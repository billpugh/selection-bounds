"""Compare the two strategy checkers on corrupted files.
  python3 -I mutate_strategy.py RUST_CHECKER VALID_FILE n i b [trials] [seed]
Each trial changes a valid strategy file in one place and gives the result to check_strategy.py (Python)
and to a Rust checker.  A change can leave the file a valid strategy (for example swapping the
two compared elements when both answers lead to the same position), so the test is not "everything
is rejected" but "the two checkers agree".  Both reject a repeated line.
Prints a table of verdicts by kind of change; exit status 1 if the checkers disagree anywhere."""
import collections
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SOLVED_KINDS = ["budget", "rank", "size", "mask bit", "high mask bit", "delete line", "repeat line", "swap two ids", "make it a comparison"]
MOVE_KINDS = SOLVED_KINDS[:-1] + ["first element", "second element", "swap elements", "swap children", "random child", "random child", "nearby child", "mark solved"]

def mutant(lines, rng, top=None):
    """One changed copy of `lines`: (kind of change, new lines).  `top` limits the change to the first `top` lines."""
    L = list(lines); j = rng.randrange(min(top or len(L), len(L))); head, tail = L[j].split("|"); h, t = head.split(), tail.split()
    masks = h[4].split(","); n = len(masks); kind = rng.choice(SOLVED_KINDS if t == ["solved"] else MOVE_KINDS)
    if kind == "high mask bit" and n == 32: kind = "mask bit"  # a 32-element position has no bit above its elements
    step = rng.choice([-1, 1])
    if kind == "budget": h[3] = str(max(0, int(h[3]) + step))
    elif kind == "rank": h[2] = str(max(0, int(h[2]) + step))
    elif kind == "size": h[1] = str(max(0, int(h[1]) + step))
    elif kind == "mask bit": x = rng.randrange(n); masks[x] = "%x" % (int(masks[x], 16) ^ 1 << rng.randrange(n))
    elif kind == "high mask bit": x = rng.randrange(n); masks[x] = "%x" % (int(masks[x], 16) | 1 << rng.randrange(n, 32))
    elif kind == "first element": t[0] = str(rng.randrange(n))
    elif kind == "second element": t[1] = str(rng.randrange(n))
    elif kind == "swap elements": t[0], t[1] = t[1], t[0]
    elif kind == "swap children": t[2], t[3] = t[3], t[2]
    elif kind == "random child": t[rng.choice([2, 3])] = str(rng.randrange(len(L) + 2))
    elif kind == "nearby child": x = rng.choice([2, 3]); t[x] = str(max(0, int(t[x]) + rng.choice([-2, -1, 1, 2])))
    elif kind == "mark solved": t = ["solved"]
    elif kind == "make it a comparison": t = ["0", "0", h[0], h[0]] if rng.random() < .5 else ["0", "1", "0", "0"]
    L[j] = " ".join(h[:4] + [",".join(masks)]) + " | " + " ".join(t)
    if kind == "delete line": del L[j]
    elif kind == "repeat line": L.append(lines[j])
    elif kind == "swap two ids":
        k = rng.randrange(len(L)); a, c = lines[j].split(" ", 1), lines[k].split(" ", 1); L[j], L[k] = a[0] + " " + c[1], c[0] + " " + a[1]
    return kind, L

def accepted(cmd):
    r = subprocess.run(cmd, check=False, capture_output=True, text=True)
    return r.returncode == 0 and r.stdout.startswith("VALID:")

def compare(rust, fn, n, i, b, trials=300, seed=1, top=None):
    """Run the trials; return (table of verdicts, list of unexpected disagreements)."""
    with open(fn) as f: lines = [l for l in f.read().split("\n") if l]
    rng = random.Random(seed); args = [str(n), str(i), str(b)]
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        for k in range(trials):
            kind, L = mutant(lines, rng, top); p = os.path.join(tmp, f"m{k}.txt"); jobs.append((kind, L != lines, p))
            with open(p, "w") as f: f.write("\n".join(L) + "\n")
        def both(job):
            kind, changed, p = job
            return kind, changed, accepted([sys.executable, "-I", os.path.join(HERE, "check_strategy.py"), p, *args]), accepted([rust, p, *args])
        with ThreadPoolExecutor(8) as ex: results = list(ex.map(both, jobs))
    table = collections.Counter(results)
    wrong = [r for r in results if r[2] != r[3]]
    return table, wrong

if __name__ == "__main__":
    rust, fn, n, i, b = sys.argv[1:6]; trials = int(sys.argv[6]) if len(sys.argv) > 6 else 300; seed = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    table, wrong = compare(rust, fn, n, i, b, trials, seed)
    word = {True: "accepts", False: "rejects"}
    for (kind, changed, py, rs), count in sorted(table.items()):
        print(f"{kind:22s} {'changed  ' if changed else 'unchanged'}  Python {word[py]}  Rust {word[rs]}  {count:4d}")
    print(f"{sum(table.values())} trials, {len(wrong)} unexpected disagreements")
    sys.exit(1 if wrong else 0)
