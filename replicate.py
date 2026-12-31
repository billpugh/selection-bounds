#!/usr/bin/env python3
"""Replicate the results of the paper.

    python3 replicate.py quick              # minutes
    python3 replicate.py standard           # a few CPU-hours: adds every strategy recorded at 10 minutes or less
    python3 replicate.py full               # about 39 CPU-hours; the search's table needs up to 16 GB: every strategy
    python3 replicate.py refutation N I     # one refutation of data/refutations/manifest.json
    python3 replicate.py cell N I           # one cell: regenerate its strategy and verify it

Options:  --jobs K   searches and checks run at once (default 4; a search can use several GB)

quick does this:
  1. recomputes every bound of data/bounds.json from the stated bounds and the rules (rules/derive.py);
  2. builds the two search programs and the two compiled verifiers;
  3. checks every strategy stored in data/strategies: its SHA-256 against data/bounds.json, then
     the Python verifier verifiers/check_strategy.py and its Rust transliteration;
  4. regenerates eight strategies with the strategy search and compares their SHA-256;
  5. settles one small cell from scratch, V_5(12) = 19: a strategy for 19 and a refutation of 18,
     each written to a file and accepted by its verifier;
  6. checks the stored refutation file for V_3(23) > 29;
  7. regenerates the refutation file for V_4(19) > 27 with the exhaustive search (90 MB, under a
     minute), compares its SHA-256 with the recorded one, and checks it. The file is not kept.

refutation regenerates one refutation file, compares its SHA-256 with the manifest and checks it.
The five largest take 11 minutes to 10 hours to write, 1.4 to 67 GB of disk and up to 115 GB of
memory; the manifest gives the figures for each. No level runs them for you: full regenerates
every strategy but, like quick, checks only the two small refutations.

standard and full add, for more cells, what step 4 does, and run a verifier on each regenerated
strategy: the Python verifier up to a million positions, the Rust transliteration above that.

The exit status is 0 only if every check passed.  Needs Python 3.9+, cargo and rustc, and a C++20
compiler.  Standard library only.
"""
import argparse
import gzip
import hashlib
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(ROOT, "build")
PY_VERIFIER = os.path.join(ROOT, "verifiers", "check_strategy.py")
PYTHON_LIMIT = 1_000_000     # above this many positions the Rust transliteration is used
QUICK_CELLS = [(12, 6), (16, 8), (19, 9), (20, 6), (22, 4), (22, 11), (26, 4), (32, 6)]
failures = []


def say(text=""):
    print(text, flush=True)


def fail(text):
    failures.append(text)
    say("  FAILED: " + text)


def run(cmd, **kw):
    return subprocess.run(cmd, check=False, capture_output=True, text=True, **kw)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def build():
    """Build the programs; returns their paths."""
    os.makedirs(BUILD, exist_ok=True)
    out = {}
    for name in ("strategy-search", "exhaustive-search"):
        target = os.path.join(BUILD, "target-" + name)
        r = run(["cargo", "build", "--release", "--target-dir", target], cwd=os.path.join(ROOT, name))
        if r.returncode:
            sys.exit(f"could not build {name}:\n{r.stderr[-2000:]}")
        out[name] = os.path.join(target, "release", name)
    out["check_strategy"] = os.path.join(BUILD, "check_strategy")
    r = run(["rustc", "-O", "-o", out["check_strategy"], os.path.join(ROOT, "verifiers", "check_strategy.rs")])
    if r.returncode:
        sys.exit(f"could not build verifiers/check_strategy.rs:\n{r.stderr[-2000:]}")
    out["check_refutation"] = os.path.join(BUILD, "check_refutation")
    cxx = os.environ.get("CXX", "c++")
    r = run([cxx, "-O2", "-std=c++20", "-pthread", os.path.join(ROOT, "verifiers", "check_refutation.cpp"), "-o", out["check_refutation"]])
    if r.returncode:
        sys.exit(f"could not build verifiers/check_refutation.cpp:\n{r.stderr[-2000:]}")
    return out


def verify(prog, path, n, i, b, python, rust):
    """Run the chosen verifiers on a strategy file; returns the list of those that did not accept it."""
    bad = []
    args = [path, str(n), str(i), str(b)]
    if python:
        r = run([sys.executable, "-I", PY_VERIFIER, *args])
        if r.returncode or not r.stdout.startswith("VALID"):
            bad.append("check_strategy.py")
    if rust:
        r = run([prog["check_strategy"], *args])
        if r.returncode or not r.stdout.startswith("VALID"):
            bad.append("check_strategy.rs")
    return bad


def check_stored(prog, cell):
    n, i, b, s = cell["n"], cell["i"], cell["upper"], cell["strategy"]
    with tempfile.TemporaryDirectory() as tmp:
        f = os.path.join(tmp, "s.txt")
        with lzma.open(os.path.join(ROOT, s["stored"]), "rb") as src, open(f, "wb") as dst:
            shutil.copyfileobj(src, dst)
        if sha256(f) != s["sha256"]:
            return f"V_{i}({n}) <= {b}: {s['stored']} does not have the recorded SHA-256"
        bad = verify(prog, f, n, i, b, python=True, rust=True)
    return f"V_{i}({n}) <= {b}: {s['stored']} not accepted by {' and '.join(bad)}" if bad else None


SETTINGS = ("M", "D", "T0", "T1", "FIT", "C", "OPEN", "OPENMIN", "CNT", "SYM", "LOAD", "KR", "NTOP", "BTOP", "WTOP",
            "NSMALL", "WSMALL", "BEST1", "BESTLOG", "KEYLOG", "BYN",
            "EXHAUSTIVE_PAIR", "EXHAUSTIVE_CAP", "EXHAUSTIVE_W0", "EXHAUSTIVE_MONO")


def clean_env(record):
    """The environment for a recorded search: the search's settings are read from the environment,
    so any the caller happens to have set are removed before the record's own are added."""
    env = {k: v for k, v in os.environ.items() if k not in SETTINGS}
    env.update(record)
    return env

def regenerate(prog, cell):
    n, i, b, s = cell["n"], cell["i"], cell["upper"], cell["strategy"]
    t = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        f = os.path.join(tmp, "s.txt")
        r = run([prog["strategy-search"], *s["args"], f], env=clean_env(s["env"]))
        if "FOUND" not in r.stdout or not os.path.exists(f):
            return f"V_{i}({n}) <= {b}: the search wrote no strategy"
        same = sha256(f) == s["sha256"]
        python = s["positions"] <= PYTHON_LIMIT
        bad = verify(prog, f, n, i, b, python=python, rust=not python)
    name = "check_strategy.py" if python else "check_strategy.rs"
    if bad:
        return f"V_{i}({n}) <= {b}: regenerated strategy not accepted by {name}"
    if not same:
        # A different file that the verifier accepts still proves the bound.
        return f"V_{i}({n}) <= {b}: regenerated strategy is accepted by {name}, but its SHA-256 differs from the record"
    say(f"  V_{i}({n}) <= {b}: {s['positions']:,} positions, SHA-256 matches, {name} accepts  [{time.time() - t:.0f} s]")
    return None


def in_parallel(fn, prog, cells, jobs):
    with ThreadPoolExecutor(jobs) as ex:
        for problem in ex.map(lambda c: fn(prog, c), cells):
            if problem:
                fail(problem)


def small_cell(prog):
    """V_5(12) = 19 from scratch, both directions with a checked file."""
    with tempfile.TemporaryDirectory() as tmp:
        s, r = os.path.join(tmp, "s.txt"), os.path.join(tmp, "r.txt")
        out = run([prog["exhaustive-search"], "solve", "12", "5", "19", "255", "600", s, "255"], env=clean_env({})).stdout
        if "FOUND" not in out or verify(prog, s, 12, 5, 19, python=True, rust=True):
            fail("V_5(12) <= 19: no accepted strategy")
        out = run([prog["exhaustive-search"], "refute", "12", "5", "18", "600", r], env=clean_env({})).stdout
        chk = run([prog["check_refutation"], r, "12", "5", "18", "2"])
        if "V_5(12) > 18" not in out or chk.returncode or not chk.stdout.startswith("VALID"):
            fail("V_5(12) > 18: no accepted refutation")
        out = run([prog["strategy-search"], "exact", "12", "5"]).stdout
        if "V_5(12) = 19" not in out:
            fail("strategy-search exact 12 5 did not print V_5(12) = 19")
        stored = os.path.join(ROOT, "data", "refutations", "r-23-3-29.txt.gz")
        big = os.path.join(tmp, "r23.txt")
        with gzip.open(stored, "rb") as src, open(big, "wb") as dst:
            shutil.copyfileobj(src, dst)
        chk = run([prog["check_refutation"], big, "23", "3", "29", "4"])
        if chk.returncode or not chk.stdout.startswith("VALID"):
            fail("V_3(23) > 29: the stored refutation file was not accepted")


def manifest_entry(n, i):
    with open(os.path.join(ROOT, "data", "refutations", "manifest.json")) as f:
        entries = json.load(f)["refutations"]
    found = [e for e in entries if (e["n"], e["i"]) == (n, i)]
    if not found:
        sys.exit(f"data/refutations/manifest.json has no refutation for n = {n}, i = {i}")
    return found[0]


def regenerated_refutation(prog, n, i, threads=4, keep_in=None):
    """One refutation of the manifest: written again, compared with its SHA-256, and checked."""
    e = manifest_entry(n, i)
    claim, b = e["claim"], e["budget"]
    search = prog["exhaustive-search"]
    if e["build_features"]:
        # a second build, with the wider arithmetic this refutation needs
        target = os.path.join(BUILD, "target-exhaustive-search-" + e["build_features"])
        r = run(["cargo", "build", "--release", "--features", e["build_features"], "--target-dir", target],
                cwd=os.path.join(ROOT, "exhaustive-search"))
        if r.returncode:
            sys.exit(f"could not build exhaustive-search with {e['build_features']}:\n{r.stderr[-2000:]}")
        search = os.path.join(target, "release", "exhaustive-search")
    with tempfile.TemporaryDirectory(dir=keep_in) as tmp:
        f = os.path.join(tmp, e["file"])
        out = run([search, *e["args"], f], env=clean_env(e["env"])).stdout
        if claim not in out:
            return fail(f"{claim}: the exhaustive search wrote no refutation")
        if sha256(f) != e["sha256"]:
            fail(f"{claim}: the regenerated refutation differs from the recorded SHA-256")
        chk = run([prog["check_refutation"], f, str(n), str(i), str(b), str(threads)])
        if chk.returncode or not chk.stdout.startswith("VALID"):
            fail(f"{claim}: the regenerated refutation was not accepted")
        else:
            say("  " + chk.stdout.strip())


def main():
    ap = argparse.ArgumentParser(description="Replicate the results of the paper.", epilog=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("level", choices=("quick", "standard", "full", "cell", "refutation"))
    ap.add_argument("cell", nargs="*", type=int, metavar="N I")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--tmp", help="folder for the refutation file while it is checked (default: the system's)")
    a = ap.parse_args()
    with open(os.path.join(ROOT, "data", "bounds.json")) as f:
        cells = json.load(f)["cells"]
    with_strategy = [c for c in cells if "strategy" in c]
    t0 = time.time()

    if a.level == "refutation":
        if len(a.cell) != 2:
            ap.error("refutation needs N and I")
        e = manifest_entry(*a.cell)
        say(f"{e['claim']}: {e['size']} file; the recorded search took {e['search']['seconds']} s on one core of an {e['search']['machine']}")
        regenerated_refutation(build(), *a.cell, threads=a.jobs, keep_in=a.tmp)
        if not failures:
            say("  SHA-256 matches the manifest; refutation accepted")
    elif a.level == "cell":
        if len(a.cell) != 2:
            ap.error("cell needs N and I")
        n, i = a.cell[0], min(a.cell[1], a.cell[0] + 1 - a.cell[1])
        chosen = [c for c in with_strategy if (c["n"], c["i"]) == (n, i)]
        if not chosen:
            sys.exit(f"V_{i}({n}) has no strategy record in data/bounds.json")
        s = chosen[0]["strategy"]
        say(f"{s['command']}\n(recorded: {s['seconds']} s on one {s['timed_on']})")
        in_parallel(regenerate, build(), chosen, 1)
    else:
        say("1. bounds from the stated bounds and the rules")
        r = run([sys.executable, "-I", os.path.join(ROOT, "rules", "derive.py")])
        say("  " + r.stdout.strip().replace("\n", "\n  "))
        if r.returncode:
            fail("rules/derive.py does not reproduce data/bounds.json")
        say("2. building the search programs and the verifiers")
        prog = build()
        stored = [c for c in with_strategy if c["strategy"]["stored"]]
        say(f"3. {len(stored)} stored strategies: SHA-256, check_strategy.py, check_strategy.rs")
        if not stored:
            fail("no stored strategies in data/strategies")
        before = len(failures)
        in_parallel(check_stored, prog, stored, a.jobs)
        if len(failures) == before:
            say(f"  all {len(stored)} accepted by both verifiers, {sum(c['strategy']['positions'] for c in stored):,} positions")
        if a.level == "quick":
            chosen = [c for c in with_strategy if (c["n"], c["i"]) in QUICK_CELLS]
        else:
            limit = 600 if a.level == "standard" else float("inf")
            chosen = sorted((c for c in with_strategy if c["strategy"]["seconds"] <= limit), key=lambda c: -c["strategy"]["seconds"])
        secs = sum(c["strategy"]["seconds"] for c in chosen)
        cost = f"{secs} s" if secs < 3600 else f"{secs / 3600:.1f} CPU-hours"
        say(f"4. regenerating {len(chosen)} strategies (recorded search time {cost}; checking takes about as long again)")
        if a.level == "full":
            say("  the largest searches use a table of 16 GB each; choose --jobs to fit your memory")
        in_parallel(regenerate, prog, chosen, a.jobs)
        say("5. V_5(12) = 19 from scratch, and 6. the stored refutation of V_3(23) <= 29")
        before = len(failures)
        small_cell(prog)
        if len(failures) == before:
            say("  strategy for 19 accepted; refutation of 18 accepted; stored refutation accepted")
        say("7. the refutation of V_4(19) <= 27, regenerated")
        before = len(failures)
        regenerated_refutation(prog, 19, 4)
        if len(failures) == before:
            say("  SHA-256 matches the manifest; refutation accepted")

    say(f"\n{time.time() - t0:.0f} s")
    if failures:
        say(f"{len(failures)} FAILED:\n  " + "\n  ".join(failures))
        sys.exit(1)
    say("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
