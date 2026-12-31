#!/usr/bin/env python3
"""Recompute every bound in data/bounds.json from the stated bounds and the rules.

    python3 rules/derive.py            # exit status 0 if the table is reproduced exactly
    python3 rules/derive.py --table    # also print the table

A *stated* bound is one that does not follow from another cell: a closed formula, a value
published in a paper, a strategy found by the strategy search (upper bounds), or an exhaustive
search (lower bounds).  Everything else in the table follows from the stated bounds by

    duality          V_i(n) = V_{n+1-i}(n)
    the step rule    V_i(n) >= V_i(n-1) + 1          and, through duality, V_i(n) >= V_{i-1}(n-1) + 1
    Schönhage (a)    V_i(n) >= 2 + min(V_i(n-1), V_{i-1}(n-1))
    Schönhage (b)    V_i(n) >= min(V_i(n-1) + 2, V_{i-1}(n-1) + 3, V_i(n-2) + 3)    and its dual
                     (Knuth 5.3.3, exercise 26; proofs for V in rules/schonhage-rule.md)

The step rule also carries upper bounds down: V_i(n-1) <= V_i(n) - 1.

This program takes the stated bounds named in data/bounds.json (each cell's "stated" entries),
adds the closed formulas, closes the table under the rules, and compares the result with the
"lower" and "upper" of every cell.  Standard library only.
"""
import json
import os
import sys
from math import comb

NMAX = 32
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def clog2(p, q=1):
    """ceil(log2(p/q)), in integers."""
    k = 0
    while q << k < p:
        k += 1
    while k <= 0 and p << (1 - k) <= q:
        k -= 1
    return k


def canon(n, i):
    return n, min(i, n - i + 1)


def top_rank(n):
    return (n + 1) // 2


# ---- closed formulas ---------------------------------------------------------------------------

def kislitsyn(n, t):
    """Upper bound, Kislitsyn 1964 (Knuth 5.3.3 eq. (6)): it finds the t largest in order."""
    return n - t + sum(clog2(j) for j in range(n + 2 - t, n + 1))


def hadian_sobel(n, t):
    """Upper bound, Hadian and Sobel 1969."""
    return n - t + (t - 1) * clog2(n - t + 2)


def yap(n, t):
    """Upper bound, Yap 1976, Theorem 2.4 (k = 0 is Kirkpatrick's improvement)."""
    base = hadian_sobel(n, t)
    best, m, lt, half = base, n - t + 2, clog2(t), (t - 1) // 2
    for s in range(clog2(m) + 2):
        for k in range(t + 2):
            if (2**lt + k) << s < m <= (2**lt + k + 1) << s and half > k * lt:
                best = min(best, base - half + k * lt)
    return best


def ramanan_hyafil(n, t):
    """Upper bound, Ramanan and Hyafil 1984: V_t(n) <= n + (t-1)(k-1) when
    n <= 2^k + 2^(k+1-t) + t - 2 and k >= t >= 3 (as stated in Knuth 5.3.3, answer 21)."""
    k = t
    while n > 2**k + 2 ** (k + 1 - t) + t - 2:
        k += 1
    return n + (t - 1) * (k - 1)


def rank3(n):
    """V_3(n), Kirkpatrick 1974 and Aigner 1982 (used as an upper bound; the lower bound side
    comes from Kirkpatrick's 1981 formula and the published values)."""
    return n + 1 + clog2(n - 1, 4) + clog2(n - 1, 5)


def kirkpatrick(n, t):
    """Lower bound, Kirkpatrick 1981: equation (10) and K_t(n) on p. 163.  (His Corollary 5.4 is
    printed with n-t+1 in the fraction; the proof gives the n-t+2 used here.)"""
    v = n + t - 3 + sum(clog2(n - t + 2, t + j) for j in range(t - 1))
    return max(v, (3 * n + t + 1) // 2 - 3) if 2 * t - 1 <= n < 3 * t else v


def fussenegger_gabow(n, t):
    """Lower bound, Fussenegger and Gabow 1979."""
    return n - t + clog2(comb(n, t - 1))


def formulas():
    ub, lb = {}, {}
    for n in range(2, NMAX + 1):
        for i in range(1, top_rank(n) + 1):
            c, d = (n, i), n - i + 1
            if i <= 2:
                ub[c] = lb[c] = n - 1 if i == 1 else n - 2 + clog2(n)
                continue
            ub[c] = min([rank3(n)] if i == 3 else [], default=10**6)
            ub[c] = min(ub[c], kislitsyn(n, i), hadian_sobel(n, i), hadian_sobel(n, d), yap(n, i), yap(n, d),
                        ramanan_hyafil(n, i), ramanan_hyafil(n, d))
            lb[c] = max(kirkpatrick(n, i), fussenegger_gabow(n, i))
    return ub, lb


# ---- the rules ---------------------------------------------------------------------------------

def close(ub, lb):
    """Close the lower bounds under the step rule and Schönhage's rules, and the upper bounds
    under the step rule."""
    changed = True
    while changed:
        changed = False
        for n in range(3, NMAX + 1):
            for i in range(2, top_rank(n) + 1):
                c = (n, i)
                forms = [[(1, n - 1, i)], [(1, n - 1, i - 1)],            # step rule and its dual
                         [(2, n - 1, i), (2, n - 1, i - 1)]]              # Schönhage (a)
                if n >= 5:
                    forms.append([(2, n - 1, i), (3, n - 1, i - 1), (3, n - 2, i)])        # (b)
                if n >= 5 and i >= 3:
                    forms.append([(2, n - 1, i - 1), (3, n - 1, i), (3, n - 2, i - 2)])    # (b), dual
                for form in forms:
                    v = min(lb[canon(m, r)] + gain for gain, m, r in form)
                    if v > lb[c]:
                        lb[c], changed = v, True
                for p in (canon(n - 1, i), canon(n - 1, i - 1)):
                    if ub[c] - 1 < ub[p]:
                        ub[p], changed = ub[c] - 1, True


def main():
    with open(os.path.join(ROOT, "data", "bounds.json")) as f:
        data = json.load(f)
    cells = {(c["n"], c["i"]): c for c in data["cells"]}
    ub, lb = formulas()
    stated = 0
    for c in data["cells"]:
        for side, table, better in (("upper_from", ub, min), ("lower_from", lb, max)):
            src = c[side]
            if src["kind"] != "formula":
                n, i, v = src["stated"]
                table[(n, i)] = better(table[(n, i)], v)
                stated += src["rule"] is None
    close(ub, lb)
    bad = [f"  V_{i}({n}): data/bounds.json has {c['lower']}..{c['upper']}, the rules give {lb[n, i]}..{ub[n, i]}"
           for (n, i), c in sorted(cells.items()) if (c["lower"], c["upper"]) != (lb[n, i], ub[n, i])]
    bad += [f"  V_{i}({n}): lower bound {lb[n, i]} above upper bound {ub[n, i]}" for (n, i) in ub if lb[n, i] > ub[n, i]]
    if "--table" in sys.argv:
        print("  n " + "".join(f"{'i=' + str(i):>8}" for i in range(3, 17)))
        for n in range(5, NMAX + 1):
            row = [(lb[n, i], ub[n, i]) for i in range(3, top_rank(n) + 1)]
            print(f"{n:3d} " + "".join(f"{l if l == u else f'{l}-{u}':>8}" for l, u in row))
    exact = sum(c["lower"] == c["upper"] for c in cells.values())
    print(f"{len(cells)} cells, {exact} exact; {stated} stated bounds that are not formulas")
    if bad:
        print("MISMATCH\n" + "\n".join(bad))
        sys.exit(1)
    print("every bound in data/bounds.json is reproduced from the stated bounds and the rules")


if __name__ == "__main__":
    main()
