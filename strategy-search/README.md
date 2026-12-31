# The upper-bound strategy search

A search for a selection strategy within a fixed budget: given n, i and b it looks for a way to
find the i-th largest of n elements with at most b comparisons in the worst case. When it finds
one it writes the strategy to a file. `verifiers/check_strategy.py` then decides whether that
file proves V_i(n) ≤ b.

About 780 lines of Rust, standard library only.

    cargo build --release
    # psolve n i budget width_from width_to seconds threads log2(table entries) [strategy file]
    target/release/strategy-search psolve 19 9 35 4 4 300 1 29 out.txt
    python3 -I ../verifiers/check_strategy.py out.txt 19 9 35

## What a result means

- `FOUND`, and a strategy file that a verifier accepts: the upper bound is proved.
- `FOUND` without an accepted file: nothing is proved. The strategy writer can fail.
- `no` or `limit`: nothing is proved. The search tries only `width` comparisons at each position
  and gives up on positions that look too hard, so it can miss strategies that exist.

## Arguments

| Argument | Meaning |
|---|---|
| `width_from`, `width_to` | the number of comparisons tried at each position; the search runs once for each width in the range and stops at the first success |
| `seconds` | time limit |
| `threads` | 1 for a reproducible run (see below) |
| `log2(table entries)` | size of the table of positions; each entry takes 8 bytes, so 29 means 4 GB |

## Settings

The settings are environment variables. `data/bounds.json` records the settings of every run.

| Setting | Meaning |
|---|---|
| `C` | weight of the easier outcome when comparisons are ranked by the counting bound of their two outcomes |
| `CNT=1` | rank comparisons by the number of (answer, set of larger elements) pairs left in the worse outcome instead |
| `SYM`, `D` | among comparisons whose score is within `D` of the best, try first those between two elements that play the same role in the position (`SYM` is the bonus); comparisons further than `D` from the best are not tried |
| `M`, `T0`, `T1`, `FIT` | the give-up rule: a position is abandoned when its budget leaves too little room above the counting bound. `M` is the margin, `T0 + T1·b` the room required of each outcome of a comparison, `FIT` selects the fitted curve. `M=99 T0=-9` turns the rule off |
| `OPEN`, `OPENMIN` | the opening, used in positions where every element is related to at most one other. `2` (default): while three or more elements are related to nothing, compare two of them and try nothing else. `1`: the same while two or more are. `0`: no forced opening. `OPENMIN` (default 0) limits the opening to problems with at least that many elements and a larger budget |

None of the settings can make a verifier accept an invalid strategy. They decide which
strategies are found, and how fast.

## Reproducing a strategy

With one thread the same command writes the same file, byte for byte; `data/bounds.json` gives
the SHA-256 of each. With several threads the strategy found can differ from run to run. It is
still a proof if a verifier accepts it.

A table entry stores budgets in 7 bits, so budgets up to 126 are accepted.

## Other commands

    target/release/strategy-search exact 12 5     # V_5(12) = 19 by exhaustive search of a small problem

`exact` tries every comparison; its only pruning is the counting bound. It is practical for n up
to about 13. `main.rs` also holds experimental modes from the work that led here (`pn`, `mine`,
`feats`, `slack`, `needle`, `speed`); no result uses them.

## Where things are

| File | Contents |
|---|---|
| `src/poset.rs` | positions: a partial order as bit masks, adding a comparison, removing decided elements, hashing, the canonical form (computed exactly, kept as a 128-bit digest) used when a strategy is written |
| `src/bound.rs` | the counting bound of a position and of every outcome of every comparison, in one pass over the up-sets |
| `src/par.rs` | the search used for all results (`psolve`): ranking, give-up rule, shared table, strategy writer |
| `src/search.rs` | a single-threaded variant (`solve`) and the exhaustive solver for small problems (`exact`) |
| `src/main.rs` | the command line |

`docs/code-to-paper.md` maps these to the sections of the paper.

The counting bound is due to J. Cremer (arXiv:2610.18740). This code is research code: the bounds
rest on the verifier, not on this program being right.
