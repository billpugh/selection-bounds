# The lower-bound exhaustive search

A search that tries every comparison at every position. If it ends without finding a strategy
for V_i(n) within b comparisons, there is none, so V_i(n) ≥ b + 1. It can write what it refuted
to a file that `verifiers/check_refutation.cpp` checks.

About 300 lines of Rust, standard library only.

    cargo build --release                  # add --features w64 for the larger problems (see below)

    # an exhaustive search: width 255 means every comparison, and the last argument starts at that width
    target/release/exhaustive-search solve 12 5 18 255 600 out.txt 255
    #   "not found" at width 255 means V_5(12) > 18

    # the same search, then a refutation file for the verifier
    target/release/exhaustive-search refute 23 3 29 3000 r.txt
    c++ -O2 -std=c++20 -pthread ../verifiers/check_refutation.cpp -o check_refutation
    ./check_refutation r.txt 23 3 29 8      # proves V_3(23) > 29, or prints the first fault

## Commands

| Command | Meaning |
|---|---|
| `solve n i budget maxwidth seconds file [first width]` | search with 1, 2, ... `maxwidth` comparisons per position, stopping at the first success; a strategy found is written to `file` in the format of `verifiers/check_strategy.py`. Only a run at width 255 is exhaustive |
| `refute n i budget seconds file` | exhaustive search; if no strategy exists, write the refutation to `file` (n ≤ 30) |

## What a result means

- `not found` at width 255, without `timeout`: no strategy exists within the budget. This is a
  lower bound that rests on this program, on the counting bound and on the removal of decided
  elements.
- A refutation file that `check_refutation.cpp` accepts: the same lower bound, resting on the
  refutation verifier in place of this program.
- `not found` at a smaller width, or `timeout`: nothing is proved.
- With `EXHAUSTIVE_PAIR=1`, `refute` writes a file that `check_refutation ... pairing` accepts.
  It is a lower bound only if the weaker pairing conjecture is true.

## Settings

| Setting | Meaning |
|---|---|
| `EXHAUSTIVE_CAP` | the number of positions the table may hold (default 24,000,000); when it is exceeded the search stops and reports `timeout`, which proves nothing |
| `EXHAUSTIVE_W0` | first width, when the last argument of `solve` is not given |
| `EXHAUSTIVE_PAIR=1` | **changes what a failed search means.** While three or more elements of the position are related to nothing, the only comparison tried is between two of them. A search that fails under this rule is a lower bound only if the weaker pairing conjecture of the paper is true. No bound in the table uses it. A strategy found under it is still valid |

The feature `w64` uses 64-bit counts in the counting bound. The program stops with "needs
--features w64" when a problem needs it.

## Where things are

| File | Contents |
|---|---|
| `src/poset.rs` | positions, adding a comparison, removing decided elements, the exact canonical form and its 128-bit digest, which is the table key |
| `src/bound.rs` | the counting bound of a position and of every outcome of every comparison, in one pass |
| `src/search.rs` | the search and the strategy writer |
| `src/refute.rs` | the refutation writer |
| `src/main.rs` | the command line; `table` and `bench` are test and timing modes |

`docs/code-to-paper.md` maps these to the sections of the paper.

The counting bound is due to J. Cremer (arXiv:2610.18740).
