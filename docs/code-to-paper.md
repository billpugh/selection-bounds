# From the paper to the code

Which file and function implements each part of the paper. Section numbers are the paper's.
Both search programs are Rust with no dependencies outside the standard library. Their source
is dense: most functions are a few long lines. This table is meant to make it readable.

## Sections 4 and 6: positions and the counting bound

| In the paper | File | Function |
|---|---|---|
| A position: a strict partial order on at most 32 elements, with a rank | `strategy-search/src/poset.rs` | `struct P`: `below[x]`, `above[x]` are bit masks of the elements below and above x |
| Adding the answer u > v, closed under transitivity | same | `P::with` |
| Removing decided elements, repeated until none is left; relabeling | same | `P::reduce` |
| The dual position | same | `P::dual` |
| Ranks 1 and 2 are decided by the bound | `strategy-search/src/search.rs` | `easy` says which positions these are; `easy_within` decides them with an exact integer calculation of the bound |
| The counting bound Φ* of a position | `strategy-search/src/bound.rs` | `all_children` returns it as `par` |
| Lemma 3 and the bound for every comparison at once | same | `Ctx::rl` enumerates the up-sets of size i-1, `Ctx::ra` those of size i; `run` turns the accumulated tables into `phi[v][u]`, the bound after u > v |
| The count of remaining answers C (Section 7), for every comparison at once | same | `all_counts` |

`all_children` picks 32-bit integers or floats for the sums according to how large Φ* can be
(`all_counts`, for the count C, uses 64-bit integers). With floats the values are rounded, so the test against the budget allows a
relative error of 1e-5 (`lim` in `W::moves`). A rounding error could make the search keep a
position it should have dropped, or drop one it should have kept. Neither can make a wrong
strategy pass the verifier.

The exhaustive search has its own copy of these in `exhaustive-search/src/poset.rs` and
`exhaustive-search/src/bound.rs`, with exact integer sums only, and with the second bound KEY
(`struct B`, `B::lb`).

## Section 7: the strategy search

Everything is in `strategy-search/src/par.rs` unless another file is named.

| In the paper | Function or field |
|---|---|
| The search at one position | `W::solve` |
| Comparisons kept: both outcomes within 2^(b-1), less the margin | `W::moves`; the margin is `T0 + T1*(b-1)` |
| The score: the count of remaining answers in the worse outcome | `W::moves`, the `cnt` branch; `all_counts` in `bound.rs` |
| The alternative score from Φ* | `W::moves`: `flog2(hi) + c * flog2(lo)`, used with `CNT=0`; `C` sets c |
| Symmetric comparisons first | `W::solve`, the block that uses `sym`; `SYM` sets the bonus, `D` the distance from the best score |
| Skipping comparisons that lead to the same two positions | `W::solve`: `done` (same pair of colors) and `seen` (same pair of hashes) |
| Width | the `w` argument of `W::solve`; `main.rs`, command `psolve`, loops from the first width to the last |
| The give-up rule | `W::need` is the fitted slack, `W::hopeless` the test; `M` is the margin, and `M=99` switches the rule off |
| The opening | the block at the top of `W::solve` and of `W::moves`; `OPEN=2`, the default, is the weaker pairing rule: pair while three fresh elements remain |
| The table: 8 bytes per position | `struct Table`, `Table::get`, `Table::put` |
| The hash, the same for isomorphic and dual positions | `poset.rs`: `P::hash`, built on `P::colors` |
| Writing the strategy | `cert` |
| The canonical form used by the writer: computed exactly, stored as a 128-bit digest | `poset.rs`: `P::canon` |

Command line, as recorded for every searched upper bound in `data/bounds.json`:

    strategy-search psolve n i budget first_width last_width seconds threads log2(table entries) file

Settings are read from the environment, and the defaults are the search the paper describes.
A recorded command names only what differs from them. Each names nothing, or names
`M=99 D=9 T0=-9`: the give-up rule and the cut on scores switched off, which is the second run
of the paper's procedure. The `threads` argument is 1 in every record.

| Variable | Default | Meaning |
|---|---|---|
| `D` | .5 | a comparison is tried only if its score is within D of the best |
| `T0`, `T1` | -.7, .12 | margin asked of both outcomes of a comparison |
| `M` | 0 | margin of the give-up rule; 99 switches it off |
| `SYM` | 100 | symmetric comparisons first; 0 switches that off |
| `CNT` | 1 | order comparisons by the count of remaining answers; 0 is the alternative score from Φ* |
| `C` | -.4 | weight of the easier outcome in the alternative score from Φ* |
| `OPEN` | 2 | the opening: 2 the weaker pairing rule, 1 pair every element, 0 none |
| `OPENMIN` | 0 | the opening applies only with at least this many elements and a budget above it |
| `FIT` | 0 | which fitted curve the give-up rule uses |

Other values of these settings are accepted (`OPEN=1 OPENMIN=20 CNT=0 SYM=0` and a value of `C`,
for example), but no record uses them.

Other commands in `main.rs` (`exact`, `test`, `speed`, `phi`, `needle` and others) and the file
`search.rs` belong to experiments and tests. No result in the paper uses them, apart from the
three small functions `easy`, `easy_within` and `flog2` in `search.rs`.

## Section 6: the exhaustive search

| In the paper | File | Function |
|---|---|---|
| The search; width 255 means every comparison | `exhaustive-search/src/search.rs` | `S::solve`, `S::moves` |
| The table keyed by a 128-bit digest of an exact canonical form | `exhaustive-search/src/poset.rs` | `P::canon` |
| Writing the refutation file | `exhaustive-search/src/refute.rs` | `write` |
| The weaker pairing rule as an option | `exhaustive-search/src/search.rs` | `S::moves`, the `pair` field (`EXHAUSTIVE_PAIR=1`) |

Commands: `exhaustive-search solve n i budget 255 seconds file 255` runs the search, and
`exhaustive-search refute n i budget seconds file` runs it and writes the refutation.
`EXHAUSTIVE_CAP` limits the number of table entries.

## Section 8: the verifiers

| In the paper | File |
|---|---|
| The strategy verifier | `verifiers/check_strategy.py` |
| Its Rust transliteration | `verifiers/check_strategy.rs` |
| The argument that an accepted file proves its bound, and that the Rust accepts only what the Python accepts | `verifiers/verifier-translation.md` |
| The refutation verifier | `verifiers/check_refutation.cpp`; the induction is stated in its header |
| Corrupting a strategy in one place and comparing verdicts | `verifiers/mutate_strategy.py` |

## Section 3: the rules

| In the paper | File |
|---|---|
| The step rule, Schönhage's rule and its companion, applied until nothing changes | `rules/` |
| Proof of Schönhage's rule | `rules/schonhage-rule.md`, and Appendix A of the paper |
