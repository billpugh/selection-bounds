# Data

Two files hold the table of bounds. `bounds.csv` is the short one: a row per cell with the two
bounds and where each comes from. `bounds.json` has the same cells with everything else: the
commands that regenerate each strategy, hashes, and how each lower bound was derived.

## `bounds.csv`

One row for each V_i(n) with 5 ≤ n ≤ 32 and 3 ≤ i ≤ ⌈n/2⌉. Columns: `n`, `i`, `lower`, `upper`,
`exact` (yes when the two are equal), `lower_kind`, `lower_by`, `lower_rule`, `upper_kind`,
`upper_by` (as `lower_from` and `upper_from` below), for an upper bound found by the strategy
search, `strategy_positions` and `strategy_sha256`, and `lower_if_weaker_pairing_rule` (below;
empty for most cells).

## `bounds.json`

One entry in `cells` for each V_i(n) with 5 ≤ n ≤ 32 and 3 ≤ i ≤ ⌈n/2⌉ (210 cells). Larger
ranks follow from V_i(n) = V_{n+1−i}(n); ranks 1 and 2 are closed formulas.

| Field | Meaning |
|---|---|
| `n`, `i` | the cell |
| `lower`, `upper` | the bounds; the value is exact when they are equal |
| `upper_from`, `lower_from` | where each bound comes from (below) |
| `lower_by_trust` | the lower bound from formulas alone; with published values added; with our exhaustive searches added |
| `strategy` | present when the strategy search has a strategy for `upper` (below) |
| `lower_if_weaker_pairing_rule` | present on a few cells: a larger lower bound that holds only if the weaker pairing rule is true (below) |

`upper_from` and `lower_from`:

| Field | Meaning |
|---|---|
| `kind` | `formula`, `published`, `strategy search` (upper bounds, this work) or `exhaustive search` (lower bounds, this work) |
| `by` | the formula, the publication, or `this work`. Credit goes to whoever published first |
| `step` | the stage of the history at which the bound entered the table; `sources` at the top of the file gives the citation for each |
| `stated` | `[n, i, value]`: the stated bound this one descends from. It is the cell itself unless `rule` is set |
| `rule` | the last rule applied to reach this cell, or `null` when the bound is stated for this cell |
| `refutation_file_checked` | for `exhaustive search` only: whether the search's refutation file was accepted by `verifiers/check_refutation.cpp` |

`python3 rules/derive.py` recomputes every `lower` and `upper` from the stated bounds and the
rules and fails on any difference.

`strategy`:

| Field | Meaning |
|---|---|
| `command`, `env`, `args` | the run that writes the strategy; `OUT` is the output file. One thread, so the run is deterministic. The time limit in the command is set to 1,000,000 s: the limit only stops a run and does not change the file, and the limits we ran with (5 minutes to 8 hours) were sized for our machine |
| `positions` | lines in the strategy file |
| `sha256` | of the uncompressed strategy file |
| `seconds`, `timed_on` | time of the search when it was recorded |
| `accepted_by` | the verifier that accepted the file |
| `stored` | the compressed file in `data/strategies`, or `null` when the strategy has more than 100,000 positions and must be regenerated |

A strategy record is given for every cell where the strategy search reaches the upper bound,
including cells where the bound was first published by someone else. `upper_from` says who has
the credit.

### A lower bound that depends on the weaker pairing rule

The weaker pairing rule says that in a position where three or more elements are related to
nothing, comparing two of them is a best move. It is not proved; we know no counterexample.
An exhaustive search restricted to strategies that follow the rule is much smaller, and when
it finds no strategy it gives a lower bound that holds only if the rule is true. Such a bound
is never in `lower`. Where one exists and has not been confirmed by a search with no
assumption, the cell has `lower_if_weaker_pairing_rule` with `lower` (the larger bound),
`exact_if_true` (whether it meets `upper`) and `from` (the search, or the cells and rules it
follows from). Where the search also wrote a refutation file, `refutation` gives the command
that regenerates it, its SHA-256 and size, and the verifier run that accepted it. That run uses
the verifier's option `pairing`, and its verdict is `VALID IF THE WEAKER PAIRING RULE HOLDS`;
these files are not in `data/refutations/manifest.json`, which lists only refutations that
assume nothing.

`exhaustive_searches` lists the lower bounds that rest on an exhaustive search of ours: the
budget refuted, whether a refutation file was written and accepted, and how many positions it
has. `also_by_cremer_dfpn` marks the two that J. Cremer's df-pn solver, run by us unchanged,
also refuted; that solver gives no file to check.

## `strategies/`

`N-I-B.txt.xz` is a strategy that finds the I-th largest of N elements in at most B comparisons.
Each line is a position:

    id n i budget below0,below1,.. | u v id_if_u>v id_if_v>u
    id n i budget below0,below1,.. | solved

`below` is, for each element, the hexadecimal mask of the elements known to be smaller. The first
line is the starting position. `verifiers/check_strategy.py` states the conditions a file must
meet, and `verifiers/verifier-translation.md` argues that they prove the bound.

    xz -dc data/strategies/19-9-35.txt.xz > s.txt && python3 -I verifiers/check_strategy.py s.txt 19 9 35

## `refutations/`

`manifest.json` has one entry per refutation file: the command that writes it (build features,
environment, arguments), its size and SHA-256, the counts the verifier reports, and the time and
memory that the search and the check used when the verdict was recorded. `README.md` and the
logs give the same runs in prose. The files are 7 MB to 67 GB; only the smallest,
`r-23-3-29.txt.gz`, is stored. `python3 replicate.py refutation N I` regenerates and checks one. Program names in the
logs were changed to the names used here.
