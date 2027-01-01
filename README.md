# Bounds for selection with few comparisons

V_i(n) is the number of comparisons needed, in the worst case, to find the i-th largest of n
distinct elements. This repository holds the programs, the data and the certificates behind the
paper *Improved bounds on selecting the i-th largest of n elements for n ≤ 32*: a table of
lower and upper bounds for every n ≤ 32.

The paper is on arXiv: William Pugh, *Improved bounds on selecting the i-th largest of n elements
for n ≤ 32*, [arXiv:2612.49678](https://arxiv.org/abs/2612.49678), December 2026. The tag `arxiv-v1`
marks the revision of this repository whose `paper/` directory is the source of version 1.

## What is here

| Directory | Contents |
|---|---|
| `strategy-search/` | the upper-bound strategy search (Rust). It writes strategies |
| `exhaustive-search/` | the lower-bound exhaustive search (Rust). It writes refutations |
| `verifiers/` | the programs that check strategies and refutations; the results rest on these |
| `rules/` | the rules that carry bounds from cell to cell, with a proof of Schönhage's rule |
| `data/bounds.json` | every cell: bounds, sources, and the command, size and SHA-256 of each strategy |
| `data/strategies/` | the strategy files of up to 100,000 positions |
| `data/refutations/` | the records of the checked refutations |
| `docs/index.html` | the bounds map, a page that shows the table and its history; served at https://billpugh.github.io/selection-bounds/ |
| `paper/` | the paper |
| `docs/code-to-paper.md` | which file implements which section of the paper |
| `replicate.py` | one command to check the results |

## How a bound is justified

- **An upper bound** V_i(n) ≤ b found by search is backed by a strategy file: one line for each
  position the strategy can reach, with the comparison to make and where each answer leads.
  `verifiers/check_strategy.py`, under 200 lines of Python, checks it.
- **A lower bound** V_i(n) > b from the exhaustive search is backed, in all seven such
  searches, by a refutation file that `verifiers/check_refutation.cpp`, about 460 lines, checks. That
  verifier relies on a published theorem; `verifiers/README.md` says which.
- **Every other bound** is a published formula, a published value, or follows from the above
  by the step rule and Schönhage's rule. `rules/derive.py` recomputes all of them.

A search that ends without a strategy proves nothing unless it was exhaustive.

## Replicating

    python3 replicate.py quick       # minutes
    python3 replicate.py standard    # a few CPU-hours
    python3 replicate.py full        # about 39 CPU-hours; the search's table needs up to 16 GB
    python3 replicate.py cell 19 9   # one cell

Needs Python 3.9 or later, Rust (cargo and rustc) and a C++20 compiler. Nothing else is
downloaded or installed.

`quick` recomputes the table from the stated bounds and the rules, checks every stored strategy
with both strategy verifiers, regenerates eight strategies and compares their hashes, settles
V_5(12) = 19 from scratch in both directions, checks one stored refutation, and regenerates
and checks a second (90 MB, under a minute).

`standard` and `full` regenerate more strategies, `full` all of them (the 39 CPU-hours are the
searches; verifying comes on top). No level regenerates the five largest refutations: each has
its own command, `python3 replicate.py refutation N I`.

## What is stored and what must be regenerated

The strategy search reaches the upper bound in 205 cells. For 151 of them the strategy has at
most 100,000 positions and is stored in `data/strategies`. The other 54 strategies have up to
78 million positions and are too large to store. For those, `data/bounds.json` gives the exact
command and the SHA-256 of the file it writes. The search is deterministic, so
running the command reproduces the file; the hash shows that it is the file we found and
checked. Regenerating all 54 takes about 39 CPU-hours; the slowest takes six hours, and the
largest table is 16 GB.

Refutation files are 7 MB to 67 GB. One is stored; `data/refutations/README.md` gives the
command, size, SHA-256 and verifier output for each.

## Tests

    python3 -m pytest tests          # needs pytest and rustc

## Credit and licenses

Credit for a bound goes to whoever published it first; `data/bounds.json` names the source of
every bound. The counting bound used by both searches and by the refutation verifier is due to
J. Cremer (arXiv:2610.18740).

Our programs were written with Cremer's published code at hand (github.com/JCremerr/selection-7-of-16,
CC BY 4.0). No file of his is included here. A comparison of the two sources found only a few
short helpers of the same form as his: an iterator over the set bits of a word, and a
rounded-up base-2 logarithm.

The programs are under the MIT license (`LICENSE`). The data, the map, the paper and the
documentation are under CC BY 4.0 (`LICENSE-data`).
