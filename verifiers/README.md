# Verifiers

The results rest on these programs, not on the searches.

| Program | Checks | Size |
|---|---|---|
| `check_strategy.py` | a strategy file proves V_i(n) ≤ b | under 200 lines of Python, standard library only |
| `check_strategy.rs` | the same, for files too large for Python | a statement-by-statement transliteration of the Python |
| `check_refutation.cpp` | a refutation file proves V_i(n) > b | about 460 lines of C++ |

    python3 -I check_strategy.py FILE n i b

    rustc -O -o check_strategy check_strategy.rs
    ./check_strategy FILE n i b                    # CHECK_STRATEGY_THREADS sets the number of threads

    c++ -O2 -std=c++20 -pthread check_refutation.cpp -o check_refutation
    ./check_refutation FILE n i b [threads [pairing]]

Each prints a line starting with `VALID` and exits with status 0, or names the first fault.

With the word `pairing` after the number of threads, `check_refutation` assumes the weaker pairing
conjecture of the paper: at a position with three or more elements related to nothing it asks
only that the pair of the two lowest-numbered of them be covered. It then prints
`VALID IF THE WEAKER PAIRING RULE HOLDS`. This is for files written by the exhaustive search
with `EXHAUSTIVE_PAIR=1`. Without the word it asks that every incomparable pair be covered, so it
rejects any file that needs the rule (the format itself does not say how a file was written). No bound in the table is checked this way.

`check_strategy.py` is the one to read. `verifier-translation.md` argues that a file it accepts
proves its bound, and sets the Rust beside it to show that the Rust accepts only what the Python
accepts. The Python needs about 8 times the file's size in memory and about 10 minutes per
million positions, which is why the largest strategies go to the Rust.

`check_refutation.cpp` states its induction in its header. It recomputes J. Cremer's counting
bound from the definition and relies on his theorem (arXiv:2610.18740, proved in Lean) that the
bound is valid, and on the removal of decided elements, proved in the paper.

`mutate_strategy.py` changes a valid strategy file in one place, many times, and compares the
two strategy verifiers' verdicts:

    python3 -I mutate_strategy.py ./check_strategy s.txt 18 5 29 400 1
