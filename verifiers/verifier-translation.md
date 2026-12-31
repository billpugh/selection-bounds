# The strategy verifier and its Rust transliteration

Every upper bound we found by search is backed by a strategy file. Two programs check such a
file:

- `verifiers/check_strategy.py`, under 200 lines of Python. This is the reference. A reader
  who wants to trust our upper bounds reads this file.
- `verifiers/check_strategy.rs`, a function-by-function transliteration of that file
  into Rust. It exists because Python needs about ten minutes and several gigabytes per
  million positions, and the largest strategy has 78 million positions.

This note makes two arguments.

1. If `check_strategy.py` prints `VALID` for a file, the bound it names is true.
2. If `check_strategy.rs` prints `VALID` for a file, `check_strategy.py` prints `VALID` for it too.

Only that direction of 2 is needed. A verifier that wrongly rejects a file costs us a result. It
never admits a false one. Where the two programs differ, the Rust one is the stricter.

## The strategy file

One line per position:

    id n i budget below0,below1,.. | u v id_if_u>v id_if_v>u
    id n i budget below0           | solved

A position asks for the i-th largest of n elements, numbered 0 to n-1, with `budget`
comparisons left. `below_x` is a hexadecimal mask of the elements already known to be smaller
than element x. A line either says the position is solved, or names the two elements to compare and
the position to go to for each answer.

## 1. Why the Python verifier's conditions are enough

The verifier checks, for every line of the file:

- **(root)** No id is used twice, and the position with id 0 has the n, i and budget given on
  the command line, and all its masks are zero. (Python keeps positions in a dictionary, where
  a repeated id would silently replace the earlier line, so `read` refuses one. Found by the
  Codex review of 2026-12-28.)
- **(order)** The masks are a strict partial order: no element is below itself, and whenever b
  is below a, everything below b is below a. This is the function `closed`.
- **(solved)** A solved position has n = 1 and i = 1.
- **(move)** Any other position names two different elements u and v, neither known to be above
  the other, and has budget at least 1.
- **(children)** For each of the two answers, the stored child has budget exactly one less, and
  it is isomorphic to the position that the answer leads to. The function `child` computes that
  position; the function `iso` tests isomorphism.

**The range of i.** The verifier has no explicit test that 1 ≤ i ≤ n, and needs none. Every
line has n ≥ 1, because it has at least one mask. A line with n = 1 and i ≠ 1 fails both the
solved test and the test that u and v differ. For n ≥ 2, if a child were stored with i ≤ 0 or
i > n, then on its own line `child` would remove every element, and the result has no elements,
which matches no stored position. So every position that the induction reaches has 1 ≤ i ≤ n.

**What `child` computes.** Take the answer "u is larger than v". Every element that is u or
above u gains v and everything below v. Given that the masks were a strict partial order and u
and v were unordered, the result is again a strict partial order, and every relation in it
follows from the old relations and the answer. Then `child` removes elements that cannot be the
one asked for:

- An element with at least i remaining elements above it is smaller than the answer. Removing
  it leaves the answer the i-th largest of the rest.
- An element with at least (number remaining) - i + 1 remaining elements below it is larger
  than the answer. Removing it leaves the answer the (i - 1)-th largest of
  the rest, so i falls by the number of such elements.

It repeats until nothing more can be removed, then renumbers the remaining elements in order.
An element that qualifies for both removals would be a contradiction, and the verifier rejects
the file.

**Claim.** If a file passes, then for every line (n, i, budget, masks) in it: given n elements
about which exactly the relations in the masks are known, the i-th largest can be found with
at most `budget` further comparisons, whatever the answers.

**Proof**, by induction on the budget. A solved line has one element and asks for the largest,
which needs no comparison. Otherwise the line compares u and v. Both answers are possible,
because the masks are a strict partial order in which u and v are unordered. For each answer,
`child` gives a position that has the same answer as the true situation and whose relations all
hold. The stored child is isomorphic to it and has budget one less, so by induction the element
asked for can be found there in budget - 1 comparisons, by carrying the stored child's
strategy across the isomorphism. One comparison plus budget - 1 is budget. Budgets fall by one
along every edge and are never negative, so the induction is well founded and the file cannot
argue in a circle. ∎

By (root), the claim for the position with id 0 is V_i(n) ≤ budget.

## 2. Why the Rust program accepts only what the Python accepts

`check_strategy.rs` has the Python's functions under the same names: `bit`, `closed`, `child`,
`cols`, `iso` (with its inner `go`), `read` and `check`, and `run` for the Python's `main`. Each Python
statement is quoted in a comment directly above the Rust that stands for it. Those functions
are about 170 lines of Rust without comments; reading the file takes another 70.

### Statement by statement

| Python | Rust | Remark |
|---|---|---|
| `bit` | `bit` | The same shift and mask. |
| `closed`: two nested loops that return False at the first fault | `closed`: one expression with iterators, true exactly when no fault exists | The test on each pair is the same; `&` is parenthesized the same way. |
| `child`: build the new masks | the first loop in `child` | Same formula. `1<<v` is safe because v < n ≤ 32. |
| `child`: `alive`, `small`, `big` as sets | the same names as 32-bit masks | A set of elements is a mask. `members` lists a mask's elements in increasing order, which is `sorted`. |
| `child`: `require(not small & big, ...)` | `return None` | The caller rejects the file. |
| `child`: renumber and return | the last loop in `child` | Same double loop over the remaining elements in increasing order. |
| `cols`: above-masks, the pair of counts, three refinement rounds | `cols` | The pair of counts is packed into one number. The hash differs; see below. |
| `iso`: compare sorted colors, order the elements, backtrack | `iso` and `go` | The dictionary `f` is an array plus a mask of used values. The sort that orders the elements is stable in both; the sorts of colors need not be, since equal numbers cannot be told apart. |
| `read` | `read` | Stricter; see below. |
| `main`: the test on position 0 | the start of `run` | Same four comparisons. |
| `check` | `check` | Same tests in the same order. |
| `main`: `for ident in positions` | the threads in `run` | Each check only reads `N`, so order does not matter. Any failure rejects the file. |

### No assertions

Until 2026-12-28 the Python verifier was 47 tightly packed lines whose checks were `assert`
statements, which `python3 -O` removes (found by the Codex review). It was rewritten for
readability, with the same tests in the same order; each test is now an explicit `require`
that raises an error, so no interpreter option can switch it off. The rewrite also makes two
things explicit that Python used to leave to an `IndexError` or `KeyError`: u and v are
elements of the position, and a named position is in the file. The Rust already tested both.

Claim 2 is about the verdict, not about resources: the Rust accepts only files that the Python
would accept given enough time and memory.

### Where the Rust is stricter

Each of these makes the Rust reject files that the Python would accept, never the reverse.

- A line must have exactly one `|`, exactly five fields before it, and either `solved` or
  exactly four numbers after it. Python ignores extra fields before the bar. (Both readers require the exact word
  `solved`.)
- Numbers must be plain digits and masks plain hexadecimal digits. Python's `int` also takes
  signs, underscores, a `0x` prefix and non-ASCII digits.
- A number of more than one digit may not start with a zero. Python allows leading zeros, but
  its `int` refuses a decimal string of more than 4,300 digits, zeros included, and without this
  rule the Rust would read such a number. (Found by the Gemini review of 2026-12-28.) The
  numbers on the command line must be at most nine plain digits.
- A line may hold only printable ASCII, spaces and tabs. This removes any difference in how the
  two languages split lines and fields. In particular Python ends a line at a lone carriage
  return and Rust does not.
- n is at most 32, and no mask has a bit at or above n. Python has no such limits.
- An id may appear only once. (The Python now refuses this too; see the root check above.)
- Numbers must fit their types (i below 256, budget below 65,536, ids below 2^64). A file that
  the Rust reads is read by Python as the same numbers. An id is never narrowed: a lookup of an
  id that does not fit the machine's index type fails, as Python's lookup of a missing id does,
  and positions are indexed by full-width integers.

### Where the representation differs

- **Masks are 32 bits.** With n ≤ 32 and no bits at or above n, every shift and every mask
  operation gives the same bits as Python's unbounded integers.
- **i and the counts in `child` are 64-bit signed.** They stay far inside that range, and i can
  go to zero or below exactly as in Python.
- **The hash in `cols`.** Python calls its built-in `hash` on a tuple. Rust uses its own
  function of the same tuple. The colors differ, so this is the one place where the argument is
  not "same statement, same value". It goes as follows.
  - The Rust `iso` returns true only after `go` has built a complete mapping f and checked, for
    every pair of elements, that the relation between them is the same on both sides. Colors
    only decide which candidates are tried. So when the Rust accepts, an isomorphism exists.
  - Both sides are strict partial orders. The stored child's masks pass `closed` when its own
    line is checked, and the computed child is one by the argument in part 1.
  - The Python's colors are a function of each element's place in the order, so an isomorphism
    carries each element to one of the same color. This uses the stricter reading above: the
    Rust has already rejected negative masks and masks with a bit at or above n, which Python
    would read and which would make its bit counts depend on more than the order. The sorted color lists are then equal.
  - The Python's `go` tries every color-respecting, relation-respecting assignment. Since one
    exists, it finds one and returns true.

### What is not covered

The argument is a reading of two short programs, not a machine-checked proof. It assumes the
Python interpreter, the Rust compiler and the hardware behave as documented. The checks below
are there to catch a slip in the reading.

## Checks that were run

- `tests/test_verifiers.py`: on the stored strategies both programs print the same line. On
  corrupted copies (one change per copy: a budget, a rank, a mask bit, a child id, a deleted
  line and so on) the two give the same verdict, including on a repeated line, which both reject. Six more tests give the Rust a line that Python would read differently and
  confirm that it is rejected.
- 1,100 further corrupted copies of three stored strategies: no disagreement.
- Every recorded strategy was regenerated on 29 December 2026 and checked: the 151 of up to
  100,000 positions by the Python, and by the Rust with the same verdict; the other 54 by the
  Rust alone.
