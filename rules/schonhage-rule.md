# Schönhage's rule as a lower-bound source

**Rule.** For n ≥ 5 and 2 ≤ t ≤ n − 2,

    V_t(n) ≥ min( V_t(n−1) + 2,  V_{t−1}(n−1) + 3,  V_t(n−2) + 3 ).

Here V_t(n) is the worst-case number of comparisons to find the t-th largest of n. Because
V_t(n) = V_{n+1−t}(n), the rule can also be read with t = n + 1 − i, which gives

    V_i(n) ≥ min( V_{i−1}(n−1) + 2,  V_i(n−1) + 3,  V_{i−2}(n−2) + 3 )      (n ≥ 5, 3 ≤ i ≤ n − 1).

`rules/derive.py` applies both forms.

## Where it comes from

Knuth, *The Art of Computer Programming*, vol. 3 (2nd ed., 1998), section 5.3.3, exercise 26
(credited to A. Schönhage, 1974), pages 218–219. Part (b) states the inequality for U_t(n), the cost
of finding the t largest elements as a set, and then says: "The inequalities in (a) and (b) apply
also when V or W replaces U, thereby establishing the optimality of several entries in Table 1."
The printed answer (page 665) gives the adversary for U only. The proof below is the same adversary
written out for V. It was reconstructed on 2026-12-23 and checked against the printed answer. The
component types agree with it, and so do the moves in every case but one (next paragraph).

**One case differs from the printed answer.** Knuth's four-element component is f < g < h > i
(our d < c < a > b). His Case 9, a comparison x : i, reads "let i = min; 2 + U_t(n−1)". Demoting
i alone leaves the chain f < g < h, which is not one of the allowed components and cannot be
forced with its two comparisons, so the reduction to U_t(n−1) is not justified there. A concrete
check for t = 2, n = 5: build f < g < h > i with 3 comparisons, compare the fifth element x with
i (the adversary says x > i and demotes i), then compare x with g; the two largest are known
after 5 comparisons, fewer than 2 + U_2(4) = 6. Our proof demotes both i and f in this case,
which leaves the pair g < h and gives the third term, V_t(n−2) + 3. The inequality itself is
unaffected, since that term is already in the minimum. (Noticed by a Gemini review on
2026-12-28 and confirmed against page 665 of the second edition.)

So the status is: **stated in print for V, proved in print for U, proof for V written out here.**

## Proof for V

Write V_t(P) for the cost of finding the t-th largest when the partial order P is already known.

**Facts used.**

1. More knowledge never hurts: if Q contains every relation of P, then V_t(Q) ≤ V_t(P).
2. Call a forest *allowed* if each component is a point, a pair (a > b), a "one above two"
   (a > b, a > c), or the four-element tree a > b, a > c, c > d. An allowed forest F with e(F) edges
   on m elements can be forced from scratch with e(F) comparisons: a pair takes 1; the four-element
   tree takes 3 (two pairs, then their winners); "one above two" takes 2 (compare two, then the winner
   with a third; the outcome is either that shape or a 3-chain, which contains it). With fact 1 this
   gives V_t(m) ≤ e(F) + V_t(F), that is, **V_t(F) ≥ V_t(m) − e(F)**.
3. Demotion: if D is a set of elements with nothing outside D below any of them, the adversary may
   announce that every element of D is below every other element. For t ≤ m − |D| the task is then to
   find the t-th largest of the rest, and comparisons with D tell the algorithm nothing new.
4. Promotion: if x is maximal, the adversary may announce that x is the largest. For t ≥ 2 the task
   is then to find the (t−1)-th largest of the rest.

**The adversary** keeps the known order an allowed forest F. Every comparison so far added one edge,
so e(F) comparisons have been made. Let the next comparison be x : y, a pair not yet ordered.

- **Case 1: both are a point or the top of a pair.** Answer so that the result is allowed: two
  points make a pair; the top of a pair beats a point, giving "one above two"; the tops of two pairs
  give the four-element tree. Continue.
- **Case 2: one of them, x, is the root of a "one above two" or of a four-element tree.** Answer
  x > y and promote x. Removing x deletes its two edges and the new one. What is left is an allowed
  forest F′ on n − 1 elements with e(F) − 2 edges. The total is at least
  e(F) + 1 + V_{t−1}(F′) ≥ e(F) + 1 + V_{t−1}(n−1) − (e(F) − 2) = **V_{t−1}(n−1) + 3**.
- **Case 3: otherwise.** At least one of them, y, is not a root, and neither is a root with two
  children. Answer x > y.
  - If y is the bottom of a pair, a lower element of a "one above two", or the element d of a
    four-element tree: demote y. One old edge and the new edge disappear and the rest is allowed.
    The total is at least e(F) + 1 + V_t(n−1) − (e(F) − 1) = **V_t(n−1) + 2**.
  - If y is the element b or c of a four-element tree: demote {b, d} or {c, d} respectively. Two old
    edges and the new edge disappear and a pair is left. The total is at least
    e(F) + 1 + V_t(n−2) − (e(F) − 2) = **V_t(n−2) + 3**.

Every unordered pair falls under exactly one case. The algorithm cannot stop while only case 1 has
occurred: components have at most four elements and n ≥ 5, so no element is comparable with all the
others, which the answer must be. So case 2 or 3 occurs, and the cost is at least the smallest of
the three totals. ∎

Demotion of two elements needs t ≤ n − 2 and promotion needs t ≥ 2, which is the stated range.

## Rule (a)

Part (a) of the same exercise: for n ≥ 3 and 2 ≤ t ≤ n − 1,

    V_t(n) ≥ 2 + min( V_t(n−1), V_{t−1}(n−1) ).

*Proof.* The same adversary, allowing only points and pairs. A comparison of two points makes a
pair. In any other comparison one element is in a pair. If one of them, y, is the bottom of a pair,
answer that y loses and demote y: its pair edge and the new edge disappear, leaving points and pairs
with e(F) − 1 edges on n − 1 elements, so the total is at least
e(F) + 1 + V_t(n−1) − (e(F) − 1) = V_t(n−1) + 2. Otherwise one of them, x, is the top of a pair and
the other is a point or another top: answer that x wins and promote x, which gives
V_{t−1}(n−1) + 2 in the same way. The algorithm cannot finish while only points and pairs exist,
because n ≥ 3. ∎

Rule (a) is its own mirror image under duality. Near the median it gives the "+2 along the
diagonal" that the table needs: V_i(n) ≥ V_{i−1}(n−1) + 2 whenever V_{i−1}(n−1) ≤ V_i(n−1).

## Checks

- On the 158 instances where V_t(n) and all three terms are exact values in the table (ranks 1 and 2 included),
  the rule is never violated.
- Applied to the stored lower bounds it never exceeds a stored upper bound.
- Three separate implementations of the rules (two used while the table was built, and
  `rules/derive.py`) give the same values.

## Effect (2026-12-23)

(Figures of 2026-12-23. On the table of 2026-12-28, rules (a) and (b) together account for 120 lower bounds, by up to 3, and five exact cells need them: V_6(17), V_6(18), V_6(19), V_6(20), V_6(22); the paper's tables are generated with these counts.)

87 lower bounds rise by 1. Two cells become exact: **V_6(17) = 29** (from the published
V_6(16) = 27, V_5(16) = 26 and V_6(15) = 26) and **V_6(19) = 32** (which also uses our
V_5(18) = 29).
