"""Verifier for strategy files.

    python3 -I check_strategy.py FILE n i budget

prints VALID if FILE proves V_i(n) <= budget: that the i-th largest of n elements can always
be found with at most `budget` comparisons.  Otherwise it prints INVALID and the reason.
Standard library only; it shares no code with any search program.

The file has one line per position:

    id n i budget below0,below1,... | u v id_if_u>v id_if_v>u
    id n i budget below0            | solved

A position asks for the i-th largest of n elements, numbered 0 to n-1, with `budget`
comparisons left.  below[x] is a hexadecimal bit mask of the elements already known to be
smaller than element x.  A line either says the position is solved, or names two elements u
and v to compare and, for each answer, the id of the position to continue from.  Position 0
is the problem itself, with nothing known.

check_strategy.rs is a transliteration of this file into Rust, for files too large for Python.  Its
functions bit, closed, child, cols, iso, go, read and check stand for the functions of the same
names here, and its run for main; it quotes each statement of this file above the Rust that stands for it.
"""
import sys


class Invalid(Exception):
    """The file does not prove the bound."""


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def bit(mask, k):
    """Bit k of a mask: 1 if element k is in the set, else 0."""
    return mask >> k & 1


def closed(n, below):
    """Are the masks a strict partial order?

    No element is below itself, and whenever b is below a, everything below b is below a.
    """
    for a in range(n):
        if bit(below[a], a):
            return False
        for b in range(n):
            if bit(below[a], b) and below[b] & ~below[a] != 0:
                return False
    return True


def child(n, i, below, u, v):
    """The position reached from (n, i, below) when the answer is "u is larger than v".

    Returns (n, i, below) of the new position, after removing every element that can no longer be
    the one asked for and renumbering the rest in order.
    """
    # u, and everything above u, is now above v and above everything below v.
    v_and_below = below[v] | 1 << v
    below = [below[x] | v_and_below if x == u or bit(below[x], u) else below[x] for x in range(n)]

    alive = set(range(n))
    while True:
        # With at least i elements above it, an element is smaller than the i-th largest.
        small = {x for x in alive if sum(bit(below[y], x) for y in alive) >= i}
        # With at least len(alive)-i+1 elements below it, an element is larger than it.
        big = {x for x in alive if sum(bit(below[x], y) for y in alive) >= len(alive) - i + 1}
        if not small | big:
            break
        require(not small & big, "an element is both above and below the one asked for")
        alive -= small | big
        i -= len(big)   # the answer is now the (i - len(big))-th largest of the rest

    order = sorted(alive)
    new_below = [sum(1 << b for b, y in enumerate(order) if bit(below[x], y)) for x in order]
    return len(order), i, new_below


def cols(n, below):
    """A color for each element, the same for any two elements that an isomorphism could match.

    The colors only narrow the search in `iso`.  Nothing is accepted because colors agree.
    """
    above = [sum(1 << y for y in range(n) if bit(below[y], x)) for x in range(n)]
    color = [(bin(below[x]).count("1"), bin(above[x]).count("1")) for x in range(n)]
    for _ in range(3):
        color = [hash((color[x],
                        tuple(sorted(color[y] for y in range(n) if bit(below[x], y))),
                        tuple(sorted(color[y] for y in range(n) if bit(above[x], y)))))
                  for x in range(n)]
    return color


def iso(n, A, B):
    """Are the orders A and B on n elements isomorphic?

    Searches, by backtracking, for a one-to-one mapping f of the elements of A onto those of B
    under which every pair is related in A exactly as its image is in B.
    """
    ca, cb = cols(n, A), cols(n, B)
    if sorted(ca) != sorted(cb):
        return False
    # Place first the elements whose color is rarest, then those with most elements below.
    order = sorted(range(n), key=lambda x: (ca.count(ca[x]), -bin(A[x]).count("1")))
    f = {}

    def go(k):
        """Extend f to order[k], order[k+1], ...; f already maps order[0..k-1]."""
        if k == n:
            return True
        x = order[k]
        for y in range(n):
            if y in f.values() or cb[y] != ca[x]:
                continue
            if all(bit(A[x], p) == bit(B[y], q) and bit(A[p], x) == bit(B[q], y)
                   for p, q in f.items()):
                f[x] = y
                if go(k + 1):
                    return True
                del f[x]
        return False

    return go(0)


def read(filename):
    """The positions of the file, as {id: (n, i, budget, below, move)}.

    `move` is None for a solved position, else (u, v, id_if_u>v, id_if_v>u).
    """
    positions = {}
    for line in open(filename):
        head, tail = line.split("|")
        fields = head.split()
        ident = int(fields[0])
        require(ident not in positions, f"id {ident} is used twice")
        below = [int(mask, 16) for mask in fields[4].split(",")]
        move = None if tail.split() == ["solved"] else tuple(map(int, tail.split()))
        positions[ident] = (int(fields[1]), int(fields[2]), int(fields[3]), below, move)
    return positions


def check(positions, ident):
    """Check one position: it is well formed, and its move leads to the positions it names."""
    n, i, budget, below, move = positions[ident]
    require(len(below) == n and budget >= 0 and closed(n, below),
            f"position {ident} is not a strict partial order on n elements")
    if move is None:
        require(n == 1 and i == 1, f"position {ident} is marked solved but is not")
        return
    u, v, id_if_u_larger, id_if_v_larger = move
    require(0 <= u < n and 0 <= v < n and u != v,
            f"position {ident} does not compare two of its elements")
    require(budget >= 1, f"position {ident} has no comparisons left")
    require(not bit(below[u], v) and not bit(below[v], u),
            f"position {ident} compares two elements that are already ordered")
    for larger, smaller, next_id in ((u, v, id_if_u_larger), (v, u, id_if_v_larger)):
        require(next_id in positions, f"position {ident} names a position that is not in the file")
        n2, i2, budget2, below2, _ = positions[next_id]
        require(budget2 == budget - 1,
                f"position {next_id} does not have one comparison fewer than {ident}")
        n1, i1, below1 = child(n, i, below, larger, smaller)
        require((n1, i1) == (n2, i2) and iso(n1, below1, below2),
                f"position {next_id} is not what position {ident} leads to")


def main(filename, n, i, budget):
    positions = read(filename)
    require(0 in positions and positions[0][:4] == (n, i, budget, [0] * n),
            "position 0 is not the problem claimed, with nothing known")
    for ident in positions:
        check(positions, ident)
    name = filename.split("/")[-1]
    print(f"VALID: V_{i}({n}) <= {budget}   ({len(positions)} nodes, {name})")


if __name__ == "__main__":
    try:
        main(sys.argv[1], *map(int, sys.argv[2:5]))
    except (Invalid, ValueError, IndexError, TypeError) as fault:   # the last three: unreadable input
        print(f"INVALID: {fault}")
        sys.exit(1)
