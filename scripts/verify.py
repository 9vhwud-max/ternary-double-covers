"""Independent, standard-library check of the twisted-cycle construction.

Each side is a string of allowed letters.  We enumerate points *inside* each
box instead of using the automaton or any Lean definitions. No optimized-mode
assertions are needed. Run 'python scripts/verify.py' at the repository root.
"""
from collections import Counter
from itertools import product, combinations
from math import prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cycle(j):
    """Return all-pair skeleton and disjoint patch list for j >= 1."""
    skeleton = [
        (b + "2",) * i + ("01",) + (c + "2",) * (j - i - 1)
        for b, c in [("0", "1"), ("1", "0")] for i in range(j)
    ]
    masks = [("2",) * j]
    for y in product("01", repeat=j):
        nxt = y[1:] + ("1" if y[0] == "0" else "0",)
        turns = [a != b for a, b in zip(y, nxt)]
        require(sum(turns) % 2 == 1, "twisted parity")
        if sum(turns) >= 3:
            masks.append(tuple(a if flip else a + "2" for a, flip in zip(y, turns)))
    return skeleton, masks


def incidence(boxes, d):
    count = Counter()
    for box in boxes:
        require(len(box) == d and all(s in {"0", "1", "2", "01", "02", "12"}
                                     for s in box), ("bad box", box))
        count.update(product(*box))
    return count


def verify_cycle(j):
    skeleton, masks = cycle(j)
    require(len(skeleton) == 2 * j and len(masks) == 2**j + 1 - 2*j, j)
    if j >= 2:
        require(len(set(skeleton)) == 2*j, ("duplicate", j))
    raw = incidence(skeleton, j)
    holes = incidence(masks, j)
    for x in product("012", repeat=j):
        active = [v for v in x if v != "2"]
        mono = bool(active) and sum(a != b for a, b in zip(active, active[1:])) <= 1
        require((raw[x], holes[x]) == (2*mono, int(not mono)), ("cycle", j, x))
    # Equality criterion: for each nonempty even set of free axes,
    # masks singleton there project to a partition of the remaining axes.
    for size in range(2, j+1, 2):
        for free in combinations(range(j), size):
            projections = [tuple(s for i, s in enumerate(b) if i not in free)
                           for b in masks if all(len(b[i]) == 1 for i in free)]
            counts = incidence(projections, j-size)
            require(len(counts) == 3**(j-size) and set(counts.values()) == {1},
                    ("even windows", j, free))


def lift(j, d, old):
    skeleton, masks = cycle(j)
    cells = list(product(("01", "2"), repeat=d))
    return ([q + u for q in skeleton for u in cells]
            + [v + b for v in masks for b in old])


def verify_lifts():
    # Start with three pairs. Each step uses the preceding actual cover.
    d, boxes = 1, [("01",), ("02",), ("12",)]
    for j in [0, 2, 3, 4]:
        if j:
            expected = 2*j*2**d + (2**j + 1 - 2*j)*len(boxes)
            boxes = lift(j, d, boxes)
            d += j
            require(len(boxes) == expected, ("size", d))
        counts = incidence(boxes, d)
        require(len(counts) == 3**d and set(counts.values()) == {2}, ("cover", d))
        require(sum(prod(map(len, b)) for b in boxes) == 2*3**d, ("volume", d))
        print(f"cover d={d:2}: {len(boxes):4} boxes; {len(counts):5} points; multiplicity 2")


def verify_weights():
    for d in range(101):
        p, q = d+9, d+5
        for k in range(d+1):
            w = (3*(2*q)**k + 2*k*p*(2*q)**max(0, k-1)) * (p+q)**(d-k)
            require(2*2**d*w <= (d+12)*(p+3*q)**d, ("weight", d, k))
    print("integer weight inequality: all 0 <= k <= d <= 100")


if __name__ == "__main__":
    for width in range(1, 10):
        verify_cycle(width)
    print("cycle support, patching and even-window partitions: all j=1..9")
    verify_lifts()
    verify_weights()
