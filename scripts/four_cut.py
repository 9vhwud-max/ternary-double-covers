"""Exact four-coordinate inequality for ternary double covers.

Only standard Python is needed. A box is a row of 4 symbols: 0,1,2 are
singleton sides, 3,4,5 are pairs omitting 0,1,2, respectively. A box
mask has bit i set when it contains the lexicographically i-th point.
Lists allow repetitions; bits track the points hit at least once and
twice. The weighted cuts used as filters follow from the layer lemma.
"""

from functools import lru_cache, reduce
from itertools import permutations, product
from operator import or_
from math import comb


POINTS = list(product(range(3), repeat=4))
FULL = (1 << len(POINTS)) - 1


def box(row):
    return sum(1 << i for i, p in enumerate(POINTS)
               if all((x == s if s < 3 else x != s-3)
                      for x, s in zip(p, row)))


def profiles(k, volume, remaining):
    """All integer histograms with the given volume and score < 606."""
    if k < 0:
        if volume == 0:
            yield ()
        return
    for count in range((volume >> k) + 1):
        cost = count * (59, 52, 38, 23, 0)[k]
        if cost >= remaining:
            return
        for prefix in profiles(k-1, volume-(count << k), remaining-cost):
            yield prefix + (count,)


def layer(t, f, m):
    """Coefficient vector and lower bound for one nonzero parent layer.

    The window weight at layer t is f and the compatibility multiplier
    on children at layer t-1 is m. No floating-point operations occur.
    """
    row = []
    for k in range(5):
        charge = max(f*(4*q + 6*r) + m*q*(2*k + 1 - 3*r)
                     for r in range(k+1) for q in range(r+1))
        row.append((1 << k) * (30*f*comb(4-k, t) + charge*comb(4-k, t-1)))
    return row, 60*f*comb(4, t)*3**(4-t)


@lru_cache(None)
def normalize(column):
    """Rename the letters of a column in order of first occurrence."""
    idx = {}
    return tuple(idx.setdefault(x, len(idx)) for x in column)


def key(rows):
    # If two keys agree, a permutation of rows and coordinates, followed
    # by independent alphabet permutations, takes one family to the other.
    return min(tuple(sorted(normalize(c) for c in zip(*order)))
               for order in permutations(rows))


def add_pair_family(reps, pairs):
    """Extend every representative by one all-pair box if capacity allows."""
    out = {}
    for rows, one, two in reps:
        for row, mask in pairs:
            if not (two & mask):
                bigger = rows + (row,)
                out[key(bigger)] = (bigger, one | mask, two | (one & mask))
    return list(out.values())


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def search(boxes):
    """Build the exact completion test for a chosen all-pair family."""
    # The k <= 2 boxes are indexed by a second bitset, different from the
    # 81-bit point masks. A bit in hit[i] denotes a box containing point i.
    small = [(k, mask) for k in (2, 1, 0) for _, mask in boxes[k]]
    group = [sum(1 << j for j, (k, _) in enumerate(small) if k == r)
             for r in range(3)]
    hit = [sum(1 << j for j, (_, mask) in enumerate(small) if mask >> i & 1)
           for i in range(len(POINTS))]

    @lru_cache(32768)
    def blocked(saturated):
        return reduce(or_, (hit[i] for i in bits(saturated)), 0)

    def finish(one, two, available, n):
        if two == FULL:
            return not any(n)
        # Every completion must cover this point again. Choose a point
        # with as few available boxes as possible, then try each of them.
        count = len(small)+1
        for i in bits(FULL ^ two):
            choices = available & hit[i]
            if not choices:
                return False
            if choices.bit_count() < count:
                best, count = choices, choices.bit_count()
        for j in bits(best):
            k, mask = small[j]
            new = one & mask
            reduced = available & ~blocked(new)
            if n[k] == 1:
                reduced &= ~group[k]
            n[k] -= 1
            if finish(one | mask, two | new, reduced, n):
                return True
            n[k] += 1
        return False

    def triples(one, two, pool, need, available, n):
        # Choose the k=3 boxes as a nondecreasing sequence of indices.
        # A candidate may be used again unless it hits a saturated point.
        if need == 0:
            return finish(one, two, available & ~blocked(two), n)
        if 2*len(pool) < need:
            return False       # no box can occur more than twice
        domain = reduce(or_, pool, 0)
        if domain.bit_count() + (domain & ~one).bit_count() < 8*need:
            return False       # not enough unused point capacity in this union
        for j, mask in enumerate(pool):
            new = one & mask
            tail = [w for w in pool[j:] if not (new & w)]
            if triples(one | mask, two | new, tail, need-1, available, n):
                return True
        return False

    def feasible(one, two, n):
        pool = [w for _, w in boxes[3] if not (two & w)]
        available = sum(group[k] for k in range(3) if n[k])
        return triples(one, two, pool, n[3], available, list(n[:3]))

    return feasible


def main():
    failed = list(profiles(4, 162, 606))
    layers = [layer(*args) for args in [(2, 4, 5), (3, 2, 5), (4, 1, 0), (2, 2, 5)]]
    candidates = [n for n in failed
                  if all(sum(a*b for a, b in zip(n, row)) >= bound
                         for row, bound in layers)]
    # Confirm that these are precisely the alternatives at size 21.
    all_optima = {n for n in profiles(4, 162, 21*59+1)
                  if sum(n) == 21 and all(sum(a*b for a, b in zip(n, row)) >= bound
                                         for row, bound in layers)}
    if all_optima != set(candidates) | {(0, 9, 0, 6, 6)}:
        raise RuntimeError("Unexpected list of optimal profiles.")
    if (len(failed), len(candidates)) != (247, 18):
        raise RuntimeError("Unexpected number of candidate profiles.")
    print(f"Profiles below 606: {len(failed)}; after layers: {len(candidates)}.")
    boxes = [[] for _ in range(5)]
    for row in product(range(6), repeat=4):
        boxes[sum(s >= 3 for s in row)].append((row, box(row)))
    feasible = search(boxes)
    # Positive test: lift the width-three twisted cycle by one axis.
    # Its six all-pair members have a completion of score exactly 606.
    one = two = 0
    for i, b in product(range(3), range(2)):
        mask = box((4-b,)*i + (5,) + (3+b,)*(2-i) + (5,))
        if two & mask:
            raise RuntimeError("Unexpected triple intersection in the test family.")
        one, two = one | mask, two | (one & mask)
    if not feasible(one, two, (0, 9, 0, 6, 6)):
        raise RuntimeError("Failed to find a known completion.")

    reps = [((), 0, 0)]
    tests = 0
    for size in range(max(n[4] for n in candidates)+1):
        if size:
            reps = add_pair_family(reps, boxes[4])
        for n in candidates:
            if n[4] != size:
                continue
            for rows, one, two in reps:
                tests += 1
                if feasible(one, two, n):
                    raise RuntimeError(f"Counterexample: profile={n}, all-pair={rows}")
            print(f"{n}: excluded all {len(reps)} representatives.", flush=True)
    if tests != 460:
        raise RuntimeError("Unexpected number of orbit checks.")
    print(f"PASS: {tests} exact completion checks; 59 n0 + 52 n1 + 38 n2 + 23 n3 >= 606.")


if __name__ == "__main__":
    main()
