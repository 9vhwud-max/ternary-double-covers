"""Independent integer support obstruction in dimension four (standard library).

For each subset S of axes let x[S] count boxes with pair sides exactly on S.
This discards every letter. Restricting axis i to a letter gives one of three
smaller covers. For each T excluding i, write A=x[T] and B=x[T union {i}].
Their three counts y_j[T] sum to A+2B and separately are at most A+B.
We use only necessity: no claim that the tests construct actual covers.

Run: python scripts/supports.py
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product


@lru_cache(None)
def splits(n, length):
    """All ordered weak compositions."""
    if length == 1:
        return [(n,)]
    return [(i,) + tail for i in range(n+1) for tail in splits(n-i, length-1)]


def projects(x, i):
    bit = 1 << i
    pairs = [(a, x[t + bit]) for t, a in enumerate(x) if not t & bit]
    return tuple(a+2*b for a, b in pairs), tuple(a+b for a, b in pairs)


def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def two():
    # With no all-singleton, exactly one box of a given one-pair support
    # would give odd total multiplicity on a perpendicular line it meets.
    for b, c, d in product(range(10), range(10), range(5)):
        a = 18 - 2*b - 2*c - 4*d
        if a >= 0 and a+b+c+d >= 6 and not (a == 0 and 1 in (b, c)):
            yield a, b, c, d


def feasible_two(total, cap, rows):
    pool = [p for p in rows if below(p, cap)]
    for p, q in combinations_with_replacement(pool, 2):
        r = tuple(v-x-y for v, x, y in zip(total, p, q))
        if r in rows and below(r, cap):
            return True
    return False


def three(m, rows):
    for c, d in product(range(m+1), repeat=2):
        b = 54 - m - 3*c - 7*d
        a = m - b - c - d
        # Volume 54 and the assigned width determine a and b.
        if min(a, b) < 0:
            continue
        for s, t in product(splits(b, 3), splits(c, 3)):
            x = (a, s[0], s[1], t[0], s[2], t[1], t[2], d)
            if all(feasible_two(*projects(x, i), rows) for i in range(3)):
                yield x


def lookup(rows):
    # Only slice sums of at most 35 are tested, hence widths 11..13 suffice.
    table = defaultdict(set)
    for sizes in combinations_with_replacement(range(11, 14), 3):
        if sum(sizes) <= 35:
            for triple in product(*(rows[n] for n in sizes)):
                total = tuple(map(sum, zip(*triple)))
                table[total].add(tuple(map(max, zip(*triple))))
    return table


def candidates():
    for b, c, d, e in product(range(12), range(16), range(27), range(11)):
        a = 162 - 2*b - 4*c - 8*d - 16*e
        if a < 0 or 59*a+52*b+38*c+23*d >= 606:
            continue
        # The four tests and the size bound of Ternary/Four.lean.
        if a+b+c+d+e < 21 or 3*a+2*b < 6 or 2*a+2*b+c < 12:
            continue
        if 9*a+12*b+13*c+9*d >= 162 and 9*a+12*b+12*c+10*d >= 162:
            yield a, b, c, d, e


@lru_cache(None)
def pair_splits(c):
    # Pair supports in binary mask order: 3, 5, 6, 9, 10, 12.
    masks = (3, 5, 6, 9, 10, 12)
    return [(p, tuple(sum(v for k, v in zip(masks, p) if k & (1 << i))
                      for i in range(4))) for p in splits(c, 6)]


def examine(profile, table):
    a, b, c, d, e = profile
    m = sum(profile)
    if m != 21:
        raise ValueError(("unexpected size", profile))
    # Permute axes to sort (singleton support count, complementary count).
    for s, t in product(splits(b, 4), splits(d, 4)):
        labels = list(zip(s, t))
        if labels != sorted(labels):
            continue
        # The three slice widths sum to m + the number of boxes paired on
        # the axis. Each slice needs 11 boxes, so this number is at least 12.
        need = tuple(12 - (u+d-v+e) for u, v in labels)
        for p, deg in pair_splits(c):
            if not below(need, deg):
                continue
            x = (a, s[0], s[1], p[0], s[2], p[1], p[2], t[3],
                 s[3], p[3], p[4], t[2], p[5], t[1], t[0], e)
            for i in range(4):
                total, cap = projects(x, i)
                if sum(total) <= 35 and not any(
                        below(z, cap) for z in table.get(total, ())):
                    break
            else:
                raise ValueError(("surviving support profile", profile, x))


def verify():
    rows = set(two())
    print("d=2 admissible support rows:", len(rows))
    lower = {m: list(three(m, rows)) for m in range(11, 14)}
    print("d=3 admissible support rows:", {m: len(v) for m, v in lower.items()})
    table = lookup(lower)
    bad = list(candidates())
    for profile in bad:
        examine(profile, table)
    print(f"d=4: {len(bad)} violating size profiles, 0 surviving support profiles")
    print("59*x0 + 52*x1 + 38*x2 + 23*x3 >= 606")


if __name__ == "__main__":
    verify()
