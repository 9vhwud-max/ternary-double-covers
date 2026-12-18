"""Recompute the dual certificates in Ternary/Numbers.lean with Python integers.

Run `python scripts/layers.py` or add `--verbose` to print all local caps.
This checks the numerical inequalities, not their combinatorial derivation.
Unlike Lean's Pascal recursions, the sums below use binomial coefficients.
"""
from argparse import ArgumentParser
from math import comb
from itertools import product


# d: (target, a, claimed_cap, F, M). F is indexed by parent layer,
# M by child layer. Both lists use zero-based indices and zero padding.
CERTIFICATES = {
    1: (3, 10, 40, [0, 1],
        []),
    2: (6, 10, 40, [0, 0, 1],
        []),
    3: (11, 100, 800, [0, 0, 6],
        [0, 15]),
    4: (20, 960, 15360, [0, 0, 39, 34],
        [0, 90, 85]),
    5: (37, 600, 19200, [0, 0, 20, 12, 30, 34],
        [0, 25, 30, 75]),
    6: (69, 9000, 576000, [0, 0, 240, 180, 306, 464, 938],
        [0, 300, 225, 765, 1160]),
    7: (129, 9900, 1267200, [0, 0, 225, 180, 240, 468, 434, 2445],
        [0, 225, 225, 300, 1170, 1085]),
    8: (241, 19800, 5068800, [0, 0, 396, 300, 480, 540, 1062, 950, 11716],
        [0, 330, 300, 600, 675, 2655, 2375]),
}


# d: (target, previous lower bound, c, a, cap, F, M)
SLICED = {
    5: (39, 21, 2400, 150, 19200, [0, 0, 0, 6, 20, 7], [0, 0, 15, 50]),
    6: (72, 39, 19200, 600, 192000, [0, 0, 0, 20, 42, 128, 66],
        [0, 0, 25, 105, 320]),
    7: (133, 72, 115200, 1800, 1382400, [0, 0, 0, 48, 108, 216, 508, 900],
        [0, 0, 60, 135, 540, 1270]),
    8: (248, 133, 1267200, 9900, 17740800, [0, 0, 0, 225, 492, 900, 2034, 3028, 16652],
        [0, 0, 225, 615, 1125, 5085, 7570]),
}


def prices(d, f, m, verbose=False):
    if min(0, *f, *m) < 0:
        raise ValueError("invalid certificate coefficients")
    f = f + [0] * (d + 2 - len(f))
    m = m + [0] * (d + 1 - len(m))
    local = []
    for t in range(d + 1):
        row = []
        for k in range(d + 1):
            row.append(max(
                30*f[t] + f[t+1]*(4*q + 6*r) + m[t]*q*(2*k + 1 - 3*r)
                for r in range(k+1) for q in range(r+1)
            ))
        local.append(row)
        if verbose:
            print(f"  d={d}, t={t}, K(k,t) for k=0..{d}: {row}")

    costs = [
        2**k * sum(comb(d-k, t)*local[t][k] for t in range(d-k+1))
        for k in range(d+1)
    ]
    total = sum(
        60*f[t]*comb(d, t)*3**(d-t) for t in range(d+1)
    )
    return total, costs


def verify(d, target, a, cap, f, m, verbose=False, c=0, prev=0):
    total, costs = prices(d, f, m, verbose)
    total += 2*a*3**d + c*3*d*prev
    costs = [cost + a*2**k + c*(d+k) for k, cost in enumerate(costs)]
    if c < 0 or cap <= 0 or max(costs) != cap or total <= (target-1)*cap:
        raise ValueError((d, total, cap, costs, target))
    print(f"d={d}: {total}/{cap} > {target-1}; f({d}) >= {target}; costs={costs}")


def four():
    tests = [prices(4, f, m) for f, m in [
        ([0, 0, 4], [0, 5]), ([0, 0, 2], [0, 5]),
        ([0, 0, 0, 2], [0, 0, 5]), ([0, 0, 0, 0, 1], [])]]
    # Enumerate all profiles with volume 162, size at most 20.
    count = 0
    for b, c, d, e in product(range(21), range(21), range(21), range(11)):
        a = 162 - 2*b - 4*c - 8*d - 16*e
        x = (a, b, c, d, e)
        if a < 0 or sum(x) > 20:
            continue
        count += 1
        if all(sum(p*q for p, q in zip(x, cost)) >= rhs for rhs, cost in tests):
            raise ValueError(x)
    print(f"d=4: all {count} small profiles excluded; f(4) >= 21")


def barrier():
    # A profile, NOT a cover. For k>=2 use q (and q+1 on z exceptions).
    x = [2, 0, 18, 25, 59, 52, 48, 32, 12]
    rows = [
        ([2, 2, 3, 3, 3, 3, 4], 7, 1448), ([2, 3, 3, 3, 4, 4], 5, 752),
        ([2, 3, 3, 3, 4], 5, 2256), ([2, 2, 3, 3], 3, 1328),
        ([2, 2, 2], 4, 792), ([1, 2], 2, 296), ([1], 2, 24), ([], 0, 0)]
    n = [[v*2**k*comb(8-k, t) for k, v in enumerate(x)] for t in range(9)]
    sliced = sum((8+k)*v for k, v in enumerate(x))
    if (sum(x), sum(n[0])) != (248, 2*3**8) or sliced < 24*133:
        raise ValueError(x)
    slack = []
    for t, (qs, j, z) in enumerate(rows):
        price, credit = 30*sum(n[t+1]), 0
        for k, q in enumerate(qs, 2):
            extra = z if k == j else 0
            if not (0 <= extra <= n[t][k] and q + int(extra>0) <= k):
                raise ValueError((t, k))
            for r, count in [(q, n[t][k]-extra), (q+1, extra)]:
                price += 10*count*r
                credit += count*r*(2*k+1-3*r)
        if credit < 0 or price != 60*comb(8, t+1)*3**(7-t):
            raise ValueError((t, credit, price))
        slack.append(credit)
    print(f"d=8 relaxation: size 248, slice sum {sliced}, credits {slack}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args()
    for dim, data in CERTIFICATES.items():
        verify(dim, *data, verbose=args.verbose)
    four()
    for dim, (goal, previous, c, a, cap, f, m) in SLICED.items():
        verify(dim, goal, -a, cap, f, m, args.verbose, c, previous)
    barrier()
    print("With the additional four-dimensional inequality:")
    g = [59, 52, 38, 23, 0, 0]
    R = [(5-k)*g[k]+2*k*g[k-1] for k in range(6)]
    T, C = prices(5, [0, 0, 0, 0, 0, 19], [])
    cap = max(C[k]+20*R[k]+230*2**k for k in range(6))
    total = T + 20*15*606 + 230*486
    if cap != 7360 or total <= 40*cap:
        raise ValueError((R, C, cap, total))
    print(f"d=5: {total}/{cap} > 40; f(5) >= 41")
    for dim, prev, goal in [(6, 41, 76), (7, 76, 140)]:
        _, _, c, a, cap, f, m = SLICED[dim]
        verify(dim, goal, -a, cap, f, m, args.verbose, c, prev)
    verify(8, 260, -1800, 1497600, [0, 0, 0, 0, 48, 60, 162, 254, 1276],
           [0, 0, 0, 60, 75, 405, 635], args.verbose, 115200, 140)
