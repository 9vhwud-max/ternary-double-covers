"""Exact finite checks for Appendix A. Not a proof for arbitrary covers.

Run as: python scripts/appendix.py
The checks use only integer products. No floating-point computations.
"""
from collections import Counter
from itertools import product

from verify import lift, require


def polynomial_check():
    def params(d, k):
        q = d+8
        h = 36*(d+1)*q + (d+12)*(d+2+2*k)**2
        cap = 2*(d+1)*q*(2*d+27)
        return q, h, cap

    for d in range(16):
        for k in range(d+1):
            q, h, cap = params(d, k)
            require(h*q**k*(q+2)**(d-k) <= cap*(q+1)**d, (d, k))

    # Degree at most seven by inspection. Recover the coefficients over
    # Z from 0..7 using forward differences in the falling factorial basis.
    for i, j in [(0, 2), (0, 1), (0, 0), (1, 0)]:
        values = []
        for r in range(8):
            q, h, cap = params(2*r+i+j, r+i)
            a = q*(q+2)
            values.append(cap*(q+1)**(i+j)*(a+r)-h*q**i*(q+2)**j*a)
        poly, basis, fac = [0]*8, [1], 1
        for n in range(8):
            scale, rem = divmod(values[0], fac)
            require(rem == 0, (i, j, n))
            for t, v in enumerate(basis):
                poly[t] += v*scale
            values = [y-x for x, y in zip(values, values[1:])]
            basis = [a-n*b for a, b in zip([0]+basis, basis+[0])]
            fac *= n+1
        require(min(poly) >= 0, (i, j, poly))
        print(f"central offsets {(i,j)}: coefficients {poly}")


def children(c, i):
    return [c[:i] + (a,) + c[i+1:] for a in "012"]


def check(boxes, d):
    # Intersection sizes are computed directly, not inferred from parity.
    windows = list(product("012*", repeat=d))
    units = {w: [] for w in windows}
    edges = {w: Counter() for w in windows}
    for b in boxes:
        for w in windows:
            pair = []
            for i, (side, letter) in enumerate(zip(b, w)):
                if letter == "*":
                    if len(side) == 2:
                        pair.append(i)
                elif letter not in side:
                    break
            else:
                if not pair:
                    units[w].append(b)
                elif len(pair) == 1:
                    edges[w][pair[0]] += 1

    good = {w: set() for w in windows}
    productive = {w: set() for w in windows}
    for w in windows:
        m = len(units[w])
        require((m + 2*sum(edges[w].values())) % 4 == 2, w)
        if m == 2:
            a, b = units[w]
            productive[w] = {i for i in range(d) if len(a[i]) == len(b[i]) == 2
                             and a[i] != b[i]}
        if m == 0:
            for i, count in edges[w].items():
                if count == 3:
                    for child in children(w, i):
                        good[child].add(i)

    # Use nine times the endpoint weights of the paper.
    for w in windows:
        require(good[w] <= productive[w], ("good", w))
        if units[w]:
            continue
        for i, count in edges[w].items():
            if count % 2:
                charge = 0
                for child in children(w, i):
                    degree = len(units[child])
                    cost = 2 if degree >= 4 else (3 if i in good[child] else
                                                 int(i in productive[child]))
                    charge += degree * cost
                require(charge >= 18, ("endpoints", w, i))

    size = d+1
    # Relative integer weights for stars and fixed letters.
    p, s = d+12, d+8
    compat = mass = 0
    for w in windows:
        stars = w.count("*")
        weight = p**stars * s**(d-stars)
        q, r = len(good[w]), len(productive[w])
        for b in units[w]:
            k = sum(len(side) == 2 for side in b)
            g9 = r+2*q if len(units[w]) == 2 else 2*k
            compat += weight*q*(3*r-2*k-1)
            mass += weight*(9*s + p*g9)
            require(4*size*g9 - 12*q*(3*r-2*k-1) <= (size+2*k+1)**2,
                    ("quadratic", w, b))
    require(compat <= 0, "compatibility")
    require(mass >= 18*s*(p+3*s)**d, "endpoint mass")
    print(f"appendix d={d}: all {4**d} windows passed")


if __name__ == "__main__":
    polynomial_check()
    old = [("01",), ("02",), ("12",)]
    check(old, 1)
    mid = lift(2, 1, old)
    check(mid, 3)
    check(lift(3, 3, mid), 6)
