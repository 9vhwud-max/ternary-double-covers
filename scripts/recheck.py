"""Optional arithmetic cross-checks for Appendices C--E. No Lean input files."""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb

from layers import prices


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def orbits():
    # Six singleton-letter choices in the normalized family in Appendix C.
    words = list(permutations(range(3)))
    actions = [tuple(words.index(tuple(u[s[v[i]]] for i in range(3))) for s in words)
               for u, v in product(words, repeat=2)]
    reps = {min(tuple(w[colour[i]] for i in p)
                for p, w in product(actions, words))
            for colour in product(range(3), repeat=6)}
    check(len(reps) == 14, len(reps))
    print("d=4 normalized label assignments: 729; orbits: 14")


def propagate():
    # Dimension, F, M, slice target, slice multiplier, volume penalty, cap, N, bound.
    rows = [
        (8, [0, 0, 0, 0, 48, 60, 162, 254, 1276], [0, 0, 0, 60, 75, 405, 635],
         24*141, 115200, 1800, 1497600, 390881760, 262),
        (9, [0, 0, 0, 0, 4500, 5520, 11580, 29988, 25838, 380246],
         [0, 0, 0, 4500, 6900, 14475, 74970, 64595],
         27*262, 25344000, 198000, 380160000, 185359520640, 488),
        (10, [0, 0, 0, 0, 14850, 13500, 37920, 41760, 106074, 137480, 2621748],
         [0, 0, 0, 12375, 13500, 47400, 52200, 265185, 343700],
         30*27*262, 6336000, 841500, 1622016000, 1481052466080, 914)]
    for d, f, m, rhs, c, a, cap, num, goal in rows:
        total, cost = prices(d, f, m)
        for k, val in enumerate(cost):
            rate = d+k if d < 10 else 90+17*k+k*k
            score = val+c*rate-a*2**k
            check(score == cap if 0 < k < d else score < cap, (d, k, score))
        check(total+c*rhs-2*a*3**d == num, (d, total))
        check((goal-1)*cap < num <= goal*cap, (d, num, cap))
        print(f"d={d}: {num}/{cap}, rounded bound {goal}, slack {num-(goal-1)*cap}")


def cube():
    # Encode edges by their two endpoints; enumerate the 12-bit masks.
    edges = [(v, v ^ i) for v in range(8) for i in (1, 2, 4) if not v & i]
    stars = [sum(1 << j for j, e in enumerate(edges) if v in e) for v in range(8)]
    faces = [sum(1 << j for j, (v, w) in enumerate(edges) if v & i == w & i == b)
             for i in (1, 2, 4) for b in (0, i)]
    equality = 0
    for mask in range(4096):
        degrees = [(mask & s).bit_count() for s in stars]
        lhs = sum(6*comb(q, 2)+(q == 1) for q in degrees)
        rhs = 4*sum(degrees)+12*sum((mask & f) == f for f in faces)
        check(lhs <= rhs, (mask, lhs, rhs))
        equality += lhs == rhs
    print(f"cube: 4096 masks, {equality} equalities")


def envelope():
    def values(d, k):
        q, p = d+8, d+12
        h = 335232*(d+1)*q+p*(96*(d+1)+192*k+119)**2
        return 36864*(d+1)*q*(d+14), h, q

    for d in range(16):
        for k in range(d+1):
            m, h, q = values(d, k)
            check(h*q**k*(q+2)**(d-k) <= m*(q+1)**d, (d, k))
    for i, j in [(0, 3), (0, 2), (0, 1), (0, 0), (1, 0)]:
        # Interpolate the degree <=8 polynomial in r, using exact rationals.
        diffs = []
        for r in range(10):
            m, h, q = values(2*r+i+j, r+i)
            a = q*(q+2)
            diffs.append(m*(q+1)**(i+j)*(a+r)-h*q**i*(q+2)**j*a)
        poly, basis = [0]*10, [Fraction(1)]
        for n in range(10):
            for t, coeff in enumerate(basis):
                poly[t] += coeff*diffs[0]
            diffs = [y-x for x, y in zip(diffs, diffs[1:])]
            basis = [(a-n*b)/(n+1) for a, b in zip([0]+basis, basis+[0])]
        check(poly[-1] == 0 and min(poly) >= 0, (i, j, poly))
    print("envelope: 136 small cases and five central polynomials")


@cache
def moment(k, t):
    return 3*moment(k-1, t)-moment(k-1, t+1) if k else Fraction(18, 4*t+9)


def profiles():
    prev, sizes = [], []
    for n in range(12):
        x = [comb(n, k)*moment(k, n-k)/2**k for k in range(n+1)]
        check(min(x) >= 0 and sum(2**k*y for k, y in enumerate(x)) == 2*3**n, n)
        for k in range(n):
            check((n-k)*x[k]+2*(k+1)*x[k+1] == 3*n*prev[k], (n, k))
        if n in (4, 6):
            p, expected = ([59, 52, 38, 23, 0], 707) if n == 4 else ([5, 5, 4, 3, 2, 1, 0], 200)
            check(int(sum(a*b for a, b in zip(p, x))) == expected, n)
        prev = x
        sizes.append(int(sum(x)))
    check(sizes == [2, 3, 6, 12, 23, 44, 83, 156, 296, 560, 1061, 2018], sizes)
    print("fractional profiles, floors:", sizes)


if __name__ == "__main__":
    orbits()
    propagate()
    cube()
    envelope()
    profiles()
