"""Optional arithmetic cross-checks for the paper. No Lean input files."""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, factorial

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
    expected = ("000000 000001 000011 000012 000110 000111 000112 "
                "000120 000121 001122 001212 001221 011001 011002").split()
    check(sorted("".join(map(str, word)) for word in reps) == expected, reps)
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


def budget(k):
    if k >= 9:
        return 15120*k
    return (0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250)[k]


def triangles():
    # Recover the eight prices from equal types and balanced productivities.
    # With weights 1/r, the linear compatibility multiplier also cancels.
    for k in range(1, 9):
        lo, rem = divmod(2*k+1, 3)
        triple = [lo]*(3-rem) + [lo+1]*rem
        harmonic = sum(Fraction(1, r) for r in triple)
        check(2*budget(k)*harmonic == 50400, (k, triple))
        check(sum(2*k+1-3*r for r in triple) == 0, (k, triple))
        check(budget(k) >= 5040*k, k)
    check(2*15120 + 4*5040 >= 50400, "large edge")

    # Check every ordered type triple directly, without the b=c reduction.
    count = 0
    for a, b, c in product(range(1, 9), repeat=3):
        limit = 1+min(a+b, a+c, b+c)
        for x in range(1, min(a, b)+1):
            for y in range(1, min(a, c)+1):
                for z in range(1, min(b, c, limit-x-y)+1):
                    paid = (budget(a)//x + budget(b)//x + budget(a)//y
                            + budget(c)//y + budget(b)//z + budget(c)//z)
                    check(paid >= 50400, (a, b, c, x, y, z))
                    count += 1
    print(f"nonlinear prices: {count} ordered triangle tests")


def step_row(d, t, score=budget):
    # F_t = 1. Contributions come from layers t and t-1.
    cost = [2**k*(25200*comb(d-k, t) +
                  (score(k)*comb(d-k, t-1) if t else 0))
            for k in range(d+1)]
    return 50400*comb(d, t)*3**(d-t), cost


def nonlinear():
    # First layer, block of prices, slice multiplier, volume penalty, U, N, goal.
    rows = [
        (3, [45, 90, 234, 439], 87091200, 1360800, 1045094400, 146455344000, 141),
        (4, [5, 5, 21, 25], 9676800, 151200, 125798400, 32869065600, 262),
        (4, [462, 517, 1188, 4037, 1218], 2128896000, 16632000,
         31933440000, 15587321702400, 489),
        (4, [630, 714, 1785, 1911, 11584], 6773760000, 26460000,
         115153920000, 105389512905600, 916),
        (4, [10000, 10250, 29700, 32675, 51750, 339178], 241920000000, 472500000,
         4596480000000, 7915235104224000, 1723),
        (4, [825, 442860, 0, 1324422, 84436, 2234529, 10774587],
         10631706624000, 20652786000, 212749092864000, 690316635936312000, 3245),
        (5, [240625, 1254950, 0, 106295, 8813910, 0, 0, 25669479],
         33530112000000, 32744250000, 737662464000000, 4506219620964230400, 6109),
    ]
    prev = 76
    for d, (first, block, c, a, cap, num, goal) in enumerate(rows, 7):
        check(first+len(block) <= d+1 and min(c, a, *block) >= 0, d)
        scores = [c*(d+k)-a*2**k for k in range(d+1)]
        total = 3*d*c*prev-2*a*3**d
        for t, price in enumerate(block, first):
            demand, cost = step_row(d, t)
            scores = [s+price*v for s, v in zip(scores, cost)]
            total += price*demand
        check(max(scores) == cap and total == num, (d, scores, total))
        check((num+cap-1)//cap == goal, (d, num, cap))
        print(f"nonlinear d={d}: {num}/{cap}, rounded bound {goal}")
        prev = goal


def projected_bounds():
    # Target rank, weight at rank seven, sparse layer schedule, volume
    # penalty, cap, adjusted demand, rounded bound.  Unlike the Lean
    # recurrence, lift each row directly by counting retained coordinates.
    rows = [
        (11, 1008000000,
         {(9, 8): 217000, (9, 9): 4525381,
          (11, 4): 560000, (11, 5): 353500, (11, 6): 1187550, (11, 7): 715075},
         38556000000, 65028096000000, 112088751427296000, 1724),
        (12, 87091200000,
         {(10, 9): 257731352, (11, 4): 64512000, (11, 10): 5331544413,
          (12, 5): 292812800, (12, 6): 945264320, (12, 7): 720121696, (12, 8): 1302102128},
         44089920000000, 119391584256000000, 389265559038789552000, 3261),
        (13, 20820240000000,
         {(11, 4): 19663560000, (11, 10): 458909663020, (12, 5): 90118224000,
          (13, 6): 2411633817600, (13, 7): 1410111629640, (13, 8): 4487873587932,
          (13, 9): 2105416277814, (13, 11): 57068260344403},
         146860767900000000, 664861884825600000000, 4111893618713270164051200, 6185),
    ]
    for d, c, weights, a, cap, num, goal in rows:
        terms = [(7, c, 141, [1]*8)]
        for (n, t), price in weights.items():
            check(7 < n <= d and 0 <= t <= n and price >= 0, (n, t, price))
            terms.append((n, price, *step_row(n, t)))
        total = -2*a*3**d
        scores = [-a*2**k for k in range(d+1)]
        for n, price, rhs, cost in terms:
            # Ordered deletions give (d-n)! orders for each retained set.
            scale = price*factorial(d-n)
            total += scale*comb(d, n)*3**(d-n)*rhs
            for k in range(d+1):
                scores[k] += scale*sum(comb(k, j)*comb(d-k, n-j)*2**(k-j)*cost[j]
                                       for j in range(min(k, n)+1))
        check(max(scores) == cap and total == num, (d, scores, total))
        check((num+cap-1)//cap == goal, (d, num, cap))
        print(f"projected d={d}: {num}/{cap}, rounded bound {goal}, slack {num-(goal-1)*cap}")


X9 = (0, 11, 0, 46, 100, 82, 103, 74, 73, 0)
X10 = (0, 21, 0, 1, 258, 0, 326, 69, 153, 88, 0)
X11 = (0, 19, 2, 1, 338, 65, 472, 283, 233, 191, 120, 0)


def integer_profile():
    x = X9
    check(sum(x) == 489 and sum(2**k*v for k, v in enumerate(x)) == 2*3**9, x)
    slices = sum((9+k)*v for k, v in enumerate(x))
    check(slices == 7080 and slices >= 27*262, slices)
    slacks = []
    for t in range(10):
        demand, cost = step_row(9, t)
        slacks.append(sum(v*w for v, w in zip(x, cost))-demand)
    check(slacks == [0, 641741760, 676333440, 62602560, 9853440,
                     10839360, 2889600, 235200, 672000, 134400], slacks)
    print("d=9 integer test profile: size 489; layer slacks:", slacks)


def low_score(k):
    return budget(k) if k <= 8 else 5600*k


def projected_profiles():
    # The top histograms are integral. Lower ranks represent averages over
    # all slices, not the histograms of any prescribed individual slice.
    floors = (2, 3, 6, 11, 21, 41, 76, 141, 262, 489, 916, 1724)
    cuts = {4: ((59, 52, 38, 23, 0), 606),
            6: ((5, 5, 4, 3, 2, 1, 0), 167)}
    for d, top in [(9, X9), (10, X10), (11, X11)]:
        check(len(top) == d+1 and sum(top) == floors[d], (d, top))
        x = list(map(Fraction, top))
        tests = 0
        for n in range(d, -1, -1):
            check(min(x) >= 0 and sum(x) >= floors[n], (d, n, x))
            volume = sum(2**k*v for k, v in enumerate(x))
            check(volume == 2*3**n, (d, n, volume))
            if n in cuts:
                price, rhs = cuts[n]
                value = sum(v*p for v, p in zip(x, price))
                check(value >= rhs, (d, n, value, rhs))
            for t in range(n+1):
                demand, cost = step_row(n, t, low_score)
                value = sum(v*w for v, w in zip(x, cost))
                check(value >= demand, (d, n, t, value, demand))
                tests += 1
            if n:
                x = [((n-k)*x[k]+2*(k+1)*x[k+1])/(3*n) for k in range(n)]
        print(f"d={d} mean projections: ranks 0..{d}, both cuts, {tests} pulse tests")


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


def joint_sections():
    """Independent checks of the pulse prices and the two tables in Appendix I."""
    cost = (285, 148, 230, 24)
    check(sum(a*b for a, b in zip(cost, X9)) == 2732 < 2898, X9)
    check(min(e for e in range(100)
              if 148*11+24*e >= 2898 and (22+8*e-2*3**9) % 16 == 0) == 54, 'prefix')
    r8, c8 = step_row(8, 2)
    r9, c9 = step_row(9, 6)
    g, demand = [1]*6, 41
    for d in range(6, 9):
        g = [(d-k)*(g+[0])[k]+2*k*g[k-1] for k in range(d+1)]
        demand *= 3*d
    for t, p in product(range(9), range(2)):
        k = t+p
        charge = 23027*c9[k]+(1+p)*(4130*c8[t]+15680000*g[t])+111720000*2**k
        check(charge <= 70748160000*(1+p*(k >= 6)), (t, p, charge))
    bound = 23027*r9+3*(4130*r8+15680000*demand)+111720000*2*3**9
    check(526*70748160000 < bound <= 527*70748160000, bound)
    x = (0, 3, 20, 36, 113, 28, 171, 38, 80, 0)
    z = [(0, 3, 0, 20, 44, 28, 98, 34, 72, 0)]+[(0, 0, 5, 11, 51, 14, 116, 29, 71, 0)]*8
    y = [((2, 0, 18, 31, 66, 27, 84, 27, 8),
          (2, 0, 22, 27, 45, 72, 35, 59, 0),
          (2, 0, 20, 46, 14, 97, 22, 62, 0))]+[
         ((0, 3, 15, 30, 55, 57, 62, 32, 8),
          (0, 3, 15, 50, 9, 101, 23, 61, 0),
          (0, 7, 7, 47, 26, 88, 28, 58, 1))]*8
    check(sum(x) == 489 and sum(a*b for a, b in zip(cost, x)) >= 2898, x)
    for k in range(10):
        check(sum(row[k] for row in z) == k*x[k], k)
    for i in range(9):
        check(sum(x)+sum(z[i][6:]) >= 527, i)
        for row in y[i]:
            check(sum(row) >= 262 and sum(a*2**k for k, a in enumerate(row)) == 2*3**8, row)
            for t in range(9):
                rhs, prices = step_row(8, t)
                check(sum(a*b for a, b in zip(prices, row)) >= rhs, (row, t))
        for k in range(9):
            a, b = x[k]-z[i][k], z[i][k+1]
            entries = [r[k] for r in y[i]]
            check(sum(entries) == a+2*b and max(entries) <= a+b, (i, k))
    check(x[3]-z[0][3] == 16 < 20 and z[1][3] == 11 < 13, 'support conflict')
    print('d=9: pulse bound 527; shared price 2732 < 2898; 27 sections, 16 < 20 and 11 < 13')


def tilted_signatures():
    """Check the integer normalizations and headroom in Appendix O."""
    k = 10**7
    for n, a, b, x, y, u, v in [
            (4, 6, 5, 48647573, 71352427, 50731673, 55326474),
            (16, 123, 100, 57343573, 62656427, 57496525, 58585877),
            (256, 31, 25, 59837323, 60162677, 59837955, 59905413)]:
        check(x+y == 12*k, (n, "mass"))
        check(u**(n+1) <= x**n * (6*k), (n, "distinguished"))
        check(v**(n+1) <= min(y**n * (2*k), (6*k)**n * (4*k)), (n, "other"))
        check(a*2**n*(12*k)**(n+1) <= b*(u+3*v)**(n+1), (n, "rate"))
    check(1025**5*23**1024 < 24**1024, "explicit base case")
    check(23*1001**5 <= 24*1000**5, "induction")
    print("signature rates: 6/5, 123/100, 31/25; full-query threshold (23/20)^d for d >= 1024")


def profiles():
    prev, sizes = [], []
    w = 217283974140808575
    for n in range(14):
        x = [comb(n, k)*moment(k, n-k)/2**k for k in range(n+1)]
        check(min(x) >= 0 and sum(2**k*y for k, y in enumerate(x)) == 2*3**n, n)
        for k in range(n):
            check((n-k)*x[k]+2*(k+1)*x[k+1] == 3*n*prev[k], (n, k))
        if n in (4, 6):
            p, expected = ([59, 52, 38, 23, 0], 707) if n == 4 else ([5, 5, 4, 3, 2, 1, 0], 200)
            check(int(sum(a*b for a, b in zip(p, x))) == expected, n)
        # Independently use the initial row of the integer moment table.
        check(w % (4*n+9) == 0, (n, w))
        mass = sum(comb(n, t)*3**(n-t)*(18*w//(4*t+9)) for t in range(n+1))
        check(mass == 2**n*w*sum(x), (n, mass))
        prev = x
        sizes.append(mass//(2**n*w))
    check(sizes == [2, 3, 6, 12, 23, 44, 83, 156, 296, 560, 1061, 2018,
                    3842, 7330], sizes)
    print("fractional profiles, floors:", sizes)


if __name__ == "__main__":
    orbits()
    propagate()
    triangles()
    nonlinear()
    projected_bounds()
    integer_profile()
    joint_sections()
    projected_profiles()
    cube()
    envelope()
    profiles()
    tilted_signatures()
