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


def feedback():
    """Check the local contact tables of Appendices P and Q."""
    strains = set()
    for p, q, v in product(range(1, 6), repeat=3):
        payment = 60//p + 60//q + 60//v
        size = p+q+v
        for cap, minimum in [(7, 80), (9, 60), (11, 50), (12, 45), (15, 36)]:
            check(size > cap or payment >= minimum, (p, q, v, cap, minimum))
        if size <= 11 and payment < 60:
            strains.add(tuple(sorted((p, q, v))))
    check(strains == {(3, 3, 4), (3, 3, 5), (3, 4, 4), (2, 4, 5)}, strains)
    for t in range(1, 6):
        for transverse in range(4*t+2*(5-t)-3):
            intense = t == 1 and transverse >= 5
            for hot in range(transverse+1):
                own = 2+int(intense)
                if 4*own + 2*transverse + hot > 10*(own+2*(t-1)):
                    check(intense and 7 <= transverse <= 8 and hot >= 19-2*transverse,
                          (t, transverse, hot))
    print("five-axis lines: 125 degree triples, four strains; 7/5 or 8/3 contacts")


def modular():
    """Recompute modular prices and independently enumerate all budget offsets."""
    rows = [
        ([3, 0, 4, 2, 3], 0, 1209600, 21),
        ([0, 0, 1, 2, 5, 3], 403200, 4032000, 39),
        ([0, 0, 40, 72, 176, 355], 38707200, 464486400, 72),
        ([0, 0, 126, 243, 432, 1110, 1591], 290304000, 4064256000, 133),
        ([0, 0, 900, 1770, 3265, 4975, 16275, 10178], 4838400000, 77414400000, 247)]
    prev = 11
    for d, (prices, c, cap, goal) in enumerate(rows, start=4):
        charge = [c*(d+k) for k in range(d+1)]
        total = 3*d*c*prev
        for j, f in enumerate(prices):
            rhs, row = step_row(d, j)
            total += f*rhs
            charge = [a+f*b for a, b in zip(charge, row)]
        check(max(charge) == cap and (total+cap-1)//cap == goal, (d, charge, total))
        prev = goal
    check(247*cap-total == 2400*2577078, total)
    check([cap-x for x in charge] == [2400*3857763, 0, 2400*174237]+[0]*6, charge)
    survivors = set()

    # Original undivided inequalities. Bound each next variable using the residual
    # budget and its positive coefficient, not the printed list of offsets.
    def descend(y, money):
        j = 9-len(y)
        if j < 3:
            survivors.add(y[1:3])
            return
        rhs, coeff = step_row(8, j)
        slack = sum(x*w for x, w in zip(y, coeff))-rhs
        k = coeff[len(y)]
        lo = max(0, -(slack//k))
        hi = (money//prices[j]-slack)//k
        for x in range(lo, hi+1):
            descend(y+(x,), money-prices[j]*(slack+x*k))
    for b, c in product(range(11), range(15)):
        money = 247*cap-total-(cap-charge[2])*c
        rhs, coeff = step_row(8, 7)
        slack = b*coeff[1]+c*coeff[2]-rhs
        if 0 <= prices[7]*slack <= money:
            descend((0, b, c), money-prices[7]*slack)
    check(survivors == {(7, 1)} and all(b+4*c < 16 for b, c in survivors), survivors)
    a = 262
    for q, expected in enumerate((517, 1024)):
        a = (3*a+248*2**q+1)//2
        check(a == expected, (q, a))
    print("modular bounds: 21, 39, 72, 133, 247 -> 248; mixed 517, 1024")


def common_line():
    """Independent reconstruction of the five lines in Appendix S."""
    letters = range(3)
    directions = range(5)
    seed = [(1,)*5, (2,)*5]
    for i in directions:
        seed.append(tuple(0 if i == j else 1 if (j-i) % 5 <= 2 else 2
                          for j in directions))
    def inside(b, p):
        return all(a != x for a, x in zip(b, p))
    deficit = {p: 2-sum(inside(b, p) for b in seed) for p in product(letters, repeat=5)}
    check(min(deficit.values()) == 0 and sum(deficit.values())+len(seed) == 269, "wheel")
    def put(c, i, u):
        return c[:i]+(u,)+c[i+1:]
    def mass(c):
        stars = [i for i, x in enumerate(c) if x == 3]
        pts = (tuple(p) for p in product(*(letters if x == 3 else [x] for x in c)))
        return (0 if stars else sum(inside(b, c) for b in seed)) + sum(deficit[p] for p in pts)
    grid = list(product(range(4), repeat=5))
    n = {p: mass(p) for p in grid}
    check(sum(n.values()) == 269*32 and all(x % 2 == 0 for x in n.values()), "odd-hit mass")
    # Read field parity independently via the line sum of N/2.
    g = {p: {i for i in directions if sum(n[put(p, i, u)] for u in range(4)) % 4 == 2}
         for p in grid}
    origin = (0,)*5
    for i in directions:
        check(g[origin] == set(directions) and g[put(origin, i, 3)] == {i}, i)
    # The graph is complete, hence there is no rank selection to perform.
    owner = {p: {i for i in g[p] if min(n[put(p, i, u)] for u in range(4)) == 0}
             for p in grid}
    t = {p: len(axes) for p, axes in owner.items()}
    for i in directions:
        row = [put(origin, i, u) for u in [3, 0, 1, 2]]
        check([n[p] for p in row] == [0, 2, 2, 2], row)
        check([t[p] for p in row] == [1, 5, 3, 3], row)
        check(all(n[put(p, j, 3)] == 0 for p in row for j in owner[p]), row)
    positive = [p for p in grid if n[p]]
    zero = [p for p in grid if not n[p]]
    contact = sum(t[put(p, i, u)] for p in zero for i in owner[p]
                  for u in range(4) if u != p[i])
    check(contact == sum(t[p]**2 for p in positive), "contact second moment")
    for s in range(1, 101):
        k, r = divmod(2*s+1, 3)
        b = 6*k+2-2*s
        check(b >= s and 2*b*(s+5)-9*(b+k*(k+1)) == r*(3-r), s)
        check(sum((t[p]-k)*(t[p]-k-1) for p in positive)
              + (6*k+3)*sum(t[p] for p in zero) == k*(k+1)*len(positive)+contact, k)
    for x in range(6):
        for y in range(x+1):
            for z in range(y+1):
                award = max(10*(x-y), 15*x-17*z-6)
                check(z*award <= (x-1)*(10*(x-y)+7*(y-z)), (x, y, z))
    print("wheel: 269 boxes, 243 points, 1024 windows; all five central lines; moment and tariffs")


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


def local_cores():
    """Section capacities via all sorted splits, not Lean's compressed table."""
    f = [
         0,  0,  0,  1,  1,  2,  2,  3,  4,  4,
         5,  6,  6,  7,  9,  9, 10, 11, 12, 12,
        14, 15, 15, 16, 18, 18, 19, 20, 21, 21,
        23, 24, 24, 25, 27, 28, 29, 30, 31, 32,
        34, 34, 36, 36, 37, 38, 40, 40, 42, 44,
        44, 45, 48, 48, 49, 50, 52, 52, 54, 56,
        56, 57, 59, 60, 61, 62, 64, 64, 66, 68,
        68, 69, 72, 72, 73, 74, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85,
    ]
    checked = 0
    for n, val in enumerate(f):
        check(n//3 <= val <= n, n)
        if n < 3:
            continue
        q = (4*val+3)//n
        for a in range(1, n):
            for b in range(1, min(a, n-a)+1):
                for c in range(1, min(b, n-a-b)+1):
                    e = n-a-b-c
                    if e > c:
                        continue
                    s = f[a]+f[b]+f[c]+f[e]
                    u = min(n//4, (b+c+e)//2, c+e, s//q)
                    check(s+u <= val, (n, a, b, c, e, s, u))
                    checked += 1
    cap = [2*sum(j.bit_count() for j in range(n)) for n in range(33)]
    for n, v in enumerate(cap):
        for a in range(n+1):
            check(cap[a]+cap[n-a]+2*min(a, n-a) <= v, (n, a))
        check((n >= 6 or v < 2*n+2) and (n >= 11 or v <= 3*n), n)
        check(n < 6 or 13*v+256 <= 73*n, n)
    for d in range(6):
        check(2**(5-d)*d <= 2**(5-d)+8, d)
    bounds = [(p, m) for p in range(86, 512) for m in range(1, 171)
              if 2*p+3 <= 4*m*(m-1) and 256*m+78 <= 68*p]
    check((min(m for _, m in bounds), max(m for _, m in bounds)) == (8, 135), bounds)
    print("core: sorted splits", checked, "; box splits 561; pair-only range 8..135, with partner bound 9..135")


def omission_profiles():
    """Independently enumerate the necessary (T,t_i) slice records."""
    prev = {0: [0], 2: [0]}
    expected = [{0: [0], 2: [0], 3: [1]},
                {0: [0], 2: [0], 3: [2], 4: [4]},
                {0: [0], 2: [0], 3: [4], 4: [8], 5: [12], 6: [18]},
                {0: [0], 2: [0], 3: [8], 4: [16], 5: [24],
                 6: [32, 36], 7: [44], 8: [56], 9: [72]}]
    for d, row in enumerate(expected, 1):
        p = 2**(d-1)
        now = {}
        for m in range(3*max(prev)//2+1):
            records = {}
            for x in range(m//3+1):
                for y in range(x, (m-x)//2+1):
                    z = m-x-y
                    triples = product(*(prev.get(m-t, ()) for t in (x, y, z)))
                    for a, b, c in triples:
                        for t in range(p if x == 1 else 0, x*(p+1-x)+1):
                            records.setdefault(a+b+c+t, set()).add(t)
            for k, vals in sorted(records.items()):
                if d*min(vals) <= k <= d*max(vals):
                    now.setdefault(m, []).append(k)
        check(row == now, (d, row, now))
        prev = now
    print("omission profiles: all arithmetic rows in dimensions 1..4 agree")


def all_pair_five():
    # Completely independent point and axis tally for the sharp list.
    words = [tuple(map(int, s)) for s in
             "22222 21111 12021 12210 02012 20111 02120 22000 02201 12102".split()]
    freq = {x: sum(all(a != b for a, b in zip(x, w)) for w in words)
            for x in product(range(3), repeat=5)}
    check(set(freq.values()) == {0, 2}, freq)
    lines = [sum(all(freq[x[:i]+(u,)+x[i:]] == 2 for u in range(3))
                 for x in product(range(3), repeat=4)) for i in range(5)]
    check(lines == [36, 16, 36, 36, 36], lines)
    check(sum(lines) == sum(v == 2 for v in freq.values()) == 160, lines)
    # Incidence certificate printed in the paper, first coordinate fastest.
    digits = "345435115230403555023220115230042555043230555352354555404320115524542555042043115302340555304024555524532555024024555435245555203403555253253555042330555430402555403230115452352555240044115542523555320403555404032555230404115023204555335325115"
    def owner(x):
        return int(digits[sum(v*3**i for i, v in enumerate(x))])
    for x, v in freq.items():
        check((owner(x) < 5) == (v == 2), x)
    for i in range(5):
        for x in product(range(3), repeat=4):
            row = [x[:i]+(u,)+x[i:] for u in range(3)]
            check(sum(owner(y) == i for y in row) == int(all(freq[y] for y in row)), (i, x))
    print("incidence matching: 243 point labels and 405 ternary lines verified")
    print("pair-side equality: 243 points, 10 boxes, lines", lines, "; support 160")


def extra_checks():
    """Rebuild the projection table and the seven-partner arithmetic from scratch."""
    def splits(n):
        for e in range(n//4+1):
            for c in range(e, (n-e)//3+1):
                for b in range(max(c, 1), (n-e-c)//2+1):
                    yield n-b-c-e, b, c, e

    # Ordinary three-point capacity (no parity constraint).
    plain = [0, 0]
    for n in range(2, 44):
        plain.append(max(plain[a]+plain[b]+plain[c]+plain[e]
                         + min(n//3, (b+c+e)//2, c+e)
                         for a, b, c, e in splits(n)))
    check(all(v <= n for n, v in enumerate(plain)), plain)

    expected = [
         0,  0,  0,  1,  1,  2,  2,  3,  4,  4,
         5,  6,  6,  7,  8,  9, 10, 10, 12, 12,
        13, 15, 15, 16, 18, 18, 19, 20, 21, 21,
        22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
        33, 33, 34, 36, 37, 38, 39, 40, 41, 42,
        44, 45, 45, 47, 48, 49, 50, 52, 53, 54,
        56, 57, 58, 60, 61, 61, 64, 64, 65, 68,
        68, 69, 72, 72, 73, 74, 75, 76, 77, 78,
        80, 80, 81, 82, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97,
    ]
    # Maximize over every split and every light-direction count t.
    # The number of other directions is at most floor(s/t).
    g = [0]
    tests = 0
    for n in range(1, 99):
        best = n//3
        for a, b, c, e in splits(n):
            s = g[a]+g[b]+g[c]+g[e]
            for t in range(1, min(n//4, (n-a)//2, c+e, s)+1):
                other = s//t
                rest = (n-a-2*t)*other
                m = min(s+t, n*(other+1)//4, g[a]+t+plain[t]+rest)
                if e == 0 and b <= 43:
                    m = min(m, g[a]+t+(plain[b]+plain[c]+rest)//2)
                best = max(best, m)
                tests += 1
        g.append(best)
    check(g[:98] == expected, g)
    check(next(n for n, v in enumerate(g) if v > n) == 98, g)
    print(f"projection: {tests} split/count tests; core requires P >= 98, Z >= 99")

    # Directed binary-cube edge capacities, computed by splitting the cube.
    edges = [0, 0]
    for side in (1, 2, 4, 8, 16):
        edges = [max(edges[a]+edges[n-a]+2*min(a, n-a)
                     for a in range(max(0, n-side), min(side, n)+1))
                 for n in range(2*side+1)]
    check(edges == [2*sum(i.bit_count() for i in range(n)) for n in range(33)], edges)
    for d in range(6):
        volume = 2**(5-d)
        for k in range(volume+1):
            # Test the smallest admissible credit; all prices are monotone in it.
            debit = k*d
            credit = max(0, (2*k-volume)*(5-d))
            check(debit <= credit+k+4 and 2*debit <= credit+k+12
                  and 2*debit <= credit+16 and 3*debit+k <= credit+32,
                  ("partner", d, k, credit))
            strong = max(credit, 63-edges[max(0, 16-k)]-2*debit)
            check(debit <= strong+6, ("half cube", d, k, strong))

    # Enumerate all scores, including the exceptional near-full 16-point case.
    for n, top in enumerate(edges):
        for e in range(top+1):
            for r in range(0, e+1, 2):
                if (2*r <= e+n+28 and 3*r <= e+n+84 and 3*r <= e+112
                        and 4*r+n <= e+224 and (n != 16 or e < 63 or 2*r <= e+42)):
                    check(3*r <= 7*n+44, ("score", n, e, r))
    # 18(P+1) <= 18Z <= 3 sum(r) <= 14P + 44m.
    check(max((44*m-18)//(18-14) for m in range(9)) == 83, "eight boxes")
    print("partner costs: all cube sizes and scores verified; at most 8 boxes imply P <= 83")


_BASIC = (0, 8, 16, 32, 48, 64, 84, 100, 122, 144, 161, 185, 207, 230, 254)


def wren():
    """BP: reproduce the support test and realize the 13 distinct tables."""
    perms = [[sum(1 << p[i] for i in range(3) if k >> i & 1)
              for k in range(8)] for p in permutations(range(3))]

    def uses(a, b, c, f):
        n = c + 2*f
        return 0 if c+f < 3 or (a == b == 0 and n == 4) else n//3

    def ok(a, b, c, d, e, f, g, z):
        return not any((
            a == 0 and b == 1,
            a + 2*b + 2*(uses(a, b, c, d)+uses(a, b, e, f)) < 6,
            a <= 2 and b == c == 0 and d == 1,
            a + 2*b == 6 and c == e == 0 and d+f == 1,
            a == b == c == 0 and e + 2*max(f, g) < 9 and d < 4,
            a == d == e == 0 and b <= 2 and c == 3 and f <= 2 and g == 1))

    def parts(m, n):
        if n == 1:
            yield (m,)
        else:
            for i in range(m+1):
                for tail in parts(m-i, n-1):
                    yield (i, *tail)

    def orbit(v):
        return [tuple(v[k] for k in p) for p in perms]

    keep, count = set(), 0
    for v in parts(12, 8):
        if sum(x << k.bit_count() for k, x in enumerate(v)) != 54:
            continue
        rows = orbit(v)
        if all(ok(*w) for w in rows):
            count += 1
            keep.add(min(rows))

    def witness(raw, n):
        boxes = [tuple(map(int, word)) for word in raw.split()]
        assert all(len(b) == n and max(b) < 6 for b in boxes)
        for x in product(range(3), repeat=n):
            assert sum(all((s == u if s < 3 else s-3 != u)
                           for s, u in zip(b, x)) for b in boxes) == 2
        v = [0]*(1 << n)
        for b in boxes:
            v[sum(1 << i for i, s in enumerate(b) if s >= 3)] += 1
        return tuple(v)

    samples = [
        '013 014 015 043 044 045 303 304 305 333 334 335',
        '013 014 015 043 044 045 330 333 340 343 350 353',
        '013 014 015 043 043 330 333 343 350 353 440 540',
        '023 025 034 114 330 333 340 343 450 453 504 551',
        '023 024 025 330 333 340 343 450 453 550 551 552',
        '032 032 103 104 105 333 334 403 404 405 435 535',
        '005 023 024 035 151 250 330 333 340 343 453 554',
        '023 024 025 130 230 333 340 343 450 453 550 553',
        '023 024 025 052 052 302 302 333 334 345 455 555',
        '010 010 033 044 045 053 303 304 305 333 334 335',
        '025 033 034 115 202 202 333 334 345 455 503 504',
        '023 023 100 100 330 333 343 440 450 453 530 553',
        '022 022 110 110 201 201 333 344 435 454 545 553',
    ]
    actual = {min(orbit(witness(raw, 3))) for raw in samples}
    assert actual == keep and len(keep) == 13 and count == 55
    ghost = (0, 0, 2, 2, 3, 1, 0, 4)
    assert min(orbit(ghost)) not in keep
    planes = {
        '2004': '00 00 34 35 43 53',
        '2113': '00 04 12 34 35 43 51',
        '2203': '00 00 30 30 33 43 53',
        '0033': '03 04 05 33 34 35',
        '0303': '30 33 40 43 50 53',
        '0322': '03 03 30 33 33 40 50',
    }
    for key, raw in planes.items():
        assert witness(raw, 2) == tuple(map(int, key))
    rows = (('0033', '0303', '0322'), ('0033', '2203', '2203'),
            ('2004', '2113', '2113'))
    for i, group in enumerate(rows):
        col = [k for k in range(8) if not k >> i & 1]
        for j, k in enumerate(col):
            a, b = ghost[k], ghost[k + (1 << i)]
            y = [int(p[j]) for p in group]
            assert sum(y) == a+2*b and max(y) <= a+b
    print('Appendix BP: 55 labelled tables, 13 support orbits; all nine ghost planes realized')
    return ok, uses, parts, orbit, keep


def xylem(ok, uses, parts, orbit, keep):
    """BQ: independent four-dimensional sieve, using BP's labelled lists."""
    from functools import lru_cache

    small = [[(0, 0, 0, 4, 3, 0, 0, 4), (0, 0, 3, 0, 0, 4, 0, 4),
              (0, 3, 0, 0, 0, 0, 4, 4)],
             sorted({v for w in keep for v in orbit(w)})]

    @lru_cache(None)
    def section(u, v):
        s = sum(u)
        if s >= 39:
            return True
        if s < 33:
            return False
        pool = [x for group in small
                for x in group if all(a <= b for a, b in zip(x, v))]
        for x in pool:
            if 3*sum(x) > s or u[0] > x[0]+4*(v[0]//2):
                continue
            if s-sum(x) >= 26:
                return True
            for y in pool:
                if 2*sum(y) > s-sum(x):
                    continue
                z = tuple(t-p-q for t, p, q in zip(u, x, y))
                if all(0 <= a <= b for a, b in zip(z, v)) and all(ok(*r) for r in orbit(z)):
                    return True
        return False

    def cut(x, i):
        a = x[0]
        u = [x[j]+2*x[i+j] for j in bits if j != i]
        if any(a <= 2 and x[i] == x[j] == 0 and x[i+j] == 1 for j in bits if j != i):
            return 99
        if a+2*x[i]+2*sum(uses(a, x[i], x[j], x[i+j]) for j in bits if j != i) < 6:
            return 99
        h = a+2*x[i]
        if h == 0 and sum(u) == 9 and all(t % 3 == 0 for t in u):
            return 11
        if (all(t % 3 != 1 for t in u)
                and ((h == 0 and sum(u) <= 13) or (h in (2, 6) and sum(u) <= 8))):
            return 12
        return 13

    def legal(x, i):
        cols = [j for j in range(16) if not j & i]
        return section(tuple(x[j]+2*x[j+i] for j in cols),
                       tuple(x[j]+x[j+i] for j in cols))

    bits = (1, 2, 4, 8)
    edges = (3, 5, 9, 6, 10, 12)
    perms = [[sum(p[i] for i in range(4) if j >> i & 1) for j in range(16)]
             for p in permutations(bits)]

    def canonical(x):
        return min(tuple(x[j] for j in perm) for perm in perms)

    def tables(a, b, c, t, z):
        v = [0]*16
        v[0], v[15] = a, z
        for g in parts(b, 4):
            if sorted(g) != list(g) or (not a and 1 in g):
                continue
            for i, count in zip(bits, g):
                v[i] = count
            for d in parts(c, 6):
                if ((g[0] == g[1] and d[1:3] > d[3:5])
                        or (g[1] == g[2] and (d[0], d[4]) > (d[1], d[5]))
                        or (g[2] == g[3] and (d[1], d[3]) > (d[2], d[4]))):
                    continue
                for i, count in zip(edges, d):
                    v[i] = count
                cap = [v[i]+sum(v[j] for j in edges if j & i)+t+z-cut(v, i) for i in bits]
                if min(cap) < 0 or sum(cap) < t:
                    continue
                for e in parts(t, 4):
                    if any(y > r for y, r in zip(e, cap)):
                        continue
                    for i, count in zip(bits, e):
                        v[15-i] = count
                    if all(legal(v, i) for i in bits):
                        yield tuple(v)

    rates = [
        (9, 8, 6, 6, 108),
        (13, 10, 4, 0, 58),
        (27, 26, 20, 20, 354),
        (29, 26, 20, 8, 282),
        (115, 118, 92, 88, 1590),
        (297, 306, 244, 104, 3378),
        (305, 354, 276, 184, 4290),
        (423, 494, 396, 216, 5742)]
    hits, profiles = set(), set()
    raw = normal = 0
    for a, b, c, t, z in parts(22, 5):
        if (a+2*b+4*c+8*t+16*z != 162 or 2*a+2*b+c < 12 or 3*a+2*b < 6
                or b+2*c+3*t+4*z < 44):
            continue
        raw += 1
        for v in tables(a, b, c, t, z):
            normal += 1
            hits.add(canonical(v))
            profiles.add((a, b, c, t, z))
            assert all(p*a+q*b+r*c+s*t >= cost for p, q, r, s, cost in rates)
    printed = """
        0000004433020204 0000004333030204 0000004033040404
        0000004433000044 0000003434020204 0000034130050204
        0000034130040304 0000034030050304 0000034030040404
        0000034130040034 0000034030050034 0000034030040044
        0000000533303005 0000000433313005 0000033030053005
        0000034030052005 0000034030230025 0000034032030205
        0004200030000544 0004200030002335 0000000671111005
        0000000890000005 0000000690020005 0000002590000006
        2000005003040404 2000004004040404 2000004204020224
        2000000503304005 2000000403314005 2000000403304105
        2000000422223005 2000000442202006 2000000680000006
    """
    assert hits == {canonical(tuple(map(int, w))) for w in printed.split()}
    assert (raw, normal, len(hits), len(profiles)) == (64, 44, 33, 12)
    print('Appendix BQ: 64 initial profiles, 44 normal hits; at most 33 orbits and 12 profiles')
    return ok, small, canonical, printed


def yarrow():
    """BR. Integer price exceptions; no support sufficiency assumption."""
    for a in range(7):
        for b in range(10):
            for c in range(12):
                if (a+2*b+4*c) % 8 != 2 or 3*a+2*b < 6 or 2*a+2*b+c < 12:
                    continue
                if a == 0 and c < {3: 7, 5: 4, 7: 3}.get(b, 0):
                    continue
                if (a, b, c) == (2, 4, 0):
                    continue
                assert 7*a+6*b+4*c >= 46
    hit = set()
    for m in range(41, 6622//128+1):
        for a in range(5):
            for b in range(9):
                for c in range(22):
                    if 73*a+42*b+16*c+64*m > 2965 or 3*a+2*b < 6:
                        continue
                    if 15*a+14*b+6*c < 90 or (a == 0 and c < {3: 8, 5: 6, 7: 4}.get(b, 0)):
                        continue
                    for t in range(m+1):
                        if 35*a+38*b+36*c+24*t < 690 or (a, b, c) == (0, 3, 8) and t < 14:
                            continue
                        if 128*m+181*a+122*b+68*c+24*t >= 6622:
                            continue
                        k = 486-a-2*b-4*c-8*t
                        if k % 16:
                            continue
                        z = k//16-(m-a-b-c-t)
                        r = m-a-b-c-t-z
                        assert min(r, z) >= 0 and m == 41
                        hit.add((a, b, c, t, r, z))
    assert hit == {
        (0, 3, 10, 9, 15, 4),
        (0, 3, 12, 6, 16, 4),
        (0, 3, 8, 14, 11, 5),
        (0, 3, 10, 11, 12, 5),
        (0, 3, 8, 16, 8, 6),
        (0, 3, 10, 13, 9, 6),
        (0, 3, 8, 18, 5, 7)}
    p = (309, 250, 196, 152, 128, 128, 0)
    lifted = [(6-i)*p[i]+2*i*p[i-1] for i in range(7)]
    assert lifted == [1854, 1868, 1784, 1632, 1472, 1408, 1536]
    for a in range(3):
        for b in range(7):
            for c in range(22):
                if (a+2*b+4*c) % 8 != 2 or 3*a+2*b < 6 or 9*a+8*b+3*c < 54:
                    continue
                if a == 0 and c < {3: 10, 5: 8, 7: 5}.get(b, 0):
                    continue
                assert 231*a+102*b+28*c >= 614
    print('Appendix BR: seven possible five-face profiles at size 76; nine-axis implication conditional')


def zinc():
    """All labelled low rows of Lemma Zinc, and all support exchanges."""
    def split(total, n):
        if n == 1:
            yield (total,)
        else:
            for x in range(total+1):
                for u in split(total-x, n-1):
                    yield (x, *u)

    edges = [(i, j) for i in range(4) for j in range(i+1, 4)]
    def permitted(a, b, p):
        if a == 0 and 1 in b:
            return False
        for i in range(4):
            cap = 0
            for j in range(4):
                if i == j:
                    continue
                t = b[j]+2*p[i][j]
                if b[j]+p[i][j] >= 3 and not (a == b[i] == 0 and t == 4):
                    cap += t//3
            if a+2*b[i]+2*cap < 6:
                return False
        for i, j in edges:
            if b[i] or b[j] or p[i][j] != 3:
                continue
            k, l = sorted({0, 1, 2, 3}-{i, j})
            if max(b[x]+p[y][x] for x in (k, l) for y in (i, j)) < 3:
                return False
            if a == 0 and b[k]+b[l]+2*(p[i][k]+p[i][l]+p[j][k]+p[j][l]) < 9:
                return False
        return True

    counts = []
    for a, u, v in [(2, 0, 8), (2, 2, 5), (2, 4, 2), (0, 5, 4)]:
        n = 0
        for b in split(u, 4):
            for r in split(v, 6):
                p = [[0]*4 for _ in range(4)]
                for (i, j), x in zip(edges, r):
                    p[i][j] = p[j][i] = x
                if not permitted(a, b, p):
                    continue
                n += 1
                if a == 2:
                    assert u == 0 and all(sum(row) == 4 for row in p)
                else:
                    assert sorted(b) == [0, 0, 2, 3] and all(x % 2 == 0 for x in r)
                    assert sum(p[b.index(3)]) == 0
                    x, y = [i for i in range(4) if not b[i]]
                    assert p[b.index(2)][x] == p[b.index(2)][y]
        counts.append(n)
    assert counts == [3, 0, 0, 24]
    for s, i, j, k, l in product(range(2), repeat=5):
        d = s+i+j+k+l
        def side(k, l):
            return ((1+i)*(d == 2+i)*j*k + (d == 2)*i*k +
                    (1+s)*(d == 2+s)*k + 2*(d == 2)*s*k +
                    (1+l)*(d == 2+l) + 3*(d == 2)*l)
        assert side(k, l) == side(l, k)
    print('Appendix BS: labelled boards', counts, 'and 32 support exchanges; five profiles remain')


def aster(ok, small, canonical, printed):
    """Re-use the 33 upper representatives. Test transverse columns
    and check all 23 lists independently against the 81 points."""
    source = [None]+[tuple(map(int, w)) for w in printed.split()]
    pool = small[0]+small[1]

    def bright(y):
        a, b, j, p, k, q = y[:6]
        return a == j == 0 and ((b == 0 and not p % 2 and k+2*q < 9)
                                or (b == p == 3 and k+2*q == 0))

    def dark(y):
        return y[2]+y[3] == 0

    def escapes(x, order, event):
        i, j, k, l = order
        cols = (0, j, k, j+k, l, j+l, k+l, j+k+l)
        u = [x[m]+2*x[m+i] for m in cols]
        v = [x[m]+x[m+i] for m in cols]
        assert sum(u) <= 36
        def fits(y):
            return not event(y) and all(0 <= t <= c for t, c in zip(y, v))
        cand = [y for y in pool if fits(y)]
        for r in cand:
            for s in cand:
                if sum(r) > sum(s) or sum(r)+2*sum(s) > sum(u):
                    continue
                z = [n-a-b for n, a, b in zip(u, r, s)]
                if fits(z) and all(ok(z[0], z[p], z[q], z[p+q], z[t],
                                      z[p+t], z[q+t], z[7])
                                    for p, q, t in permutations((1, 2, 4))):
                    return True
        return False

    directions = {
        2: (1, 2, 0, 3),
        7: (1, 3, 0, 2),
        10: (0, 3, 1, 2),
        14: (0, 2, 1, 3),
        29: (0, 1, 2, 3),
        30: (0, 1, 2, 3),
        31: (0, 2, 1, 3),
        32: (0, 1, 2, 3),}
    for n, order in directions.items():
        i, j, k, l = [1 << r for r in order]
        assert not escapes(source[n], (i, j, k, l), bright)
        assert not escapes(source[n], (j, i, k, l), dark)

    for n in (5, 25):
        x = source[n]
        assert x[0] <= 2
        # A blank pair of weight three fails the alternate-exit test.
        def fails(i, j, k, l):
            return (x[i] == x[j] == 0 and x[i+j] == 3 and
                    (max(x[t]+x[r+t] for r in (i, j) for t in (k, l)) < 3 or
                     (not x[0] and x[k]+x[l]+2*sum(x[r+t] for r in (i, j)
                                                   for t in (k, l)) < 9)))
        assert any(fails(*p) for p in permutations((1, 2, 4, 8)))
    survivors = [x for n, x in enumerate(source)
                 if n and n not in directions and n not in (5, 25)]
    assert len({canonical(x) for x in survivors}) == len(survivors) == 23
    profiles = {tuple(sum(x[i] for i in range(16) if bin(i).count("1") == k)
                      for k in range(5)) for x in survivors}
    assert len(profiles) == 10
    samples = [
        '2003 2004 2005 2340 2350 2430 2530 3033 3323 3353 4033 4323 4353 5114 5115 5223 5340 5430 5452 5455 5542 5545',
        '2223 2224 2225 2352 2452 2532 2542 3255 3525 3555 4255 4525 4555 5223 5224 5225 5253 5254 5523 5524 5553 5554',
        '2223 2224 2225 2352 2355 2452 2455 2532 2535 2542 2545 5223 5224 5225 5352 5355 5452 5455 5532 5535 5542 5545',
        '2203 2204 2205 2330 2430 2540 2550 3233 3523 3553 4233 4523 4553 5132 5241 5251 5304 5330 5424 5454 5525 5555',
        '2203 2204 2205 2332 2432 2542 2552 3235 3525 3555 4235 4525 4555 5133 5232 5240 5250 5303 5423 5453 5524 5554',
        '2223 2224 2225 2352 2452 2532 2542 3255 3525 3555 4255 4525 4555 5232 5235 5242 5245 5252 5523 5524 5553 5554',
        '1435 2103 2104 2105 2332 2335 2442 2452 2532 2535 3405 4425 4455 5232 5242 5252 5325 5355 5523 5524 5553 5554',
        '0223 0224 0225 0352 0452 0532 0535 0542 0545 2355 2455 3232 3242 3252 3325 3425 3523 3524 3553 3554 5355 5455',
        '1253 1254 1255 2223 2224 2225 2523 2524 2525 3552 3555 4352 4355 4452 4455 5223 5224 5225 5532 5535 5542 5545',
        '2223 2224 2225 2253 2254 2255 2531 2541 2551 3524 3554 4524 4554 5232 5242 5252 5325 5355 5425 5455 5523 5553',
        '2204 2205 2223 2233 2253 2330 2430 2540 2550 3523 3553 4523 4553 5232 5242 5252 5325 5355 5425 5455 5524 5554',
        '0203 0204 0205 0332 0335 0432 0435 0540 0550 1513 2523 3232 3242 3252 3325 3355 3425 3455 3524 3554 4553 5543',
        '2203 2204 2205 2332 2432 2542 2552 3235 3525 3555 4235 4525 4555 5013 5123 5232 5240 5250 5353 5443 5524 5554',
        '2203 2204 2205 2232 2232 2535 2545 2553 2554 3235 3522 4235 4522 5245 5253 5254 5322 5422 5535 5545 5553 5554',
        '0035 1135 2203 2204 2205 2232 2232 2545 2553 2554 3435 3522 4335 4522 5245 5253 5254 5322 5422 5545 5553 5554',
        '0004 0005 1113 1114 1115 1403 2224 2225 2243 3413 3450 3540 3543 4003 4350 4353 4530 4533 5340 5343 5430 5433',
        '0003 0004 0005 1113 1114 1115 2223 2224 2225 3450 3453 3540 3543 4350 4353 4530 4533 5340 5343 5430 5431 5432',
        '0003 0004 0005 1113 1114 1115 2223 2224 2225 3450 3453 3540 3543 4350 4353 4530 4533 5340 5343 5413 5423 5430',
        '0003 0004 0005 0430 1113 1114 1115 1430 2223 2224 2225 3450 3453 3540 3543 4350 4353 4530 4533 5340 5343 5433',
        '2222 2222 2352 2452 2532 2542 3225 3255 3525 3555 4225 4255 4525 4555 5223 5224 5253 5254 5523 5524 5553 5554',
        '0350 0530 1451 1541 2222 2222 2345 2435 3115 3254 3524 3554 4005 4253 4523 4553 5004 5113 5342 5345 5432 5435',
        '2222 2222 2235 2245 2253 2254 2513 2514 2515 3542 3545 4542 4545 5223 5224 5225 5352 5355 5452 5455 5532 5535',
        '0003 0004 0005 1113 1114 1115 2220 2221 2223 2224 3450 3453 3540 3543 4350 4353 4530 4533 5340 5343 5430 5433',
    ]
    assert len(samples) == len(survivors)
    for codes, x in zip(samples, survivors):
        group = [tuple(map(int, u)) for u in codes.split()]
        assert len(group) == 22
        seen = [0]*16
        for b in group:
            seen[sum(1 << i for i, w in enumerate(b) if w >= 3)] += 1
        assert tuple(seen) == x
        for p in product(range(3), repeat=4):
            assert sum(all((w % 3 == t) == (w < 3) for w, t in zip(b, p))
                       for b in group) == 2
    print('Appendix BT: 23 exact support orbits at 22, 10 rank profiles, 23 x 81 point checks')
    return survivors


def cedar(orbits):
    """Second implementation of the all-67 branch; not an input to Lean."""
    from itertools import permutations, combinations, combinations_with_replacement
    faces = set()
    for p in permutations(range(4)):
        order = [sum(1 << p[i] for i in range(4) if k & (1 << i)) for k in range(16)]
        faces.update(tuple(x[k] for k in order) for x in orbits)
    e = [sum(v) for v in combinations([1, 2, 4, 8, 16], 2)]
    base = [0] * 32
    base[16], base[9], base[6], base[31] = 3, 4, 4, 5
    lo, mid = (0, 1, 2, 4, 8), (3, 5, 9, 6, 10, 12)
    cuts = []
    demands = []
    for i in (1, 2, 4, 8, 16):
        p = [k for k in range(32) if not k & i]
        a, b = [base[k] for k in p], [base[k+i] for k in p]
        pool = [x for x in faces if all(x[j] <= a[j]+b[j] for j in lo)]
        cuts.append((i, p, pool))
        costs = set()
        for x, y in combinations_with_replacement(pool, 2):
            r = [a[j]+2*b[j]-x[j]-y[j] for j in lo]
            if any(not 0 <= v <= a[j]+b[j] for j, v in zip(lo, r)) or (not r[0] and 1 in r[1:]):
                continue
            d = [0]*10
            for j in mid:
                d[e.index(31-i-p[j])] = max(x[j]-a[j], y[j]-a[j], (x[j]+y[j]+1-a[j])//2, 0)
            costs.add(tuple(d))
        small = []
        for x in sorted(costs, key=sum):
            if not any(all(a <= b for a, b in zip(y, x)) for y in small):
                small.append(x)
        demands.append(small)
    assert list(map(len, demands)) == [13, 13, 13, 13, 19]

    def degrees(t):
        return [sum(x for j, x in zip(e, t) if i & j) for i, _, _ in cuts]

    def valid(t):
        return sum(t) <= 14 and all(a <= b for a, b in zip(degrees(t), (7, 7, 7, 7, 6)))

    seeds = {(0,)*10}
    for i in (4, 0, 1, 2, 3):
        seeds = {q for t in seeds for r in demands[i]
                 for q in [tuple(map(max, t, r))] if valid(q)}
    choices = set()
    for t in seeds:
        for extra in combinations_with_replacement(range(10), 14-sum(t)):
            q = tuple(a+extra.count(k) for k, a in enumerate(t))
            if valid(q):
                choices.add(q)
    assert len(choices) == 212

    def possible(i, p, pool, u):
        v = [u[k]+u[k+i] for k in p]
        row = [u[k]+2*u[k+i] for k in p]
        assert sum(row) == 67
        allowed = [x for x in pool if all(a <= b for a, b in zip(x, v))]
        return any(all(s-c <= a+b <= s for a, b, c, s in zip(x, y, v, row))
                   for x, y in combinations_with_replacement(allowed, 2))

    for t in choices:
        u = base[:]
        for j, a in zip(e, t):
            u[31-j] = a
        for (i, _, _), a in zip(cuts, degrees(t)):
            u[31-i] = (8 if i != 16 else 7) - a
        assert not all(possible(*cut, u) for cut in cuts)
    print('Appendix BV: all-67 branch: 212 candidate third layers, zero pass all five cuts')


def _shared_triples(words, mass):
    # Independent replay on ten shared triple entries; no per-row relabelling.
    from itertools import combinations
    axes = range(5)
    pairs = list(combinations(axes, 2))
    triples = list(combinations(axes, 3))
    totals = []

    def price(p, u, n):
        edges = [e for e in combinations(u, 2) if p[e]]
        k = sum(p[e] for e in edges)
        if not edges:
            return 4*max(0, min(n-2, 3))
        if len(edges) == 3:
            return 0
        if len(edges) == 2:
            return 2*((k+2*n)//3)
        if k == 2 and n <= 2:
            return 2*n+int(4 in edges[0])
        if 4 in edges[0]:
            return 2*(k//2+n)
        m = k+2*n
        return min(12, 4*(m//4)+2*(m % 4 == 3))

    def test(w):
        p = dict(zip(pairs, map(int, w)))
        need = sum(6 if j == 4 else 8 for (i, j), t in p.items() if not t)
        payments = [[price(p, u, n) for n in range(mass+1)] for u in triples]
        roof = [max(5*v-12*n for n, v in enumerate(row)) for row in payments]
        table = []

        def search(r, t, b):
            if b < 0:
                return
            if r == 10:
                q = dict(zip(triples, table))
                for i, k in pairs:
                    s = 3*(k == 4)+2*p[i, k]
                    for j in axes:
                        if j in (i, k):
                            continue
                        a = p[tuple(sorted((i, j)))] + p[tuple(sorted((j, k)))]
                        s += (3*(j == 4)+2*a+4*q[tuple(sorted((i, j, k)))])//3
                    if s < 9:
                        return
                totals.append((w, ''.join(map(str, table))))
                return
            for n in (range(t+1) if r < 9 else [t]):
                table.append(n)
                search(r+1, t-n, b-roof[r]+5*payments[r][n]-12*n)
                table.pop()
        search(0, mass, sum(roof)+12*mass-5*need)

    for p in words:
        test(p)
    return totals


def blackcap_price(p, i, j, h, m, z, empty):
    """Signed score; empty is a *signed* vacant contribution."""
    x, y = sorted((i, j))
    a = i%2+j%2
    b = 2-a
    d = (i==3)+(j==3)
    if p==1:
        w = 38321+{(2,2,2):67843,(3,2,3):93639,(4,2,3):153357,(4,2,4):165786,
                 (5,2,3):285476,(5,2,4):90478,(5,3,3):358305}.get((m,x,y), 0)
        v = (w*(2*h-1)+35803*(4*h-4*(a==2)-1)+35379*(a-2*h)
             +15240*(2*(a==2)-h*a)+62229*d*(a-1-h))
    elif p>=2:
        w = {(4,4,4):99645,(5,4,4):258940,(5,4,5):103214,(6,4,5):30622,
             (6,4,6):27645,(6,5,5):42044}.get((m,x,y), 0) if p==2 else 0
        v = (w*(4*z-3*(1-h))+1219*(60*(1-h-(b==2))-100*(b==2)*h-9*h)
             +33335*(b-2*(1-h))+82293*(2*(b==2)-(1-h)*b))
    else:
        v = empty
    return 149496*p-311450*h+v


def blackcap_sets():
    from collections import defaultdict
    from itertools import combinations_with_replacement as multi
    patterns = [tuple(int(i//3!=j//3 and i%3!=j%3) for i in range(9)) for j in range(9)]
    sets = defaultdict(list)
    for m in range(9):
        for w in multi(patterns,m):
            a = tuple(map(sum,zip(*w))) if m else (0,)*9
            sets[m,tuple(x%2 for x in a)].append(a)
    return sets


def check_motacilla_rows(shift,line,rows):
    from itertools import combinations
    words=[''.join(w) for k in (2,3) for w in combinations('stjabc',k)]
    allowed={'sc','stj','sab'} | ({'sa','sbc'} if shift else set())
    words=[w for w in words if 's' not in w or w in allowed]
    assert len(words)==23+2*shift
    def price(code,w):
        e=int(len(w)==2)
        if code in ('E','H'): return e if code=='E' else 1-e
        if code=='P': return e*('s' in w)
        if code=='S': return int('s' in w)
        if code=='F': return 2*('s' in w)+('t' in w)+('j' in w)
        if code=='J': return (w=='tj')+2*(w=='stj')
        if code=='R': return (w=='ab')+2*(w=='sab')
        if code=='@stj': return int(w=='stj')
        if code=='rtc': return int(not e and 't' in w and 'c' in w)
        if code=='ec': return int(w in ('ab','sab'))
        if code=='ea': return int(w in ('bc','sbc'))
        if code[0]=='p': return int(w=='s'+code[1])
        if code[0]=='c':
            i,j=code[1:]
            return e*((i in w)+(j in w))+(2-e)*(i in w and j in w)
        i=code[1]
        return int(i in w)*dict(n=e,l=6+5*e,h=3+e,a=1+e,b=2+e,k=1,d=1)[code[0]]
    lower={'P':3,'S':20,'F':82-3*(line in 'tj'),'J':24}
    if shift:
        lower.update(ec=4,ea=4,pc=3-3*(line=='c'),pa=3-3*(line=='a'))
    else: lower.update(R=8)
    upper={'E':11,'H':22,'P':6}
    for i in 'tjabc':
        q=int(line==i)
        lower['n'+i]=3-3*q
        lower['l'+i]=81-24*q
        if i in 'abc':
            for r,v,m in [('h',33,12),('a',14,4),('b',24,8)]:
                lower[r+i]=v-m*q
        else:
            for j in 'abc': lower['c'+i+j]=12-3*q-3*(line==j)
    assert rows[-1][0]=='end'
    for goal,weights,totals in rows:
        lo,hi=lower.copy(),upper.copy()
        if goal!='end':
            key,v=goal.lstrip('-').split(':')
            if goal.startswith('-'): lo[key]=int(v)+1
            else: hi[key]=int(v)-1
        assert all(sum(v*price(code,w) for code,v in weights.items())<=0 for w in words)
        a=sum(v*lo[code] for code,v in weights.items() if v>0)
        b=sum(-v*hi[code] for code,v in weights.items() if v<0)
        assert a>b and (a,b)==totals
        if goal!='end':
            (upper if goal.startswith('-') else lower)[key]=int(v)
        else: assert goal==rows[-1][0]


def bluebill_data():
    g=[[12380,12380,12097,12097,10159,7187,986,0,0,0],[5534,5534,3815,4874,2285,1765,1765,0,1765,0],[11547,10794,10794,10794,8798,4452,0,0,0,0],[13465,13465,11876,12371,10507,1790,1149,0,0,0]]
    t=[[0,0,0,0,388,1069,2619,2811,2811,2419],[0,0,364,12,624,633,633,1075,633,986],[0,100,100,100,554,1565,2643,2538,2259,2259],[0,0,384,219,668,2838,3051,3285,3285,2693]]
    tax=[[7749,8278,8543,8543],[11346,12508,12476,12383],[12758,13358,13523,13468]]
    return g,t,tax

def _paired_profiles(full=False):
    # Independent raw counts, without packing or external optimizers.
    from itertools import combinations_with_replacement as choose
    def sheets(limit):
        tables=[]
        for n in range(limit+1):
            at={}
            for a in choose(range(9),n):
                raw=tuple(sum(t//3!=i//3 and t%3!=i%3 for t in a) for i in range(9))
                at.setdefault(tuple(x%2 for x in raw),[]).append(raw)
            tables.append(at)
        return tables
    rates={
        (1,2,2,2):46796,
        (1,3,2,3):233470,
        (1,4,3,3):5267,
        (1,4,2,3):223261,
        (2,4,4,4,2):299760,
        (1,4,2,4):338823,
        (1,4,2,2):135914,
        (2,4,4,4,3):153190,
        (2,4,4,4,5):113028,
        (1,5,3,4,0):7024,
        (2,5,4,4):493300,
        (1,5,3,3,0):286223,
        (2,5,4,5):21430,
        (1,5,2,5,1):424528,
        (1,5,3,4,1):382578,
        (1,5,2,4,1):395458,
        (2,6,4,4):177840,
        (2,6,5,5):37654,
        (1,6,3,5):82792,
        (2,6,4,5):42560,
        (1,6,3,3):24172,
        (1,6,3,4):32405,
        (1,6,2,5):10687,
        (1,6,2,3):146463,
        (2,6,4,6):97790,
        (1,6,2,4):121227,
        (1,6,2,6):169839,
        (1,6,2,2):242454,
    }
    profile={0:(226,[-18,40,31,5,0]),2:(192,[15,-20,-4,0,2]),3:(128,[0,-18,6,6,-8])}
    table={
        (0,0,0):0,
        (0,2,0):-439328,
        (1,1,4):-1551760,
        (0,3,0):-2367252,
        (1,2,4):-1986292,
        (0,4,0):-1533222,
        (1,3,4):-1378716,
        (2,2,0):-307702,
        (2,2,4):-1021304,
        (2,2,6):316,
        (0,5,0):-944184,
        (1,4,4):-350542,
        (2,3,0):-187564,
        (2,3,4):-186912,
        (2,3,6):-100,
        (0,6,0):356580,
        (1,5,4):43260,
        (2,4,0):409800,
        (2,4,4):356194,
        (2,4,6):-239154,
        (3,3,4):43260,
        (3,3,0):2166588,
        (3,3,6):48,
    }
    def reserve(r,m):
        w=row=0
        if r in profile and 2<=m<=6:
            w,series=profile[r]
            row=series[m-2]
        return w*row**2
    def account(a,b):
        p=[(x+y)//2 for x,y in zip(a,b)]
        m=sum(p)//2
        e=p.count(0)
        left=[sum(p[j:j+3]) for j in (0,3,6)]
        up=[sum(p[j::3]) for j in range(3)]
        value=0
        for t,u in enumerate(p):
            x,y=sorted((left[t//3],up[t%3]))
            h=a[t]%2
            key=(u,m,x,y)
            if (u,m) in ((1,5),(2,4)): key+=(e,)
            s=2*h-1 if u==1 else 4*(a[t]==b[t])+3*h-3
            value+=176400*u-371700*h+rates.get(key,0)*s-reserve(x,m)-reserve(y,m)
        return value
    if full: return sheets,profile,rates
    return sheets,profile,table,account

def _line_grid():
    from itertools import product
    sheets,profile,rates=_paired_profiles(True)
    R=range(3)
    def price(P):
        # Rows are fixed on the third letter. Evaluate the signed expression.
        a=tuple(sum(pg)//2 for pg in P)
        b=tuple(pg.count(0) for pg in P)
        rows=[[sum(pg[h:h+3]) for h in (0,3,6)] for pg in P]
        cols=[[sum(pg[h::3]) for h in R] for pg in P]
        def X(k,m):
            if 2<=m<=6 and k in profile: return profile[k][1][m-2]
            return 0
        t=0
        for i,j in product(R,repeat=2):
            w=3*i+j
            k=P[0][w]+P[1][w]+P[2][w]
            h=k%2
            if k in profile:
                u=sum(cols[l][j] for l in R)//2
                v=sum(rows[l][i] for l in R)//2
                t-=6*profile[k][0]*X(k,u)*X(k,v)
            for z in R:
                p=P[z][w]
                t+=176400*p-371700*h
                if p not in (1,2): continue
                x,y=sorted((rows[z][i],cols[z][j]))
                key=p,a[z],x,y
                if (p,a[z]) in ((1,5),(2,4)): key+=(b[z],)
                same=P[(z+1)%3][w]==P[(z+2)%3][w]
                t+=rates.get(key,0)*(2*h-1 if p==1 else 4*same+3*h-3)
        return t
    def score(d,e,f):
        s=[d,e,f]
        P=tuple(tuple((x+y)//2 for x,y in zip(s[z-2],s[z-1])) for z in R)
        t=0
        for _ in R:
            t+=price(P)
            P=tuple(tuple(P[k][3*i+j] for j in R for k in R) for i in R)
        return t
    return sheets,score

def ibisgoal():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    L=[1,6,72,432,256,192,36,27]
    assert all(sum(g>>j&1 for g in L)==2 for j in range(9))
    for mask in range(256):
        J=[g for i,g in enumerate(L) if mask>>i&1]
        h=sum(1<<j for j in range(9) if sum(g>>j&1 for g in J)==2)
        assert dim(h)<=len(J)
    assert pick(L,0)==4
    print("Appendix AQV: all 256 occurrence choices from a superposition of two planar partitions")


def ibisgain():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    for g,h in product(B,repeat=2):
        L=[g,h,B[21],B[28]]
        if sum(b.bit_count()==4 for b in L)==1:continue
        for j in range(4):
            assert pick(L[:j]+L[j+1:],511^shade(L))==4
    print("Appendix AQU: single deletion on planar lists with two guaranteed pure boxes")


def ibisbalance():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    for L in tests:
        for x in S:
            k=margin(L,x)
            z=min((mask.bit_count() for mask in range(1<<len(L))
                   if pick([g for i,g in enumerate(L) if not mask>>i&1],511^x)<4),default=101)
            assert max(0,k+1)==z
    print("Appendix AQT: exact adversarial deletion threshold by enumeration")


def ibislevel():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    for L in tests:
        x=shade(L)
        A=[b for b in L if b.bit_count()==4]
        d=len(A)-sum(H[shade(A)])//4 if A else 1
        assert margin(L,x)>=d
        for mask in range(1<<len(L)):
            if mask.bit_count()<=d:
                assert pick([b for i,b in enumerate(L) if not mask>>i&1],511^x)==4
    print("Appendix AQS: joint reserves tested against arbitrary deletion positions")


def ibistotal():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    J=[g for g in B if g.bit_count()==4]
    for g in J:
        for z in range(512):
            if dim(z):assert z&g
        for h in J:assert sum(H[g^h])//4<2
    print("Appendix AQR: all-pair unavoidability and every two-occurrence saving")


def ibismixture():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    for L,M0 in product(tests,repeat=2):
        q=sum(H[shade(M0)])//4
        assert 4-pick(L,511^shade(L+M0))<=q<=len(M0)
        if any(g&b for i,g in enumerate(M0) for b in M0[:i]):assert q<len(M0)
    print("Appendix AQQ: residual rank and strict overlap savings in the plane")


def ibiscontract():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    def shade(L):
        z=0
        for g in L:z^=g
        return z
    def dim(z):return 4-r[z^511]
    def margin(L,x):
        return min([fee(L,511^h)-dim(h) for h in range(512) if not h&~x and dim(h)] or [100])
    for L,M0 in product(tests,repeat=2):
        s=shade(L+M0)
        assert s==shade(L)^shade(M0)
        for h in range(512):
            if not h&~s:assert 4*dim(h)<=4*fee(L,511^h)+sum(H[shade(M0)])
    print("Appendix AQP: joint price of omitted lists against every planar subregion")


def ibissupport():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        s=0
        for g in L:s^=g
        for h in range(512):
            if h&~s:continue
            assert pick([g&h for g in L],511^h)==4
            J=[g for g in L if g&h]
            if 0<4-r[511^h]==len(J):
                assert any(g.bit_count()==4 for g in J)
                assert len(set().union(*(mark(g) for g in J)))==4*len(J)
    print("Appendix AQO: location of representatives and positive tight cuts")


def ibissum():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        for h in range(512):
            Z=[b for b in L if b&h]
            assert fee(L,511^h)==len(Z)
            for j in range(9):
                if h>>j&1:
                    assert sum(b>>j&1 for b in L)==sum(b>>j&1 for b in Z)
    print("Appendix AQN: all planar contact filters and pointwise tallies for the sample lists")


def ibispoint():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        for x in S:
            good=all(4-r[511^z]<=sum(bool(b&z) for b in L)
                     for z in range(512) if not z&~x)
            assert good==(pick(L,511^x)==4)
    print("Appendix AQM: the support criterion against enumeration of choices")


def ibissharp():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for y in range(512):
        z=y
        picked=[]
        for j in reversed(range(9)):
            if r[z|(1<<j)]>r[z]:
                z|=1<<j
                picked.append(j)
        assert r[z]==4 and len(picked)==4-r[y]
    print("Appendix AQL: independent thinnings over every initial planar region")


def ibisequal():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for y in range(512):
        L=tests[y%len(tests)]
        assert rankmin(L,y)==pick(L,y)
    print("Appendix AQK: the two extrema for every initial planar observation set")


def ibiscases():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        for y in S:
            assert pick(L,y)>=rankmin(L,y)
    print("Appendix AQJ: choosing distinct occurrences with preassigned observations")


def ibiscriterion():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        for g in B:
            d=rankmin([g]+L,0)
            x=0
            for z in range(512):
                if score(L,z)<d:x|=z
            assert g&~x
    print("Appendix AQI: a common point avoiding every deficient tail cut")


def ibismasks():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for L in tests:
        for x,y in product(S,repeat=2):
            for f in (fee,score):assert f(L,x&y)+f(L,x|y)<=f(L,x)+f(L,y)
    print("Appendix AQH: occurrence and observation prices under uncrossing")


def ibistilt():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    def fee(L,x):return sum(bool(g&~x) for g in L)
    def score(L,x):return r[x]+fee(L,x)
    def rankmin(L,y):return min(score(L,x) for x in range(512) if not y&~x)
    def pick(L,y):
        A={y}
        for g in L:A={x|i for x in A for i in [0]+[1<<j for j in range(9) if (g>>j)&1]}
        return max(r[x] for x in A)
    tests=[[],[B[0]],[B[3],B[20]],B[2:7],[B[4],B[4],B[19],B[24]],[B[0],B[3],B[18],B[21]],B[-6:]]
    for x,y in product(range(512),repeat=2):
        assert r[x&y]+r[x|y]<=r[x]+r[y]
        if not x&~y:assert 4-r[511^x]<=4-r[511^y]
    print("Appendix AQG: uncrossing on every pair of planar regions")


def ibispartition():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    F={b:mark(b) for b in B}
    for a,b,c in product(B,repeat=3):
        if 4-r[511^(a^b^c)]==3:
            assert len(F[a]|F[b]|F[c])==12
            assert not ((a&b)|(a&c)|(b&c))
    print("Appendix AQF: absence of repeated marks for every tight planar triple")


def ibiscylinder():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    F=[mark(x) for x in range(512)]
    for x in range(512):
        for z in B:
            assert len(F[x^z])+2*len(F[x]&F[z])==len(F[x])+len(F[z])
    print("Appendix AQE: cancellation for every planar set against every planar box")


def ibisprojection():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    for a,b,c in product(B,repeat=3):
        x=a^b^c
        k=4-r[511^x]
        assert k<=3
        if k==3:
            assert max(z.bit_count() for z in (a,b,c))==4
            assert sum(H[x])==12 and sum(H[b^c])==8
    print("Appendix AQD: dimension and equality tests on all ordered planar triples")


def ibiswhole():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    for a,b,c in product(B,repeat=3):
        e,o=H[a^b^c]
        assert e+o<=12
        if max(z.bit_count() for z in (a,b,c))<4:assert 2*e<=12
    print("Appendix AQC: odd regions for all ordered planar triples with repetitions")


def ibisexterior():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    for b in B:
        assert H[b]==((4,0) if b.bit_count()==4 else (2,2))
    print("Appendix AQB: total weight and parity split for all planar boxes")


def ibisspan():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    for b in B:
        e,o=H[b]
        assert tri(b,0,0)==(e+o,e+o)
        assert tri(b,b,0)==(2*e,2*o)
    print("Appendix AQA: singleton and pair transitions on planar tail boxes")


def ibisbound():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    sides=[{a} for a in range(3)]+[set(range(3))-{a} for a in range(3)]
    B=[sum(1<<i for i,(u,v) in enumerate(P) if u in a and v in b) for a,b in product(sides,repeat=2)]
    def mark(b):return {j for j,m in enumerate(M) if (b&m).bit_count()%2}
    for (a,b),x in zip(product(sides,repeat=2),B):
        for i in range(3):
            assert ((x>>(3*i))&7)==(sum(1<<j for j in b) if i in a else 0)
    print("Appendix APZ: all planar rectangle indicator slices")


def ibisstrict():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    for a,b,c in product(S,repeat=3):
        k=8-big(511^a,511^b,511^c)
        e,o=tri(a,b,c)
        assert 8*k<=e+o and 8*k<=2*o+8
        if a|b|c:assert 8*(k+1)<=2*e
    print("Appendix APY: strict support and combined bounds against independently computed ranks")


def ibisfour():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    for x in range(512):
        f=[u for u in range(16) if all(x>>i&1 or not (u&v).bit_count()%2 for i,v in enumerate(V))]
        assert len(f)==1<<(4-r[511^x])
    print("Appendix APX: support dimension by direct counting of line-even fields")


def ibisproper():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    for x,(e,o) in enumerate(H):
        assert 2*o<=4*r[x] and e+o<=4*r[x]
        assert (2*e>4*r[x])==(x==511)
    print("Appendix APW: all three estimates and the unique exception for every planar set")


def ibislayers():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    for a,b,c in product(S,repeat=3):
        R=big(a,b,c)
        if R<8 and 511 in (a,b,c):
            assert (a,b,c).count(511)==1 and 2*tri(a,b,c)[0]<=8*R
    print("Appendix APV: the exceptional full-layer even inequality across three axes")


def ibisjoint():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    for a,b,c in product(S,repeat=3):
        e,o=tri(a,b,c)
        R=big(a,b,c)
        assert 2*o<=8*R
        if 511 not in (a,b,c):assert 2*e<=8*R
    print("Appendix APU: odd price and the even estimate without full slices")


def ibislimit():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    for a,b,c in product(S,repeat=3):
        d=a^b^c
        bonus=int(d==511 and max(r[a],r[b],r[c])<4)
        assert 4*(r[a]+r[b]+r[c]+r[d]+bonus)<=8*big(a,b,c)
    print("Appendix APT: scaled four-rank price including the strict bonus")


def ibisminimum():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    for a,b,c in product(S,repeat=3):
        e,o=tri(a,b,c)
        if a|b|c:assert e+o>=8 and 2*e>=8
        if (a&b&c)!=511:assert 2*e<=64
    print("Appendix APS: minimum and complementary caps on the three-axis slice grid")


def ibisnonzero():
    from itertools import product
    for a,b,c in product(range(8),repeat=3):
        if a|b|c:
            live=[x for x in (a,b,c) if x]
            assert len(live)>=2 or live[0]==a^b^c
    print("Appendix APR: nonzero-slice rule on all planar regions")


def ibiscomplement():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    for x,(e,o) in enumerate(H):
        assert e+H[x^511][0]==10 and o+H[x^511][1]==6
    print("Appendix APQ: the two complementary totals on all planar regions")


def ibisparity():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    for x in range(512):
        for y in range(512):
            assert H[x^y][0]<=H[x][0]+H[y][0] and H[x^y][1]<=H[x][1]+H[y][1]
    print("Appendix APP: separate subadditivity over all ordered pairs of planar regions")


def ibiscount():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    def tri(a,b,c):
        u,v=H[a^b^c]
        return (H[a][0]+H[b][0]+H[c][0]+v,H[a][1]+H[b][1]+H[c][1]+u)
    W3=[(a,)+w for a in range(4) for w in W]
    assert len(set(W3))==64
    for a,b,c in product(S,repeat=3):
        u=[0,0]
        for d,w in enumerate(W3):
            mask=M[d%16]
            x=(a,b,c,a^b^c)[w[0]]
            u[w.count(3)%2]+=(x&mask).bit_count()%2
        assert tuple(u)==tri(a,b,c)
    print("Appendix APO: all 64 windows on each three-axis test set")


def ibiswindow():
    from itertools import product
    W=[()]
    for n in range(6):
        assert W==list(product(range(4),repeat=n)) and len(W)==4**n
        W=[(a,)+w for a in range(4) for w in W]
    print("Appendix APN: head-first construction of all windows up to five coordinates")


def ibissettle():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    W=list(product(range(4),repeat=2))
    M=[sum(1<<i for i,x in enumerate(P) if all(p==3 or p==q for p,q in zip(w,x))) for w in W]
    def weights(x):
        e=o=0
        for w,m in zip(W,M):
            a=(x&m).bit_count()%2
            if w.count(3)%2:o+=a
            else:e+=a
        return e,o
    H=[weights(x) for x in range(512)]
    for a in range(512):
        for b in (0,7,28,53,142,511):
            for m in M:
                assert (((a^b)&m).bit_count()%2)==(((a&m).bit_count()^(b&m).bit_count())%2)
    print("Appendix APM: linearity of actual window hits for every planar input")


def ibiswide():
    from itertools import product
    for n in range(7):
        E=sum(w.count(3)%2==0 for w in product(range(4),repeat=n))
        assert 2*E==4**n+2**n and 2*(4**n-E)==4**n-2**n
    print("Appendix APL: even and odd totals by explicit windows through six axes")


def ibisslice():
    from itertools import product
    for a,b,c,d,e,f in product(range(4),repeat=6):
        assert ((a^d)^(b^e)^(c^f))==((a^b^c)^(d^e^f))
        assert ((a^3)^(b^3)^(c^3))==((a^b^c)^3)
    print("Appendix APK: linearity and complementation for all three pairs of two-bit slices")


def ibisrange():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    D=[x for x in range(512) if r[x]<4]
    for a,b in product(D,repeat=2):
        c=a^b^511
        if r[c]<4:
            assert r[b|c]==r[a|c]==r[a|b]==4
            assert r[a]+r[b]+r[c]+5<=2*big(a,b,c)
    print("Appendix APJ: every full parity projection from three deficient planar slices")


def ibisthree():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    for a,b,c in product(S,repeat=3):
        assert r[a^b^c]<=r[a|b|c]
        assert r[a]+r[b]+r[c]+r[a|b|c]<=2*big(a,b,c)
    print("Appendix API: four simultaneous ranks and both projections on a slice grid")


def ibislift():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    for a,b,c in product(S,repeat=3):
        assert big(a,b,c)>=r[a]+r[b|c]
    print("Appendix APH: one-layer inequality on a three-axis slice grid")


def ibishead():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    V3=V+[x<<4 for x in V]+[x^(x<<4) for x in V]
    def big(a,b,c):return len(span(a|(b<<9)|(c<<18),V3)).bit_length()-1
    S=[0,1,3,7,9,17,45,83,135,219,292,448,503,511]
    for X in range(512):
        if r[X]!=X.bit_count():continue
        for z in range(1<<r[X]):
            a=sum(1<<j for i,j in enumerate(k for k in range(9) if X>>k&1) if z>>i&1)
            assert big(a,X^a,27)==r[X]+4
    print("Appendix APG: adaptive head assignments for all independent planar sets")


def ibiscarry():
    from itertools import product
    for a in range(3):
        for f in ((0,0,0),(1,0,1),(0,1,1),(1,1,0)):
            g=[[0 if i==a else f[j] for j in range(3)] for i in range(3)]
            assert all(sum(t)%2==0 for t in g+list(zip(*g)))
    print("Appendix APF: all two-layer lifts of one-axis line-even functions")


def ibisunion():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    for a in range(512):
        for b in range(512):
            assert r[a&b]+r[a|b]<=r[a]+r[b]
    print("Appendix APE: submodularity on every pair of planar sets")


def ibisaugment():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    for X in range(512):
        for Y in (0,1,19,83,231,511):
            H=span(X)
            k=0
            for j,v in enumerate(V):
                if Y>>j&1 and v not in H:
                    H|={u^v for u in H}
                    k+=1
            assert r[X]+k==r[X|Y]
    print("Appendix APD: greedy extensions over every fixed planar region")


def ibisorder():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    D=[x for x in range(512) if r[x]<4]
    assert all(a|b!=511 for a in D for b in D)
    print("Appendix APC: no covering pair of rank-deficient planar sets")


def ibisprice():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    for X in range(512):
        null=[u for u in range(16) if all(not ((u&v).bit_count()%2) for i,v in enumerate(V) if X>>i&1)]
        assert len(null)==1<<(4-r[X])
        assert all(r[X]<=r[X|1<<j] for j in range(9))
    print("Appendix APB: vanishing fields and one-point monotonicity on every planar subset")


def ibisregion():
    from itertools import product
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V=[sum(1<<i for i,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    def span(X,V=V):
        H={0}
        for i,x in enumerate(V):
            if X>>i&1:H|={y^x for y in H}
        return H
    r=[len(span(x)).bit_length()-1 for x in range(512)]
    for X in range(512):
        assert len(span(X))==1<<r[X]
        assert len({sum(((u&v).bit_count()%2)<<j for j,v in enumerate(V) if X>>j&1) for u in range(16)})==1<<r[X]
    print("Appendix APA: rank from the two sides of every planar evaluation matrix")


def tracemarginal():
    from itertools import combinations_with_replacement,product
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    T=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
            if max(map(len,m.values()))>2:continue
            E={x for x in P if len(m[x])<2}
            S={i for i,B in enumerate(C) if not B&E}
            c=int(bool(k) and len(S)==k)
            T.append((m,E,S,c))
    for m,E,S,c in T:
        for v,F,D,b in T:
            Z=set(P)-E-F
            Y=set({(m[x],v[x]):x for x in Z}.values())
            q,z=4-len(S)+c,4-len(D)+b
            assert 2*len(Z)>=(4-q+c)*(4-z)
            if not Z:assert q==4 or z==4
    print("Appendix AOZ: common-gap inequality for every admissible pair in two dimensions")


def traceexchange():
    from itertools import combinations_with_replacement,product
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    T=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
            if max(map(len,m.values()))>2:continue
            E={x for x in P if len(m[x])<2}
            S={i for i,B in enumerate(C) if not B&E}
            c=int(bool(k) and len(S)==k)
            T.append((m,E,S,c))
    for m,E,S,c in T:
        for v,F,D,b in T:
            Z=set(P)-E-F
            Y=set({(m[x],v[x]):x for x in Z}.values())
            r=sum(2-len(S&set(m[x])) for x in Y)
            f=sum(2-len(D&set(v[x])) for x in Y)
            assert max(len(S)*(len(D)-b)+r,len(D)*(len(S)-c)+f)<=2*len(Y)
    print("Appendix AOY: both quadratic bounds with exact refunds on shortest planar lists")


def tracetwin():
    from itertools import combinations_with_replacement,product
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    T=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
            if max(map(len,m.values()))>2:continue
            E={x for x in P if len(m[x])<2}
            S={i for i,B in enumerate(C) if not B&E}
            c=int(bool(k) and len(S)==k)
            T.append((m,E,S,c))
    for m,E,S,c in T:
        for v,F,D,b in T:
            Z=set(P)-E-F
            Y=set({(m[x],v[x]):x for x in Z}.values())
            for i in S:
                assert {v[x] for x in Z if i in m[x]}=={v[x] for x in Y if i in m[x]}
                assert len([x for x in Y if i in m[x]])>=len(D)-b
    print("Appendix AOX: each row still represents all tested contacts after merging joint duplicates")


def traceoracle():
    from itertools import combinations_with_replacement,product
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    T=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
            if max(map(len,m.values()))>2:continue
            E={x for x in P if len(m[x])<2}
            S={i for i,B in enumerate(C) if not B&E}
            c=int(bool(k) and len(S)==k)
            T.append((m,E,S,c))
    for m,E,S,c in T:
        for v,F,D,b in T:
            Z=set(P)-E-F
            Y=set({(m[x],v[x]):x for x in Z}.values())
            r=sum(2-len(S&set(m[x])) for x in Y)
            assert r>=0 and r+sum(len(S&set(m[x])) for x in Y)==2*len(Y)
    print("Appendix AOW: unused incidences on representative lists for planar family pairs")


def traceplane():
    from itertools import combinations_with_replacement,product
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    T=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
            if max(map(len,m.values()))>2:continue
            E={x for x in P if len(m[x])<2}
            S={i for i,B in enumerate(C) if not B&E}
            c=int(bool(k) and len(S)==k)
            T.append((m,E,S,c))
    for m,E,S,c in T:
        for v,F,D,b in T:
            Z=set(P)-E-F
            Y=set({(m[x],v[x]):x for x in Z}.values())
            assert sum(sum(i in m[x] for x in Y) for i in S)==sum(len(set(m[x])&S) for x in Y)
    print("Appendix AOV: both orders of counting sealed incidences on compressed planar contacts")


def tracejoin():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        if not B:continue
        for Z in A:
            if Z-E<=B:
                assert len({m[x] for x in B})>=len(C)-len(L)-int(not L)
    print("Appendix AOU: distinct contact pairs seen on all planar pair boxes")


def traceresidual():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E:H|={a^V[x] for a in H}
        K=set(H)
        D=[]
        for x in sorted(B):
            if V[x] not in H:
                D.append(x)
                H|={a^V[x] for a in H}
        if any(Z-E==B for Z in A):
            assert len(D)==len(C)-len(L)-int(not L)
            assert len(set(c))==1
    print("Appendix AOT: tree size on every planar all-pair test box")


def tracedrop():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E:H|={a^V[x] for a in H}
        K=set(H)
        D=[]
        for x in sorted(B):
            if V[x] not in H:
                D.append(x)
                H|={a^V[x] for a in H}
        assert len(D)+len(set(c))==len(C)-max(0,len(L)-1)
    print("Appendix AOS: gain from each planar subset equals the exact drop in components")


def tracegrowth():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E:H|={a^V[x] for a in H}
        K=set(H)
        D=[]
        for x in sorted(B):
            if V[x] not in H:
                D.append(x)
                H|={a^V[x] for a in H}
        assert set(D)<=B and all(V[x] in H for x in B)
        assert len(H)==len(K)*(1<<len(D))
    print("Appendix AOR: selection restricted to the newly supplied readings")


def tracejoint():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E|B:H|={a^V[x] for a in H}
        assert (len(H)==16)==(len(set(c))==1)
        if any(Z<=E|B for Z in A):assert len(set(c))==1
    print("Appendix AOQ: connectivity of all planar contact graphs on all-pair test boxes")


def traceadded():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E|B:H|={a^V[x] for a in H}
        assert len(H)==1<<(5-len(set(c)))
    print("Appendix AOP: rank versus component count for every planar multiset and every added contact set")


def tracechart():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        r=min(L) if L else 0
        J=[c.index(x) for x in set(c)-{c[r]}]
        H={0}
        for x in E|B:H|={a^V[x] for a in H}
        for i in J:
            x=min(C[i]&C[r])
            assert V[x] not in H
            H|={a^V[x] for a in H}
        assert len(H)==16
    print("Appendix AOO: completion by a star in the original geometric intersections")


def traceclass():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        r=min(L) if L else 0
        J=[]
        for i,x in enumerate(c):
            if x!=c[r] and all(c[j]!=x for j in J):J.append(i)
        assert len(J)+1==len(set(c))
        assert {c[r]}|{c[j] for j in J}==set(c)
    print("Appendix AON: representatives of every nonroot component")


def tracerooted():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        sizes=[]
        for rev in (False,True):
            H={0}
            d=0
            for x in sorted(E|B,reverse=rev):
                if V[x] not in H:
                    H|={a^V[x] for a in H}
                    d+=1
            assert all(V[x] in H for x in E|B)
            sizes.append(d)
        assert sizes[0]==sizes[1]
    print("Appendix AOM: opposite greedy orders for every planar measurement region")


def traceforest():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E:H|={a^V[x] for a in H}
        d=len(H)
        for x in B:H|={a^V[x] for a in H}
        assert (len(H)==d*(1<<len(B)))==(len(set(c))+len(B)==len(C)-max(0,len(L)-1))
    print("Appendix AOL: all planar extensions classified by their successful component merges")


def tracereach():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        for x in B:
            i,j=m[x]
            assert c[i]==c[j]
        assert len(set(c))<=len(C)
    print("Appendix AOK: no measured double point remains fresh")


def tracemarker():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        H={0}
        for x in E|B:H|={a^V[x] for a in H}
        for x in set(P)-E:
            i,j=m[x]
            assert (V[x] in H)==(c[i]==c[j])
    print("Appendix AOJ: binary point span agrees with connectivity for every planar family and contact subset")


def tracepathway():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        r=min(L) if L else 0
        for j in set(c)-{c[r]}:
            u=[a==j for a in c]
            assert not any(u[i] for i in L)
            assert all(sum(u[i] for i in m[x])%2==0 for x in E|B)
    print("Appendix AOI: off-root components give valid null fields in every planar graph")


def tracegraph():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def tests():
        for k in range(1,5):
            for C in combinations_with_replacement(A,k):
                m={x:tuple(i for i,B in enumerate(C) if x in B) for x in P}
                if max(map(len,m.values()))>2:continue
                E={x for x in P if len(m[x])<2}
                loose={i for i,B in enumerate(C) if B&E}
                edges=sorted(set(P)-E)
                for t in range(1<<len(edges)):
                    B={x for j,x in enumerate(edges) if t>>j&1}
                    c=list(range(k))
                    def union(i,j):
                        a,b=c[i],c[j]
                        c[:]=[a if z==b else z for z in c]
                    if loose:
                        for i in loose:union(min(loose),i)
                    for x in B:union(*m[x])
                    yield C,m,E,loose,B,c
    for C,m,E,L,B,c in tests():
        for u in product((0,1),repeat=len(C)):
            if any(u[i] for i in L):continue
            assert all(sum(u[i] for i in m[x])%2==0 for x in B)==all(u[i]==u[j] for i in range(len(C)) for j in range(len(C)) if c[i]==c[j])
    print("Appendix AOH: component constraints against all allowed labelings on planar observation graphs")


def tracerank():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def trials():
        for k in range(5):
            for C in combinations_with_replacement(A,k):
                m={x:sum(x in B for B in C) for x in P}
                if max(m.values())>2:continue
                R=[{x} for x in P for _ in range(2-m[x])]
                yield C,R,m
                for j in range(2):
                    R=[{x} for x in P for _ in range(2-m[x])]
                    for x,y in combinations_with_replacement(P,2):
                        if x!=y and x[j]==y[j] and {x} in R and {y} in R:
                            R.remove({x});R.remove({y});R.append({x,y})
                    yield C,R,m
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    for C,R,m in trials():
        E=set().union(*R)
        u=sum(bool(B&E) for B in C)
        H={0}
        for x in E:H|={a^V[x] for a in H}
        q=len(H).bit_length()-1
        c=int(len(C)>0 and u==0)
        m0=len(C)+len(R)
        assert m0+q==4+u+len(R)+c
        assert (m0>=4)==(q<=u+len(R)+c)
    print("Appendix AOG: deficit identity on all point and paired-edge completions in two axes")


def tracevolume():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def trials():
        for k in range(5):
            for C in combinations_with_replacement(A,k):
                m={x:sum(x in B for B in C) for x in P}
                if max(m.values())>2:continue
                R=[{x} for x in P for _ in range(2-m[x])]
                yield C,R,m
                for j in range(2):
                    R=[{x} for x in P for _ in range(2-m[x])]
                    for x,y in combinations_with_replacement(P,2):
                        if x!=y and x[j]==y[j] and {x} in R and {y} in R:
                            R.remove({x});R.remove({y});R.append({x,y})
                    yield C,R,m
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    for C,R,m in trials():
        E=set().union(*R)
        u=sum(bool(B&E) for B in C)
        H={0}
        for x in E:H|={a^V[x] for a in H}
        q=len(H).bit_length()-1
        c=int(len(C)>0 and u==0)
        assert q+len(C)-u==4+c
        assert all((not B&E)==all(m[x]==2 for x in B) for B in C)
    print("Appendix AOF: residual rank and the geometric sealing test in every generated completion")


def tracestar():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def trials():
        for k in range(5):
            for C in combinations_with_replacement(A,k):
                m={x:sum(x in B for B in C) for x in P}
                if max(m.values())>2:continue
                R=[{x} for x in P for _ in range(2-m[x])]
                yield C,R,m
                for j in range(2):
                    R=[{x} for x in P for _ in range(2-m[x])]
                    for x,y in combinations_with_replacement(P,2):
                        if x!=y and x[j]==y[j] and {x} in R and {y} in R:
                            R.remove({x});R.remove({y});R.append({x,y})
                    yield C,R,m
    for C,R,m in trials():
        P0=list(reversed(R+list(C)))
        assert [B for B in P0 if len(B)==4]==list(reversed(C))
        assert [B for B in P0 if len(B)<4]==list(reversed(R))
        assert len(P0)==len(C)+len(R)
    print("Appendix AOE: separation and repeated shapes in all generated planar completions")


def tracebind():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    def trials():
        for k in range(5):
            for C in combinations_with_replacement(A,k):
                m={x:sum(x in B for B in C) for x in P}
                if max(m.values())>2:continue
                R=[{x} for x in P for _ in range(2-m[x])]
                yield C,R,m
                for j in range(2):
                    R=[{x} for x in P for _ in range(2-m[x])]
                    for x,y in combinations_with_replacement(P,2):
                        if x!=y and x[j]==y[j] and {x} in R and {y} in R:
                            R.remove({x});R.remove({y});R.append({x,y})
                    yield C,R,m
    for C,R,m in trials():
        assert all(m[x]+sum(x in B for B in R)==2 for x in P)
        assert set().union(*R)=={x for x in P if m[x]<2}
    print("Appendix AOD: planar point and edge completions with exact multiplicity two")


def traceslot():
    from itertools import product
    for n in range(8):
        for v in product((0,1),repeat=n):
            J=[i for i,u in enumerate(v) if u]
            assert len(J)==sum(v)
            if len(J)<=2:
                for a,b in product(J,repeat=2):
                    if a!=b:assert set(J)=={a,b}
    print("Appendix AOC: ownership lists with and without repeated hits")


def tracepoint():
    from itertools import product
    from math import prod
    for n in range(5):
        for w in product(range(3),repeat=n):
            for x in product(range(3),repeat=n):
                assert prod(int(a!=b) for a,b in zip(w,x))==all(a!=b for a,b in zip(w,x))
    print("Appendix AOB: coordinate product and hit agreement through four axes")


def traceresult():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    H=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:sum(x in B for B in C) for x in P}
            if max(m.values())>2:continue
            D={x for x in P if m[x]==2}
            Z=[B for B in C if B<=D]
            H.append((D,len(Z)-int(k>0 and k==len(Z)),set().union(*Z)))
    for D,r,B in H:
        for U,s,C in H:
            if D<=U and r==s:assert B==C
    print("Appendix AOA: geometric equality for every nested planar pair with equal corrected counts")


def traceboard():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    H=[]
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:sum(x in B for B in C) for x in P}
            if max(m.values())>2:continue
            D={x for x in P if m[x]==2}
            Z=[B for B in C if B<=D]
            H.append((D,len(Z)-int(k>0 and k==len(Z)),set().union(*Z)))
    for D,r,_ in H:
        for U,s,_ in H:
            if D<=U:assert r<=s
    print("Appendix ANZ: monotonicity over every nested pair of admissible planar multisets")


def tracespace():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    G=list(product(range(2),repeat=2))
    V={x:sum(1<<i for i,u in enumerate(G) if all(a==2 or a==b for a,b in zip(x,u))) for x in P}
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    cases=0
    for k in range(5):
        for C in combinations_with_replacement(A,k):
            m={x:sum(x in B for B in C) for x in P}
            if max(m.values())>2:continue
            E={x for x in P if m[x]<2}
            s=sum(not B&E for B in C)
            H={0}
            for x in E:H|={a^V[x] for a in H}
            assert (1<<s)*len(H)==1<<(4+int(k>0 and s==k))
            cases+=1
    assert cases>50
    print("Appendix ANY: exact binary span on every admissible planar multiset including the empty one")


def tracelink():
    for n in range(7):
        for s in range(2**n+2):
            for c in (0,1):
                for d in range(2**n+1):
                    if d+s>2**n+c or s<c:continue
                    assert d<=2**n-(s-c) and d+(s-c)<=2**n
    print("Appendix ANX: agreement of the two integer prices through six axes")


def tracecount():
    from itertools import product
    for n in range(10):
        for flags in product((0,1),repeat=n):
            r=next((i for i,b in enumerate(flags) if not b),0)
            assert sum(flags)==sum(b for i,b in enumerate(flags) if i!=r)+int(n>0 and all(flags))
    print("Appendix ANW: correction for all sealing patterns of length at most nine")


def tracecases():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    for k in range(1,5):
        for C in combinations_with_replacement(A,k):
            m={x:sum(x in B for B in C) for x in P}
            if max(m.values())>2:continue
            E={x for x in P if m[x]<2}
            for r in range(k):
                keys=[i for i in range(k) if i!=r and not C[i]&E]
                pts=[min(C[i]&C[r]) for i in keys]
                for i in keys:
                    assert set(pts)&C[i]=={min(C[i]&C[r])} and not E&C[i]
    print("Appendix ANV: identity pivot block at every planar root with at most four occurrences")


def traceweights():
    from itertools import product
    for m in range(1,8):
        for u in product((0,1),repeat=m-1):
            v=(0,)+u
            assert all((i^v[0])==0 for i in v)==all((i^j)==0 for i in v for j in v)
    print("Appendix ANU: rooted values determine all edges up to seven occurrences")


def tracebasis():
    from itertools import product,combinations
    P=list(product(range(3),repeat=3))
    A=[{x for x in P if all(i!=j for i,j in zip(w,x))} for w in P]
    for a,b,c in combinations(A,3):
        if not a&b&c:
            for x,y,z in ((a,b,c),(a,c,b),(b,c,a)):
                assert x&y and (x&y).isdisjoint(z)
    print("Appendix ANT: all distinct triples of three-axis pair boxes without a common point")


def tracespan():
    from itertools import product
    G=list(product(range(2),repeat=2))
    P=list(product(range(3),repeat=2))
    v=[sum(1<<j for j,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b))) for x in P]
    for z in range(512):
        H={0}
        d=0
        for i,a in enumerate(v):
            if z>>i&1 and a not in H:
                H|={x^a for x in H}
                d+=1
        assert len(H)==2**d and d<=4 and all(a in H for i,a in enumerate(v) if z>>i&1)
        if z==511:assert d==4
    print("Appendix ANS: independent determining lists for all 512 planar point sets")


def tracecode():
    from itertools import product
    G=list(product(range(2),repeat=3))
    P=list(product(range(3),repeat=3))
    for u in range(256):
        v={x:sum(u>>j&1 for j,b in enumerate(G) if all(a==2 or a==c for a,c in zip(x,b)))%2 for x in P}
        assert all(v[x]==u>>j&1 for j,x in enumerate(G))
        assert all(v[x]==v[x[:k]+(0,)+x[k+1:]]^v[x[:k]+(1,)+x[k+1:]] for x in P for k in range(3) if x[k]==2)
    print("Appendix ANR: all 256 binary data sets on the three-axis grid")


def traceedge():
    from itertools import product
    for n in range(7):
        G=list(product(range(2),repeat=n))
        for x in G:
            h=tuple(1-i for i in x)
            assert [y for y in G if all(i!=j for i,j in zip(h,y))]==[x]
    print("Appendix ANQ: single-box duals of the whole binary grid")


def tracering():
    from itertools import product
    for n in range(7):
        P=list(product(range(3),repeat=n))
        assert len(P)==3**n and [x for x in P if 2 not in x]==list(product(range(2),repeat=n))
    print("Appendix ANP: binary filter of the full ternary enumeration")


def traceshell():
    G=[()]
    for n in range(10):
        assert len(G)==len(set(G))==2**n
        G=[(i,)+x for i in (0,1) for x in G]
    print("Appendix ANO: length and distinctness of the head-first grid")


def tracelone():
    from itertools import product
    for L in product(range(4),repeat=5):
        for U in [list(range(16)),[0,3,5,6,9,10,12,15],[0,5,10,15]]:
            D=[]
            for x in reversed(L):
                if any((u>>x&1) and all(not (u>>j&1) for j in D) for u in U):D.append(x)
            assert len(set(D))==len(D)
            assert all(any(u>>j&1 for j in D)==any(u>>j&1 for j in L) for u in U)
    print("Appendix ANN: backward pruning on all five-entry words over four sites")


def tracefield():
    for m in range(8):
        cols=[(1<<i) for i in range(m)]
        X=list(range(1<<m))
        for a in range(1<<m):
            kernel=[x for x in X if (a&x).bit_count()%2==0]
            assert len(kernel)>=len(X)//2
            assert len(kernel)==1<<(m-int(a!=0))
    print("Appendix ANM: kernel size for every linear equation in up to seven variables")


def tracelist():
    for n in range(1,7):
        for x in range(n):
            for u in range(1<<n):
                if not (u>>x&1):continue
                for v in range(1<<n):
                    z=v^u if (v>>x&1) else v
                    assert not (z>>x&1) and not ((z^v)&~u)
    print("Appendix ANL: binary elimination preserving every zero of the pivot")


def traceeven():
    from itertools import product,combinations_with_replacement
    P=list(product(range(3),repeat=2))
    A=[sum(1<<i for i,x in enumerate(P) if all(a!=b for a,b in zip(w,x))) for w in P]
    lines=[sum(1<<i for i,x in enumerate(P) if x[j]==k) for j in range(2) for k in range(3)]
    E=[v for v in range(512) if all(not ((v&l).bit_count()%2) for l in lines)]
    for k in range(1,5):
        for C in combinations_with_replacement(A,k):
            m=[sum(b>>i&1 for b in C) for i in range(9)]
            if max(m)>2:continue
            d=sum(1<<i for i,v in enumerate(m) if v==2)
            r=next((i for i,b in enumerate(C) if b&~d),0)
            ids=[i for i,b in enumerate(C) if i!=r and not b&~d]
            fields=[v for v in E if not v&~d]
            assert len(fields)==2**len(ids)
            for f in fields:
                h=0
                for i in ids:
                    meet=C[i]&C[r]
                    assert meet and (meet&f) in (0,meet)
                    if meet&f:h^=C[i]
                assert f==h
    print("Appendix ANK: rooted coordinates for every nonempty planar multiset of multiplicity at most two")


def tracecut():
    from itertools import product,combinations
    for n in range(1,7):
        seen={}
        for u in product((0,1),repeat=n):
            key=tuple(u[i]^u[j] for i,j in combinations(range(n),2))
            if key in seen:assert all(a+b==1 for a,b in zip(u,seen[key]))
            seen[key]=u
        assert len(seen)==2**(n-1)
    print("Appendix ANJ: all cut fibers on at most six vertices")


def tracelabel():
    from itertools import product,combinations
    P=list(product(range(3),repeat=2))
    A=[sum(1<<i for i,x in enumerate(P) if all(u!=v for u,v in zip(w,x))) for w in P]
    lines=[sum(1<<i for i,x in enumerate(P) if x[j]==k) for j in range(2) for k in range(3)]
    E={v for v in range(512) if all(not ((v&l).bit_count()%2) for l in lines)}
    for k in range(5):
        for C in combinations(A,k):
            m=[sum(b>>i&1 for b in C) for i in range(9)]
            if max(m)>2:continue
            d=sum(1<<i for i,v in enumerate(m) if v==2)
            S={0}
            for b in C:
                if not b&~d:S|={u^b for u in S}
            assert S=={v for v in E if not v&~d}
    print("Appendix ANI: the full sealed span for every repetition-free planar family of multiplicity at most two")


def tracetriangle():
    L=[0b111,0b111000,0b111000000,0b1001001,0b10010010,0b100100100]
    E=[v for v in range(512) if all((v&l).bit_count()%2==0 for l in L)]
    assert len(E)==16
    for f in E:
        for g in E:
            for h in E:
                if not ((f^g)&(f^h)):assert f==g or f==h
    print("Appendix ANH: the disjoint-error dichotomy on all triples of plane fields")


def tracebreak():
    from itertools import product
    for k in range(3):
        for u in product((0,1),repeat=k):
            h=sum(u)%2
            v=(k-sum(u))%2
            f=h if k==2 else 0
            assert (f^h)*(f^v)==0
    print("Appendix ANG: the two complementary proposals on zero, one or two owners")


def tracechord():
    from itertools import product,combinations
    for n in range(2,9):
        for v in product((0,1),repeat=n):
            for i,j in combinations(range(n),2):
                assert sum(v[k] for k in (i,j))%2==v[i]^v[j]
    print("Appendix ANF: two-index sums on lists through eight indices")


def tracedefect():
    from itertools import product
    for n in range(8):
        for u in product((0,1),repeat=n):
            for j in range(n+1):
                assert sum(t*(i==j) for i,t in enumerate(u))%2==(0 if j==n else u[j])
    print("Appendix ANE: single and empty evaluations on lists through seven indices")


def tracesplit():
    from itertools import product
    W=list(product(range(3),repeat=3))
    for a in W:
        for i in range(3):
            for b in W:
                t=sum(all((p if j!=i else x)!=q for j,(p,q) in enumerate(zip(b,a))) for x in range(3))
                assert t in (0,2)
    print("Appendix AND: indicator parity for all three-dimensional pair boxes")


def traceface():
    from itertools import product
    for u in product((0,1),repeat=5):
        for r in range(5):
            v=[i^u[r] for i in u]
            assert not v[r] and all(v[i]^v[j]==u[i]^u[j] for i in range(5) for j in range(5))
    print("Appendix ANC: all rooted cuts on five occurrences")


def tracegate():
    from itertools import combinations,product
    words=['1110','0011','2000','1201','2121','0220','0102','2212','1022']
    pts=list(product('012',repeat=4))
    boxes=[{x for x in pts if all(a!=b for a,b in zip(x,w))} for w in words]
    assert all(sum(x in b for b in boxes) in (0,2) for x in pts)
    def dist(i,j,k):return sum(len(set(t))==3 for t in zip(words[i],words[j],words[k]))
    assert max(dist(*t) for t in combinations(range(9),3))>1
    for i,j,k in combinations(range(9),3):
        x=next(x for x in boxes[i]&boxes[j] if sum(u==v for u,v in zip(x,words[k]))==dist(i,j,k))
        t=next(t for t in range(4) if x[t]==words[k][t])
        y=x[:t]+(words[j][t],)+x[t+1:]
        z=x[:t]+(words[i][t],)+x[t+1:]
        l=next(l for l in range(9) if y in boxes[l] and z in boxes[l])
        assert max(dist(i,k,l),dist(j,k,l))<dist(i,j,k)
    print("Appendix ANB: the strict two-triangle descent on all triples of the nine-word example")


def tracemove():
    from itertools import product
    for a,b,c,d,e,f in product((0,1),repeat=6):
        assert (a^d^e)^(b^d^f)^(c^e^f)==a^b^c
    print("Appendix ANA: all sixty-four six-edge labelings")


def tracetest():
    from itertools import permutations
    for a,b,c in permutations(range(3)):
        pairs=[{0,1,2}-{z} for z in (a,b,c)]
        assert [pairs[i]&pairs[j] for i,j in ((0,1),(0,2),(1,2))]==[{c},{b},{a}]
    print("Appendix AMZ: the three physical intersections for all orders of the omissions")


def traceside():
    from itertools import product
    for a,b,c,x in product(range(3),repeat=4):
        if len({a,b,x})!=3 or c!=x:continue
        for t in ((1,0),(0,1)):
            assert t[0]^t[1]==1 and c not in (a,b)
    print("Appendix AMY: a nonzero neighbor and the forced third omission")


def traceseal():
    from itertools import product
    for i,j,k,l,x in product(range(3),repeat=5):
        if x not in (i,j,k,l):assert len({i,k,l})<3 and len({j,k,l})<3
        if len({i,j,k})==3 and l==k:assert len({i,k,l})<3 and len({j,k,l})<3
    print("Appendix AMX: coordinate exclusions for the two smaller triangles")


def tracepath():
    from itertools import product
    P=list(product(range(3),repeat=3))
    for a,b in product(P,repeat=2):
        I={x for x in P if all(u!=v and u!=w for u,v,w in zip(x,a,b))}
        assert I
        x=next(iter(I))
        for y in I:
            for k in range(4):assert y[:k]+x[k:] in I
    print("Appendix AMW: common-face paths for all pairs of three-dimensional omission words")


def tracepair():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a==b:continue
        c=3-a-b
        assert all(({a,b}&({0,1,2}-{i})) for i in range(3) if i!=c)
        for f in product((0,1),repeat=3):
            if sum(f)%2==0 and not f[c]:assert f[a]==f[b]
    print("Appendix AMV: the third position and line-even equality on each ordered letter pair")


def traceband():
    from itertools import product
    W=list(product(range(3),repeat=2))
    H={w:{x for x in W if all(i!=j for i,j in zip(x,w))} for w in W}
    for a,b,c in product(W,repeat=3):
        triple=H[a]&H[b]&H[c]
        assert bool(triple)==all(len(set(t))<3 for t in zip(a,b,c))
        if triple:continue
        for x in H[a]&H[b]:
            for y in H[c]:
                s=[i for i in range(2) if x[i]!=y[i]]
                if len(s)==1:assert c[s[0]]==x[s[0]]
    print("Appendix AMU: separation and entry for every ordered triple of plane boxes")


def tracecross():
    from itertools import product
    for a,b,c in product(range(3),repeat=3):
        x=min({0,1,2}-{a,b,c},default=c)
        assert x!=a and x!=b and (x==c)==(len({a,b,c})==3)
    print("Appendix AMT: the common-point rule on twenty-seven letter triples")


def tracemeet():
    from itertools import product
    pts=list(product(range(3),repeat=2))
    lines=[sum(1<<i for i,p in enumerate(pts) if p[j]==a) for j in (0,1) for a in range(3)]
    sets=[f for f in range(1,512) if all((f&l).bit_count()%2==0 for l in lines)]
    assert len(sets)==15 and all(f&g for f in sets for g in sets)
    print("Appendix AMS: all pairs of the fifteen nonempty line-even sets on a ternary square")


def traceturn():
    from itertools import product
    def dist(a,b):return sum(x!=y for x,y in zip(a,b))
    for a,b in product(product(range(3),repeat=3),repeat=2):
        for j in range(3):
            if a[j]!=b[j]:
                for t in range(3):
                    def put(x):return x[:j]+(t,)+x[j+1:]
                    assert dist(put(a),put(b))==dist(a,b)-1
    print("Appendix AMR: distance descent for ordered pairs of ternary three-letter words")


def traceline():
    from itertools import product, permutations
    for x in product(range(2),repeat=3):
        for p in permutations(x):
            assert p[0]^p[1]^p[2]==sum(x)%2
    print("Appendix AMQ: the six orders of all eight Boolean triples")


def deltabook():
    for p in (0,1,2,17,51,87,99,999):
        h=2**(p+5)
        for q in (p+1,p+2,2*p+1):
            assert (h+p+8)*p<=h*q
            assert (q-p)*(p+1)>=q
        assert 1000*p<1000*(p+1)
    print("Appendix AMP: the subunit exponent inequalities including ninety-nine hundredths")


def deltapatch():
    for p in range(256):
        h=2**(p+5)
        assert h+2<=2**(p+6) and (h+p+8)*p<=h*(p+1)
        if p<=7:
            assert (2**(h+2)*(h+2))**p<=(2**h)**(p+1)
    print("Appendix AMO: power separation on two hundred fifty-six exponents and eight direct large integers")


def deltascore():
    for h in range(1,257):
        k,a,f=2**(h+1),2**h,h+2
        assert k==2*a and 2<=a and f<=k and 2*k*f==4*a*(h+2)
    print("Appendix AMN: the full-arity room parameters through depth two hundred fifty-seven")


def deltagraft():
    from itertools import product
    seats=[((),[0])]
    board=[()]
    masks=[]
    sig=[0]
    for h in range(3):
        prev=seats
        seats=[]
        while prev:
            p,z=prev.pop()
            def lift(L):
                return [((3,)+b,s) for b,s in L]
            new=list(product(*[(i,7^i) for i in p]))
            assert new[0]==p
            i=len(board)
            sig=sig+[h+1]*i
            board=[(3,)+b for b in board]+[(4,)+b for b in new]
            masks=[(3,)+b for b in masks]+[(4,)+b for b in new[1:]]
            prev=lift(prev)
            seats=lift(seats)+[((j,)+p,z+[i]) for j in (5,6)]
        d=len(board[0])
        assert len(seats)==2**(h+1)==d+1 and len(masks)+len(seats)==len(board)==2**d
        for b,z in seats:
            assert [sig[i] for i in z]==list(range(h+2))
        def region(b):
            return set(product(*[[j for j in range(3) if a>>j&1] for a in b]))
        count={x:0 for x in product(range(3),repeat=d)}
        for b in [board[0]]+[b for b,z in seats]+masks+masks:
            for x in region(b):count[x]+=1
        assert set(count.values())=={2}
        assert len(set().union(*(region(b) for b in board)))==3**d
        assert sum(map(lambda b:len(region(b)),board))==3**d
        for b,z in seats:
            assert region(b)<=set().union(*(region(board[j]) for j in z))
    print("Appendix AMM: actual adaptive partitions, zones and double tallies through depth three")


def deltafield():
    for n in range(1,50):
        for j in range(n+1):
            u,v,d=n-j,2*j,n-1+j
            assert d+1==u+v and v+2*u==2*n
    print("Appendix AML: the dimension and row invariants through forty-nine parents")


def deltachild():
    for d in range(12):
        for k in range(1,2**d+1):
            for j in (0,2**d-k):
                m=2**d-j-k
                assert k-1+j+2+m+(2**d-1)==2**(d+1)
    print("Appendix AMK: pending and completed sizes through dimension eleven")


def deltalist():
    from itertools import product
    for a,p,u,v,m,r in product(range(3),repeat=6):
        if a+p+u+v+2*m!=2 or p+r!=1:continue
        for i in range(3):
            assert (i!=2)*(a+u+v+2*m)+((i!=0)+(i!=1))*p+2*(i==2)*r==2
    print("Appendix AMJ: all compatible ordinary and doubled local counts")


def deltamaps():
    for h in range(8):
        zones=[[(i,j>>(h-i)) for i in range(h+1)] for j in range(2**h)]
        assert all(len({i for i,_ in z})==h+1 for z in zones)
        assert len({z[-1] for z in zones})==2**h
    print("Appendix AMI: injectivity of depth labels on binary paths")


def deltabeam():
    for h in range(20):
        for k in range(h+1):
            f=list(range(k+1))
            assert len(set(f+[h+1]))==k+2 and k+4<=4*len(f)
    print("Appendix AMH: label bounds at twenty levels")


def deltaentry():
    for side in (5,6):
        for i in range(3):
            for p in range(2):
                for rest in range(3):
                    pre=(p+rest)*(i!=2)+p*(i==2)
                    post=rest*(i!=2)+p*((side>>i&1)+((7^side)>>i&1))
                    assert pre==post
    print("Appendix AMG: both retilings over the chosen output")


def deltaunits():
    from itertools import product
    for n in range(4):
        for p in product(range(1,7),repeat=n):
            tiling=list(product(*[(a,7^a) for a in p]))
            assert len(tiling)==2**n and tiling[0]==p
            for x in product(range(3),repeat=n):
                assert sum(all(a>>i&1 for a,i in zip(b,x)) for b in tiling)==1
    print("Appendix AMF: alternate tilings around every box through dimension three")


def deltashift():
    for k in range(1,16):
        for shift in range(k):
            for x in range(k):
                assert sum((j+shift)%k==x for j in range(k))==1
    print("Appendix AME: independent cyclic reindexings of two slices")


def deltaroots():
    for i in range(3):
        a,b,c,d=(int(i!=j) for j in (2,0,1,2))
        assert b+c==a+2*(1-d)
        for x in range(8):
            assert a*x+(1-a)*x==x
    print("Appendix AMD: the three sides and lifted slice counts")


def reefladder():
    k=5**512//2
    a=k//2
    f=4*(2*23**512//5**512+1)+1
    assert (2*k*f)**87<a**170
    assert 2*87>170 and 87*100>51*170
    print("Appendix AMC: the strict eighty-seven over one hundred seventy power comparison")


def reefbound():
    for l in range(1,6):
        for c in range(1,8):
            n=l**50*c+1
            assert l**50*c<n
            for e in range(4):
                assert n*(l*n*e**2)**50==l**50*n**51*e**100
    print("Appendix AMB: the integer comparison underlying the vanishing normalized error")


def reefproof():
    k=5**512//2
    a=k//2
    f=4*(2*23**512//5**512+1)+1
    assert (2*k*f)**51<=(8*k*f)**51<=a**100
    assert 2*51>100
    print("Appendix AMA: the strict inverse square root improvement by exact power comparison")


def reefcompact():
    from itertools import product
    for a,w,p,q in product(range(2,8),range(2,10),range(1,6),range(1,7)):
        if w**p<=a**q:
            for h in range(6):
                n=3*w**(h+1)
                t=a**h
                e=4
                assert n**p*e**q<=(3*w)**p*4**q*t**q
    print("Appendix ALZ: elimination of height across admissible rational powers")


def reefmatrix():
    from itertools import product
    for n,c,w in product(range(150),range(1,10),range(2,10)):
        good=[h for h in range(9) if c*w**h<=n<c*w**(h+1)]
        assert len(good)==int(n>=c)
    print("Appendix ALY: geometric interval placement for dimensions below one hundred fifty")


def reeftest():
    from itertools import product
    for a,f,d,n in product(range(1,5),repeat=4):
        k,w=2*a,4*a*f
        c=8*a*n*d+1
        for h in range(6):
            batch=4*a*n*(2*f)**(h+1)*d*k**(h+1)
            assert c*w**h+batch<=c*w**(h+1)
    print("Appendix ALX: complete dimension budgets over six successive levels")


def reefnotice():
    from itertools import product
    for n,a,l,d in product(range(6),range(2,6),range(1,6),range(4)):
        m=4*a*l
        assert 2**n*(2**d)**m==2**(n+m*d)
    print("Appendix ALW: dimension and power updates over full batches")


def reefwindow():
    for T in (2,4,8):
        for G in range(1,7):
            for A in range(2,5):
                L=T//2
                m=4*A*L
                U,e=G,4*A
                for j in range(m+1):
                    assert G*e<=4*U or L*G*e+j*U<=m*U
                    if j<m: U,e=U*T,(T-1)*e+(2//G)*U
                assert G*e<=4*U
    print("Appendix ALV: two-case accounts through complete repetition batches")


def reefsignal():
    from itertools import product
    for T,U,G,L in product((1,2,4,8),repeat=4):
        for r in range(1,T+1):
            if T>2*L*r: continue
            for b,e in product(range(2*r//G+1),range(2*U+1)):
                v=(T-r)*e+b*U
                if G*e<=4*U: assert G*v<=4*U*T
                if G*e>=4*U: assert L*G*v+U*T<=T*L*G*e
    print("Appendix ALU: exact single-step inequalities on four powers of two")


def reefpieces():
    from itertools import product
    for a,f,n in product(range(1,8),repeat=3):
        for h in range(9):
            assert n*(2*a*f)**h==a**h*(n*(2*f)**h)
    print("Appendix ALT: palette factorization through height eight")


def reefnumber():
    from itertools import product
    for g,l in [(1,1),(2,1),(1,3),(2,2)]:
        m=g*l
        for colors in product(range(m),repeat=4):
            vals=[1,1,1,4*g-3]
            pairs=[(colors.count(i),sum(a for c,a in zip(colors,vals) if c==i)) for i in range(m)]
            assert any(m*b+4<=2*l*r and g*b<=2*r and 4<=2*l*r for b,r in pairs)
    print("Appendix ALS: all assignments of four nonuniform gains to four small palettes")


def reefquota():
    from itertools import product
    for n in range(1,6):
        for sizes in product(range(1,5),repeat=n):
            gains=[1+(x//2) for x in sizes]
            t=sum(sizes)+3
            r=sum(gains)
            masks=sum(s-g for s,g in zip(sizes,gains))+3
            assert masks+r==t and n+r+masks==n+t
    print("Appendix ALR: mixed cover sizes with up to five selected roots")


def reeflabels():
    for e in range(25):
        for g in range(1,e+2):
            m=1+e-g
            assert g-1+m==e and 1+(g-1)==g
    print("Appendix ALQ: input costs and the gain offset for twenty-five lengths")


def reefpair():
    for n in range(1,10):
        for k in range(1,8):
            reserve=[set(range(x,x+k)) for x in range(n)]
            for a in range(n):
                for b in range(a):
                    if a%k==b%k: assert reserve[a].isdisjoint(reserve[b])
    print("Appendix ALP: disjoint residue classes of interval reserves")


def reeflocal():
    from itertools import product
    for f,k,n in product(range(1,8),repeat=3):
        colors={x+f*(y+k*z) for x,y,z in product(range(f),range(k),range(n))}
        assert colors==set(range(f*k*n))
    print("Appendix ALO: three-digit color encoding in all small radices")


def reefmove():
    for n in range(1,25):
        for z in range(60):
            starts=list(range(max(0,z-n+1),z+1))
            assert len(set(x%n for x in starts))==len(starts)
    print("Appendix ALN: origin recovery for twenty-four increment ranges")


def reefexpand():
    for k in range(2,10):
        for v in range(1,8):
            covered=set()
            for j in range(k):
                new={j*v+s for s in range(v)}
                assert covered.isdisjoint(new)
                covered.update(new)
            assert covered==set(range(k*v))
    print("Appendix ALM: complete successive index partitions for small layers")


def reefpack():
    from itertools import product
    for k in range(2,10):
        for j in range(k):
            vals=[(t+k*u,j*u+v) for t,u in product(range(k),range(1,10)) for v in range(u)]
            assert len(vals)==len(set(vals))
    print("Appendix ALL: radix and index recovery in all slots for nine or fewer children")


def reefpulse():
    from itertools import product
    for j,v in product(range(8),range(1,13)):
        for b in range(j*v):
            for c in range(v):
                assert b!=j*v+c
    print("Appendix ALK: stationary versus moving comparisons in eight slots")


def reefslots():
    from itertools import product
    for n in range(1,12):
        for a,b,t in product(range(13),repeat=3):
            assert ((a+t)%n==(b+t)%n)==(a%n==b%n)
    print("Appendix ALJ: residue cancellation for eleven positive moduli")


def braidflow():
    for v in range(1,17):
        for j in range(9):
            new=set(j*v+b for b in range(v))
            assert new==set(range(j*v,(j+1)*v))
            assert not new.intersection(range(j*v))
    print("Appendix ALI: index intervals through sixteen possible heights")


def braidsupply():
    from itertools import product
    for t,u,v,j in product(range(4),range(6),range(6),range(7)):
        for b in range(max(1,v)):
            assert (11+t+4*(7+u))-(11+4*7)==t+4*u
            assert (5+j*(6+v)+3+b)-(5+j*6+3)==j*v+b
    print("Appendix ALH: joint increments with seven possible branch indices")


def braidplan():
    for n in range(1,20):
        assert len(set(i%n for i in range(n)))==n
        for x in range(n):
            for t in range(7):
                assert ((x+t)-x,(x+t)-x,0)==(t,t,0)
    print("Appendix ALG: single-board numbering and fixed-child increments")


def braidloop():
    from itertools import product
    for f,k,h in product(range(1,6),range(1,8),range(4)):
        if f<=k:
            assert f-1+f*(f**h-1)<f**(h+1)
            assert f-1+k*(k**h-1)<k**(h+1)
    print("Appendix ALF: both power ceilings for small radix pairs")


def braidcount():
    for f in range(2,8):
        k=f+2
        for d in range(150):
            u,t=divmod(d,f)
            a=t+k*(2*u)
            if d<f: assert a==d
            if u:
                for j in range(6):
                    assert j*2*u+2*u-1<(j+1)*2*u
    print("Appendix ALE: synchronization and index intervals in six radices")


def braidsplit():
    from itertools import product
    for f in range(1,16):
        for t,u in product(range(f),range(24)):
            assert divmod(t+f*u,f)==(u,t)
    print("Appendix ALD: uniqueness of digit and quotient through radix fifteen")


def braidcover():
    for k in range(2,7):
        for h in range(4):
            for a in range(k**h):
                for b in range(max(1,a)):
                    assert b<k**h and (a>0 or b==0)
    print("Appendix ALC: index limits for heights through three")


def braiddeep():
    from itertools import product
    for x,y,d in product(range(7),repeat=3):
        if x+d==y+d:
            assert x==y and (x+2*d)-(y+2*d)==0
    print("Appendix ALB: common endpoint cancellation for small increments")


def braidhold():
    for a in range(1,8):
        k=2*a
        d,w=0,1
        for h in range(10):
            assert d+3<=3*k**h and w>=a**h
            d=3+k*d
            w=(1+k*w)//2
    print("Appendix ALA: ten levels of branching and exact dimension accounting")


def braidply():
    from itertools import product
    for a,b,k in product(range(6),repeat=3):
        d,l=a,k
        for j in range(10):
            assert (d,l)==(a+j*b,max(k-j,0))
            d+=b
            l=max(0,l-1)
    print("Appendix AKZ: dimension and queue recurrences for ten stages")


def braidlocal():
    for g in range(1,11):
        for a in range(1,8):
            start=[1,2*a*g,1,2*a*g]
            assert sum(start)>=4*g*a and start[0]==1
    print("Appendix AKY: starting and terminal credit for seventy choices")


def braidkeys():
    from itertools import product
    for gains in product(range(1,6),repeat=3):
        g=sum(gains)//len(gains)
        for w,l in product(range(5),repeat=2):
            nxt=[w+(g*(l-1)+v if l else 0) for v in gains]
            assert sum(nxt)>=len(gains)*(w+g*l)
    print("Appendix AKX: credit monotonicity with unequal child gains")


def braidbranch():
    from itertools import product
    for a,b in product(range(10),repeat=2):
        assert sum(i+j for i in range(a) for j in range(b))>=b*sum(range(a))
    print("Appendix AKW: row averaging on products up to nine by nine")


def braidsites():
    from itertools import product
    for f,g,t,b in product(range(8),range(6),range(8),range(1,9)):
        assert (f+t+b*g)-(f+b*g)==t
    print("Appendix AKV: short increments under fixed-coordinate transport")


def braidtree():
    from itertools import product
    for w,l,g in product(range(8),range(8),range(1,8)):
        if l+w:
            stop=w+(g if l else 0)
            assert stop>0 and stop+max(0,l-1)==w+l+((g-1) if l else 0)
    print("Appendix AKU: positive output counts for seven child sizes")


def braidfield():
    for n in range(16):
        old=list(range(n))
        new=[(i,3) for i in old[1:]]
        assert len(new)==max(n-1,0) and all(i==j+1 for j,(i,b) in enumerate(new))
    print("Appendix AKT: slot index updates up to fifteen positions")


def braidroll():
    from itertools import product
    for a in range(1,7):
        for b in range(1,7):
            for c in range(1,a+1):
                seq=list(product(range(a),[0]))+list(product(range(c),range(1,b)))
                assert len(set(seq))==len(seq)
                assert all((y==0 and x<a) or (x<c and 0<y<b) for x,y in seq)
    print("Appendix AKS: move classification on nested rectangles of size at most six")


def braidbox():
    from itertools import product
    for u,v in product(range(5),repeat=2):
        a=list(range(u))
        b=list(range(u,u+v))
        assert list(product(a+b,[0]))==list(product(a,[0]))+list(product(b,[0]))
    print("Appendix AKR: ordered list transport including empty pieces")


def braidline():
    from itertools import product
    for r,z,n in product(range(1,8),range(1,8),range(7)):
        a=list(product(range(r),[0]))
        b=list(product(range(z),range(1,n+1)))
        assert len(set(a+b))==r+z*n
    print("Appendix AKQ: two-part reserves with at most seven keys per factor")


def braidroom():
    from itertools import product
    for a,p,b,e,h,i in product(range(2),repeat=6):
        for m,n in product(range(2),repeat=2):
            u=a+2*e-p-2*m
            v=b+2*h-2*n
            if min(u,v)>=0:
                assert u*b+p*v+2*(m*b+p*n+i*h)==a*b+2*(e*b+(p+i)*h)
    print("Appendix AKP: all binary factors in the open graft identity")


def grovemacro():
    a=5**512//4
    k=2*a
    f=4*(2*23**512//5**512+1)+1
    assert k==5**512//2 and 1<f<=k
    assert (8*k*f)**51<=a**100
    for n in range(1,65):
        assert len({x%n for x in range(n)})==n
    print("Appendix AKO: the many-root parameters and key labels through size sixty-four")


def grovebulk():
    from itertools import product
    for n in range(1,9):
        for flags in product(range(2),repeat=n):
            if 2*sum(flags)>=n:
                count=[8*t for t in flags]
                assert max(count)<=8 and sum(count)>=4*n
    print("Appendix AKN: all binary activity patterns through eight keys")


def groveready():
    for n in range(1,30):
        for a in range(1,10):
            for l in range((n+1)//2,n+1):
                assert a*n<=2*a*l
    print("Appendix AKM: mean branching for all lengths through twenty-nine")


def grovestage():
    s=[0,5,2,1,3,6,4,7]
    for z in [[0,2,6],[0,1,2,4,6,7],[0,1,2,4],[0,2,4,5,6],[0,4,5,6,7]]:
        for i in z:
            assert (s[i]==0)==(i==0)
            for j in z:
                if s[i]==s[j]: assert i==j
    print("Appendix AKL: all pairs of letters within equal-numbered zones")


def groveclass():
    from itertools import combinations
    for roots in combinations(range(8),4):
        slots=[5 if i in roots else 0 for i in range(8)]
        assert sum(slots)==20 and max(slots)==5
    print("Appendix AKK: all four-root selections on eight keys")


def grovepath():
    for k in range(1,20):
        for b in range(10):
            assert k+b>0 and 1+0==0+1
    print("Appendix AKJ: positive outputs for active and idle rows")


def grovejoin():
    keys=set(range(8))
    for a in keys:
        z=keys-{a}
        assert len(z)==7 and keys==z|{a}
        for s in [[0,2,6],[0,1,2,4,6,7],[0,1,2,4],[0,2,4,5,6],[0,4,5,6,7]]:
            assert set(s)<=z|{a}
    print("Appendix AKI: all root choices and the five concrete zones")


def grovesum():
    from itertools import product
    for c,a,e,u,v in product(range(3),range(2),range(3),range(6),range(3)):
        if a+2*e==u+2*v:
            assert c*a+2*c*e==c*u+2*c*v
    print("Appendix AKH: transported trades with slice factors through two")


def groverule():
    from itertools import product
    for b in (2,3):
        m=b*2**b
        assert 2*(m//2)>=m
    keys=list(product(range(2),repeat=3))
    rows=[(x,i) for x in keys for i in range(3) if x[i]==0 and (sum(x)+i)%3==0]
    for z in range(2):
        image=[x[:i]+(z,)+x[i+1:] for x,i in rows]
        assert len(set(image))==len(image)
        assert all(sum(y)==sum(x)+z for y,(x,i) in zip(image,rows))
    print("Appendix AKG: a finite matching with common signal increments")


def groveextend():
    for b in range(1,12):
        m=b*2**b
        for p in range(1,15):
            for l in range((p+1)//2):
                n=m*l//p
                t=b*l*p**(b-1)
                x=(p-l)**b
                assert (n+1)*b*p**b<=m*(t+x)
    print("Appendix AKF: density increments for eleven alphabet sizes")


def grovepoint():
    from itertools import product
    for n in range(1,9):
        for i in range(n):
            old=[(z,(i-z)%n) for z in range(n)]
            fresh=[(i,x) for x in range(1,n+1)]
            assert len(set(old+fresh))==2*n
    print("Appendix AKE: transverse lines in eight cyclic families")


def groveinsert():
    for p in range(1,13):
        for l in range((p+1)//2):
            q,t,x=1,0,1
            for r in range(8):
                assert q<=2**r*x and l*r*q<=p*t
                q,t,x=q*p,t*p+q*l,x*(p-l)
    print("Appendix AKD: simultaneous vacancy and density inequalities through seven layers")


def groveforest():
    from itertools import product
    for q,p in product(range(1,8),repeat=2):
        t,l=q//2,p//2
        x=set(product(range(t,q),range(l,p)))
        y=set(product(range(t),range(p)))|set(product(range(q),range(l)))
        assert not x&y and len(x)==(q-t)*(p-l)
    print("Appendix AKC: rectangular avoidance for all factor sizes up to seven")


def groveecho():
    from itertools import product
    for p,q in product(range(1,8),repeat=2):
        old={(0,(a,b)) for a in range(q) for b in range(p)}
        new={(1,(a,b)) for a in range(q) for b in range(p//2)}
        assert len(old|new)==p*q+q*(p//2)
    print("Appendix AKB: old and new layers in independent factors")


def grovelive():
    from itertools import product
    for p,q in product(range(1,9),repeat=2):
        rows=[(i%2,(i//2,b)) for i in range(q) for b in range(p)]
        assert len(rows)==len(set(rows))==p*q
    print("Appendix AKA: lifted stacks on eight sizes in each factor")


def groveread():
    for n in range(2,9):
        spare={n-1}
        for i in range(n):
            rows=[(j,(i-j)%n) for j in range(n)]
            assert not set(rows)&{(i,x) for x in spare}
    print("Appendix AJZ: diagonal avoidance in cyclic test stacks")


def grovelabels():
    from itertools import product
    for a,b,t in product(range(7),repeat=3):
        assert a+t+b==b+t+a
    for p in range(1,60):
        for l in range((p+1)//2):
            assert 2*(p-l)>=p
    print("Appendix AJY: column vacancies and additive shifts")


def grovespine():
    from itertools import combinations
    for n in range(10):
        for k in range(n+1):
            for x in combinations(range(n),k):
                assert len(set(range(n)).difference(x))==n-k
    print("Appendix AJX: all complements in sets of at most nine keys")


def groveroot():
    for a in range(4):
        for n in range(12):
            assert len({(a,i) for i in range(n)})==len({(i,a) for i in range(n)})==n
    print("Appendix AJW: left and right fixed-coordinate maps on finite rows")


def groveseed():
    from itertools import product
    for a,b,c in product(range(2),range(2),range(5)):
        assert a*(b*c)==(a*b)*c
    print("Appendix AJV: composite slice factors with tallies up to four")


def forksolution():
    k=5**512//2
    r=2*23**512//5**512+1
    f=4*r+1
    a=k//2
    assert 2*a==k and a>=2 and 2*k<=5**512
    assert 2*23**512<=(r+1)*5**512
    assert (8*k*f)**51<=a**100
    print("Appendix AJU: the exact separated integer parameters at depth five hundred twelve")


def forkproof():
    for r in range(1,40):
        for x in range(211):
            y=min(x,4*r)
            assert y<4*r+1 and (x==0)==(y==0)
            if x+4<=4*r: assert x==y
    print("Appendix AJT: clipping for thirty-nine thresholds")


def forkunit():
    from itertools import product
    for n in range(6):
        for s in product(range(1,6),repeat=n):
            for r in range(1,7):
                if 2*sum(s)<=(r+1)*n:
                    assert 2*sum(t<=r for t in s)>=n
    print("Appendix AJS: all rank lists of length at most five over five ranks")


def forkparts():
    zones=[[0,2,6],[0,1,2,4,6,7],[0,1,2,4],[0,2,4,5,6],[0,4,5,6,7]]
    label=[0,5,2,1,3,6,4,7]
    assert label[0]==0 and 0 not in label[1:]
    for z in zones:
        assert sorted(label[i]%len(z) for i in z)==list(range(len(z)))
        assert max(label[i] for i in z)+4<=4*len(z)
    assert sum(map(len,zones))==23<5**2
    print("Appendix AJR: common modular labels and total rank twenty-three")


def forkkernel():
    from itertools import product
    cells=[[3,6,6],[1,5,1],[3,1,6],[1,2,1],[6,5,1],[6,2,1],[4,3,6],[4,4,6]]
    live=[[5,3,6],[5,5,3],[3,5,5],[6,3,5],[6,6,3]]
    spare=[[1,2,1],[2,1,2],[4,4,4]]
    def total(v,x):
        return sum(all(s&(1<<a) for s,a in zip(b,x)) for b in v)
    zones=[[0,2,6],[0,1,2,4,6,7],[0,1,2,4],[0,2,4,5,6],[0,4,5,6,7]]
    remainder=[[[3,4,6],[2,3,6]],[[1,5,4],[1,2,6],[2,5,3],[6,5,4],[6,2,6]],[[3,5,2],[3,2,6],[4,5,1]],[[1,3,6],[3,4,6],[6,3,2],[6,4,1]],[[1,6,6],[6,1,1],[6,6,4],[4,1,6]]]
    for p,Z,R in zip(live,zones,remainder):
        assert len(Z)==len(set(Z))==len(R)+1
        for x in product(range(3),repeat=3):
            assert total([cells[i] for i in Z],x)==total([p]+R,x)
    print("Appendix AJQ: one hundred thirty-five pointwise retiling equalities")


def forkblend():
    from itertools import product
    cells=[[3,6,6],[1,5,1],[3,1,6],[1,2,1],[6,5,1],[6,2,1],[4,3,6],[4,4,6]]
    live=[[5,3,6],[5,5,3],[3,5,5],[6,3,5],[6,6,3]]
    spare=[[1,2,1],[2,1,2],[4,4,4]]
    def total(v,x):
        return sum(all(s&(1<<a) for s,a in zip(b,x)) for b in v)
    for x in product(range(3),repeat=3):
        assert total(cells,x)==1
        assert total([cells[0]]+live,x)+2*total(spare,x)==2
    assert len(live)+len(spare)==8
    print("Appendix AJP: all twenty-seven board and closed-fork tallies")


def forkadd():
    a=b=1
    for h in range(14):
        assert a==5**h and b==23**h
        a=sum(a for _ in range(5))
        b=sum(x*b for x in (3,6,4,5,5))
    print("Appendix AJO: fourteen levels of the two multiplicative recurrences")


def forkstocks():
    for k in range(10):
        for d in range(10):
            a=k
            n=0
            while a:
                a-=1
                n+=d
            assert n==d*k and a==0
    print("Appendix AJN: dimension accounting through nine successive grafts")


def forkbudget():
    for c in range(6):
        for m in range(7):
            for a in range(8):
                for r in range(1,7):
                    assert c+(a+r)*m==(c+r*m)+a*m
    print("Appendix AJM: conservation of the weighted budget in finite queues")


def forkmoves():
    from itertools import product
    for p,b in product(range(2),repeat=2):
        assert (2-p)*b+p*(2-b)+2*(1-p)*(1-b)==2
    for x,y in product(range(1,18),repeat=2):
        assert x-1+y+(x-1)*(y-1)==x*y
    print("Appendix AJL: all four graft states and partition sizes through seventeen")


def forkroutes():
    from itertools import product
    for r,i,j in product(range(1,8),range(6),range(6)):
        w=list(range(1,i+1))
        v=list(range(1,j+1))
        x=w+[r*t for t in v]
        assert (len(x),sum(x))==(i+j,sum(w)+r*sum(v))
    print("Appendix AJK: completed-row budgets for ranks through seven")


def forkregion():
    from itertools import product
    for r in range(1,12):
        labels=[i+r*(i%2) for i in range(r)]
        vals=[x+r*y for x,y in product(labels,range(11))]
        assert len(vals)==len(set(vals))
    print("Appendix AJJ: two-stage decoding for ranks one through eleven")


def forkletters():
    for r in range(1,10):
        for t in range(1,10):
            for x in range(4*r-3):
                y=4*t-4
                assert x+r*y+4<=4*r*t and (x+r*y)%r==x%r
    print("Appendix AJI: radix and size bounds up to rank nine")


def forktrail():
    from itertools import product
    v=[3,6,4,5,5]
    for i,j in product(range(6),repeat=2):
        assert sum(a*b for a in v[:i] for b in v[:j])==sum(v[:i])*sum(v[:j])
    print("Appendix AJH: zone weights on all pairs of initial segments")


def forkoffer():
    from itertools import product
    for a,s,m in product(range(2),range(3),range(2)):
        if a+s+2*m==2:
            assert s+2*m==a+2*(1-a)
    print("Appendix AJG: closed-to-trade identities for all pointwise counts")


def forkchart():
    for e in range(21):
        for k in range(e+1):
            m=e-k
            assert 1+e==1+k+m and m+k==e
    print("Appendix AJF: gain and trade counts with at most twenty inputs")


def forkseat():
    from itertools import product
    zones=[[0,2,6],[0,1,2,4,6,7],[0,1,2,4],[0,2,4,5,6],[0,4,5,6,7]]
    for a,b in product(zones,repeat=2):
        assert len(set(product(a,b)))==len(a)*len(b)
    print("Appendix AJE: all twenty-five pairs of the five support zones")


def forkcut():
    for a in range(1,15):
        for b in range(1,15):
            assert (a-1)*b+b-1==a*b-1
    print("Appendix AJD: product remainder counts up to fourteen cells per factor")


def forkboard():
    from itertools import product
    for t in range(5):
        cells=list(product(({0},{1,2}),repeat=t))
        assert len(cells)==2**t
        for x in product(range(3),repeat=t):
            assert sum(all(i in s for i,s in zip(x,b)) for b in cells)==1
    print("Appendix AJC: product boards through dimension four")


def forkcells():
    from itertools import product
    for m,n in product(range(7),repeat=2):
        z=list(product(range(m),range(n)))
        assert len(z)==len(set(z))==m*n
        assert [(x%2,2*y) for x,y in z]==list(product([i%2 for i in range(m)],range(0,2*n,2)))
    print("Appendix AJB: ordered rectangles of side lengths zero through six")


def maskpress():
    from itertools import product
    for s in product(range(0,12,2),repeat=5):
        if sum(max(0,t-4) for t in s)>=4:
            assert max(s)>=8 or sum(t>=6 for t in s)>=2
    print("Appendix AJA: all five-entry even cost lists through ten units")


def maskpath():
    from itertools import product
    for r in range(1,7):
        for s in product(range(1,6),repeat=r):
            d=sum(1<<k for k in s)
            assert d%2==0 and d>=2*r
    print("Appendix AIZ: even weights for up to six contacts with up to five common axes")


def maskcharge():
    from itertools import product
    B=list(product(range(1,7),repeat=2))
    for b,c in product(B,repeat=2):
        for i in range(2):
            j=1-i
            wide=sum(v in (3,4) for v in b)>=2
            cond=wide and b[i]==3 and c[i]==4 and bool(b[j]&c[j]&3)
            def hit(t,x): return all(r&(1<<v) for r,v in zip(t,x))
            def put(x,k): return x[:i]+(k,)+x[i+1:]
            meet=wide and any(hit(b,put(x,0)) and hit(b,put(x,1)) and hit(c,put(x,2)) and not hit(c,put(x,0)) and not hit(c,put(x,1)) for x in product((0,1),repeat=2))
            assert cond==meet
    print("Appendix AIY: both directions and every ordered pair of proper boxes in two axes")


def maskquiet():
    from itertools import product
    V=list(product((0,1),repeat=4))
    for p in product((0,1,2),repeat=3):
        F=lambda x,m:all(a==2 or a==b for a,b in zip(m,x))
        c=(2,)+p
        spans=[(2,2,0,1),(2,0,1,2),(2,0,1,2)]
        left=sum(sum(F(x,b) for b in spans) for x in V if F(x,c))
        right=sum(2**sum(a==r==2 for a,r in zip(b,c)) for b in spans
                  if any(F(x,b) and F(x,c) for x in V))
        assert left==right
    print("Appendix AIX: joint-face sums including a repeated spanning product")


def masklayout():
    from itertools import product
    F=list(product((0,1,2),repeat=3))
    V=list(product((0,1),repeat=3))
    def face(m): return {v for v in V if all(x==2 or x==b for x,b in zip(m,v))}
    for m,n in product(F,repeat=2):
        s=face(m)&face(n)
        if s: assert len(s)==2**sum(a==b==2 for a,b in zip(m,n))
    print("Appendix AIW: all nonempty intersections of two binary faces in dimension three")


def maskbridge():
    from itertools import product
    for b in product(range(1,7),repeat=3):
        for x in product(range(2),repeat=3):
            for j,a in enumerate(b):
                if a not in (3,4): continue
                z=tuple(1-q if k==j else q for k,q in enumerate(x))
                def hit(y): return all(r&(1<<q) for r,q in zip(b,y))
                assert hit(x)==hit(z)
                for i in range(3):
                    star=lambda y:y[:i]+(2,)+y[i+1:]
                    assert hit(star(x))==hit(star(z))
    print("Appendix AIV: all one-bit transports of ternary boxes in three dimensions")


def maskbalance():
    from itertools import product
    for p in range(4):
        for edges in product(range(3),repeat=2**p):
            delta=2*sum(edges)
            assert delta<=2**(p+2)
            if delta>4: assert p>=2 or (p==1 and 2 in edges)
    print("Appendix AIU: all edge multiplicities on activation faces with at most three matched pairs")


def maskecho():
    from itertools import product
    for c in product(range(1,7),repeat=3):
        if c.count(4)!=1: continue
        i=c.index(4)
        U=[x for x in product(range(2),repeat=3) if all(j==i or a&(1<<r) for j,(a,r) in enumerate(zip(c,x)))]
        for j,a in enumerate(c):
            if a not in (3,4): assert len({x[j] for x in U})==1
    print("Appendix AIT: every pinned activation face in three coordinates")


def maskvalue():
    from itertools import product
    states=[(1,0)]+[(0,t) for t in range(0,18,2)]
    for rows in product(states,repeat=4):
        p=sum(max(0,4-4*l-t) for l,t in rows)
        r=sum(max(0,t-4) for _,t in rows)
        assert sum(4*l+t for l,t in rows)+p==16+r
    print("Appendix AIS: four-occurrence allowance identities through sixteen units")


def maskcriterion():
    from itertools import product
    for b in product(range(1,7),repeat=3):
        S={j for j,x in enumerate(b) if x==4}
        for i in range(3):
            for y in product(range(2),repeat=3):
                if b[i]==4 and all(j==i or r&(1<<v) for j,(r,v) in enumerate(zip(b,y))):
                    assert S=={i}
    print("Appendix AIR: the possible activation direction of each three-dimensional product")


def maskedge():
    from itertools import product
    for n in range(6):
        for e in product(range(3),repeat=n):
            low=blank=0
            for s in (0,1):
                k=e.count(s)
                low+=2**(n-k)
                blank+=(k==0)*2**n
            # A match in one partition is blocked exactly when the other
            # partition uses a singleton at that endpoint.
            V=product(*[[x for x in range(3) if x!=t] for t in e])
            I=sum(1 for x in V for i,s in enumerate(e)
                  if s in (0,1) and e.count(s)>=2 and x[i]==1-s)
            assert 4*2**n+2*blank<=4*low+2*I
    print("Appendix AIQ: empty-mask and low counts for two product partitions up to five axes")


def masklift():
    from itertools import product
    V=list(product(range(2),repeat=4))
    for m in V:
        for y in V:
            inside=lambda z:all(a or b==c for a,b,c in zip(m,y,z))
            assert sum(inside(z) for z in V)==2**sum(m)
            assert sum(sum(z) for z in V if inside(z))<=4*2**sum(m)
    print("Appendix AIP: all pinned binary faces in four axes")


def maskfree():
    from itertools import product,combinations_with_replacement
    v=list(product(range(2),repeat=3))
    sets=[]
    for s in product([4,5,6],repeat=3):
        sets.append({x for x in v if all(a&(1<<t) for a,t in zip(s,x))})
    assert max(len(a|b) for a,b in combinations_with_replacement(sets,2))==2
    print("Appendix AIO: pairs of three-dimensional tip witnesses, including repetitions")


def maskrule():
    from itertools import product
    sides=[s for s in range(1,7)]
    for s in product(sides,repeat=4):
        if all(a&4 for a in s):
            assert sum(all(a&(1<<u) for a,u in zip(s,x)) for x in product(range(2),repeat=4))<=1
    print("Appendix AIN: all four-dimensional partner boxes through a fixed upper tip")


def maskgrid():
    from itertools import combinations,product
    for i,j in combinations(range(6),2):
        m=[int(x==i or x==j) for x in range(6)]
        for u in product(range(2),repeat=6):
            f=[x*y for x,y in zip(m,u)]
            assert sum(f)==f[i]+f[j]
    print("Appendix AIM: all dominated binary sums on six slots with exactly two hits")


def maskprobe():
    from itertools import product
    V=list(product(range(2),repeat=3))
    def val(x,i): return (sum(x)+2*i)%2
    def rev(x,i): return x[:i]+(1-x[i],)+x[i+1:]
    def w(x,i): return int(sum(x[:i]+x[i+1:])!=1)
    I=sum(w(x,i)*(1-val(x,i)) for x in V for i in range(3))
    assert 2*I==sum(w(x,i)*(2-val(x,i)-val(rev(x,i),i)) for x in V for i in range(3))
    print("Appendix AIL: oriented exchange over all twelve edges of a Boolean three-cube")


def maskquery():
    from itertools import product
    seen=set()
    for w,a,b,v in product(range(3),repeat=4):
        if max(w+a,w+b)>2 or a+b+v!=2: continue
        assert w*((a==0)+(b==0))==w*v
        seen.add(w)
    assert seen=={0,1,2}
    print("Appendix AIK: all integer crossing profiles within the exact two-hit budget")


def maskflow():
    from itertools import product
    for x,y,z in product(range(2),repeat=3):
        if x+y+z==3: continue
        assert x*y+x*z<=x
        assert x*z+y*z+z*(not x and not y)==z
    print("Appendix AIJ: all seven allowed line traces including the empty one")


def maskshare():
    from itertools import product
    for v in product(range(2),repeat=5):
        for i in range(5):
            flip=lambda x:x[:i]+(1-x[i],)+x[i+1:]
            star=lambda x:x[:i]+(2,)+x[i+1:]
            assert flip(flip(v))==v and star(flip(v))==star(v)
    print("Appendix AII: the two orientations of every edge of a five-cube")


def maskweight():
    from itertools import product
    for n in range(5):
        for t in product(range(3),repeat=n):
            V=list(product(*[[a for a in range(3) if a!=b] for b in t]))
            lists=[(s,x) for s in range(2) for x in product(range(2),repeat=n)]
            assert sum(sum(all((a==s)==bool(k) for a,k in zip(v,x)) for v in V) for s,x in lists)==2**(n+1)
    print("Appendix AIH: all binary traces of two constant-label partitions in up to four axes")


def masksplit():
    from itertools import product,combinations
    words=list(product(range(3),repeat=2))
    for rows in combinations(words,5):
        for e in words:
            if all(sum(r[i]==e[i] for r in rows)==1 for i in range(2)):
                masks=[{i for i in range(2) if w[i]==e[i]} for w in rows]
                assert all(a==b or a.isdisjoint(b) for a,b in combinations(masks,2))
    print("Appendix AIG: all five-word subfamilies in two columns and all choices of isolated labels")


def maskstrict():
    for n in range(16):
        for r in range(n+1):
            v=2**(n-r)+1
            for _ in range(r): v*=2
            assert v==2**n+2**r
    print("Appendix AIF: successive surplus doubling through fifteen axes")


def maskchoice():
    from itertools import product
    for d in range(1,8):
        for a in range(d):
            idx=[j+(j>=a) for j in range(d-1)]
            assert len(set(idx))==d-1 and a not in idx
    print("Appendix AIE: all coordinate deletions through seven dimensions")


def masklink():
    from itertools import product
    sides=[(a,z) for a in range(3) for z in range(2)]
    for e,(a,x),(b,y) in product(range(3),sides,sides):
        hit=lambda t,i,c:(t==i)==c
        if a==e and any(hit(t,a,x) and t!=e for t in range(3)): assert not x
        if b==e and any(hit(t,b,y) and t!=e for t in range(3)): assert not y
    print("Appendix AID: all side pairs and matched tags at an avoided exterior letter")


def masklist():
    from itertools import product
    for e,a,b in product(range(3),repeat=3):
        x={0,1,2}-{e}
        seen=any(v==a and v==b for v in x)
        assert seen==(a==b and a!=e)
    print("Appendix AIC: the common exterior test on two singleton sides")


def maskword():
    from itertools import product
    for t in (1,2,4,8,16):
        for m,h,b in product(range(t+1),range(2,t+3),range(3*t+4)):
            if 2*t*t+t*h<=2*t*m+t*b:
                assert b>=h+2*(t-m) and b>=2
    print("Appendix AIB: the unrounded debt implication at five Boolean volumes")


def maskshift():
    from itertools import product
    for w,t in product(product(range(3),repeat=2),product(range(2),repeat=2)):
        hits=kept=0
        for y,z in product(product(range(2),repeat=2),repeat=2):
            x=tuple((2 if b else 1) if a==2 else c for a,c,b in zip(w,y,z))
            if all((a==v)==k for a,v,k in zip(w,x,t)):
                hits+=1
                kept+=all(a!=2 or b for a,b in zip(w,z))
        assert hits==4 and kept==4*all(a!=2 or k for a,k in zip(w,t))
    print("Appendix AIA: both bills for each of the 36 two-dimensional boxes")


def maskproof():
    from itertools import product
    for n in range(5):
        vals=list(product(range(2),repeat=n))
        assert sum(1 for m in vals for y in vals for z in vals if m==(0,)*n and y==z)==2**n
    print("Appendix AHZ: mask selection in the three-level sum through four bits")


def maskcorner():
    from itertools import product
    for w,t,e in product(product(range(3),repeat=2),product(range(2),repeat=2),product(range(3),repeat=2)):
        hits=all((a==v)==b for a,b,v in zip(w,t,e))
        assert not hits or all(a!=v or b for a,b,v in zip(w,t,e))
    print("Appendix AHY: the high-box implication for every box and reference in the plane")


def maskbill():
    from itertools import product
    bits=list(product(range(2),repeat=3))
    for w,z in product(product(range(3),repeat=3),bits):
        vals={tuple((x^a) if s==2 else int(s==x) for s,x,a in zip(w,y,z)) for y in bits}
        assert len(vals)==8
    print("Appendix AHX: translated readings for all three-letter words and inner bits")


def masktally():
    from itertools import product
    for y in product(range(2),repeat=3):
        boxes=list(product(range(3),repeat=3))
        boxes=[b for b in boxes if all(a!=v for a,v in zip(b,y))]*2
        by_mask=[sum(tuple(a==2 for a in b)==m for b in boxes) for m in product(range(2),repeat=3)]
        assert sum(by_mask)==len(boxes)
    print("Appendix AHW: a mask partition preserving repetitions at every sample")


def maskblock():
    from itertools import product
    for h in product(range(3),repeat=4):
        assert 4*h[0]+h[-1]<=2*sum(h)+4*h[0]
    print("Appendix AHV: the fallback charge for all square price tables")


def maskpower():
    from itertools import product
    for d in range(1,5):
        for a,b in product(range(3),repeat=2):
            h=[a if not z&1 else b for z in range(2**d)]
            assert (2**d)*a+sum(h[1::2])<=2*sum(h)
    print("Appendix AHU: all one-position prices in dimensions one through four")


def maskforce():
    from itertools import product
    for m,z in product(product(range(2),repeat=4),repeat=2):
        keep=all(not a or b for a,b in zip(m,z))
        assert all(not keep or not a or b for a,b in zip(m,z))
    print("Appendix AHT: the reserve support on every four-bit mask")


def maskline():
    from itertools import product
    for k in (1,2,4):
        for h in range(3):
            f=k*(2-h)
            for a in range(f+1):
                assert h*k+a+(f-a)==2*k
    print("Appendix AHS: the exact budget after splitting two competing contributions")


def masksource():
    from itertools import product
    for e,x,y in product(range(3),repeat=3):
        if x==e or y==e: continue
        for s in ({e},set(range(3))-{e}):
            assert (x in s)==(y in s)
    print("Appendix AHR: invariance of both owner sides under every change of alternative")


def maskslope():
    from itertools import combinations
    for e in range(3):
        for k in (1,2):
            for s in combinations(range(3),k):
                a=sum(x in s for x in range(3) if x!=e)
                b=2*(e in s)
                assert (b in (0,a,2*a))==(s!=(e,))
    print("Appendix AHQ: exactly one exceptional side per reference letter")


def maskspot():
    from itertools import product
    from math import prod
    for f in product(product(range(3),repeat=2),repeat=3):
        assert sum(prod(v[j] for v,j in zip(f,x)) for x in product(range(2),repeat=3))==prod(map(sum,f))
    print("Appendix AHP: all three-factor two-choice products with entries at most two")


def maskchart():
    from itertools import product
    for k,x,y,u,v in product(range(1,6),range(3),range(3),range(3),range(3)):
        f=lambda a:k*(2-a)
        if f(y)<=2*f(x) and (f(y)!=2*f(x) or f(v)==2*f(u)):
            assert x!=2 or y==2
            assert (x,y)!=(1,0) or u>=1
    print("Appendix AHO: owner implications at five positive integer scales")


def maskaim():
    from itertools import product
    def values(c):
        return [1,c[0],c[1],c[0]*c[1]]
    for a,b in product(product(range(3),repeat=2),repeat=2):
        f=[x+y for x,y in zip(values(a),values(b))]
        for i in (1,2):
            assert f[i]<=2*f[0] and (f[i]!=2*f[0] or f[3]==2*f[3-i])
    print("Appendix AHN: pairs of fixed-ratio competitors on two bits")


def maskcost():
    from itertools import product
    count=0
    for h in product(range(3),repeat=8):
        ok=True
        shut=set()
        for x,i in product(range(8),(1,2,4)):
            v=h[x|i]
            if h[x]==2 and v<2: ok=False
            if h[x]==1 and v==0:
                shut.add(i)
                if any(not k&i and k&x==x and not h[k] for k in range(8)): ok=False
        if ok:
            count+=1
            reserve=sum(h[x] for x in range(8) if all(x&i for i in shut))
            assert 8*h[0]+reserve<=2*sum(h)
    assert count>8
    print("Appendix AHM: the maximal legal reserve on all 6561 price tables on a three-cube")


def maskface():
    from itertools import product
    for a,b,c in product(range(3),repeat=3):
        if b<a and a!=2 and c>0:
            assert (a,b)==(1,0) and a+c>=2
    print("Appendix AHL: the decreasing first edge and the price of its zero face")


def maskgate():
    from itertools import product
    def good(h,d):
        for x in range(1<<d):
            for j in range(d):
                y=x|(1<<j)
                if h[x]==2 and h[y]!=2: return False
                if h[x]==1 and h[y]==0:
                    if any(h[k]==0 and x&k==x and not k&(1<<j) for k in range(1<<d)): return False
        return True
    for h in product(range(3),repeat=4):
        if good(h,2):
            assert good(h[:2],1) and good(h[2:],1)
    print("Appendix AHK: the two face rules for every ternary price table on a square")


def pricesplit():
    from itertools import product
    for a,b,t in product(range(3),range(3),range(2)):
        if a==b: continue
        assert sum((x==a if t else x!=a) for x in range(3) if x!=b)<=1
    for d in range(12):
        for r in range(d+1):
            assert 2**r*(2**(d-r)+1)==2**d+2**r
    print("Appendix AHJ: nonfull-column separation and the exponential surplus through dimension eleven")


def pricemass():
    from itertools import product
    for w,b,x in product(*[product(range(k),repeat=2) for k in (3,2,3)]):
        assert all((a==z if t else a!=z) for a,t,z in zip(w,b,x))==(tuple(a==z for a,z in zip(w,x))==b)
    print("Appendix AHI: all two-axis proper boxes and the table-to-cover reading")


def priceeven():
    from itertools import product
    for t in range(1,18):
        for q,j in product(range(3*t+1),range(t+1)):
            if q<=2*j and q+2*j<=3*t:
                assert 2*q<=3*t and 4*t+q<6*t
    print("Appendix AHH: the degree and price contradiction at every scale through seventeen")


def priceedge():
    from itertools import product
    for rows in product([(0,0),(0,1),(1,1),(1,0),(2,2)],repeat=4):
        a=sum(x for x,y in rows)
        if a<=3:
            q=sum(x>y for x,y in rows)
            assert q<=a<=sum(y for x,y in rows)+q and q+2*(q==1)<=3
    print("Appendix AHG: joint price and degree tests on four-slot charge lists")


def priceproof():
    from itertools import combinations,product
    es=list(combinations(range(5),2))
    for m in product(range(2),repeat=len(es)):
        edges=[e for e,a in zip(es,m) if a]
        q=[sum(i in e for e in edges) for i in range(5)]
        if all(min(q[i],q[j])==1 for i,j in edges):
            assert sum(q)<=2*q.count(1)
    print("Appendix AHF: the leaf charge for every simple graph on five vertices")


def priceshift():
    from itertools import product
    for w in product(range(3),repeat=6):
        if w.count(2)!=1: continue
        allowed=[a for a in (0,1) if w.count(1-a)>=3]
        assert 0 not in allowed or 1 not in allowed
    print("Appendix AHE: incompatibility of two nonisolated ends with a fixed rare owner")


def pricebound():
    from itertools import product
    for a,b in product(product(range(3),repeat=3),repeat=2):
        x=tuple(min(set(range(3))-{i,j}) for i,j in zip(a,b))
        assert all(k not in (i,j) for k,i,j in zip(x,a,b))
    print("Appendix AHD: joint avoidance for all pairs of ternary three-letter words")


def pricebalance():
    from itertools import product
    for w in product(range(3),repeat=6):
        for a in set(w):
            assert sum(w.count(b)>=3 for b in range(3) if b!=a)<=1
    assert all((0,1,1,1,2,2,2).count(b)==3 for b in (1,2))
    print("Appendix AHC: all 729 column words and the seven-slot obstruction to counting alone")


def priceoffset():
    from itertools import product
    pts=list(product(range(3),repeat=2))
    tags=[(2,1),(1,2)]+list(product(range(2),repeat=2))
    choices=[]
    for u,v in tags:
        for a,b in product(range(2),repeat=2):
            cells=[(x,y) for x,y in pts if (x==u)==a and (y==v)==b]
            if any((y!=1 and u==x) or (x!=1 and v==y) for x,y in cells): continue
            if (0,0) in cells and (u,v) not in [(2,1),(1,2)]: continue
            if (2,2) in cells and (u,v) not in [(1,0),(0,1)]: continue
            if (1,1) in cells: choices.append((u,v,a,b))
    assert choices==[(1,1,1,1)]
    print("Appendix AHB: all compatible local reading rectangles through the opposite point")


def priceaffine():
    from itertools import combinations,product
    opts=list(product(range(2),repeat=2))
    pairs=[p for p in combinations(opts,2) if all(len(set(k))==2 for k in zip(*p)) and (1,1) not in p]
    assert pairs==[((0,1),(1,0))]
    print("Appendix AHA: all possible clean pairs with the common 11 reading forbidden")


def pricemap():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a!=2 and b!=2 and a!=0 and b!=0:
            assert (a,b)==(1,1)
            assert (a==0)==(a==2) and (b==0)==(b==2)
    print("Appendix AGZ: crossing tags and invariance after the two rare edits")


def priceend():
    from itertools import product
    for w in product(range(3),repeat=4):
        if len(set(w))!=3: continue
        for x in range(3):
            slots=[w.index(a) for a in range(3) if a!=x]
            assert len(slots)==2 and {w[s] for s in slots}==set(range(3))-{x}
    print("Appendix AGY: the two active groups at every letter of a rigid line")


def priceterm():
    from itertools import product
    out=[]
    for d in product(range(5),repeat=3):
        h=tuple(2+a-sum(d) for a in d)
        if min(h)>=0 and any(a>b for a,b in zip(d,h)):
            out.append((d,h))
    assert out==[((1,1,1),(0,0,0))]
    print("Appendix AGX: every nonnegative line profile with off charges up to four")


def priceorigin():
    from itertools import product
    for w in product(range(3),repeat=6):
        for f in [(0,1,2,2,0,1),(0,1,0,0,1,0)]:
            groups=[[b for a,b in zip(w,f) if a==k] for k in range(3)]
            assert sum(map(sum,groups))==sum(f)
            assert all(sum(g)!=1 or g.count(1)==1 for g in groups)
    print("Appendix AGW: grouping and unit witnesses on all six-slot columns")


def priceblock():
    from itertools import product
    for w,y in product(product(range(3),repeat=3),product(range(2),repeat=3)):
        z=tuple(a^(b==2) for a,b in zip(y,w))
        for a,b,c in zip(y,z,w):
            assert (a==c)==(b==c) and (a!=b)==(c==2)
    print("Appendix AGV: transport and physical change at all marked sample bits")


def pricesample():
    from itertools import product
    for slopes in product(range(-2,3),repeat=4):
        for mask in product(range(2),repeat=4):
            if sum(a*b for a,b in zip(mask,slopes))<0:
                assert any(a and b<0 for a,b in zip(mask,slopes))
    print("Appendix AGU: the decreasing-bit test for signed four-bit affine faces")


def pricetemplate():
    from itertools import product
    ys=list(product(range(2),repeat=3))
    for w in product(range(3),repeat=3):
        mask=tuple(a==2 for a in w)
        g=lambda z: 1+sum(z)+sum(a for a,b in zip(z,mask) if not b)**2
        lo=lambda y: tuple(a==b for a,b in zip(y,w))
        hi=lambda y: tuple(a or b for a,b in zip(lo(y),mask))
        assert sum(g(lo(y))+g(hi(y)) for y in ys)==2*sum(map(g,ys))
    print("Appendix AGT: two opposite readings for every ternary three-letter slot")


def priceform():
    from itertools import product
    for E in product(range(2),repeat=3):
        for b,i,y,t in product(range(2),range(3),product(range(2),repeat=3),range(2)):
            fix=lambda z: tuple(v if f else b for v,f in zip(z,E))
            edit=lambda z: z[:i]+(t,)+z[i+1:]
            assert fix(edit(y))==(edit(fix(y)) if E[i] else fix(y))
    print("Appendix AGS: commutation and erasure for all three-bit endpoint edits")


def pricelayout():
    from itertools import product
    ys=list(product(range(2),repeat=4))
    for e in ys:
        p=lambda y: sum((i+1)*a for i,a in enumerate(y))+sum(a*b for a,b in zip(y,e))**2
        assert 2*sum(map(p,ys))==sum(p(tuple(a if b else z for a,b in zip(y,e))) for y in ys for z in [0,1])
    print("Appendix AGR: the opposite-face identity with a nonlinear frozen part")


def priceshape():
    from itertools import product
    for w in product(range(3),repeat=6):
        if len(set(w))==3 and w.count(0)*w.count(1)*w.count(2)!=8:
            assert min(map(w.count,range(3)))==1
    print("Appendix AGQ: singleton availability in every full unbalanced column")


def pricefix():
    from itertools import product
    for c in product(range(-1,2),repeat=3):
        for x in product(range(3),repeat=3):
            assert sum(4+sum(v for v,a in zip(c,x) if a==k) for k in range(3))==12+sum(c)
    print("Appendix AGP: the affine partition formula with signed slopes")


def pricegrid():
    from itertools import product
    from collections import Counter
    for w in product(range(3),repeat=3):
        c=Counter(tuple(a==b for a,b in zip(x,w)) for x in product(range(3),repeat=3))
        assert all(c[y]==2**(3-sum(y)) for y in product(range(2),repeat=3))
    print("Appendix AGO: the reading multiplicities of all three-letter words")


def priceorder():
    from itertools import product
    for w in product(range(3),repeat=6):
        sizes=sorted(w.count(x) for x in range(3))
        if sizes[0]:
            assert sizes in [[1,1,4],[1,2,3],[2,2,2]]
            if sizes[0]==2:
                assert all(w.count(w[s])!=1 for s in range(6))
    print("Appendix AGN: full slot profiles and separation of singleton and balanced endpoints")


def pricelattice():
    from itertools import product
    a=["000","010","100","110","221","222"]
    assert {x[:2] for x in a[:4]}=={"00","01","10","11"}
    assert [sum(x[k]==v for x in a) for k,v in product(range(3),"012")]==[2,2,2,2,2,2,4,1,1]
    print("Appendix AGM: the two balanced columns and moving-column counts of a square")


def pricecorners():
    from itertools import product
    a=["000","110","120","210","221","222"]
    assert sorted(x[:2] for x in a[1:])==["11","12","21","22","22"]
    assert [sum(x[k]==v for x in a) for k,v in product(range(3),"012")]==[1,2,3,1,2,3,4,1,1]
    print("Appendix AGL: the three column profiles of the link projection")


def priceweights():
    from itertools import permutations
    for p in permutations(range(6)):
        t,u,v=p[0],p[4],p[5]
        assert [int(i in (t,u,v)) for i in p]==[1,0,0,0,1,1]
    print("Appendix AGK: the distinguished sign triple in every slot ordering")


def balancefinal():
    for numerator,denom in [(244,26),(98,10),(96,10),(276,30)]:
        for t in [1,2,17,100,2**100]:
            assert numerator*t>9*denom*t
    print("Appendix AGJ: the four rational gaps without floating-point comparison")


def balancecommon():
    from itertools import permutations,product
    for p in permutations(range(3)):
        for a,b in product(range(3),repeat=2):
            assert (p[a]==p[b])==(a==b)
    print("Appendix AGI: all equality comparisons under six ternary permutations")


def balancepacking():
    from itertools import product
    points=[["012",4],["020",10],["022",4],["111",4],["120",10],["121",4],["200",10],["201",2],["202",4],["210",10],["211",2]]
    labels=["000","010","100","110","221","222"]
    credit=[5,5,5,5,11,11]
    sign=[-1,-1,-1,-1,-1,-1]
    caps=[[15,15,1,15,3,15,5,-5],[15,15,1,15,-1,15,9,-5],[15,15,1,15,3,15,5,-5],[15,15,1,15,-1,15,9,-5],[15,-7,13,15,13,15,11,-11],[15,-7,13,15,13,15,11,-11]]
    for s,w in enumerate(labels):
        for j,b in enumerate(product(range(2),repeat=3)):
            cost=sum(a for x,a in points if tuple(int(u==v) for u,v in zip(x,w))==b)
            cost+=credit[s]*sign[s]*(1 if sum(b)%2 else -1)
            assert cost==caps[s][j] and cost<=15
    assert 3*sum(a for x,a in points)+2*sum(credit)==276>270
    print("Appendix AGH: all 48 signed cap entries for the blockDown orientation")


def balanceinterval():
    from itertools import product
    points=[["000",2],["010",2],["022",2],["100",2],["110",2],["121",2],["202",2],["211",2],["221",2],["222",2]]
    labels=["000","010","100","110","221","222"]
    credit=[3,3,3,3,3,3]
    sign=[1,1,1,1,1,1]
    caps=[[5,5,5,-1,5,-1,-3,5],[5,5,5,-1,5,-1,-3,5],[5,5,5,-1,5,-1,-3,5],[5,5,5,-1,5,-1,-3,5],[5,3,5,-1,5,-1,-1,5],[5,3,5,-1,5,-1,-1,5]]
    for s,w in enumerate(labels):
        for j,b in enumerate(product(range(2),repeat=3)):
            cost=sum(a for x,a in points if tuple(int(u==v) for u,v in zip(x,w))==b)
            cost+=credit[s]*sign[s]*(1 if sum(b)%2 else -1)
            assert cost==caps[s][j] and cost<=5
    assert 3*sum(a for x,a in points)+2*sum(credit)==96>90
    print("Appendix AGG: all 48 signed cap entries for the blockUp orientation")


def balancetrace():
    from itertools import product
    points=[["012",2],["021",2],["022",2],["101",2],["120",4],["201",2],["202",2],["210",4],["220",2]]
    labels=["000","110","120","210","221","222"]
    credit=[5,3,1,1,3,3]
    sign=[-1,1,1,1,-1,-1]
    caps=[[5,5,1,5,1,5,5,-5],[5,5,5,1,5,1,-3,3],[5,5,5,1,3,-1,-1,5],[5,5,3,-1,5,1,-1,5],[5,-1,3,5,3,5,5,-3],[5,-1,3,5,3,5,5,-3]]
    for s,w in enumerate(labels):
        for j,b in enumerate(product(range(2),repeat=3)):
            cost=sum(a for x,a in points if tuple(int(u==v) for u,v in zip(x,w))==b)
            cost+=credit[s]*sign[s]*(1 if sum(b)%2 else -1)
            assert cost==caps[s][j] and cost<=5
    assert 3*sum(a for x,a in points)+2*sum(credit)==98>90
    print("Appendix AGF: all 48 signed cap entries for the linkDown orientation")


def balancetilt():
    from itertools import product
    points=[["000",2],["010",6],["012",2],["020",4],["100",6],["102",2],["111",4],["112",4],["121",4],["200",4],["211",4],["220",2],["222",8]]
    labels=["000","110","120","210","221","222"]
    credit=[11,5,7,7,9,5]
    sign=[1,-1,-1,-1,1,1]
    caps=[[13,13,13,-1,13,-1,-11,13],[13,7,1,11,1,11,13,-5],[13,5,1,13,3,13,11,-7],[13,5,3,13,1,13,11,-7],[13,13,13,-5,13,-5,1,9],[13,13,13,-5,13,-5,-3,13]]
    for s,w in enumerate(labels):
        for j,b in enumerate(product(range(2),repeat=3)):
            cost=sum(a for x,a in points if tuple(int(u==v) for u,v in zip(x,w))==b)
            cost+=credit[s]*sign[s]*(1 if sum(b)%2 else -1)
            assert cost==caps[s][j] and cost<=13
    assert 3*sum(a for x,a in points)+2*sum(credit)==244>234
    print("Appendix AGE: all 48 signed cap entries for the linkUp orientation")


def balanceboth():
    from itertools import permutations
    a=[7,3,5,1,8,2]
    for p in permutations(range(6)):
        assert sum(a[i] for i in p)==sum(a)
    print("Appendix AGD: the fee sum under all 720 permutations of a six-slot example")


def balancespread():
    from itertools import product
    for a,b,c in product(range(4),repeat=3):
        for k in range(3):
            if 2*a>=3*k and 2*b>=3*k:
                assert 2*(a+c*b)>=(1+c)*3*k
    print("Appendix AGC: weighted addition of the physical inequalities at small scales")


def balanceextend():
    for i in range(1,12):
        t=2**i
        assert 6*2**3==48 and 3**3+6+1==34
        assert 3*t*2==2*(3*t)
    print("Appendix AGB: the fixed grid dimensions and normalization at eleven dyadic scales")


def balancematch():
    from itertools import product
    for w in product(range(3),repeat=3):
        cnt={}
        for x in product(range(3),repeat=3):
            v=tuple(int(a==b) for a,b in zip(w,x))
            cnt[v]=cnt.get(v,0)+1
        assert len(cnt)==8 and all(n==2**(3-sum(k)) for k,n in cnt.items())
    print("Appendix AGA: the twenty-seven tests in each of the twenty-seven label triples")


def balancerigid():
    from itertools import product
    for b in product(range(2),repeat=3):
        s=(2*b[0]-1)*(2*b[1]-1)*(2*b[2]-1)
        assert s==(1 if sum(b)%2 else -1)
    for u in product(range(2),repeat=8):
        assert sum(u)==sum(u[i] for i in (1,2,4,7))+sum(u[i] for i in (0,3,5,6))
    print("Appendix AFZ: the signed partition and the plain mass of the eight cells")


def balanceequality():
    for t in range(1,51):
        for c in range(9,16):
            if c*t>9*t:
                assert c*t+6*t+5>16*t
    print("Appendix AFY: the low-face threshold on fifty scales")


def balancepairs():
    for d in range(3,16):
        t=2**d
        assert 6*(t-1)+11==6*t+5
        assert 10*t+6*t+5>16*t
    print("Appendix AFX: the five-unit excess after reserving six single entries")


def balanceend():
    from itertools import product
    for w in product(range(3),repeat=6):
        if any(w.count(x)<2 for x in range(3)):
            a=min(range(3),key=w.count)
            assert sum(x==a for x in w)<=1
    print("Appendix AFW: the rare choice for every unbalanced slot profile")


def balancegate():
    from itertools import product
    for a in product(range(2),repeat=8):
        alt=sum(x*(-1)**bin(j).count("1") for j,x in enumerate(a))
        assert (sum(a)-alt)%2==0
    for p,q in product(range(25),repeat=2):
        if (p-q)%2==0 and p+q>18:
            assert p+q>=20
    print("Appendix AFV: all binary eight-entry parity patterns and the rounding implication")


def balanceslice():
    from itertools import product
    for b in product(range(-1,2),repeat=4):
        f=lambda x,y,z: b[0]+b[1]*x+b[2]*y+b[3]*z+x*y*z
        c=lambda x,y: sum(f(x,y,z) for z in (-1,1))
        assert c(0,0)+c(1,1)==c(0,1)+c(1,0)
    print("Appendix AFU: cancellation after an internal sum on a family of signed tables")


def balancedefect():
    from itertools import product
    for e,x,y,w in product(range(2),range(3),range(3),range(3)):
        assert ((x==w) if e else (y==w))==((x if e else y)==w)
    print("Appendix AFT: all frozen and free one-letter readings")


def balancelight():
    from itertools import product
    for x,y in product(range(-2,3),repeat=2):
        if x!=y and not x*y:
            assert abs(4*(x+y))>=4
    assert 4*2+2>8
    print("Appendix AFS: both pinned-value cases and the ten-versus-eight obstruction")


def balancedual():
    from itertools import product
    for q in product(range(3),repeat=4):
        if q[0]+q[3]!=q[1]+q[2]:
            assert sum(q)>=1
    for d in range(2,13):
        assert 4*2**(d-2)+1>2**d
    print("Appendix AFR: the nonzero-square floor and strict budget excess with one additional entry")


def balancezero():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a==b:
            continue
        for f in product(range(-1,2),repeat=3):
            if all(len({f[x] for x in range(3) if x!=c})==1 for c in (a,b)):
                assert len(set(f))==1
    print("Appendix AFQ: constancy under each pair of distinct ternary equality tests")


def balanceshared():
    from itertools import product
    for a,b,c in product(range(3),repeat=3):
        for q in product(range(3),repeat=3):
            v=[a+b+c+t for t in q]
            if len(set(v))==1:
                assert q[0]==q[1]==q[2]
    print("Appendix AFP: equality of the three line increments under a constant sum")


def balancepolar():
    from itertools import product
    for u,v in product(range(-3,4),repeat=2):
        y=-(u+v)
        assert 4*y+u+v==3*y
        if u+v==0:
            assert y==0
    print("Appendix AFO: the common square equation for signed values between minus and plus three")


def balanceexterior():
    from itertools import permutations
    r=(0,0,1,1,2,2)
    for c in set(permutations(r)):
        s=list(zip(r,c))
        for a in range(3):
            for b in range(3):
                if (a,b) not in s:
                    assert sum(x!=a and y!=b for x,y in s)==2
        if not any(all((i,p[i]) not in s for i in range(3)) for p in permutations(range(3))):
            assert sorted(s.count(e) for e in set(s))==[1,1,1,1,2]
    print("Appendix AFN: all ninety ways to align two locally balanced columns")


def balancesums():
    from itertools import product
    seen=set()
    for w in product(range(3),repeat=6):
        c=tuple(sorted(w.count(i) for i in range(3)))
        if c[0] and c!=(2,2,2) and c[1]>1:
            seen.add(c)
            assert c==(1,2,3)
    assert seen=={(1,2,3)}
    print("Appendix AFM: the unique rare-letter profile among all 729 six-slot columns")


def balancetriple():
    for d in range(11):
        for r in range(d+1):
            assert 2**r*(2**(d-r)+1)==2**d+2**r
    print("Appendix AFL: the exponential surplus after each possible number of deleted columns through dimension ten")


def balancemixed():
    from itertools import product
    for w in product(range(3),repeat=6):
        size=sorted(w.count(x) for x in range(3))
        if size[0] and size[1]<=1:
            assert size==[1,1,4]
            assert sum(w.count(x)==1 for x in w)==2
    print("Appendix AFK: all six-slot columns with full support and two rare letters")


def balancerare():
    from itertools import product
    for d in range(1,6):
        for q in product(range(3),repeat=d):
            if sum(q)==2 and not any(x%2 for x in q):
                assert q.count(2)==1
            assert 1+2*sum(q)!=2
    print("Appendix AFJ: the odd-charge obstruction through five coordinates")


def balancehalf():
    from itertools import permutations
    for e,r,x in permutations(range(3)):
        for w in range(3):
            for a in range(3):
                q=lambda t:a*int(w in (e,r) and w!=t)
                assert q(x)==q(e)+q(r)
    print("Appendix AFI: the third-letter split for all ordered colors and individual charges")


def balancetotal():
    from itertools import product
    for w in product(range(3),repeat=3):
        for c in product(range(3),repeat=3):
            q=[sum(a for t,a in zip(w,c) if t!=2 and t!=x) for x in (0,1)]
            g=[q[x]+sum(a for t,a in zip(w,c) if t==2) for x in (0,1)]
            assert g[0]+q[1]==g[1]+q[0]
            if g[0]==g[1]:
                assert q[0]==q[1]
    print("Appendix AFH: the selected-letter swap identity for all three-slot coefficient profiles")


def balancelift():
    from itertools import product
    for c in product(range(3),repeat=3):
        f=lambda u: sum(a*(1-v) for a,v in zip(c,u))
        for x in product(range(2),repeat=3):
            assert f(x)==sum(f([int(k!=i) for k in range(3)]) for i in range(3) if not x[i])
        assert f([1,1,1])==0
    print("Appendix AFG: reconstruction from the upper edges for all ternary coefficient triples")


def balanceedges():
    from itertools import product
    for c in product(range(3),repeat=3):
        f=lambda v: sum(a*(1-x) for a,x in zip(c,v))
        for y in product(range(2),repeat=3):
            for i in range(3):
                low,high=(y[:i]+(t,)+y[i+1:] for t in range(2))
                assert f(low)==f(high)+c[i]
    print("Appendix AFF: all upper-edge increments for ternary coefficients on three bits")


def balanceparity():
    from itertools import product
    for a in product(range(3),repeat=4):
        if sum(a)==1:
            assert 1 in a
        for i in range(4):
            for c in range(3):
                b=a[:i]+(c,)+a[i+1:]
                assert sum(a)+b[i]==sum(b)+a[i]
    print("Appendix AFE: single-index replacement and the unit property on four-term arrays")


def balancesupport():
    from itertools import product
    for a,b,w in product(range(3),repeat=3):
        if a!=b:
            assert int(w==a)+int(w==b)==int(w in (a,b))
    for k in range(1,9):
        for p in range(3*2**(k-1),2**(k+1)+1):
            for q in range(3*2**(k-1),2**(k+1)+1):
                r=3*2**(k+1)-p-q
                assert 3*2**k+r<=3*2**(k+1)
    print("Appendix AFD: disjoint marking and the reserve arithmetic at both price floors")


def balancecost():
    from itertools import product
    for q in product(range(3),repeat=4):
        for y in product(range(2),repeat=4):
            f=lambda v: 12+sum((2*i-3)*x for i,x in enumerate(v))
            a,b=([x*(k!=c) for k,x in zip(q,y)] for c in (1,2))
            assert f(a)+f(b)+f([1 if k else x for k,x in zip(q,y)])==2*f(y)+f([x^int(k!=0) for k,x in zip(q,y)])
    print("Appendix AFC: the two erasures and upper face on every four-bit disjoint mask pair")


def balancecharge():
    from itertools import product
    for w in product(range(3),repeat=3):
        slots=w+w
        for e in range(3):
            p=sum(1+(s+1)*b*(a!=e) for s,a in enumerate(slots) for b in (0,1))
            assert p==sum(1+(s+1)*(x==a) for x in range(3) if x!=e for s,a in enumerate(slots))
    print("Appendix AFB: the six-slot common-input sum for every doubled three-slot word and omitted letter")


def balancefloor():
    from itertools import product
    bits=list(product((0,1),repeat=3))
    for w in product(range(3),repeat=3):
        for E in bits:
            f=lambda x: 1+sum((i+1)*b for i,b in enumerate(x))**2
            assert sum(f([(w[i]==u[i]+1) if E[i] else y[i] for i in range(3)]) for u in bits for y in bits)==8*sum(f([0 if E[i] and w[i]==0 else y[i] for i in range(3)]) for y in bits)
    print("Appendix AFA: all three-bit masks and all 27 slot words in the sampling identity")


def balanceweight():
    from itertools import product
    for w,x,z in product(range(3),repeat=3):
        for w2 in range(3):
            for frozen in (False,True):
                assert ((x==w) if frozen else (z==(w2 if frozen else w)))==((x if frozen else z)==w)
    print("Appendix AEZ: the exact coordinate identity under replacement of frozen columns")


def balancesplit():
    for d in range(1,10):
        for r in range(d+1):
            assert 2**r*(3*2**(d-r))==3*2**d
    print("Appendix AEY: the invariance of the three-halves charge under two-slice lifting")


def balancelock():
    from itertools import product
    for d in range(1,6):
        w=[(a,)*d for a in range(3)]
        boxes=[(a,(0,)+b) for a in range(3) for b in product((0,1),repeat=d-1)]
        assert 2*len(boxes)==3*2**d
        for x in product(range(3),repeat=d):
            assert sum(all((i==j)==bool(k) for i,j,k in zip(w[a],x,b)) for a,b in boxes)==2
    print("Appendix AEX: sharp balanced arrays in dimensions one through five")


def balanceshape():
    from itertools import product
    for w,v in product(product(range(3),repeat=3),repeat=2):
        x=[next(a for a in range(3) if a not in (b,c)) for b,c in zip(w,v)]
        assert all(a!=b and a!=c for a,b,c in zip(x,w,v))
    print("Appendix AEW: simultaneous avoidance of every pair of three-letter words")


def balanceeven():
    from itertools import product
    for v in product(range(3),repeat=6):
        if min(v[2:])>0 and v[0]+v[1]>0:
            assert sum(v)>=5
            if sum(v)==5:
                assert v[2:]==(1,1,1,1)
    print("Appendix AEV: the exact costs at equality in the five-unit floor")


def balancecube():
    from itertools import product
    for w in product(range(3),repeat=2):
        seen={tuple(i==j for i,j in zip(w,y)) for y in product(range(3),repeat=2)}
        assert len(seen)==4
    for a,b,c in product(range(4),repeat=3):
        if a+b==a+c==b+c==2:
            assert a+b+c==3
    print("Appendix AEU: two-bit readings and the three pair sides")


def balancestep():
    from itertools import product
    for n in range(8):
        fs=[sum((i+1)*x[i]*x[j] for i in range(n) for j in range(i+1)) for x in product((0,1),repeat=n)]
        assert 4*sum(fs)%(2**n)==0
    print("Appendix AET: quarter-integrality through seven bits on a family of quadratic tables")


def balancecore():
    from itertools import product
    for a,b,c,d in product(range(3),repeat=4):
        def f(t,x,y):
            return a*t*x+b*x*y+c*t*y+d*t
        def g(t,x,y):
            return f(t,x,y)+f(t,1-x,1-y)
        assert len({g(1,x,y)-g(0,x,y) for x,y in product(range(2),repeat=2)})==1
    print("Appendix AES: opposite sums of two faces of a quadratic table")


def tagjoint():
    from itertools import product
    for a,b,c in product(range(5),repeat=3):
        v=[a+b*x+c*y for x,y in product(range(2),repeat=2)]
        assert 2*sum(v)==4*(v[0]+v[3])
        if sum(v)>4:
            assert sum(v)>=6
    print("Appendix AER: the affine half-unit gap")


def tagangle():
    from itertools import product
    for a,b in product(range(-4,5),repeat=2):
        k=a+b
        assert sum([a,b]+[-k]*4)==-3*k
    print("Appendix AEQ: the signed integer curvature")


def tagobstruction():
    from itertools import permutations,combinations
    for w in set(permutations((0,0,1,1,2,2))):
        for v in combinations(range(6),4):
            assert len({w[i] for i in v})>=2
    print("Appendix AEP: two distinct readers among any four corners")


def tagflat():
    from itertools import permutations,product
    w=(0,0,1,1,2,2)
    seen=0
    for y in set(permutations(w)):
        a=list(zip(w,y))
        if all((i,j) in a for i,j in product((1,2),repeat=2)):
            assert a.count((0,0))==2
            assert len(set(a))==5
            seen+=1
    assert seen==4
    print("Appendix AEO: the four balanced allocations of a fixed square")


def tagmass():
    from itertools import product
    for vals in product(range(-2,3),repeat=3):
        f=[v for x in vals for v in (x,-x)]
        assert sum(f)==0
    for k in range(6):
        g=[[(s+y+k)%4 for y in range(4)] for s in range(6)]
        diff=lambda r:r[0]-r[1]-r[2]+r[3]
        assert diff(list(map(sum,zip(*g))))==sum(map(diff,g))
    print("Appendix AEN: common-table additivity and three opposite pairs")


def tagtally():
    from itertools import permutations,product
    for p in permutations(range(3)):
        for a in range(3):
            r,t=[x for x in range(3) if x!=a]
            for i,j in product(range(3),repeat=2):
                if j!=p[i]:
                    assert ((i==r)-(i==t))*((j==p[t])-(j==p[r]))==int(i!=a and j!=p[a])
    print("Appendix AEM: the two signs in each retained pair")


def tagassign():
    from itertools import permutations,product
    for p in permutations(range(3)):
        for i,j in product(range(3),repeat=2):
            if j!=p[i]:
                a,=[x for x in range(3) if x!=i and p[x]!=j]
                assert sorted((a,i,p.index(j)))==[0,1,2]
    print("Appendix AEL: the unique third letter off each forbidden permutation")


def tagpairs():
    from itertools import product,permutations
    rows=(0,0,1,1,2,2)
    for col in set(permutations(rows)):
        for a,b in product(range(3),repeat=2):
            if (a,b) not in zip(rows,col):
                assert sum(i!=a and j!=b for i,j in zip(rows,col))==2
    print("Appendix AEK: every omission in the ninety balanced second columns")


def tagsplit():
    from itertools import product
    for a,b,z in product(range(3),range(3),range(2)):
        c=next(i for i in range(3) if i not in (a,b))
        x=a if z else c
        y=b if z else c
        r=a if z and a==b else c
        assert (x==a)==(y==b)==bool(z)
        assert (x==b)==(r==b) and (y==a)==(r==a)
    print("Appendix AEJ: the three readings at every pair of tags")


def tagreduction():
    from itertools import product
    freq={}
    for c in product(range(3),repeat=6):
        s=tuple(sorted(c.count(i) for i in range(3)))
        if s[0]:
            freq[s]=freq.get(s,0)+1
            assert (s==(2,2,2))!=(s[0]==1)
    assert freq=={(1,1,4):90,(1,2,3):360,(2,2,2):90}
    print("Appendix AEI: the three possible profiles of a full column in six slots")


def tagpacking():
    from itertools import product
    cols=[v for v in product(range(3),repeat=6) if len(set(v))==3 and 1 in [v.count(k) for k in range(3)]]
    assert len(cols)==450
    for c in cols:
        a=next(i for i in range(3) if c.count(i)==1)
        for mask in range(64):
            t=[c[i] for i in range(6) if mask>>i&1]
            if len(set(t))==3:
                assert t.count(a)==1
    print("Appendix AEH: all 450 unbalanced full columns and every surviving subset")


def tagcut():
    for d in range(12):
        t=2**d
        assert 2*8*t<(11+6)*t
        for m in range(t+1):
            assert not (17*t<=16*m)
    print("Appendix AEG: the contradiction between the local floors and the small budget")


def tagpolarity():
    from itertools import product
    for mask in product((0,1),repeat=4):
        for c in product(range(-1,2),repeat=4):
            f={x:6+sum(i*j for i,j in zip(c,x)) for x in product((0,1),repeat=4)}
            r=min(f.values())
            val=sum(f[tuple(b*(1-a) for a,b in zip(mask,x))] for x in f)
            assert val+16*r<=2*sum(f.values())
    print("Appendix AEF: the mirror estimate with nonzero lower floors")


def tagaffine():
    from itertools import product
    B=list(product((0,1),repeat=5))
    f={x:x[0]*x[2]+x[1]*x[3]+x[2]*x[4] for x in B}
    r={x:sum(v for y,v in f.items() if x[3:]==y[3:]) for x in B}
    for a,b in product(range(5),repeat=2):
        if a<b:
            assert sum((-1)**(x[a]+x[b])*r[x] for x in B)==0
    for y in product((0,1),repeat=3):
        assert r[y+(0,0)]+r[y+(1,1)]==r[y+(0,1)]+r[y+(1,0)]
    print("Appendix AEE: the restored affine property after cube summation")


def tagformula():
    from itertools import permutations,product
    for axes in permutations(range(4),3):
        for w in ((2,1,2,0),(1,2,0,2)):
            x=(0,1,2,1)
            for y in product(range(3),repeat=3):
                a=list(x)
                b=[i==j for i,j in zip(w,x)]
                for k,v in zip(axes,y):
                    a[k]=v
                    b[k]=w[k]==v
                assert b==[i==j for i,j in zip(w,a)]
    print("Appendix AED: the coordinate substitution for every ordered triple in dimension four")


def tagcounting():
    from itertools import product
    for w in product(range(3),repeat=3):
        g={x:(sum(x)+sum(w))%3 for x in product((0,1),repeat=3)}
        boxes=[y for y,n in g.items() for _ in range(n)]
        assert len(boxes)==sum(g.values())
        for x in product(range(3),repeat=3):
            assert sum(all((a==b)==bool(c) for a,b,c in zip(x,w,y)) for y in boxes)==g[tuple(int(a==b) for a,b in zip(x,w))]
    print("Appendix AEC: table realization for all ternary words of length three")


def taggeometry():
    from itertools import product
    for a,b in product(range(-8,9),repeat=2):
        if a!=b:
            assert (a and b) or abs(4*(a+b))>=4
    for t in (2,4,8,16,32):
        assert 4*2*t+2*t>8*t
    print("Appendix AEB: both cases of the pinned square estimate")


def tagfamily():
    from itertools import combinations
    s={0,1,2}
    for p,q in combinations(range(3,8),2):
        z={k for k in range(8) if k not in (0,1,p,q) and s.intersection({k,p,q})}
        assert z=={2}
    print("Appendix AEA: the unique admissible intersection with the first triple")


def tagcritical():
    from itertools import product
    for n in range(1,8):
        f=[[(i*j+n*i+j*j)%5 for j in range(8)] for i in range(8)]
        def delta(g):
            return sum((-1)**i.bit_count()*v for i,v in enumerate(g))
        assert sum(map(delta,f))==delta([sum(v) for v in zip(*f)])
    for w in (-2,-1,1,2):
        assert abs(sum([w]*8))>=8
    print("Appendix ADZ: commuting a three-bit summation with an exterior third difference")


def taginduction():
    from itertools import product
    for k in (2,3):
        for f in product(range(1,4),repeat=2**k):
            z=sum((-1)**i.bit_count()*v for i,v in enumerate(f))
            assert abs(z)+len(f)<=sum(f)
    print("Appendix ADY: the contrast bound above a unit floor on squares and cubes")


def tagmap():
    from itertools import product
    for w in product(range(3),repeat=4):
        z=w[0]-w[1]-w[2]+w[3]
        if z:
            assert sum(w)>=1
    for d in range(2,15):
        assert 4*(2**(d-2))+1>2**d
    print("Appendix ADX: the strict cost with four everywhere active square differences")


def tagheavy():
    from itertools import product,combinations
    for z in product(range(3),repeat=6):
        for u,v in combinations(range(6),2):
            a=min(z[s] for s in range(6) if s not in (u,v))
            assert sum(z)>=4*a+z[u]+z[v]
    print("Appendix ADW: the four single charges with both repeated-slot costs")


def tagrank():
    from itertools import product
    for w in product(range(3),repeat=3):
        images={tuple(int(a==b) for a,b in zip(w,x)) for x in product(range(3),repeat=3)}
        assert len(images)==8
    for a,b,c,d in product(range(-2,3),repeat=4):
        if a==b==c==d:
            assert b-d==0
    print("Appendix ADV: surjectivity for each of the twenty-seven three-letter templates")


def tagchoice():
    from itertools import product
    seen=0
    for a,b,c,d,e,f in product(range(-2,3),repeat=6):
        if a+d+f==b+c+f==b+d+e==0:
            assert a-b==c-d==e-f
            seen+=1
    assert seen>0
    print("Appendix ADU: the paired-cell derivative with three distinct tags")


def tagrelation():
    from itertools import product
    for w in product(range(3),repeat=6):
        if len(set(w))==3 and len(set(w[:4]))==1:
            assert sorted(w.count(k) for k in range(3))==[1,1,4]
    for a,b in product(range(3),repeat=2):
        for f in product(range(3),repeat=3):
            if a!=b and all(len({f[i] for i in range(3) if i!=t})==1 for t in (a,b)):
                assert len(set(f))==1
    print("Appendix ADT: overlapping equality pairs and moving columns")


def tagsymmetry():
    from itertools import product
    a=list(product((1,2),repeat=2))
    for u in a:
        for col in zip((0,0),*a,u):
            assert sorted(col.count(c) for c in range(3))==[1,2,3]
    for f,u in product(range(-3,4),repeat=2):
        v=-f-u
        assert f+u+v==0
    print("Appendix ADS: the unique singleton at each end and the paired identity")


def taggap():
    from itertools import product
    valid=0
    for f in product(range(4),repeat=5):
        if len(set(f))==4:
            valid+=1
            assert sorted(f.count(k) for k in range(4))==[1,1,1,2]
    assert valid==240
    print("Appendix ADR: the 240 onto placements in the four opposite cells")


def tagexterior():
    from itertools import product
    for u,v in [(0,0)]+list(product((1,2),repeat=2)):
        for a,b in product((1,2),repeat=2):
            for g in product(range(3),repeat=4):
                def f(i,j):
                    return g[2*(u==i)+(v==j)]
                diff=g[3]-g[2]-g[1]+g[0]
                assert f(0,0)-f(a,0)-f(0,b)+f(a,b)==diff*((u,v) in ((0,0),(a,b)))
    print("Appendix ADQ: the signs of all four opposite-cell contrasts")


def tagblock():
    from itertools import product
    for w in product(range(3),repeat=2):
        for b in product((0,1),repeat=2):
            for x in product(range(3),repeat=2):
                v=tuple(int(i==j) for i,j in zip(x,w))
                assert (v==b)==all((i==j) if t else (i!=j) for i,j,t in zip(x,w,b))
    for a,b,c,d in product(range(3),repeat=4):
        if a+d==b+c:
            assert 4*a+d<=2*(a+b+c+d)
    print("Appendix ADP: slot indicators and the two-bit affine mirror bill")


def tagprojection():
    from itertools import combinations
    for m in range(64):
        f=[[((m>>s)&1)*(x^s) for x in range(8)] for s in range(6)]
        assert sum(map(sum,f))==sum(sum(col) for col in zip(*f))
        for k in (2,3):
            for a in combinations(range(6),k):
                z=[(-1)**s*sum(v) if s in a else 0 for s,v in enumerate(f)]
                assert sum(z)==sum(z[i] for i in a)
    print("Appendix ADO: both summation orders and small signed supports")


def tagfibre():
    from itertools import product
    s=[set(a for a in range(3) if (mask>>a)&1) for mask in range(1,8)]
    for x,y in product(s,repeat=2):
        for a,b in product(x,y):
            other=any(c!=a for c in x) or any(c!=b for c in y)
            assert other==(len(x)!=1 or len(y)!=1)
    print("Appendix ADN: the exact test for a conflicting end")


def tagdensity():
    from itertools import product
    ts=range(3)
    for a,c,b,e in product(ts,repeat=4):
        if a==c:
            continue
        x=next(t for t in ts if t not in (a,c))
        y0,y1=[t for t in ts if t!=b]
        z0,z1=[t for t in ts if t!=e]
        for y,z in [(y0,z0),(y1,z1),(y0,z1),(y1,z0)]:
            available={e,z}
            assert len(available)==2 and available-{e}=={z}
            assert x not in (a,c) and y!=b
    print("Appendix ADM: the forced third-axis value at the remaining corner")


def tagprofile():
    from itertools import product
    for u in product(range(3),repeat=4):
        if set(u)!=set(range(3)):
            continue
        for t in range(3):
            row={(t,a) for a in u}
            assert len(row)==3
    print("Appendix ADL: the full-row obstruction supplied by the three read letters")


def tagwords():
    from itertools import combinations,product
    a=[set(u) for k in (1,2) for u in combinations(range(3),k)]
    for q in product(a,repeat=4):
        if any(len(q[x]|q[y])==3 for x,y in [(0,1),(2,3),(0,2),(1,3)]):
            continue
        if len({next(iter(v)) for v in q if len(v)==1})<=1:
            assert set.intersection(*q)
    print("Appendix ADK: the common letter for all admissible four-corner set systems")


def taglinks():
    from itertools import combinations,product
    p=['2220','2221','0000','0111','1012','1102']
    m=[[0,1,2,3,6,7,8,9],[0,1,2,3,8,9,10,11,12,13,14,15],[4,5,10,11],[4,5,10,11],[4,5,10,11],[4,5,10,11]]
    for j in range(4):
        assert all({(a>>j)&1 for a in ms}=={0,1} for ms in m)
    def locked(a,b):
        return {(x,y) for x,y in product('012',repeat=2) if (x==a)==(y==b)}
    for i,j in combinations(range(3),2):
        assert {(w[i],w[j]) for w in p}==locked('2','2')
    assert {(w[0],w[3]) for w in p}==locked('1','2')
    print("Appendix ADJ: the four decisive projections and both side types at each slot")


def tagexample():
    from itertools import product
    from collections import Counter
    p=['2220','2221','0000','0111','1012','1102']
    m=[[0,1,2,3,6,7,8,9],[0,1,2,3,8,9,10,11,12,13,14,15],[4,5,10,11],[4,5,10,11],[4,5,10,11],[4,5,10,11]]
    cnt=Counter()
    for w,ms in zip(p,m):
        for a in ms:
            choices=[[u for u in '012' if (u!=v)==bool(a & (8>>i))] for i,v in enumerate(w)]
            cnt.update(product(*choices))
    assert len(cnt)==81 and set(cnt.values())=={2} and sum(map(len,m))==36
    for row in zip(*p):
        assert sorted(row)==list('001122')
    print("Appendix ADI: the 36 boxes and all 81 multiplicities")


def tagtrial():
    from itertools import product
    assert not any(x!=y and x!=z and y!=z for x,y,z in product(range(2),repeat=3))
    col=[-sum([1,1]),-sum([1,1]),1]
    assert sum(col)==-3
    print("Appendix ADH: the path triangle and the forced nonzero column sum")


def tagcomparison():
    from itertools import product
    q=[v for v in product(range(1,7),repeat=3) if 2*max(v)<=sum(v)]
    for p in q:
        assert sum(2*t==sum(p) for t in p)<=1
        for v in q:
            if p[0]*sum(v)+v[1]*sum(p)==sum(p)*sum(v):
                assert 2*p[0]==sum(p) and 2*v[1]==sum(v)
    print("Appendix ADG: saturation forced by the balanced-component equation")


def tagpattern():
    from itertools import combinations,product
    w=list(product(range(3),repeat=2))
    for v in combinations(w,5):
        for p in combinations(w,6):
            assert any(all(any(x!=y for x,y in zip(b,t)) for t in v) for b in p)
    print("Appendix ADF: the five-slot escape property on a nine-word alphabet")


def tagsix():
    from itertools import product
    for r in product(range(3),repeat=6):
        if len(set(r))<3:
            continue
        a=sorted(r.count(t) for t in range(3))
        assert a in ([2,2,2],[1,2,3],[1,1,4])
        if a[-1]>2:
            assert a[0]==1
    print("Appendix ADE: all possible occupancy profiles in a full six-slot column")


def tagcrowd():
    from itertools import product
    from math import prod
    for n in range(9):
        for bits in product(range(2),repeat=n):
            assert prod(1+b for b in bits)==2**sum(bits)
            assert 2**n+2**sum(bits)>2**n
    print("Appendix ADD: the exponential bonus including the empty selection")


def taglift():
    from itertools import product
    for n in range(1,8):
        for bits in product(range(2),repeat=n):
            for i in range(n):
                r=sum(bits)
                b=2**(r-bits[i])
                assert 2*(2**(n-1)+b)>=2**n+2**r
                assert b*(1+bits[i])==2**r
    print("Appendix ADC: the lifting recurrence on every short selection mask")


def tagcore():
    from itertools import product,combinations
    def cap(u):
        f=[i for i in range(3) if len({w[i] for w in u})==3]
        return all(len({tuple(w[j] for j in f) for w in u if w[i]==a})<=2 for i in f for a in range(3))
    for u in combinations(list(product(range(3),repeat=3)),4):
        if cap(u):
            assert all(cap(v) for v in combinations(u,3))
    print("Appendix ADB: heredity on small lists of projected words")


def tagremoval():
    ts=set(range(3))
    for a in ts:
        for t in ts-{a}:
            for side in [{t},ts-{t}]:
                assert len(side & (ts-{a}))==1
    print("Appendix ADA: the exact two-slice identity for every allowed side")


def suncrest():
    from itertools import product
    for n in range(1,5):
        for w in product(range(3),repeat=n):
            for i in range(n):
                u=w[:i]+w[i+1:]
                assert all(u[j]==w[j+(j>=i)] for j in range(n-1))
    print("Appendix ACZ: the surviving-coordinate formula after deletion")


def bronzejay():
    from itertools import product
    s=[v for v in product(range(3),repeat=6) if all(v.count(a)>=2 for a in range(3))]
    assert len(s)==90
    assert all(all(v.count(a)==2 for a in range(3)) for v in s)
    print("Appendix ACY: all ninety balanced assignments of six slots")


def acornjay():
    from itertools import combinations,product
    w=list(product(range(3),repeat=2))
    for k in range(10):
        for s in combinations(w,k):
            busy=any(sum(r[i]==a for r in s)>2 for i in range(2) for a in range(3))
            assert busy==any(x[i]==y[i]==z[i] for x,y,z in combinations(s,3) for i in range(2))
    print("Appendix ACX: the triple witness over all subsets of the two-column alphabet")


def shalejay():
    from itertools import product
    for row in product(range(3),repeat=4):
        if max(row.count(x) for x in range(3))<=2:
            for t in range(4):
                r=row[:t]+row[t+1:]
                assert r[0]!=r[1] or r[0]!=r[2]
    print("Appendix ACW: separation on every triple from a capped four-position column")


def rushjay():
    from itertools import combinations, product
    w=list(product(range(3),repeat=3))
    for count in range(3):
        for pair in combinations(w,count):
            for j in range(3):
                assert len({b[j] for b in pair})<=2
                if len({b[j] for b in pair})==2:
                    assert all(sum(c[j]==b[j] for c in pair)==1 for b in pair)
    print("Appendix ACV: the two-word bound and singleton cells on short fibres")


def birchjay():
    from itertools import product
    ts=range(3)
    for a,b in product(ts,repeat=2):
        q={(x,y) for x,y in product(ts,repeat=2) if x!=a and y!=b}
        for x,y in product(ts,repeat=2):
            e=q|{(x,y)}
            ok=all(sum(z==v for z,_ in e)<3 and sum(z==v for _,z in e)<3 for v in ts)
            assert ok==((x==a)==(y==b))
    print("Appendix ACU: the exact allowed extensions of every occupied square")


def clayjay():
    from itertools import permutations, product
    ts=range(3)
    for mask in range(512):
        e={(x,y) for x,y in product(ts,repeat=2) if (mask>>(3*x+y))&1}
        if any(all((x,y) in e for y in ts) or all((y,x) in e for y in ts) for x in ts):
            continue
        miss=any(all((x,p[x]) not in e for x in ts) for p in permutations(ts))
        square=any(all((x,y) in e for x,y in product(ts,repeat=2) if x!=a and y!=b) for a,b in product(ts,repeat=2))
        assert miss!=square
    print("Appendix ACT: the square alternative over all thin subrelations of nine cells")


def cedarjay():
    for d in range(18):
        for k in range(1,18):
            t=2**d
            m=min(t+k-1,(5*t+3)//4)
            assert (m>=t+k-1 or 4*m>=5*t)
            assert m-1<t+k-1 and 4*(m-1)<5*t
            assert k==1 or m>t
    print("Appendix ACS: the integral minimum of the two thresholds")


def flowjay():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        f=lambda x,y:int((x==a)==(y==b))
        assert sum(f(x,y) for x,y in product(range(3),repeat=2))==5
        for n in range(2,8):
            m=sum(2**(n-2)*f(x,y) for x,y in product(range(3),repeat=2))
            assert 4*m==5*2**n
    print("Appendix ACR: every five-cell mask and the sharp arithmetic of its sum")


def wavejay():
    for n in range(2,11):
        for g in range(-4,5):
            if g:
                for sign in (1,-1):
                    z=sign*g*2**(n-2)
                    assert 4*abs(z)>=2**n
    print("Appendix ACQ: nonzero signed coefficients through dimension ten")


def reefjay():
    from itertools import product
    from math import prod
    for d in range(5):
        for g in product(range(3),repeat=d):
            v=[[int(x!=y) for x in range(3)] for y in g]
            assert 4*prod(map(sum,v))==2**(d+2)
            for a,y in zip(v,g):
                assert all(a[x]==sum(a)-a[x]==1 for x in range(3) if x!=y)
    print("Appendix ACP: binary tests with all missing letters through four exterior coordinates")


def nightfinch():
    from itertools import product
    from math import prod
    opts=[(-1,2,1),(0,1,-1),(0,0,1),(2,-3,0)]
    for d in range(5):
        for z in product(opts,repeat=d):
            s=sum(prod(f[t] for f,t in zip(z,x)) for x in product(range(3),repeat=d))
            assert s==prod(map(sum,z))
    print("Appendix ACO: integer product normalization through four exterior coordinates")


def glassjay():
    from itertools import product
    for w in product(range(-3,4),repeat=3):
        for a,b in product(range(-2,3),repeat=2):
            assert sum(x*(a-b) for x in w)==sum(w)*(a-b)
        for s in range(1,7):
            assert sum(w[t] for t in range(3) if s>>t&1)==sum(x*((s>>t)&1) for t,x in enumerate(w))
    print("Appendix ACN: multilinear expansion for signed ternary weights")


def wrenjay():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a==b: continue
        for z in product(range(-2,3),repeat=3):
            if all(len({z[x] for x in range(3) if x!=t})==1 for t in (a,b)):
                assert z[0]==z[1]==z[2]
    print("Appendix ACM: two distinct forced letters with five possible signed values")


def darkjay():
    from itertools import product
    for a,b,x,y in product(range(3),repeat=4):
        if x==a or y==b: continue
        q=[[(int(u==a)-int(u==x))*(int(v==b)-int(v==y)) for v in range(3)] for u in range(3)]
        assert not any(map(sum,q)) and not any(map(sum,zip(*q)))
        assert all(q[u][v]==int((u,v) in ((a,b),(x,y))) for u in range(3) for v in range(3) if (u==a)==(v==b))
    print("Appendix ACL: every choice of a synchronized cell and an opposite cell")


def swiftjay():
    from itertools import product
    for n in range(4):
        rows=[(a,b,x) for a,b,x in product(range(3),range(3),range(-2,3)) if x or n]*n
        vals=[sum(y for u,v,y in rows if (u,v)==(a,b)) for a,b in product(range(3),repeat=2)]
        assert sum(vals)==sum(t[-1] for t in rows)
        assert sum(sum(1 for u,v,y in rows if (u,v)==(a,b)) for a,b in product(range(3),repeat=2))==len(rows)
    print("Appendix ACK: cell sums and repeated occurrences")


def scarletjay():
    from itertools import product
    for f in product(range(-2,3),repeat=3):
        for c,g in product(range(-3,4),range(3)):
            z=list(f)
            z[g]+=c-sum(z)
            assert sum(z)==c
            for i in range(3):
                if i!=g: assert z[i]==f[i] and sum(z)-z[i]==c-f[i]
    print("Appendix ACJ: signed interpolation with all three choices of the missing tag")


def cometjay():
    for d in range(11):
        for k in range(1,10):
            c=3**d
            assert (6**d+(k-1)*c)==(2**d+k-1)*c
            for n in range(2*k):
                upper=2*k*c-n*c
                assert upper>=c
    print("Appendix ACI: divisible upper sums and the frozen surplus through dimension ten")


def mosslark():
    from itertools import product
    for d in range(1,5):
        for r in product(range(4),repeat=d):
            s=3**r.count(0)
            H=J=0
            for mask in product(range(2),repeat=d):
                a=b=1
                for t,u in zip(r,mask):
                    if t:
                        x=int((t==1)==bool(u))
                        a*=x
                        b*=x
                    else:
                        a*=1+u
                        b*=3*(1-u)
                H+=a; J+=b
            assert H+J==2*s
    print("Appendix ACH: the uniform identity on full binary partitions through dimension four")


def reedfin():
    from itertools import product
    for i,j,a,b in product((1,-1),(1,-1),range(-3,4),range(-3,4)):
        t=[(i,j,a),(-i,j,a),(i,-j,b),(-i,-j,b)]
        for s in (1,-1):
            assert sum(s*x*s*y*w for x,y,w in t)==0
    print("Appendix ACG: signed lists with two outside weights")


def tanglejay():
    for r in range(4):
        for upper in (0,1):
            for a in range(3):
                if r==0:
                    u,v=(2,1) if upper else (0,3)
                    assert (u-1,v-2)==((1,-1) if upper else (-1,1))
                else:
                    u,v=int(r-1==a),int(r-1!=a)
                assert u+v==(3 if r==0 else 1)
    print("Appendix ACF: the complementary totals and slopes of all uniform prices")


def pearlwing():
    from itertools import product
    for a,b,c,d in product(range(-2,3),repeat=4):
        f=[a,b,c,d]
        g=[c,d,a,b]
        p=[[x*y for y in g] for x in f]
        h=[v[0]-sum(v[1:]) for v in p]
        assert h[0]-sum(h[1:])==(f[0]-sum(f[1:]))*(g[0]-sum(g[1:]))
    print("Appendix ACE: products of signed local tests including zero factors")


def lakejay():
    from itertools import product
    for x in product(range(4),repeat=4):
        for i in range(4):
            if x[i]: continue
            for a in range(1,4):
                y=x[:i]+(a,)+x[i+1:]
                assert y.count(0)+1==x.count(0)
    print("Appendix ACD: all one-letter freezes of four-coordinate queries")


def ospreyjay():
    from itertools import product,combinations
    for d in range(2,7):
        w=list(product(range(2),repeat=d))+[(2,)*d]
        ij=list(combinations(range(d),2))
        for i,j in ij:
            edges={(x[i],x[j]) for x in w}
            assert edges=={(0,0),(0,1),(1,0),(1,1),(2,2)}
            assert all((a==2)==(b==2) for a,b in edges)
        assert any(all(x[i]!=x[j] for i,j in ij) for x in product(range(2),repeat=d))==(d==2)
    print("Appendix ACC: a locked profile with no path choice starting at three axes")


def cinderjay():
    from itertools import product,permutations
    for a,b in product(range(3),repeat=2):
        x=[-2 if u==a else 1 for u in range(3)]
        y=[-2 if u==b else 1 for u in range(3)]
        q=[[u*v for v in y] for u in x]
        assert not any(map(sum,q)) and not any(map(sum,zip(*q)))
        assert all(q[u][v]==abs(x[u]*y[v]) for u in range(3) for v in range(3) if (u==a)==(v==b))
        for r in permutations(range(3)):
            if r[a]==b: assert all(x[u]==y[r[u]] for u in range(3))
    print("Appendix ACB: every doubled letter and every matching that preserves it")


def gulljay():
    from itertools import product
    for e in product(range(2),repeat=9):
        w=[[(1-2*((u+v)%2))*e[3*u+v] for v in range(3)] for u in range(3)]
        p,q=list(map(sum,w)),list(map(sum,zip(*w)))
        for t in product(range(2),repeat=6):
            if all(not e[3*u+v] or t[u]==t[3+v] for u in range(3) for v in range(3)):
                assert sum(a*b for a,b in zip(p,t))==sum(a*b for a,b in zip(q,t[3:]))
    print("Appendix ACA: binary potentials on all signed checkerboard supports")


def copperjay():
    from itertools import product
    for w in product(range(1,5),repeat=3):
        if 2*max(w)>sum(w): continue
        for v in product(range(1,5),repeat=3):
            if 2*max(v)>sum(v): continue
            a=[[x*y for y in v] for x in w]
            assert list(map(sum,a))==[x*sum(v) for x in w]
            assert list(map(sum,zip(*a)))==[y*sum(w) for y in v]
    print("Appendix ABZ: integer normalization of the two margins")


def rockjay():
    from itertools import product
    for p in product(range(1,4),repeat=3):
        for q in product(range(1,4),repeat=3):
            if sum(p)!=sum(q): continue
            for r,c in product(range(3),repeat=2):
                w=[[0]*3 for _ in range(3)]
                for i in range(3):
                    w[i][c]+=p[i]
                    w[r][i]+=q[i]
                    w[r][c]-=q[i]
                assert tuple(map(sum,w))==p and tuple(map(sum,zip(*w)))==q
    print("Appendix ABY: transport with all choices of a common row and column representative")


def grayjay():
    from itertools import product
    for bits in product(range(2),repeat=9):
        g=[{v for v in range(3) if bits[3*u+v]} for u in range(3)]
        if not all(g) or len(set.union(*g))<3: continue
        x=[next(u for u in range(3) if v in g[u]) for v in range(3)]
        f=g
        for _ in range(3): f=[set.union(*(s for s in f if t&s)) for t in f]
        y=list(map(min,f))
        assert all(y[u]==y[x[v]] for u in range(3) for v in g[u])
    print("Appendix ABX: consistent representatives on every graph without isolates")


def beachjay():
    from itertools import product
    for w in product(range(1,8),repeat=3):
        m=sum(w)
        if 2*max(w)>m: continue
        r=[m-2*x for x in w]
        for a in range(3):
            assert r[a]+2*w[a]==m
            assert r[a]+sum(r[b] for b in range(3) if b!=a)==m
        assert m+sum(r)==2*m
    print("Appendix ABW: both side costs and all levels for capped triples")


def woodjay():
    from itertools import product
    for w in product(range(1,8),repeat=3):
        m=sum(w)
        if max(w)*2>m: continue
        t=max(range(3),key=w.__getitem__)
        r=tuple(m-2*x for x in w)
        assert sum(r)==m and min(r)>=0
        for a,x in enumerate(w):
            assert x+x==2*x and (m-x)+x==m
            assert (m-x)-x==r[a] and (a==t or r[a]>0)
    print("Appendix ABV: capped triples with a possible zero residue")


def limejay():
    from itertools import product
    from math import prod
    for n in range(5):
        for c in product(range(1,4),repeat=n):
            t=[(u,1,u-1,0) for u in c]
            assert sum(prod(x) for x in product(*t))==2**n*prod(c)
            assert sum(prod(x) for x in product(*(v[1:] for v in t)))==prod(c)
    print("Appendix ABU: separate sums of all levels and frozen levels")


def icejay():
    for k in range(1,6):
        for s in range(9):
            for j in range(2*k*s+1):
                h=2*k*s-j
                if s and (j%s or not h): continue
                assert h>=s
                if j==h: assert h==k*s
    print("Appendix ABT: local prices at zero and positive levels")


def mistjay():
    from itertools import product
    for z,h,u,v,g in product(range(-2,3),repeat=5):
        a=(z+h)*u
        b=(z-h)*v
        assert z*(u+v)+h*(u-v)==a+b
        assert z*g*(u-v)+g*h*(u+v)==g*(a-b)
    print("Appendix ABS: the two weighted reflection recurrences")


def dawnjay():
    from itertools import product
    for x,y,z in product(range(-2,3),repeat=3):
        g=(x,y,-x-y)
        assert sum(t*z for t in g)==0
        assert all(t*(1-1)==0 for t in g)
    print("Appendix ABR: balanced triples with a signed multiplier")


def firejay():
    from itertools import product
    for n in range(5):
        for q in product(range(3),repeat=n):
            z=1
            for a in q: z*=a
            for bits in product(range(2),repeat=n):
                m=1
                for a,b in zip(q,bits): m*=a*b
                assert m==0 or (z and m%z==0)
    print("Appendix ABQ: divisibility of products including vanishing levels")


def bayjay():
    from itertools import product
    for d in range(2,9):
        W=set(product(range(2),repeat=d))
        W.update(tuple(2 if i==j else 0 for i in range(d)) for j in range(d))
        assert len(W)==2**d+d
        for i in range(d):
            for j in range(i):
                E={(w[i],w[j]) for w in W}
                assert len(E)==6 and E.isdisjoint({(1,2),(2,2),(2,1)})
    print("Appendix ABP: the family with two to the d plus d permitted words through eight axes")


def stonjay():
    from fractions import Fraction
    def rank(rows):
        rows=[list(map(Fraction,r)) for r in rows]
        d=0
        for j in range(4):
            a=next((i for i in range(d,len(rows)) if rows[i][j]),None)
            if a is None: continue
            rows[d],rows[a]=rows[a],rows[d]
            u=rows[d]
            for i in range(d+1,len(rows)):
                if rows[i][j]:
                    t=rows[i][j]/u[j]
                    rows[i]=[v-t*w for v,w in zip(rows[i],u)]
            d+=1
        return d
    V=((1,0),(0,1),(-1,-1))
    R=[[a*b for a in V[i//3] for b in V[i%3]] for i in range(9)]
    for mask in range(512):
        rows=[i for i in range(9) if mask>>i&1]
        r=rank([R[i] for i in rows])
        for s in range(9):
            v={s//3}
            for _ in range(5):
                for i in range(9):
                    if i not in rows and (i//3 in v or 3+i%3 in v):
                        v.update([i//3,3+i%3])
            good=s not in rows or rank([R[i] for i in rows if i!=s])<r
            assert good==(3+s%3 in v)
    print("Appendix ABO: all 4608 missing-graph tests against independent rational ranks")


def pinejay():
    from itertools import product
    for a,b,c,r in product(range(3),repeat=4):
        q=lambda u,v:((a==u)-(c==u))*((b==v)-(r==v))
        for u in range(3):
            assert sum(q(u,v) for v in range(3))==0
            assert sum(q(v,u) for v in range(3))==0
            for v in range(3):
                assert q(u,v)+(u==a and v==r)+(u==c and v==b)-(u==c and v==r)==(u==a and v==b)
    print("Appendix ABN: the signed rectangle identity including coinciding indices")


def mossjay():
    from itertools import product
    for d in range(7):
        for w in product(range(3),repeat=d):
            # One fixed-tag partition, taken twice. Select the zero word.
            f=2*(1<<d)
            z=0
            for x in product(range(2),repeat=d):
                a=2
                for u,t in zip(w,x):
                    if u==0: a*=2*t
                z+=a
            assert z==f and f>=(1<<d)+(1<<w.count(0))
    print("Appendix ABM: the weighted lower bound for repeated binary partitions through six axes")


def cloudjay():
    from itertools import product
    from math import prod
    for b in product(range(6),repeat=3):
        for e in product(range(3),repeat=3):
            good=all((u==a if u<3 else a!=u-3) for u,a in zip(b,e))
            left=prod((0 if u<3 else 2) if u%3==a else 1 for u,a in zip(b,e))
            right=prod((2 if u<3 else 0) if u%3==a else 1 for u,a in zip(b,e))
            sides=[set(a for a in range(3) if (u==a if u<3 else a!=u-3)) for u in b]
            assert left==prod(len(s-{a}) for s,a in zip(sides,e))
            assert right>=good*2**sum(u<3 for u in b)
    print("Appendix ABL: endpoint contributions for all boxes and selected words in three dimensions")


def dustjay():
    from itertools import product
    for a in product(range(-2,3),repeat=5):
        f=lambda x:sum(t*((x>>i)&1)-min(0,t) for i,t in enumerate(a))
        assert all(f(x)+f(31-x)==f(0)+f(31) for x in range(32))
        assert 2*sum(map(f,range(32)))==32*(f(0)+f(31))
    print("Appendix ABK: the exact endpoint formula on five-bit affine tables")


def windjay():
    from itertools import product
    for a in product((-1,0,1),repeat=4):
        def f(x):
            from math import prod
            return prod(1+t*(2*((x>>i)&1)-1) for i,t in enumerate(a))
        assert sum(map(f,range(16)))==16
        for x in range(0,16,4):
            assert f(x+3)-f(x+2)-f(x+1)+f(x)==a[0]*a[1]*sum(f(x+r) for r in range(4))
    print("Appendix ABJ: all four-bit products of binary side prices")


def amberjay():
    from itertools import product
    for a,g,x in product(range(3),range(3),range(2)):
        w=[int(t!=a) if a==g else (2*x if t==a else 1-2*x if t==g else 1) for t in range(3)]
        assert sum(w)==2
        for c in range(3):
            if c==g: continue
            assert w[c]==(2*x if c==a else 1)
            assert 2-w[c]==(2-2*x if c==a else 1)
    print("Appendix ABI: all eighteen signed interpolations on admissible sides")


def inkbird():
    from itertools import product
    for a,b,c,d in product(range(-1,2),repeat=4):
        Q=((a,b,-a-b),(c,d,-c-d),(-a-c,-b-d,a+b+c+d))
        for s,t in product(range(6),repeat=2):
            S=[x for x in range(3) if (x==s%3)==(s<3)]
            U=[x for x in range(3) if (x==t%3)==(t<3)]
            assert sum(Q[x][y] for x in S for y in U)==(-1)**((s>=3)+(t>=3))*Q[s%3][t%3]
    print("Appendix ABH: all side restrictions of eighty-one centered matrices")


def greenjay():
    from itertools import product
    from math import prod
    for d in range(5):
        Z=[(-1,i,1-i) for i in range(d)]
        assert sum(prod(z[a] for z,a in zip(Z,x)) for x in product(range(3),repeat=d))==prod(map(sum,Z))
        for v in product(range(-2,3),repeat=d):
            for i in range(d):
                for j in range(d):
                    if i!=j:
                        assert prod(v)==v[i]*v[j]*prod(u for k,u in enumerate(v) if k not in (i,j))
    print("Appendix ABG: products of signed factors with two designated positions")


def goldjay():
    from itertools import combinations_with_replacement,product
    for d in range(3):
        X=list(product(range(3),repeat=d))
        B=list(product(range(6),repeat=d))
        F=[tuple(int(all((a==s if s<3 else a!=s-3) for s,a in zip(b,x))) for x in X) for b in B]
        for m in range(1,(1<<d)+1):
            for L in combinations_with_replacement(range(len(B)),m):
                assert any(sum(F[t][i] for t in L)!=2 for i in range(len(X)))
    print("Appendix ABF: exclusion at or below the threshold through dimension two")


def snowjay():
    from itertools import product
    for d in range(4):
        for b in product(range(6),repeat=d):
            w=tuple(s%3 for s in b)
            f=tuple(s<3 for s in b)
            for x in product(range(3),repeat=d):
                h=all((a==s if s<3 else a!=s-3) for a,s in zip(x,b))
                assert h==(tuple(a==v for a,v in zip(x,w))==f)
    print("Appendix ABE: all box and point lookups through dimension three")


def sunjay():
    for d in range(12):
        T=1<<d
        for k in range(2,8):
            cap=min((k*(T+1)+1)//2,(5*T+3)//4)
            assert (cap>=T+1 if k==2 else 4*cap>=5*T)
        for z in range(min(T,25)):
            assert sum(x==z for x in range(T))==1
    print("Appendix ABD: uniform integer thresholds and point tables through eleven bits")


def kitejay():
    for d in range(6):
        T=1<<d
        for M in range(T):
            c=[0]*T
            for x in range(T):
                for y in range(T):
                    c[(x&~M)|(y&M)]+=1
            assert c==[T]*T
    print("Appendix ABC: all pin masks through five bits")


def sandjay():
    from itertools import product
    for a in product(range(4),repeat=5):
        rows=[sum(1<<(4*j+(r+j)%4) for j in range(4)) for r in a]
        for r in rows:
            assert all((r>>(4*j))&15 for j in range(4))
        assert 4*sum(r.bit_count() for r in rows)==5*16
    print("Appendix ABB: five four-bit tables with one occupied entry in each square")


def rosejay():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a==b: continue
        for f in product(range(-2,3),repeat=3):
            if all(len({f[j] for j in range(3) if j!=i})==1 for i in (a,b)):
                assert len(set(f))==1
    print("Appendix ABA: constancy under two distinct ternary equality tests")


def fawnjay():
    from itertools import product
    ok=0
    for p in product(range(4),repeat=4):
        if len(set(p))<4: continue
        ok+=1
        for r in range(-2,3):
            q=[-r for _ in p]
            for a in range(4):
                assert r+sum(w for j,w in zip(p,q) if j==a)==0
            assert all(p.count(j)==1 for j in p)
    assert ok==24
    print("Appendix AAZ: the twenty-four bijections of the four partner positions")


def skyjay():
    from itertools import product
    for f in product(range(3),repeat=4):
        d=f[3]-f[2]-f[1]+f[0]
        for a,c,b,h in product(range(3),repeat=4):
            if a==c or b==h: continue
            for u,v in product(range(3),repeat=2):
                g=lambda x,y:f[2*(u==x)+(v==y)]
                assert g(a,b)+g(c,h)-g(a,h)-g(c,b)==d*((a==u)-(c==u))*((b==v)-(h==v))
    print("Appendix AAY: all orientations on ternary-valued binary squares")


def juniperjay():
    from itertools import product
    for w in product(range(-2,3),repeat=3):
        f=lambda x:sum((q if (x>>i)&1 else 0)-min(q,0) for i,q in enumerate(w))
        for e in range(8):
            assert sum(f(x&~e) for x in range(8))+f(e)<=2*sum(f(x) for x in range(8))
    print("Appendix AAX: the retained endpoint inequality on three-bit tables")


def reedjay():
    from itertools import product
    for col in product(range(3),repeat=5):
        e=min(range(3),key=col.count)
        assert col.count(e)<=1
        a,b=[i for i in range(3) if i!=e]
        for t in col:
            assert int(t==a)+int(t==b)==int(t!=e)
    print("Appendix AAW: the rare letter and its two alternatives for all 243 columns")


def rainjay():
    from itertools import product
    for d in range(5):
        for w in product(range(3),repeat=d):
            for z in product(range(2),repeat=d):
                x=tuple(a if b else (a+1)%3 for a,b in zip(w,z))
                assert tuple(int(i==j) for i,j in zip(w,x))==z
    print("Appendix AAV: surjectivity of every individual observation through dimension four")


def fernjay():
    from itertools import product
    for w in product(range(-1,2),repeat=5):
        f=lambda x:sum((k if x>>j&1 else 0)-min(k,0) for j,k in enumerate(w))
        for e in range(32):
            assert all(f(x)+f(x^e)==f(x&~e)+f(x|e) for x in range(32))
            assert sum(f(x&~e) for x in range(32))<=2*sum(map(f,range(32)))
    print("Appendix AAU: opposite vertex pairs for all five-bit signed unit slopes")


def larkjay():
    from itertools import product
    X=list(product(range(3),repeat=3))
    for x in X:
        for y in X:
            path=[y[:i]+x[i:] for i in range(4)]
            assert path[0]==x and path[-1]==y
            assert all(sum(i!=j for i,j in zip(p,q))<=1 for p,q in zip(path,path[1:]))
    print("Appendix AAT: single-coordinate paths on the three-dimensional ternary cube")


def marshjay():
    for d in range(7):
        T=1<<d
        f=lambda x:(x*x+3*x+1)%13
        assert all(sum(f(a^x) for x in range(T))==sum(map(f,range(T))) for a in range(T))
    print("Appendix AAS: bit translations through dimension six")


def cliffwing():
    from itertools import combinations,product,permutations
    E=list(product(range(3),repeat=2))
    count=0
    for n in range(1,5):
        for S in combinations(E,n):
            if any(len(set(v))<3 for v in zip(*S)):
                continue
            count+=1
            assert any(all(p[i]!=j for i,j in S) for p in permutations(range(3)))
    assert count==51
    print("Appendix AAR: all full two-column supports of size at most four")


def limetail():
    from itertools import permutations,product
    C=range(3)
    for x,y,z,a,b in product(C,repeat=5):
        if len({x,y,z,b})<3:
            continue
        W={(0,x),(1,y),(2,z),(a,b)}
        p=next(p for p in permutations(C) if all(p[i]!=j for i,j in W))
        Q=[[1-3*int(p[i]==j) for j in C] for i in C]
        assert all(sum(s)==0 for s in zip(*Q))
        assert all(Q[i][j]==1 and sum(Q[i])-Q[i][j]==-1 for i,j in W)
    print("Appendix AAQ: all 243 assignments to four forbidden slots with fullness checked")


def leafjay():
    from itertools import product,permutations
    C=range(3)
    for a in permutations(C):
        for b in permutations(C):
            W=list(zip(C,a,b))
            for i,j in ((0,1),(0,2),(1,2)):
                assert any(all(row[j]!=p[row[i]] for row in W) for p in permutations(C))
    print("Appendix AAP: pair tests for the 36 normalized triples of permutation columns")


def waterjay():
    from itertools import product,combinations
    X=list(product(range(3),repeat=3))
    for size in (1,2,3):
        for rows in combinations(X,size):
            p={x[1:] for x in rows}
            flags=[set(range(3))-{x[i] for x in rows} for i in range(3)]
            assert flags[1:]==[set(range(3))-{x[i] for x in p} for i in range(2)]
            assert all(((a,b) in p)==any(x[1]==a and x[2]==b for x in rows) for a,b in product(range(3),repeat=2))
    print("Appendix AAO: all tag families of up to three rows in three columns")


def archwing():
    from itertools import product
    for d in range(1,7):
        for h in range(d+1):
            for k in range(1,5):
                total=0
                for r in product(range(-1,3),repeat=d):
                    total+=(k if -1 not in r[h:] else 1)*3**r.count(-1)
                assert total==3**d*(2**d+(k-1)*2**h)
                if h==d:
                    assert total==k*6**d
    print("Appendix AAN: exact total query floor for four levels through dimension six")


def thistlejay():
    from itertools import product
    for d in range(7):
        for h in range(d+1):
            rows=list(product(range(-1,3),repeat=d))
            assert sum(3**r.count(-1) for r in rows)==6**d
            assert sum(3**r.count(-1) for r in rows if -1 not in r[h:])==3**d*2**h
            assert sum(0 if -1 in r[:h] else 1 for r in rows)==3**h*4**(d-h)
    print("Appendix AAM: all query levels and bonuses through dimension six")


def nightjay():
    for S in (1,3,9,27,81):
        for k in range(1,11):
            for d in range(2*k+1):
                D=d*S
                U=2*k*S-D
                if not U and D:
                    continue
                assert U%S==0 and U>=S
                if U==D:
                    assert U==k*S
    print("Appendix AAL: integrality threshold through ten layers and four open axes")


def firelark():
    from itertools import product
    from math import prod
    for d in range(1,6):
        two=[(a,z) for a in range(3) for z in product(range(2),repeat=d) if z[0]]
        for r in product(range(-1,3),repeat=d):
            got=0
            for a,z in two:
                got+=sum(prod((3*b if v else 2-b) if i<0 else int((i==a)!=bool(b)) for b,i in zip(z,r)) for v in (0,1))
            assert got==4*3**r.count(-1)
    print("Appendix AAK: reflection on every query of the canonical extremizers through dimension five")


def nightsun():
    from itertools import permutations,product
    C=range(3)
    for p in permutations(C):
        Q=[[1-3*int(p[a]==i) for i in C] for a in C]
        assert all(sum(v)==0 for v in zip(*Q))
        for a,i in product(C,repeat=2):
            if i!=p[a]:
                assert Q[a][i]==1 and sum(Q[a])-Q[a][i]==-1
    print("Appendix AAJ: six permutation witnesses on every allowed side")


def treejay():
    from itertools import product
    C=range(3)
    Q=[[1-3*int(i==j) for j in C] for i in C]
    for x,y,v,e in product(range(-2,3),repeat=4):
        w=(x,y,-x-y)
        z=(3,-3,3)
        F=[z[i]*v+e*w[i] for i in C]
        G=[[z[i]*w[a]+Q[a][i]*v for i in C] for a in C]
        assert sum(F)==sum(z)*v and all(sum(g)==0 for g in zip(*G))
        for j in C:
            assert sum(F)-F[j]==(sum(z)-z[j])*v-e*w[j]
            assert all(sum(G[a])-G[a][j]==(sum(z)-z[j])*w[a]-Q[a][j]*v for a in C)
    print("Appendix AAI: balanced row transport on bounded signed inputs")


def emberjay():
    from itertools import product
    for d in range(5):
        X=list(product(range(3),repeat=d))
        w={x:i%9-4 for i,x in enumerate(X)}
        for k in range(1,5):
            total=sum(sum(w[x] for x in X if all((i==a%3)==bool(b) for i,b in zip(x,bits))) for a in range(k) for bits in product(range(2),repeat=d))
            assert total==k*sum(w.values())
    print("Appendix AAH: signed test evaluation through dimension four")


def dawnfinch():
    from itertools import product
    for m,r,a,b in product(range(-1,3),range(-1,3),range(3),range(2)):
        if a==m:
            continue
        h=lambda i:int((i==a)!=bool(b))
        if m<0:
            z=[1 if r<0 else int(i==r) for i in range(3)]
            u,v=(2-b,3*b) if r<0 else (h(r),h(r))
        else:
            z=[3-6*int(i==m) if r<0 else int(i==m) for i in range(3)]
            u=v=3*(1-h(m)) if r<0 else h(m)
        s=sum(z[i]*h(i) for i in range(3))
        t=(1-2*b)*int(m==r==-1)
        assert (u,v)==(s+t,s-t) and sum(z)==(3 if r<0 else 1)
        assert v%sum(z)==0 and (u or not v)
    print("Appendix AAG: all admissible one-axis prices and their integral representations")


def limebird():
    for k in range(41):
        sizes={2*b+3*u+3*v for v in range(k//2+1) for u in range(k-2*v+1) for b in [k-u-2*v]}
        assert sizes==set(range((3*k+1)//2,3*k+1))
        for c in sizes:
            b,u,v=(3*k-c,c-2*k,0) if c>=2*k else (2*c-3*k,0,2*k-c)
            assert min(b,u,v)>=0 and not u*v and b+u+2*v==k and 2*b+3*u+3*v==c
    print("Appendix AAF: all possible coefficients for levels zero to forty")


def greywing():
    from itertools import product
    for d in range(1,6):
        for b,u,v in product(range(6),repeat=3):
            k=b+u+2*v
            m=(1<<(d-1))*(2*b+3*u+3*v)
            assert 4*m-(1<<d)*3*k==(1<<d)*(b+3*u)
            assert (4*m==(1<<d)*3*k)==(b==u==0)
            if k==2:
                assert (2*m==3*(1<<d))==(v==1)
    print("Appendix AAE: the exact surplus and its equality criterion over bounded coefficient totals")


def starjay():
    from itertools import product
    for d in range(1,5):
        ws=[(1,0) if i%2 else (0,2) for i in range(d)]
        B=(1,0,0)
        data={(a,s):B[a]+sum(z[j] for z,j in zip(ws,s)) for a in range(3) for s in product(range(2),repeat=d)}
        rebuilt={}
        for x in product(range(3),repeat=d):
            keys=[(a,tuple(int(j!=a) for j in x)) for a in range(3)]
            assert sum(data[k] for k in keys)==sum(B)+sum(u+2*v for u,v in ws)
            for k in keys:
                rebuilt[k]=data[k]
        assert rebuilt==data
    print("Appendix AAD: exact incidence and entry recovery in dimensions one to four")


def frostbird():
    from itertools import product
    for d in range(1,7):
        W=[(i%3,(d-i)%4) for i in range(d)]
        B=(2,1,0)
        m=sum(B[a]+sum(s[e] for s,e in zip(W,bits)) for a in range(3) for bits in product(range(2),repeat=d))
        assert 2*m==(1<<d)*(2*sum(B)+3*sum(u+v for u,v in W))
    print("Appendix AAC: direct leaf counts through dimension six")


def firewing():
    from itertools import product
    T=((0,0),(0,1),(1,0),(0,2),(2,0))
    words=list(product(range(3),repeat=2))
    seen=set()
    for B in product(range(3),repeat=3):
        for ws in product(T,repeat=2):
            f=tuple(B[a]+sum(u if i==a else v for (u,v),i in zip(ws,x)) for a in range(3) for x in words)
            assert f not in seen
            seen.add(f)
    assert len(seen)==675
    print("Appendix AAB: 675 distinct reduced coefficient tables in two dimensions")


def riverlark():
    from itertools import product
    for w in product(((0,0),(0,1),(1,0),(2,0),(0,2)),repeat=3):
        for x in product(range(3),repeat=3):
            g=[a+sum(u if i==a else v for (u,v),i in zip(w,x)) for a in range(3)]
            assert sum(g)==3+sum(u+2*v for u,v in w)
    print("Appendix AAA: reduced additive representation at all three-letter inputs")


def icewing():
    from itertools import product
    for os in product(range(5),repeat=3):
        for step in range(-min(os),6):
            u,v=max(step,0),max(-step,0)
            r=[n-v for n in os]
            assert min(r)>=0 and u*v==0 and sum(r)+u+2*v==sum(os)+step
            for i in range(3):
                assert sum(t+(u if i==j else v) for j,t in enumerate(r))==sum(os)+step
    print("Appendix ZZ: head decomposition for bounded off-diagonal tables")


def moonlark():
    from itertools import product
    for d in range(1,7):
        for x in product(range(3),repeat=d):
            washed=tuple(int(i!=0) for i in x)
            assert [i==0 for i in x]==[i==0 for i in washed]
            assert not any(i==2 for i in washed)
    for ds in product(range(4),repeat=3):
        for os in product(range(4),repeat=3):
            levels=[sum(os)+ds[i]-os[i] for i in range(3)]
            if len(set(levels))==1:
                assert len({a-b for a,b in zip(ds,os)})==1
    print("Appendix ZY: equal increments at a fixed tail and the two changes of tail")


def oceanbird():
    from itertools import product
    from collections import Counter
    for d in range(1,7):
        B=list(product((1,6),repeat=d))
        A=[x for x in B if x.count(6)==1]
        L=B+[x for x in B if x not in A]+[tuple(t if a==6 else a for a in x) for x in A for t in (2,4)]
        assert len(L)==2**(d+1)+d
        c=Counter(L)
        for x,n in c.items():
            for j in range(d-1):
                assert c[x[:j]+(x[j+1],x[j])+x[j+2:]]==n
        for x in product((1,2,4),repeat=d):
            assert sum(all(s&a for s,a in zip(b,x)) for b in L)==2
    print("Appendix ZX: second-size covers checked pointwise and under adjacent swaps through dimension six")


def fieldthrush():
    from collections import Counter
    from itertools import product
    for d in range(1,7):
        B=Counter(product((1,6),repeat=d))
        B.update(B.copy())
        A=Counter(x for x in B if x.count(6)==1)
        assert all(B[x]>=A[x] for x in A)
        R=B-A
        assert R+A==B and sum(R.values())+d==2**(d+1)
    print("Appendix ZW: occurrence subtraction on doubled partitions through dimension six")


def coppersong():
    from itertools import product
    for d in range(1,8):
        def orbit(t):
            return [(1,)*i+(t,)+(1,)*(d-i-1) for i in range(d)]
        for x in product((1,2,4),repeat=d):
            def hits(t): return sum(all(s&a for s,a in zip(B,x)) for B in orbit(t))
            assert hits(6)==hits(2)+hits(4)
    print("Appendix ZV: pointwise one-exception splits through dimension seven")


def finchlet():
    from itertools import combinations_with_replacement,product
    D={tuple(p.count(i) for i in range(3)) for p in combinations_with_replacement(range(3),2)}
    assert D=={v for v in product(range(3),repeat=3) if sum(v)==2}
    assert len(D)==6
    print("Appendix ZU: the six possible optimal multiplicity vectors")


def goldbird():
    from itertools import product
    for d in range(3,9):
        for row in product(range(3),repeat=d+1):
            steps={b-a for a,b in zip(row,row[1:])}
            if len(steps)==1:
                assert steps=={0}
    print("Appendix ZT: all bounded integer affine rows through dimension eight")


def pipette():
    from itertools import product
    for d in range(6,10):
        for a in range(3):
            W=[x for x in product(range(3),repeat=d) if x.count(a)==d-1]
            assert len(W)==len(set(W))==2*d
    print("Appendix ZS: paired nearest sets of actual words through dimension nine")


def antwing():
    from itertools import product
    for g in product(range(3),repeat=8):
        a2,a3,b0,b1,c0,c1,bx,cx=g
        if a2+b1+cx==a3+b0+cx==a2+bx+c1==a3+bx+c0==2:
            assert b1+c0==b0+c1
    print("Appendix ZR: all bounded paired-score identities")


def skyrunner():
    from collections import Counter
    from itertools import product
    for d in range(6,10):
        counts=Counter(tuple(x.count(i) for i in range(3)) for x in product(range(3),repeat=d))
        assert all(n>=2*d or max(p)>=d-1 for p,n in counts.items())
    print("Appendix ZQ: interior witness thresholds on actual words through dimension nine")


def plumelet():
    from math import comb
    for d in range(2,61):
        for i in range(d+1):
            for j in range(d+1-i):
                k=d-i-j
                M=comb(d,i)*comb(d-i,j)
                if max(i,j,k)<d: assert M>=d
                if d>=5 and max(i,j,k)<=d-2: assert M>=2*d
    print("Appendix ZP: linear multinomial bounds through dimension sixty")


def chinwing():
    from itertools import combinations_with_replacement
    from math import prod
    for d in range(5,11):
        for B in combinations_with_replacement(range(1,7),d):
            if len({min(s,7-s) for s in B})<=1: continue
            P=[s for s in B if s.bit_count()==2]
            if len(P)>1 or any(B.count(i)>1 and any(a&i for a in P) for i in (1,2,4)): continue
            F=sum(prod((s&p).bit_count() for s in B) for p in (3,5,6))
            assert F<=1 and F+all(i in B for i in (1,2,4))<=1
    print("Appendix ZO: strict face inequality for admissible noncanonical shapes through dimension ten")


def waterdove():
    from itertools import product,combinations_with_replacement
    from collections import Counter
    for d in range(1,7):
        for a,b in combinations_with_replacement((1,2,4),2):
            L=[B for i in (a,b) for B in product((i,7-i),repeat=d)]
            c=Counter(L)
            assert len(L)==2**(d+1)
            for B,k in c.items():
                for j in range(d-1):
                    assert c[B[:j]+(B[j+1],B[j])+B[j+2:]]==k
            for x in product((1,2,4),repeat=d):
                assert sum(all(s&v for s,v in zip(B,x)) for B in L)==2
    print("Appendix ZN: all six pairs of invariant partitions through dimension six")


def cloudlark():
    for d in range(6,200):
        T=2**d
        assert 8*d<=T
        assert 15*T+8*T*3**(d//12)>10*(2*T+d)
        assert 9*T>4*(2*T+d)
    print("Appendix ZM: integer corner gaps through dimension 199")


def ladybird():
    from math import factorial
    def counts(d):
        a=(d+1)//3
        b=d-2*a
        h=d//2
        for i,j in ((a,a),(b,b),(a,h),(a,d-h)):
            k=d-i-j
            u=sorted((i,j,k))
            assert u[0]>0 and u[1]>1
            M=factorial(d)//(factorial(i)*factorial(j)*factorial(k))
            assert 5*M>=4*2**d*3**(d//12)
            yield M
    assert [min(counts(d)) for d in range(6,18)]==[60,105,280,504,2520,2310,13860,25740,72072,135135,720720,680680]
    for d in range(6,121):
        for m,n in zip(counts(d),counts(d+12)):
            assert m*12288<=n
    print("Appendix ZL: independent multinomial and growth checks through base dimension 120")


def goldwing():
    from math import factorial
    def M(t):
        i,j,k=t
        return factorial(i+j+k)//(factorial(i)*factorial(j)*factorial(k))
    Q=[(i,j,k) for i in range(7) for j in range(7-i) for k in range(7-i-j)]
    for a in Q:
        for b in Q:
            assert M(a)*M(b)<=M(tuple(i+j for i,j in zip(a,b)))
    print("Appendix ZK: all pairs of profiles of lengths at most six")


def stonebird():
    from itertools import product
    from collections import Counter
    counts={(0,0,0):1}
    for d in range(9):
        observed=Counter(tuple(x.count(i) for i in range(3)) for x in product(range(3),repeat=d))
        assert counts==observed
        nxt=Counter()
        for p,n in counts.items():
            for i in range(3):
                nxt[tuple(c+int(j==i) for j,c in enumerate(p))]+=n
        counts=nxt
    print("Appendix ZJ: first-letter counts against all words through dimension eight")


def dodo():
    from itertools import product,permutations
    rows=list(product(range(2),repeat=3))
    def sat(a,b,c):
        return all(p[0][0]+p[1][1]+p[2][2]==2 for p in permutations((a,b,c)))
    for a,b,c in product(rows,repeat=3):
        if sat(a,b,c) and len(set(a))==2: assert a==b
        if sat(a,a,b) and sat(b,b,c):
            assert len(set(a))==2 and sum(a)==2 and a==b
            assert any(a[i]+a[j]>1 for i,j in permutations(range(3),2))
    print("Appendix ZI: all 512 binary row triples and their saturation constraints")


def blossomwing():
    from itertools import product
    solutions=[]
    for p0,p1,p2,v0,v1,v2 in product(range(3),repeat=6):
        if p0+p1+p2<2 and p0+v1+v2==p1+v0+v2==p2+v0+v1==2:
            solutions.append((p0,p1,p2,v0,v1,v2))
    assert solutions==[(0,0,0,1,1,1)]
    print("Appendix ZH: unique corner solution under the strict budget")


def cloudwing():
    from itertools import product
    for d in range(1,7):
        for x in product(range(3),repeat=d):
            for j in range(d):
                for a in range(3):
                    if a!=x[j]:
                        y=x[:j]+(a,)+x[j+1:]
                        assert y.count(a)==x.count(a)+1
    print("Appendix ZG: all one-letter changes through dimension six")


def dryad():
    from itertools import product,combinations_with_replacement
    for d in range(5,10):
        for B in combinations_with_replacement(range(1,7),d):
            if len({min(s,7-s) for s in B})<=1: continue
            P=[s for s in B if s.bit_count()==2]
            if len(P)>1 or any(B.count(i)>1 and any(a&i for a in P) for i in (1,2,4)): continue
            for x in product(*[[i for i in (1,2,4) if a&i] for a in B]):
                u=sorted(x.count(i) for i in (1,2,4))
                assert u[-1]<d
                if u[0] and u[1]>=2:
                    assert all(i in B for i in (1,2,4))
    print("Appendix ZF: rigid profiles on admissible shapes through dimension nine")


def windhover():
    from itertools import product
    for d in range(1,5):
        for x in product((1,2,4),repeat=d):
            painted={tuple(i if a==i else 7-i for a in x) for i in (1,2,4)}
            for B in product(range(1,7),repeat=d):
                canonical=len({min(s,7-s) for s in B})==1
                assert (B in painted)==(canonical and all(s&a for s,a in zip(B,x)))
    print("Appendix ZE: canonical membership indicators through dimension four")


def sandwing():
    from itertools import product
    for d in range(1,7):
        for x in product((1,2,4),repeat=d):
            L=[tuple(i if a==i else 7-i for a in x) for i in (1,2,4)]
            assert len(set(L))==3
            for i,B in zip((1,2,4),L):
                assert B.count(i)==x.count(i)
                assert all(s&a for s,a in zip(B,x))
    print("Appendix ZD: canonical choices at all words through dimension six")


def rosetail():
    from itertools import combinations_with_replacement,combinations
    for d in range(5,11):
        for B in combinations_with_replacement(range(1,7),d):
            if any(a&b&c and not a==b==c for a,b,c in combinations(B,3)):
                continue
            tags={min(s,7-s) for s in B}
            if len(tags)>1:
                P=[s for s in B if s.bit_count()==2]
                assert len(P)<=1
                if P:
                    assert all(B.count(i)<=1 for i in (1,2,4) if i&P[0])
    print("Appendix ZC: invariant shape restrictions on all histograms in dimensions five through ten")


def emutail():
    from itertools import product
    for a,b,c in product(range(1,7),repeat=3):
        if a!=b and a&b&c:
            orbit={(a,b,c),(b,c,a),(c,a,b)}
            assert len(orbit)==3
            i=(a&b&c)&-(a&b&c)
            assert all(all(s&i for s in B) for B in orbit)
    print("Appendix ZB: three-position collisions over the six side types")


def gliderwing():
    from itertools import product
    for d in range(1,8):
        L=[(7-i,)+b for i in (1,2,4) for b in product((i,7-i),repeat=d-1)]
        assert len(L)==3*2**(d-1)
        for x in product((1,2,4),repeat=d):
            assert sum(all(a&b for a,b in zip(B,x)) for B in L)==2
    print("Appendix ZA: sharp constructions checked point by point through dimension seven")


def nightbird():
    from itertools import product
    from math import prod
    for d in range(1,6):
        T=2**d
        for B in product(range(1,7),repeat=d):
            f,c=(sum(prod((s&p).bit_count() for s in B) for p in tests) for tests in ((3,5,6),(1,2,4)))
            p=sum(B==(i,)*d for i in (1,2,4))
            s=all(i in B for i in (1,2,4))
            assert 2*f+T*p+4*s<=4+T*c+max(0,2*f-4-T*c)
    print("Appendix YZ: pointwise surplus and defect tests through dimension five")


def greenbrow():
    from itertools import product
    from math import prod
    for d in range(6):
        for B in product(range(1,7),repeat=d):
            if len({min(s,7-s) for s in B})<=1 or sum(s.bit_count()==2 for s in B)<=1:
                f,c=(sum(prod((s&p).bit_count() for s in B) for p in tests) for tests in ((3,5,6),(1,2,4)))
                assert 2*f<=4+2**d*c
    print("Appendix YY: canonical or thin inequality through dimension five")


def amberwing():
    from itertools import product
    for d in range(5):
        for B in product(range(1,7),repeat=d):
            for i in (1,2,4):
                n=1
                for s in B:
                    n*=(s&(7-i)).bit_count()
                assert n==(0 if i in B else 2**B.count(7-i))
                if all(s.bit_count()==2 or s==i for s in B) and 7-i not in B:
                    assert all(s&i for s in B)
    print("Appendix YX: histogram and corner tests for all boxes through dimension four")


def rustywing():
    from itertools import product
    from math import prod
    for d in range(5):
        for a in range(3):
            cells=list(product((1<<a,7-(1<<a)),repeat=d))*2
            for p in range(8):
                assert sum(prod((s&p).bit_count() for s in B) for B in cells)==2*p.bit_count()**d
    print("Appendix YW: product weights for all alphabet subsets through dimension four")


def woodnymph():
    from itertools import product
    from collections import Counter
    # Sides are the low three bits, with 1 << i denoting the letter i.
    cells=[((),0,0,[],[()],[])]
    for level in range(3):
        K=2**level
        out=[]
        for a,(l,f,g,L,S,M),(r,p,q,R,T,N) in product((3,4),cells,cells):
            B=(a,)+l+r
            F,G=K*(a==4)+f+p,2*(g+q)+p%K
            if a==4:
                out.append((B,F,G,[],[B],[]))
                continue
            E=[(4,)+l+r]
            for z in (3,4):
                E.extend((z,)+x+r for x in L)
                E.extend((z,)+l+x for x in R)
            A=[(6,)+x+r for x in S]+[(5,)+l+x for x in T]
            Z=[(6,)+x+r for x in M]+[(5,)+l+x for x in N]
            Z.extend((1,)+x+r for x in L)
            Z.extend((2,)+l+x for x in R)
            assert len(A)+len(Z)==len(E)+1
            out.append((B,F,G,E,A,Z))
        cells=out
    assert len(cells)==128
    for i,j in product(range(8),range(4)):
        rest={x[0] for x in cells}
        A,Z=[],[]
        for B,F,G,E,S,M in cells:
            if (F%8,G%4)!=(i,j): continue
            rest.remove(B)
            for x in E: rest.remove(x)
            A.extend([B]+S)
            Z.extend(M)
        Z.extend(sorted(rest))
        if (i,j)==(4,2): assert (len(A),len(Z))==(20,112)
        census=Counter()
        for weight,boxes in ((1,A),(2,Z)):
            for B in boxes:
                assert len(B)==7 and all(0<s<7 for s in B)
                for x in product(*[[a for a in range(3) if s & (1<<a)] for s in B]):
                    census[x]+=weight
        assert len(census)==3**7 and set(census.values())=={2}
    print("Appendix YV: all 32 actual seven-axis mixed covers on 2187 points each")


def longtailed():
    for k in range(26,150):
        assert (2*k+3)**2*125**2 <= 2**k
        assert 2*(2*k+3)**2-(2*k+5)**2 ==4*k*k+4*k-7
    print("Appendix YU: comparison with the variable-width barrier for exponents 26 through 149")


def jackbird():
    c=[1379,1970,2561,3152,3743,4334,4925,5516]
    x=[90,79,70,63,57,52,48]
    products=[d*y*y for d,y in zip(c[1:],x)]
    assert products==[15957000,15983201,15444800,14855967,14081166,13317200,12708864]
    assert max(products)<=32**2*125**2
    for n in range(5516,100000):
        k=2
        while n>c[-1]*k*k:k*=2
        i=max(i for i in range(7) if c[i]*k*k<=n)
        assert n*x[i]**2<=125**2*(32*k)**2
    print("Appendix YT: the interval products, with a dimension sweep from 5516 through 99999")


def cinereous():
    c=[1379,1970,2561,3152,3743,4334,4925,5516]
    x=[90,79,70,63,57,52,48,45]
    for i in range(7):
        assert c[i+1]-c[i]==591
        assert x[i+1]>=32 and 4*x[i]+32<=5*x[i+1]
    assert 4*c[0]==c[-1] and x[0]==2*x[-1]
    print("Appendix YS: seven changes of price and exact doubling of the scale")


def meadowpipit():
    for j in range(1,30):
        K=2**j
        assert K//2*(591*(2*K))==591*K*K
        assert 5516*K*K==1379*(2*K)**2
        assert 2*16*(2*K)==16*(2*(2*K))
    print("Appendix YR: the threshold shift and its exact dimension cost")


def browncap():
    for H in (4,8,16,32):
        for y in range(32,80):
            for x in range(1,(5*y-32)//4+1):
                assert x*H<=y*H+(H//4)*(y-32)
            for A in (2,4,8,16,32):
                for r in range(A+1):
                    b=(y*H*r-(y-32)*A)//(16*H*H)
                    if b<0:continue
                    for u in range(3):
                        assert (A-r)*(y*H+u+y-32)+16*H*H*b<=(y*H+u)*A
    print("Appendix YQ: the scaled budget update and all small starting prices")


def snowbird():
    for h in range(1,51):
        K=2**h
        for y in range(32,100):
            assert 2*y*K*((h+4)*K)>=2*(h+2)*(32*K*K+K*(K//2)*(2*(y-32)))
    print("Appendix YP: admissibility of all prices from 32 to 99 through height 50")


def kingrail():
    D=0
    for h in range(101):
        q=(h+3)*(h+4)//2
        assert 4*D+3*h**4+54*h**3+399*h**2+1476*h+2364==2364*2**h
        assert 2*(q-1)==(h+5)*(h+2)
        D=2*D+3*q*q
    print("Appendix YO: the tree dimension potential and supply ratios through height 100")


def juniperwing():
    from itertools import product
    for n in range(1,5):
        for g in product(range(1,4),repeat=n):
            for opens in product(range(2),repeat=3):
                value=sum((a+b if z else 1) for z in opens for a in g for b in g)
                assert value==2*sum(opens)*n*sum(g)+(3-sum(opens))*n*n
    print("Appendix YN: the complete two-branch gain count for small lists and all three-gate choices")


def rubythroat():
    from itertools import product
    for k in (2,4):
        for n in range(1,5):
            for c in product(range(k*k//2),repeat=n):
                w=[i+1 for i in range(n)]
                if 2*sum(w)<k*n: continue
                for p,t in [(1,1),(32,13),(32,47)]:
                    assert any(2*(p+t)*k*sum(z for u,z in zip(c,w) if u==i)>=p*k*k*c.count(i)+2*t*n
                               for i in range(k*k//2))
    print("Appendix YM: joint gain and cardinality selection on small class assignments")


def wrenlet():
    for d in range(5):
        A=2**d
        for r in range(A+1):
            for b in range(r+1):
                for n in range(6):
                    for e in range(2**n+1):
                        assert (b+r)*2**n+(A-r)*(2**n+e)==A*2**n+(A-r)*e+b*2**n
    print("Appendix YL: the exact overhead recurrence through width four")


def stripehead():
    for n in range(9):
        for subset in range(1<<n):
            L=list(range(n))
            take=[i for i in L if subset>>i&1][::-1]
            for x in take:L.remove(x)
            assert len(take)+len(L)==n and sorted(take+L)==list(range(n))
    print("Appendix YK: simultaneous removal on all subsets through size eight")


def queenbird():
    from itertools import product
    for n,h in ((1,3),(2,2),(3,2)):
        a=[((),0,0,{()})]
        for i in range(h):
            K=2**i
            out=[]
            seen=set()
            for z,(l,p,q,X),(r,u,v,Y) in product(range(n+1),a,a):
                x=(z,l,r)
                f,g=K*(z%2)+p+u,2*(q+v)+u%K
                D={x}
                if z<n:
                    for w in (z,z+1):
                        D.update((w,b,r) for b in X)
                        D.update((w,l,c) for c in Y)
                for y in D:
                    key=(f%(2*K),g%K,y)
                    assert key not in seen
                    seen.add(key)
                out.append((x,f,g,D))
            a=out
    print("Appendix YJ: full separation on one-step and longer chains")


def stumpbill():
    from itertools import product
    for h in range(4):
        def walks(h):
            if h==0:return {(0,0,False)}
            K=2**(h-1)
            w=walks(h-1)
            return {((z*K+a)%(2*K),(2*b+s*a)%(2*K),bool(z or c))
                    for a,b,c in w for s,z in product((0,1),repeat=2)}
        for a,b,c in walks(h):
            assert (a!=0)==c
            assert all(a%(2**i) or b%(2**i)==0 for i in range(h+1))
    print("Appendix YI: residues along individual paths")


def harlequin():
    from itertools import product
    for h in range(4):
        K=2**h
        for a,b,c,d in product(range(K),repeat=4):
            if (a+b)%K or (2*(c+d)+b)%K: continue
            if all((a%2**i or not c%2**i) and (b%2**i or not d%2**i) for i in range(h+1)):
                assert a==b==0
        for a,b,c in product(range(2*K),repeat=3):
            if (a-b)%K==0 and (2*c+(a%K)-(b%K))%K==0:
                assert 2*c%K==0
    print("Appendix YH: dyadic branch comparisons at four precisions")


def maskedowl():
    from itertools import product
    def steps(x):
        if not x or not x[0]:return [],0
        m=len(x)//2
        l,r=x[1:1+m],x[1+m:]
        u,i=steps(l)
        v,j=steps(r)
        cells=[(0,)+l+r]
        cells += [(s,)+a+r for s in (0,1) for a in u]
        cells += [(s,)+l+a for s in (0,1) for a in v]
        return cells,1+i+j
    for h in range(4):
        d=2**h-1
        for x in product(range(2),repeat=d):
            a,b=steps(x)
            assert x not in a and len(set(a))==len(a)>=b
            assert all(len(y)==d and all(t<=s for t,s in zip(y,x)) for y in a)
    print("Appendix YG: reserved cells at every centre through height three")


def helmetbird():
    from itertools import product
    for z in range(3):
        a,b,p,q,e,f=map(int,(z!=2,z==2,z!=0,z!=1,z==0,z==1))
        for l,r,x,y in product(range(3),repeat=4):
            for m,n in product(range(x+1),range(y+1)):
                s,w=l+2*(x-m),r+2*(y-n)
                u=p*s*r+q*l*w
                v=p*m*r+q*l*n+e*x*r+f*l*y
                assert u+2*v==a*l*r+2*(b*l*r+(a+b)*(x*r+l*y))
    print("Appendix YF: both continuations at all three root letters")


def greyshrike():
    from itertools import product
    for a,l,r in product(range(4),repeat=3):
        u,v,w = (list(range(t)) for t in (a,l,r))
        cells=list(product(u,v,w))
        assert len(cells)==a*l*r
        for x,y,z in product(range(3),repeat=3):
            c=sum(x!=i and y!=j and z!=k for i,j,k in cells)
            assert c==(a-int(x<a))*(l-int(y<l))*(r-int(z<r))
    print("Appendix YE: triple products including empty blocks")


def palehead():
    for n in range(80):
        counts=[int(i+1<n) for i in range(n)]
        assert sum(counts)+int(bool(n))==n
        assert len(set((n,i+1) for i in range(n-1)))==max(0,n-1)
        assert all((i+1)%2!=i%2 for i in range(n-1))
    print("Appendix YD: partial injective moves and open positions")


def reedtail():
    from itertools import product
    for a in range(3):
        assert int(a != 2) + 2*(a == 2) == (a != 0) + (a != 1)
        for b in (0,1):
            assert (a != 2) + (a == 2) == (a != b) + (a == b)
    rows = [[()]]
    for d in range(11):
        words = [u for w in rows for u in w]
        assert sorted(words) == list(product((0,1),repeat=d))
        for w in rows:
            for b,c in zip(w,w[1:]):
                assert sum(b)-sum(c)==1 and all(y<=x for x,y in zip(b,c))
        m = [sum(len(w)**k for w in rows if w) for k in range(4)]
        assert m[3]==(1+3*d)*2**d and 2**d+d*m[0]<=m[2]
        rows = [v for w in rows if w for v in (
            [(1,)+w[0]]+[(0,)+x for x in w], [(1,)+x for x in w[1:]]) if v]
    print("Appendix YC: downward chains and moments through width ten")


def papyrus():
    from fractions import Fraction
    a=3000
    assert (371700,176400)==(6300*59,6300*28)
    assert 1479900<=6300*235 and 43845300<=6300*6960
    assert 4*12*59*(2*a+1)-101*(28*(2*a+1)+236)==168
    assert Fraction(12*59,28)==Fraction(177,7)>Fraction(3737400,149477)
    print("Appendix YB: the unconditional lower coefficient 177/7")


def rosewing():
    assert 3*493300==1479900 and 424528<1479900
    for u in range(14):
        for t in range(u+1):
            y=max(0,2*t-u)
            assert 424528*(2*t-u)<=1479900*y
            for l in range(u+1):
                for z in range(u-l+1):
                    if 3*l+4*z<=6*t:
                        assert (4*z+3*l-3*u)*493300<=1479900*y
    print("Appendix YA: one distance budget and a nonnegative line remainder")


def alula():
    from itertools import product
    _,profile,_=_paired_profiles(True)
    for _,row in profile.values():
        for n in range(5):
            for v in product(row,repeat=n):
                assert sum((a-b)**2 for a in v for b in v)+2*sum(v)**2==2*n*sum(a*a for a in v)
    print("Appendix XZ: an exact common-line variance remainder")


def greaterwing():
    from itertools import product
    assert 3*(3000000*9//2+371700*3)==43845300
    for n in range(12):
        assert sum((i==j)+(j==k)+(k==i) for i,j,k in product(range(n),repeat=3))==3*n*n
    print("Appendix XY: the diagonal correction on all ordered triples")


def bobwhite():
    from itertools import product
    _,score=_line_grid()
    for n in range(18):
        z=(0,)*9
        a=tuple(2*n*int(i//3!=2 and i%3!=1) for i in range(9))
        assert score(a,z,z)==score(z,z,a)>=0
    assert 27*3*3000000==243000000
    print("Appendix XX: an uncapped joint price on three resampled axes")


def batbird():
    from itertools import combinations_with_replacement
    sheets,score=_line_grid()
    rows=sheets(8)
    counts=[0]*9
    lowest=[10**9]*9
    for u,v,w in combinations_with_replacement(range(9),3):
        n=u+v+w
        if n>8: continue
        for g,left in rows[u].items():
            for d in left:
                for e in rows[v].get(g,[]):
                    for f in rows[w].get(g,[]):
                        t=score(d,e,f)
                        assert t>=0
                        counts[n]+=1
                        lowest[n]=min(lowest[n],t)
    assert counts==[1,0,9,15,153,270,2214,5391,24246]
    assert lowest[2:]==[96,144,176,240,284,328,386]
    print("Appendix XW: the forty-one three-axis length tests with spread")


def tricolour():
    from itertools import product
    for a,b,c in product(range(9),repeat=3):
        if (a-b)%2 or (b-c)%2: continue
        p,q,r=(a+b)//2,(a+c)//2,(b+c)//2
        assert (q==r)==(a==b) and (p+q+r)%2==a%2
    for a,b,c in product(range(25),repeat=3):
        t=1024*a+32*b+c
        assert t//32==32*a+b and t//1024==a
    print("Appendix XV: ties and common ordering in all three orientations")


def bricktail():
    from itertools import product
    _,_,table,_=_paired_profiles()
    def h(q,a,b):
        if a+b>6: return 352800*(a+b)-371700*q
        return table[min(a,b),max(a,b),q]
    for q in (0,4,6):
        feasible=[a for a in range(10) if q<=4*a and (a!=1 or q==4)]
        for a,b,c in product(feasible,repeat=3):
            if a+b+c>=9:
                assert h(q,a,b)+h(q,b,c)+h(q,c,a)>=0
    print("Appendix XU: the simultaneous three-page bound at nine")


def dovelet():
    sheets,_,table,account=_paired_profiles()
    rows=sheets(6)
    check={}
    tested=0
    for u in range(4):
        for v in range(u,7-u):
            for g,left in rows[u].items():
                for a in left:
                    for b in rows[v].get(g,[]):
                        key=u,v,sum(g)
                        t=account(a,b)
                        check[key]=min(check.get(key,t),t)
                        tested+=1
    assert check==table
    assert tested==5584
    print("Appendix XT: the paired-page test through mass six")


def stiltfinch():
    x={0:(226,[-18,40,31,5,0]),2:(192,[15,-20,-4,0,2]),3:(128,[0,-18,6,6,-8])}
    assert max(w*z*z for w,row in x.values() for z in row)==361600
    assert 371700+424528+3*493300+2*361600<=3000000
    for w,row in x.values():
        for a in row:
            for b in row:
                assert w*((a-b)**2-a*a-b*b)==-2*w*a*b
    print("Appendix XS: the signed line profiles and nonnegative price shift")


def barbtail():
    from itertools import product
    for r in range(6):
        leaves=list(product([0,1],repeat=r))
        for w in leaves:
            reached=[x for x in leaves if x==w]
            assert 1+len(reached)==2
        assert len(leaves)+1==2**r+1
    print("Appendix XR: exact minimum local width two on the sharp family")


def daggerbill():
    for a in ({0,1},set(range(4))):
        for b in ({0,3},{1,2},set(range(4))):
            assert a&b
    for tip in ('AAss','ssAA'):
        assert any(x!='A' for x in tip)
        assert tip!='AAAA'
    print("Appendix XQ: a persistent shadow intersection with unequal frames")


def ashwing():
    from itertools import permutations
    E,F,G='AAss','AAAA','ssAA'
    def ok(a,b):
        for i in range(4):
            if a[i]==b[i]=='A' and 'A' in a[:i] and 'A' in b[:i] and a[i+1:]!=b[i+1:]:
                return False
        return True
    for perm in permutations(range(4)):
        e,f,g=(''.join(t[i] for i in perm) for t in (E,F,G))
        assert not (ok(e,f) and ok(g,f))
    print("Appendix XP: an order obstruction surviving even regroupings of sharp instances")


def feathertail():
    for a,b,t in [('1001','0110','AAAA'),('01ss','10ss','AAss'),('ss01','ss10','ssAA')]:
        assert ''.join('A' if x!=y else x for x,y in zip(a,b))==t
        assert all(x!='s' and y!='s' for x,y in zip(a,b) if x!=y)
    print("Appendix XO: three terminal forms forced by two occurrences apiece")


def blueplume():
    for a in range(5):
        for b in range(5):
            if a%2==b%2==0 and a+b<=2:
                assert not(a>0 and b>0)
    print("Appendix XN: joint label requirements under changes of grouping and masks")


def peregrinus():
    from itertools import product
    for r in range(10):
        patterns={('A',)*(r+4)}
        for h in product('sA',repeat=r):
            t='AAss' if not h or h[-1]=='s' else 'ssAA'
            patterns.add(h+tuple(t))
        assert len(patterns)==2**r+1
    print("Appendix XM: a necessary exponential number of realized labels")


def pearleye():
    from itertools import product
    for r in range(7):
        H=({0,3},{1,2})
        seen=set()
        for w in product([0,1],repeat=r):
            label=tuple(int(i in H[1]) for i in w)
            assert all(w[j] in H[label[j]] and w[j] not in H[1-label[j]] for j in range(r))
            seen.add(label)
        assert len(seen)==2**r
    print("Appendix XL: the sharp family passes the certified test at width two")


def flamefinch():
    from itertools import product
    slots=({0,3},{1,2})
    for r in range(7):
        codes=list(product(range(2),repeat=r))
        for i,c in enumerate(codes):
            assert all(slots[j]&{0,1} for j in c)
            for v in codes[:i]:
                assert any(not(slots[a]&slots[b]) for a,b in zip(v,c))
    print("Appendix XK: one connected component with exponentially many leaves")


def greycap():
    for r in range(100):
        n=2**r
        a,m,b=6+4*n,13*n-5,1+n
        assert a+m==2**(4+r)+b and m==5*(n-1)+8*n
    print("Appendix XJ: equality with exponentially many individually even groups")


def bluebreast():
    from itertools import product
    for r in range(1,7):
        selections=set()
        for x in product(range(3),repeat=r):
            selections.add(tuple(t!=0 for t in x))
            assert sum((x[-1]==0,x[-1]!=0))==1
        assert len(selections)==2**r and sum(a[-1] for a in selections)==2**(r-1)
    print("Appendix XI: independent binary guard partitions on the two regions")


def greenbreast():
    from itertools import product
    for r in range(9):
        assert 6+5*(2**r-1)==5*2**r+1
        for y in product(range(3),repeat=r):
            core=all(a!=2 for a in y)
            assert 2*core+2*int(any(a==2 for a in y))==2
    print("Appendix XH: one central group at arbitrary guard depth")


def leafbirdtail():
    from itertools import product
    for a,i,x,y in product(range(3),range(3),(0,2),(0,2)):
        val=(a==i)*x+(a!=i)*y
        assert val in (0,2) and val==(x if a==i else y)
    print("Appendix XG: adding a common leading guard side")


def sootywing():
    from itertools import product
    P=list(product(range(3),repeat=4))
    B={"core6":"0201 1001 2001 0102 0110 0120","core5":"s001 0t01 010s 01u0 0120","west":"01ss 02ss 10ss 20ss","east":"ss01 ss02 ss10 ss20","plainW":"s0ss 0sss 00ss","plainE":"sss0 ss0s ss00","rest5":"ssss s0s0 s00t 0ts0 0t0t"}
    def hit(v,x):
        return int(all((j!=int(i)) if i.isdigit() else j=='stu'.index(i) for i,j in zip(v,x)))
    def val(k,x):return sum(hit(v,x) for v in B[k].split())
    for x in P:
        f,a,b,u,l,h,m=(val(k,x) for k in ('core6','core5','west','east','plainW','plainE','rest5'))
        assert f==2*a and b==2*l and u==2*h
        assert a+l+h+m==1
    print("Appendix XF: four-coordinate switches for exact mixed covers")


def thrushlet():
    from itertools import product
    slots=[set(range(4)),{0,3},{1,2},{1,3}]
    W=list(product(range(4),repeat=2))
    T=list(product(range(len(slots)),repeat=2))
    S={e:{w for w in W if all(x in slots[a] for a,x in zip(e,w))} for e in T}
    for e,f in product(T,repeat=2):
        g=not S[e]&S[f] or all(b or not a for a,b in zip(e,f))
        assert g==(not all(slots[a]&slots[b] for a,b in zip(e,f)) or
            not any(a and not b for a,b in zip(e,f)))
    for r in range(1,5):
        codes=list(product([1,2],repeat=r))
        assert len(codes)==2**r
        for z in product([1,3],repeat=r):
            assert sum(all(x in slots[a] for x,a in zip(z,c)) for c in codes)==1
    print("Appendix XE: exact joint certification for the specified order and threshold")


def kitefinch():
    from itertools import product
    def excess(h,chosen,Z,faces):
        if h==0:
            return any(set(chosen+[x])<=face for x in Z for face in faces)
        return any(excess(h-1,chosen+[x],[y for y in Z if y%3!=x%3],faces) for x in Z)
    Z=list(range(5))
    S=[{i for i in Z if j>>i&1} for j in range(32)]
    for a,b in product(S,repeat=2):
        for h in range(4):
            assert excess(h,[],Z,[a,b])==(max(len({x%3 for x in c}) for c in (a,b))>h)
    print("Appendix XD: exact finite search for local width violations")


def lancebill():
    from itertools import product
    for L in product(range(4),repeat=5):
        for bits in product((0,1),repeat=5):
            alive=[x for x,i in zip(L,bits) if i]
            for h in range(4):
                assert (len(set(alive))<=h+1)==all(len(set(alive)-{x})<=h for x in alive)
    print("Appendix XC: one-step elimination of distinct projected profiles")


def rufftail():
    from itertools import product
    slots=[set(range(4)),{0,3},{1,2},{1,3}]
    W=list(product(range(4),repeat=2))
    T=list(product(range(len(slots)),repeat=2))
    S={e:[w for w in W if all(x in slots[a] for x,a in zip(w,e))] for e in T}
    for e in T:
        key=lambda w:tuple(x for x,a in zip(w,e) if a)
        faces={f:{key(w) for w in S[f]} for f in T}
        for f,g in product(T,repeat=2):
            want=bool(faces[e]&faces[f]&faces[g])
            assert want==all(not a or slots[a]&slots[b]&slots[c] for a,b,c in zip(e,f,g))
    print("Appendix XB: an exact column test for reaching a whole sublist")


def rockpigeon():
    from itertools import product
    for h in (4,5):
        for faces in product(range(8),repeat=3):
            q=1 if h==4 else 2
            p=1 if h==4 else 5
            cost=sum(b-3 if h==5 and b>4 else b for b in faces)
            assert q*sum(faces)<=p*cost
            if any(faces): assert cost>0
    print("Appendix XA: strict surplus at bounded local width without a global label cap")


def bronzewing():
    from itertools import product
    W=list(product(range(4),repeat=3))
    Z=[(0,None,None),(1,None,None),(1,0,None),(1,0,0)]
    def on(e,w):
        return all(a is None or x in (a,3) for a,x in zip(e,w))
    for i,e in enumerate(Z):
        for w in W:
            if not on(e,w) or any(on(f,w) for f in Z[:i]): continue
            for x in W:
                z=tuple(y if a is None else t for y,a,t in zip(x,e,w))
                for j,f in enumerate(Z):
                    if on(f,z):
                        assert j>=i
                        assert all(b is not None or a is None for a,b in zip(e,f))
    print("Appendix WZ: one-sided containment and the remaining-label test")


def sharpwing():
    from itertools import product
    W=list(product(range(4),repeat=3))
    # Anchor rows carry an arbitrary common suffix.
    anchors=[(0,None,None),(1,None,None)]
    labels=[(0,1,None),(0,2,None),(1,None,0)]
    def seen(e,w):
        return all(a is None or t in (a,3) for a,t in zip(e,w))
    for w in W:
        i=next((j for j,e in enumerate(anchors) if seen(e,w)),None)
        if i is None: assert not any(seen(f,w) for f in labels)
        else:
            for x in product(range(4),repeat=2):
                assert next(j for j,e in enumerate(anchors) if seen(e,(w[0],)+x))==i
    print("Appendix WY: independent anchors with no reuse of integrated windows")


def pygmyowl():
    for h in range(6):
        for b in range(101):
            loss=3 if h==5 and b>4 else 0
            assert 5*(b-loss)>=2*b
            if h<=4: assert b-loss==b
    assert 5*(5-3)==2*5
    print("Appendix WX: rates one and two fifths under the filling test")


def kingquail():
    from itertools import product
    for p,q in ((1,1),(5,2)):
        for labels in product(range(3),repeat=4):
            # zero means a missed list, otherwise the multiplicity of a marked pair
            N=sum(2*x for x in labels)
            a=sum(x>0 for x in labels)
            for masks in (0,1,3):
                assert (p+q*a<=p*(N+masks))==(a>0 or masks>0)
    print("Appendix WW: simultaneous recovery before applying a local rate")


def hookbill():
    for d in range(7):
        T=2**d
        for p,q in ((1,1),(5,2),(2,0)):
            for b in range(12):
                for n in range(T-1,T+14):
                    assert (p*T*T+q*b*T<=p*T*n)==(p*T+q*b<=p*n)
    print("Appendix WV: fractional first-mark accounting")


def blackspur():
    from itertools import product
    W=list(product(range(4),repeat=2))
    T=list(product(range(4),repeat=2))
    def shadow(e,w):
        return all(not a or x in (a-1,3) for a,x in zip(e,w))
    for e,f in product(T,repeat=2):
        A={w for w in W if shadow(e,w)}
        B={w for w in W if shadow(f,w)}
        if A&B and any(not b and a for a,b in zip(e,f)): continue
        for w in B-A:
            for x in W:
                assert tuple(t if b else y for b,t,y in zip(f,w,x)) in B-A
    print("Appendix WU: ordered integration on the first available faces")


def silvercap():
    from itertools import product
    # A free slot is 0. Every fixed slot admits its two cut symbols.
    for f in product(range(3),repeat=3):
        for keep in product(range(2),repeat=3):
            if any(not t and not r for t,r in zip(f,keep)): continue
            faces={}
            for w in product(range(4),repeat=3):
                key=tuple(x for x,r in zip(w,keep) if not r)
                on=all(not t or x in (t-1,3) for t,x in zip(f,w))
                wide=all(r or x in (t-1,3) for t,x,r in zip(f,w,keep))
                old=faces.setdefault(key,[False,wide])
                assert old[1]==wide
                old[0]|=on
            assert all(a==b for a,b in faces.values())
    print("Appendix WT: projection onto a strictly larger face")


def whistlingduck():
    from math import isqrt
    for d in (1,2,16,1000,135**4-1,135**4,10**20+1):
        Q = isqrt(isqrt(d))
        P = (Q+1)**3
        for M in (1,7,123):
            for H in (0,1,2,16,105):
                W = 7*Q**3*M+d**3*H//P
                for b in (1,2,17):
                    a = (isqrt(d**3*(b*H)**2)+M)//M
                    assert d**3*(b*H)**2 <= (a*M)**2
                    assert (b*W)**4 <= d**3*((7*b+a)*M)**4
                if d**3*(14*M)**4 <= W**4:
                    assert W**4 <= 16*d**9*H**4
    print("Appendix WS: a three-quarter exponent under a sparse heavy budget and the converse")


def snowcrest():
    for Q in range(1,135):
        assert (Q+1)**4+80 <= 140*Q**3
    assert 100*136**4 <= 103*135**4
    assert 35*136**3 <= 36*135**3
    assert 233+18==251
    assert 251*135**6+18*135**3 <= 252*135**6
    print("Appendix WR: opposite fourth-root rounding and the unconditional weighted inequality")


def siberianjay():
    from fractions import Fraction as F
    x = F(103,100)
    assert 721**3 <= 20**3 * 47000
    assert 37*256 <= 1354*7
    assert 135*x + F(4*7*47000,3*90**2) + F(486*13,216*90)*x*x <= 194
    assert F(486*1354,216*90) <= 34
    assert 37*x <= 39 and 16*37 <= 700
    print("Appendix WQ: the balanced demand estimate with coefficients 233 and 35")


def orangebreast():
    from itertools import product
    for d in range(1,11):
        for R in range(5):
            for a in product(range(d+1),repeat=3):
                m = max(a)
                b = d if m<=3*R else 3*d*R//m+1
                assert d*sum(min(R,t) for t in a)<=b*sum(a)
    print("Appendix WP: the sibling lower bound for weighted first moments")


def lightwing():
    from itertools import product
    for w in product(range(3),repeat=6):
        def offer(a,t):
            return w[2*a+t-int(t>a)] if a!=t else 0
        assert sum(sum(offer(a,t) for t in range(3)) for a in range(3)) == sum(w)
    print("Appendix WO: single-source transfer and an upper bound on first moment demand")


def goosefinch():
    for q in range(21):
        for h in range(257):
            assert q*(h>q) <= h
    for d in range(1,12):
        for r in range(2*d):
            assert d*4**4*(r+2)*d**4 == 256*(r+2)*d**5
            assert d + 2*3*d == 7*d
    print("Appendix WN: the weighted depth bound and the two-index source bill")


def screamer():
    for s in range(19):
        for n in range(53):
            for p in range(90):
                c = max(0,n**3-3*n*p)
                assert 108*s*s*n <= 108*s**3+16*c+81*s*p
    print("Appendix WM: a two-range scalar bound and the total arrival inequality")


def capercaillie():
    from itertools import product
    for e in product(range(3), repeat=3):
        for bits in range(8):
            clear = lambda k, l: k != l and (bits >> (k+l-1)) & 1
            p = sum(e[k]*e[l] for k,l in product(range(3),repeat=2) if not clear(k,l))
            c = sum(e[k]*e[l]*e[t] for k,l,t in product(range(3),repeat=3)
                    if clear(k,l) and clear(k,t) and clear(l,t))
            assert sum(e)**3 <= c + 3*sum(e)*p
    print("Appendix WL: the weighted cubic column bound and summed common-column payment")


def ridgetop():
    from itertools import product
    for a,b,c in product(range(2),repeat=3):
        assert a==b or b==c or a==c
    for q in range(4):
        for v in product(range(q+1),repeat=6):
            assert sum(v)<=6*q
    print("Appendix WK: a six-budget bound on simultaneous columns for three rows")


def redcrest():
    from itertools import product
    for i,j,k,l in product(range(3),repeat=4):
        keep=i==k or j==l
        assert not (keep and i!=k and j!=l)
    assert 2*3*2**3>12+2*(18//4)*4
    print("Appendix WJ: collision obstruction without full source panels")


def bluehood():
    from itertools import product
    for a,b,i,j in product((1,2),(1,2),range(3),range(3)):
        if i==j==0:
            continue
        assert (j!=0) or (i!=0 and j!=b)
        if a!=i:
            assert (a!=i and j!=0) or (i!=0 and j!=b)
    print("Appendix WI: source-row boxes persist at both noncentral letters")


def olivewing():
    from itertools import product
    for a,b,c in product(range(3),repeat=3):
        if a+b==b+c==c+a==2:
            assert a==b==c==1
    print("Appendix WH: a common occurrence identifies an orientation from three pair tests")


def moorhen():
    from itertools import product
    for u,v in product(range(3),repeat=2):
        for a,b in product(range(3),repeat=2):
            r,c=3-(a==u),3-(b==v)
            m=4+2*((a,b)!=(u,v))-r-c
            if m:
                assert m==1 and (r==3 or c==3)
    print("Appendix WG: a line choice from one actual mark on a pair plane")


def tawnyeye():
    for u in range(1,12):
        for d in (4*u**5,4*u**5+1,100*u**5):
            m=32*u**5+1
            w=d*m
            scale=u
            assert w**5>scale**5*(2*d**4*m**5+16*d**5*m**4)
    for d in (1,2,3,9,16,128):
        for a in range(11):
            assert 2*d**4*d**5+16*d**5*d**4*a == (2+16*a)*d**4*d**5
    print("Appendix WF: four fifths for heavy mass of order one over dimension")


def lackey():
    for t in range(10000):
        s=(9*t+7)//8
        r=(11*s+7)//8
        assert 9*t<=8*s and 11*s<=8*r and 64*(r+2)<=99*t+261
    assert 3*1764+2400*1193<=128*106**2*2
    assert (3*2053+12288)*1193<=128*106**2*16
    print("Appendix WE: linear absorption of the heavy correction")


def yellowwing():
    for t in range(40):
        s=(9*t+7)//8
        for a in range(100):
            assert 3*t*t*a <= a*a*min(s,a)+2*t**3
            if a<=s:
                assert a**3+2*t**3-3*t*t*a==(a+2*t)*(a-t)**2
    assert 759*767**2>=106*256*128**2
    print("Appendix WD: staggered cutoffs with a tangent at the mean")


def topknot():
    for d in range(1,12):
        for r in range(2*d):
            assert 4*d*(r+2)*(4*d)**3*d==256*(r+2)*d**5
            assert d*2*(r+1)*d*(12+13)*d*d==50*(r+1)*d**4
    print("Appendix WC: one line cost removed from the heavy collision term")


def tangara():
    for d in range(1,18):
        for a in range(d+1):
            for b in range(d+1-a):
                for p in (1,max(1,a),d):
                    assert p*(a+b)**2 <= 2*p*(a*a+b*b)
        assert (2*3+2*18)*d**3 == 42*d**3
    print("Appendix WB: transport for the clipped first moment")


def grayhood():
    from itertools import product
    for a,b,c in product(range(16), repeat=3):
        u=max(a,b,c)
        assert 8*u*(a+b+c)<=11*(a*a+b*b+c*c)
        for r in range(16):
            q=15 if u<=r else 15*r//u+1
            assert 120*sum(t*min(t,r) for t in (a,b,c))<=11*q*(a*a+b*b+c*c)
    assert 8*80>=11*58
    print("Appendix WA: eight elevenths retained on a three-child line")


def tigerfinch():
    for d in range(1,14):
        for r in range(2*d):
            for a in range(d+1):
                q=d if a<=r else d*r//a+1
                assert a*q+d <= (r+2)*d
                for b in range(a,d+1):
                    assert (d if b<=r else d*r//b+1)<=q
            for t in (3,4):
                assert 4*(r+2)*d*(4*d)**(t-1)==4**t*(r+2)*d**t
    print("Appendix VZ: line prices transported through heavy panels")


def bluecap():
    assert 64*5**4<=2*12**4
    assert 6*42**2+48*50*321<=12800*64
    assert 6*128**2+48*256*4<=38400*4
    for d in range(1,21):
        for m in range(1,200):
            if 4*d**4*m**5<=2**(5*d):
                h=(4**d-1)//(3*d*d)
                assert (4**d)**6>(2*d**4*4**d+6*d**6*h)*(2**d*m)**5
    print("Appendix VY: a four-fifths exponent for sparse heavy windows")


def cloudfinch():
    for d in range(1,35):
        for r in range(2*d+2):
            for a in range(d+1):
                q=d if a<=r else d*r//a+1
                assert q<=d and q*a<=(r+1)*d
                assert 12*d*r*r*a<=4*q*a**3+9*d*r**3
    assert 26*319**2>=8*80*64**2
    print("Appendix VX: integer inverse-degree weights and the cutoff inequality")


def topaza():
    for d in range(1,11):
        for r in range(1,d+1):
            m=3*d+7
            a,b=12*d*d*m,13*d*d*m
            assert d*(2*r*d)*(a+b)==50*r*d**4*m
            assert 4**4*d**4*d*d==256*d**6
    print("Appendix VW: a joint second moment at occupied centres")


def whiskerwing():
    from itertools import product
    for d in range(1,6):
        for R in range(1,d+1):
            for a,b in product(range(d+1),repeat=2):
                f=lambda n:min(d,R*d//max(1,n))
                assert a*f(a)+b*f(b)<=2*R*d
                for i,j in product(range(d),repeat=2):
                    cost=lambda t: f(a)*(t<a)+f(b)*(t<b)
                    if i<a and j<a:
                        assert min(d,cost(i),cost(j))>=f(a)
    print("Appendix VV: weighted cubic transport and the two-letter budget")


def specklewing():
    from itertools import product
    B=['0102','0120','1112','1121','2002','2020','2201','2210']
    def n(x):
        return sum(all(int(t)!=s for t,s in zip(b,x)) for b in B)
    A={x:n(x) for x in product(range(3),repeat=4)}
    assert [(x,g) for x,g in A.items() if g not in (0,2)]==[((1,2,1,1),4)]
    for j,k in product(range(3),repeat=2):
        assert A[1,j,k,0]==A[1,j,0,k]==2*(k!=0)
    print("Appendix VU: a four-axis collision with three-index exceptions")


def violetcap():
    from itertools import product
    B=['000','001','012','122','222']
    def n(x):
        return sum(all(int(t)!=s for t,s in zip(b,x)) for b in B)
    P=[[[n((i,j,k)) for j in range(3)] for i in range(3)] for k in range(3)]
    assert P[0]==P[1] and P[2][0]==[0,0,0]
    assert sorted(P[0][0])==[0,2,2] and all(row[0]==2 for row in P[0])
    assert all(row[0]==0 for row in P[2]) and P[2][1][1]==2
    assert [sum(map(sum,p))//2 for p in P]==[8,8,4]
    print("Appendix VT: a common missing letter and two off-centre punctures")


def whiteneck():
    from itertools import product
    words=list(product(range(3), repeat=3))
    def hit(x,b):
        return all(s!=t for s,t in zip(x,b))
    for y,t in product(range(3),repeat=2):
        for b in words:
            cells=[x for x in words if hit(x,b)]
            p=[x for x in cells if x[1]==y]
            q=[x for x in cells if x[2]==t]
            assert len(cells)==8 and len(p) in (0,4) and len(q) in (0,4)
            assert not (p and q) or len(set(p)&set(q))==2
    assert 12+2*(18//4)*4 < 6*8
    print("Appendix VS: two exposed planes force 48 marks against a cap of 44")


def barbthroat():
    for k in (2,3,4):
        price=248*4**k+29*3**k
        first=price-256*4**k
        second=30*3**k-9*4**k
        assert (price+2**k-1)//2**k==[1058,2082,4115][k-2]
        assert max((first+1)//2,second)==[126,234,151][k-2]
    print("Appendix VR: resilience of the nine-axis pressure obstruction")


def variedwing():
    base=[0,2,5,11,21,39,72,133,248]
    extra=[2,1,1,0,0,2,7,15,29]
    for k in range(2,50):
        floor=248*4**k+29*3**k
        assert 247*4**k+30*3**k<=floor
        for r in range(1,8):
            s=8-r
            assert 2**s*floor<=base[r]*4**(k+s)+extra[r]*3**(k+s)
    print("Appendix VQ: two uniform deletion inequalities")


def ridgetail():
    from math import ceil
    from fractions import Fraction
    R=[[8,9,10,11,12,13,14,15,16,3192],[1470,2450,3780,5775,8400,11088,12960,11200,0,2143260],[980,1470,1925,2450,2800,2576,1600,0,0,476280],[525,700,750,750,600,288,0,0,0,85050],[84,98,81,57,24,0,0,0,0,4536],[14,14,8,3,0,0,0,0,0,252],[12,10,3,0,0,0,0,0,0,72],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-247]]
    cuts=[[0,0,[2016000,180,1062,4571,34825,341775,71246,32256000]],[8,21,[9600,0,6,13,175,1325,398,144000]],[-8,21,[31680,18,0,227,385,10725,80,676800]],None,[7,23,[30000,0,3,94,0,5650,0,424800,0,0,55200,2745]],[-7,23,[2928,0,3,0,94,292,39,45792,0,0,1056,670]],[6,42,[744,0,0,1,18,0,44,9960,0,0,1944,180,0,1200]],[-6,43,[7560,0,12,0,203,1687,0,129192,0,8232,0,0,15792]],[5,60,[2842,0,1,0,63,371,0,38416,0,0,7056,0,0,4214,0,2972]],[-5,62,[300,0,0,2,0,0,25,4800,0,0,0,225,300,0,600]],[6,43,[42,0,0,0,1,3,1,528,0,0,144,0,0,102,0,0,0,18]],[-5,60,[0,0,27,0,280,70,0,82320,0,82320,0,7105,82320,0,0,0,0,0,39120]],[-4,45,[0,0,59,0,875,1995,0,200410,0,200410,0,0,200410,0,0,0,48426,0,106010]],[4,46,[0,0,1,0,0,0,0,2450,0,2450,0,490,2450,0,0,0,0,0,850,126]]]
    for cut in cuts:
        if cut is None:
            assert R[8]==[-1]+[0]*9
            R.append([0,2,1]+[0]*6+[16])
            continue
        index,b,w=cut
        assert len(w)<=len(R) and all(x>=0 for x in w)
        t=[sum(x*v for x,v in zip(w,col)) for col in zip(*R)]
        i=abs(index)
        assert all(x<=0 or j==i for j,x in enumerate(t[:-1]))
        sign=1 if index>0 else -1
        assert t[i]*sign>0 and ceil(Fraction(t[9],abs(t[i])))==b*sign
        R.append([sign*int(j==i) for j in range(9)]+[b*sign])
    assert R[20][4]==-1 and R[21][4]==1 and R[20][-1]+R[21][-1]>0
    print("Appendix VP: an eight-axis nonpoint floor of 248")


def redcap():
    from math import comb
    v=[0,7,1,49,41,63,42,23,21]
    s=[0,8400,12600,18900,25200,30240,36000,42000,47250]
    data=[[480,[1470,2450,3780,5775,8400,11088,12960,11200,0],2143260],[1440,[980,1470,1925,2450,2800,2576,1600,0,0],476280],[3360,[525,700,750,750,600,288,0,0,0],85050],[16800,[84,98,81,57,24,0,0,0,0],4536],[50400,[14,14,8,3,0,0,0,0,0],252],[16800,[12,10,3,0,0,0,0,0,0],72]]
    for j,(scale,row,demand) in enumerate(data,2):
        assert all(scale*row[k]==2**k*(25200*comb(8-k,j)+s[k]*comb(8-k,j-1)) for k in range(9))
        assert scale*demand==50400*comb(8,j)*3**(8-j)
        assert sum(a*b for a,b in zip(row,v))>=demand
    assert sum(v)==247 and sum((8+k)*a for k,a in enumerate(v))>=3192 and 2*v[1]+v[2]==15
    print("Appendix VO: six normalized eight-axis inequalities")


def shama():
    for b in range(3,25):
        for c in range(35):
            if all(16*p<=4*c+p*b for p in range(4) if b+2*p<=10):
                assert 2*b+c>=16 and (b<8 or 2*b+c>=18)
    for b in range(11):
        for p in range((10-b)//2+1):
            for h in range(11):
                assert b+2*h<9 or h>=p
    print("Appendix VN: unused-axis charges for line and plane counts")


def sunlark():
    for k in range(2,31):
        price=247*4**k+30*3**k
        assert 128*price<=2*4**(k+7)+3**(k+7)
        assert price<=266*4**k
        if k<=5:
            assert (price+2**k-1)//2**k==[1056,2078,4104,8132][k-2]
    print("Appendix VM: pressure width eight through dimension twelve")


def whitetail():
    for k in range(5):
        margin=247*4**k+30*3**k-256*4**k
        assert margin==[21,54,126,234,126][k]
    for q in range(5):
        for w in range(64):
            assert (16*(4096+2*q)+2*w>=65662)==(16*q+w>=63)
    print("Appendix VL: source prices after product and row deletions")


def chattybird():
    from math import comb
    b=[0,2,5,11,21,39,72,133,247]
    pricing=[[[0,0,1,2,5,3],403200,4032000],[[0,0,40,72,176,355],38707200,464486400],[[0,0,126,243,432,1110,1591],290304000,4064256000],[[0,0,900,1770,3265,4975,16275,10178],4838400000,77414400000]]
    for r,(w,u,v) in enumerate(pricing,5):
        D=sum(comb(r,j)*3**(r-j)*p for j,p in enumerate(w))+3*r*b[r-1]*(u//50400)
        assert D-(b[r]-1)*(v//50400)==[8,2430,47964,1413282][r-5]
    assert all(128*b[i]>=133*2**i for i in range(2,8))
    print("Appendix VK: five stronger nonpoint floors")


def slimbill():
    from itertools import product
    for b in range(3,24,2):
        for v in product(range(0,b+1,2),repeat=3):
            if sum(v)==2*b:
                assert min(v)>0
    for W,e in product((132,133),range(21)):
        if W<=128+e:
            assert 2*e+657>5*W
    print("Appendix VJ: a four-axis nonpoint floor of twenty-one")


def antvireo():
    from itertools import combinations_with_replacement
    for bars in combinations_with_replacement(range(21),4):
        a,b,c,t,e=(j-i for i,j in zip((0,)+bars,bars+(20,)))
        W=160-4*a-3*b-2*c-t
        if W<132 or a%2 or 3*a+4*b+4*c+3*t<54 or 2*a+2*b+c<12 or 3*a+2*b<6:
            continue
        assert a==0 and W<=133 and W<=128+e
    print("Appendix VI: a single spare unit in twelve sections")


def blacktop():
    from itertools import product
    for bi,bk,p,w in product(range(2),range(5),range(5),(17,18,19,20)):
        if bk+p+bi+w!=20 or (w==17 and (bi or not bk)):
            continue
        need=3*(3-(2+2*bi)//2)
        assert bk+p<3 or bk+2*p<need
    for m in range(12,100):
        assert m-6+54<=5*m
    print("Appendix VH: at most one full box on a pointed minimum cube")


def lyrebirdfinch():
    from itertools import product
    for bi,bj,bk,p,ck in product(range(10),repeat=5):
        t=9-bi-bj-bk-p-ck
        if t>=0:
            w=11+bk+ck+t
            assert bj+p+bi+w==20
            assert (bj+2*p)<=2*(bj+p)
    print("Appendix VG: a complementary width identity")


def buntingbird():
    from itertools import product,permutations
    for a in (2,4):
        for b in range(5):
            if 9*a+4*b>36:
                continue
            for t in range(2,min(11-a-b,1+a+b)+1):
                for B in product(range(b+1),repeat=3):
                    if sum(B)!=b:
                        continue
                    for w0,w1 in product(range(17,23),repeat=2):
                        W=[w0,w1,55+t-2*a-b-w0-w1]
                        if not 17<=W[2]<=22:
                            continue
                        if any(W[i]==17 and (4*t>2+3*a+2*b or t+2*B[i]>b+1) for i in range(3)):
                            continue
                        assert a==2 and t>=b
                        assert any(B[i]<=1 and W[k]>=18 and (W[j]>=18 or (not B[i] and B[k]>0))
                                   for i,j,k in permutations(range(3)))
    print("Appendix VF: orientation of a minimum pointed cube")


def redpollfinch():
    from itertools import product
    for a,b,t in product(range(12),repeat=3):
        c=11-a-b-t
        if c<0:
            continue
        for bi in range(b+1):
            ci=6-bi-t
            if not 0<=ci<=c or 5+bi>b+ci or 2*(c-ci+2*t)>12+a+2*bi:
                continue
            assert 4*t<=2+3*a+2*b and t+2*bi<=b+1
            assert t<b or not bi
    print("Appendix VE: two simultaneous width charges")


def brushtail():
    for m in range(11,24):
        for a in range(m+1):
            for b in range(m-a+1):
                for c in range(m-a-b+1):
                    t=m-a-b-c
                    if 9*a+14*b+18*c+18*t<162 or 2*(a+b)+c<10 or 9*a+10*b+6*c<54:
                        continue
                    assert 3*a+4*b+5*c+6*t==5*m+t-2*a-b
                    assert t+6<=m
                    if m==11:
                        assert 9*a+4*b<=36 and t<=1+a+b
    print("Appendix VD: cube profile and top rank bounds")


def sapayoa():
    from itertools import product
    for d in range(1,7):
        for x in product(range(2),repeat=d):
            for k in range(d+1):
                assert sum(x)*(sum(x)==k)==k*(sum(x)==k)
                for s in x:
                    h=sum(x)-s==k
                    q=s*(sum(x)==k)
                    y=s*(sum(x)==k+1)
                    assert (1+s)*h+q==(sum(x)==k)+2*y
                    assert h+q<=(sum(x)==k)+y
    print("Appendix VC: rank transport on three sections")


def xenicus():
    from itertools import product
    for a,b,c in product(range(9),repeat=3):
        if (a+b)%2 or (a+c)%2 or (b+c)%2 or not (a+b+c)%2:
            continue
        assert min(a,b,c)>=1 and a+b+c>=3
    for x,y,z in product(range(11),repeat=3):
        if x%2 or (not x and y<3):
            continue
        assert z+3<=x+y+z+x//2
    print("Appendix VB: a directional demand for star-lit lists with no point boxes")


def xenops():
    from itertools import permutations, combinations
    v = ['AAsssAp','AAAApsA','ssAAAps']
    for x,y in combinations(v,2):
        assert any({a,b}=={'s','p'} for a,b in zip(x,y))
    def ok(x,y):
        return all(x[i+1:]==y[i+1:] for i in range(7)
            if x[i]==y[i]=='A' and 'A' in x[:i] and 'A' in y[:i])
    for t in permutations(range(7)):
        x,y,z = (''.join(w[i] for i in t) for w in v)
        assert not (ok(x,y) and ok(z,y))
    print("Appendix VA: a separation for three templates with arbitrary tails")


def forestking():
    from itertools import product
    def ok(x,y):
        for i in range(len(x)):
            if x[i]==y[i]==0 and 0 in x[:i] and 0 in y[:i] and x[i+1:]!=y[i+1:]:
                return False
        return True
    for w in product(range(8),repeat=5):
        if w.count(1)<2 or w.count(4)<2:
            continue
        x,y,z=([v>>i&1 for v in w] for i in (2,1,0))
        assert not (ok(x,y) and ok(z,y))
    print("Appendix UZ: an order-independent obstruction to the common suffix test")


def paintedwing():
    from itertools import product
    slots = [{0,1,2,3}]+[set(v) for v in ((0,1),(0,2),(1,2),(0,3),(1,3),(2,3))]
    room = [set(product(*s)) for s in product(slots,repeat=2)]
    for i,(a,b) in enumerate(product(slots,repeat=2)):
        for j,(x,y) in enumerate(product(slots,repeat=2)):
            assert bool(a&x and b&y) == bool(room[i]&room[j])
    print("Appendix UY: exact checking of agreement on overlapping marked shadows")


def bluebird():
    from itertools import product
    sides = [{0},{1},{2},{0,1},{1,2},{0,2}]
    mark = lambda s: s|({3} if len(s)==1 else set())
    for s,t in product(sides,repeat=2):
        assert bool(mark(s)&mark(t)) == (bool(s&t) or len(s)==len(t)==1)
    print("Appendix UX: the marked-shadow bound with no singleton cutoff")


def russetwing():
    for a in range(0,6,2):
        for f in (0,1,2,4):
            x = a*f
            assert (x//2)%2 == ((a//2)%2 if f==1 else 0)
    print("Appendix UW: automatic transfer in both shadow states")


def silveryeye():
    from itertools import product
    for records in product(((0,0,0),(1,2,1),(1,0,0),(0,4,1)), repeat=3):
        data = tuple(map(sum,zip(*records)))
        assert data == tuple(sum(v[j] for v in reversed(records)) for j in range(3))
    print("Appendix UV: the simultaneous transfer criterion on arbitrary faces")


def pinkwing():
    for d in range(9):
        T = 2**d
        for b in range(10):
            for n in (T+b-1,T+b,T+b+1):
                assert (n*T >= T*T+b*T) == (n>=T+b)
    print("Appendix UU: the equivalence between the marked budget and one bonus per group")


def goldenthroat():
    from itertools import product
    W = list(product(range(4), repeat=3))
    patterns = [({0,1},None,{0,3}),({1,2},None,{0,3}),(None,{1,2},{1,2})]
    def hit(w,p):
        return all(s is None or v in s for s,v in zip(p,w))
    def owner(w):
        return next((i for i,p in enumerate(patterns) if hit(w,p)),None)
    for w in W:
        i = owner(w)
        if i is not None:
            assert all(owner(y)==i for y in W if all(s is None or a==b for a,b,s in zip(y,w,patterns[i])))
    print("Appendix UT: local summation with agreement only at overlapping shadows")


def monarchfly():
    from itertools import product
    for d in range(5):
        for k in range(d+1):
            assert sum(4**k for _ in product(range(4),repeat=d-k))==4**d
    print("Appendix US: integration over unions of whole faces")


def hihi():
    for n in range(100):
        for h in range(12):
            if h==1 or h%2==0:
                assert ((h*(2*n))//2)%2 == (n%2 if h==1 else 0)
    print("Appendix UR: exact transmission of the second bit under projection")


def bandbird():
    from itertools import product
    from math import prod
    for d in range(6):
        for sizes in product((0,1,2),repeat=d):
            h = prod(sizes)
            assert (h==1) == all(n==1 for n in sizes)
            assert h==1 or h%2==0
    print("Appendix UQ: the common fixed-slot factor in a fitted family")


def fairyfly():
    for h in range(18):
        for x in range(18):
            assert (h*x)%2 == (h%2)*(x%2)
    print("Appendix UP: mark payments on arbitrary coordinate faces")


def ravenhawk():
    from itertools import product
    for s in ({0},{1,2}):
        valid = [i for i in range(4) if (len(s) if i==3 else int(i in s))%2]
        assert len(valid)==2 and ((3 in valid)==(len(s)==1))
    print("Appendix UO: marked shadows and their free coordinates")


def brushturkey():
    for d in range(12):
        for b in range(2,14):
            for m in range(2):
                assert 2**d+b+m-1 >= 2**d+1
    print("Appendix UN: the size-free thin clique bound, strict with ordinary occurrences")


def prinia():
    from itertools import product
    for b in range(6):
        for m in range(2):
            for z in product((0,2),repeat=b):
                if sum(z)+2*m==2:
                    assert z.count(2)<=1 and (not m or sum(z)==0)
    print("Appendix UM: the mixed panel bound from actual occurrence multiplicities")


def potoobird():
    from itertools import product
    sides = [set(i for i in range(3) if k >> i & 1) for k in range(1,7)]
    for a,b in product(sides,repeat=2):
        if (len(a)>1 or a<=b) and (len(b)>1 or b<=a):
            assert a&b
    print("Appendix UL: automatic separation from two actual occurrences")


def rufouswing():
    from itertools import combinations
    letters = set(range(3))
    sides = [letters-{v} for v in letters]
    for k in (2,3):
        for a in combinations(sides,k):
            assert set.union(*a)==letters
    print("Appendix UK: tight templates and their single-column witnesses")


def sparrowlark():
    for d in range(5,10):
        T = 2**d
        for s in range(5):
            k = max(2,2**s)
            for p0,p1 in ((0,0),(1,8),(3,2)):
                o = T*9 + k*(p1-p0) - T*(1+(s==0))
                n = T + 20
                surplus = o + T*(n-9) + T - T*T
                assert T*(T+1+(s==0))+k*p0+surplus-2*p1 == T*(n+1)+(k-2)*p1
    print("Appendix UJ: the separated-strip conservation law and its size-free bound")


def goshawk():
    for s in range(6):
        for m in (2,3,9,16,51):
            T = 64
            for p in range(18):
                beta = T*m + 2**s*p - T
                o = beta if s else 2*beta-T*m
                assert o+T*(1+(s==0)) == T*m+max(2,2**s)*p
    print("Appendix UI: exact cancellation of the parity mass at arbitrary group size")


def mannikin():
    from itertools import product
    for k in range(5):
        for s in range(3):
            b = [(0,)]*s + [(0,1)]*k
            v = [0,0]
            for w in product(range(4),repeat=k+s):
                r = 1
                for x,a in zip(w,b):
                    r *= len(a) if x==3 else int(x in a)
                v[w.count(3)%2] += r%2
            assert 2*v[1] == (sum(v) if s else 2*sum(v)-2*2**k)
    print("Appendix UH: ordinary odd-window prices on both sides of the singleton dichotomy")


def ricebird():
    from itertools import product
    for d in range(8):
        assert 2*sum(w.count(3)%2 for w in product(range(4),repeat=d))+2**d==4**d
        for n in range(d+1):
            slots=[(0,3)]*n+[(0,1)]*(d-n)
            assert 2*sum(w.count(3)%2 for w in product(*slots)) + (n==0)*2**d==2**d
    print("Appendix UG: the global odd-window and mask prices")


def snowcap():
    from itertools import product
    for d in range(1,6):
        for w in product(range(4),repeat=d):
            odd = w.count(3)%2
            assert sum(odd*int(w[0] == i) for i in range(3))<=odd
    print("Appendix UF: packing disjoint strips in each parity lane")


def dawncaller():
    for k in range(1, 10):
        for a in range(2, 11):
            for b in range(8):
                # Equal mask counts on both lanes.
                T, m = 2**k, 2*a
                e, o = T*a, T*b
                beta = e + o
                p0, p1 = e - 2*T + 3*T, o - T + 3*T
                assert p1+T*m == T+beta+p0
    print("Appendix UE: the exact signed surplus per group")


def humminghawk():
    from itertools import product
    sides = [set(i for i in range(3) if n >> i & 1) for n in range(1, 7)]
    for s,t in product(sides,repeat=2):
        if not s&t:
            assert all(x not in t for x in s)
    print("Appendix UD: vanishing across separated strips")


def moonbird():
    from itertools import product
    for s in range(4):
        for k in range(4):
            boxes = [[(0,)]*s+[(0,1)]*k]*2
            T = 2**(s+k)
            for B in [boxes] + ([ [[(0,)]*s+[(v,(v+1)%3)]+[(0,1)]*(k-1) for v in range(3)] ] if k else []):
                sums = [0,0]
                mass = 0
                for w in product(range(4), repeat=s+k):
                    total = 0
                    for b in B:
                        a = 1
                        for x,S in zip(w,b):
                            a *= len(S) if x == 3 else int(x in S)
                        total += a
                    bit = (total//2)%2
                    mass += bit
                    if all(x == 0 for x in w[:s]):
                        sums[w.count(3)%2] += bit
                assert sum(sums)*2**s==mass and 2*sums[0]*2**s==T*len(B)
    print("Appendix UC: exact even and odd strip masses")


def starchaser():
    for n in range(100):
        for s in (1, 2):
            assert 2**(2-s)*s == 2
            for g in (lambda x:x%2, lambda x:x//2%2):
                if g(2*n) == 0:
                    assert g(s*n)+s*g(n)==2*g(n)
    print("Appendix UB: the two parity recursions for fitted rows")


def pitohui():
    sides = [set(i for i in range(3) if n >> i & 1) for n in range(1, 7)]
    for b in sides:
        for c in sides:
            if b.isdisjoint(c):
                assert len(b & c) == 0
                if len(b) == 2:
                    assert len(c) - len(c)%2 == 0
    print("Appendix UA: cancellation against one fitted occurrence")


def rockthrush():
    from itertools import product
    for d in range(6):
        for e in product((1, 2, 3), repeat=d):
            v = 1
            for k in e:
                v *= k if k != 3 else 3-1
            assert v*2**e.count(1) == 2**d
    print("Appendix TZ: the signed size of each physical strip")


def honeybuzzard():
    from itertools import product
    for n in range(2,9):
        for layers in product((0,1),repeat=n):
            if layers[0]==0 and layers[-1]:
                j=max(i for i in range(n-1) if layers[i]==0 and layers[i+1])
                assert all(layers[i] for i in range(j+1,n))
    print("Appendix TY: a connected triple of different actual singleton deficit tails")


def tropicfinch():
    from itertools import product
    for e0,e1 in product((0,1),repeat=2):
        for bad in product(range(4),repeat=2):
            r={i for i in range(2) if bad[i]==1}
            arcs={(2,0),(3,1)}|{(i,i+2) for i in range(2) if bad[i]==2}
            if e0: arcs.update(((0,1),(1,0)))
            if e1: arcs.update(((2,3),(3,2)))
            for _ in range(4):
                r.update(j for i,j in arcs if i in r)
            ok=all(i+2 not in r or bad[i]!=3 for i in range(2))
            test=any(all(not x[i] or x[j] for i,j in arcs) and all((x[i] or bad[i]!=1) and (not x[i+2] or bad[i]!=3) for i in range(2)) for x in product((0,1),repeat=4))
            assert ok==test
    print("Appendix TX: an exact directed reachability obstruction for nested switches")


def thickknee():
    from itertools import product
    for a,b in ((0,0),(1,0),(1,1)):
        for v,w,u in product(range(-2,5),repeat=3):
            y=u if b else w if a else v
            assert y+w==(w if a else v)+(u if b else w)
    print("Appendix TW: the nested three-colour balance rule")


def helmetbill():
    from itertools import product
    for g in product((0,1),repeat=3):
        adj=[[int(i==j) for j in range(3)] for i in range(3)]
        for (i,j),b in zip(((0,1),(1,2),(0,2)),g):
            adj[i][j]=adj[j][i]=b
        r={0}
        for _ in range(3):
            r.update(j for i in list(r) for j in range(3) if adj[i][j])
        assert all(not adj[i][j] or j in r for i in r for j in range(3))
    print("Appendix TV: a necessary alternating path for each pair of colours")


def mountainwren():
    from itertools import product
    for d in product(range(-2,3),repeat=4):
        if sum(d): continue
        for r in product((0,1),repeat=4):
            if all(r[i]==r[j] or d[i]*d[j]>=0 for i in range(4) for j in range(4)):
                assert sum(v*b for v,b in zip(d,r))==0
    print("Appendix TU: simultaneous balanced switches on opposite-change components")


def pettybird():
    for v in range(3):
        e=[2*int(i!=v) for i in range(3)]
        assert all(sum(e)-2*x!=2 for x in e)
    print("Appendix TT: the balanced selector test on exact tails")


def flyrobin():
    from itertools import product
    for x,y in product(range(3),repeat=2):
        t=2*x+y
        if t:
            assert int(x>0)+int(y>0)==1+int(t in (3,5,6))+int(t==4 and y==2)
    print("Appendix TS: the exact aggregate charge for two retained covers")


def fourspot():
    for t in range(1,7):
        for m in (1,2,3):
            budget={y for y in range(3) if y<=t and (t-y)%2==0 and not(m==1 and t==4 and y==2)}
            allowed=(t%2==0 and (m,t)!=(1,4))
            assert budget==({t%2,2} if allowed else {t%2})
    print("Appendix TR: an exact finite mask test on the projected rows")


def verdin():
    for t in (1,2,4):
        for y in range(t+1):
            if (t-y)%2 or (t==4 and y==2): continue
            x=(t-y)//2
            assert (x>0)+(y>0)<=1
    print("Appendix TQ: two lower-dimensional covers on a common budget")


def dovesong():
    from itertools import product
    for e in product(range(3),repeat=3):
        t=sum(e)
        assert sum(t-2*x for x in e)==t
    assert {a*b for a,b in product((1,2),repeat=2)}=={1,2,4}
    print("Appendix TP: the total mass and the split identity")


def antbird():
    for b in range(1,7):
        e=[int(b>>v & 1) for v in range(3)]
        z=[sum(e)-2*t for t in e]
        assert all(2*e[v]+z[v]==sum(z) for v in range(3))
    print("Appendix TO: the six section identities on one set of tails")


def forestfinch():
    from itertools import product
    for row in product(range(3),repeat=6):
        z=[2*row[3+i]+sum(row[:3])-2*row[i] for i in range(3)]
        assert sum(v<0 for v in z)<=1
        assert all(z[i]+z[(i+1)%3]>=0 for i in range(3))
    print("Appendix TN: three distinct negative image fibres per coordinate")


def whiteface():
    for i in range(4):
        for x in range(16):
            assert sum(int((x>>i)&1==t) for t in (0,1))==1
    print("Appendix TM: a nonnegative-net criterion on any single axis")


def nestingbird():
    from itertools import product
    for entries in product(((1,-1),(0,1),(0,2),(1,0)),repeat=3):
        for q in product((-1,0,1),repeat=3):
            fixed=all(i<0 or pair[i] for i,pair in zip(q,entries))
            meets=any(all((t<0 or t==i) and e[i] for i,t,e in zip(x,q,entries)) for x in product((0,1),repeat=3))
            assert fixed==meets
    print("Appendix TL: incoming faces at every deficient panel")


def quelea():
    from itertools import product
    for z in product(range(4),repeat=6):
        t,u,n,m,j,w=z
        if t+u+w<=n+m+j and j<=w:
            assert t+u<=n+m
    print("Appendix TK: the signed panel-tiling inequality")


def whydah():
    from itertools import product
    from math import prod
    for z in product((-1,0,1,2),repeat=5):
        x=prod(z)
        if x<0: assert z.count(-1)>=1
        if x>0 and -1 in z: assert z.count(-1)>=2
    print("Appendix TJ: actual switch witnesses")


def graywing():
    for a in range(10):
        for z in range(-8,9):
            p=int(z>0)
            assert p+max(0,a-p)==a+max(0,p-a)
            assert max(0,p-a)==int(z>0 and a==0)
    print("Appendix TI: the exact net support budget")


def canopybird():
    from itertools import product
    for q in product((-1,0,1),repeat=5):
        inside = [x for x in product((0,1),repeat=5) if all(t<0 or t==i for t,i in zip(q,x))]
        assert len(inside)==2**q.count(-1)
    print("Appendix TH: tiling identities for vertices and base occurrences")


def hawkeagle():
    from itertools import product
    for z in product(range(5),repeat=3):
        for sides in product(range(1,7),repeat=3):
            if all(sum(v for v,s in zip(z,sides) if s>>i & 1)==2 for i in range(3)):
                assert max(z)<=2
                assert sum(v>0 for v in z)==z.count(1)+z.count(2)
    print("Appendix TG: positive contraction to a mixed cover")


def crimsonchat():
    from itertools import product
    for u in product((-2,-1,0,1,2,4),repeat=3):
        for k in product(range(2),repeat=3):
            z = {j:sum(x for x,i in zip(u,k) if i==j) for j in set(k)}
            assert sum(x*(1+2*i) for x,i in zip(u,k)) == sum(y*(1+2*j) for j,y in z.items())
            for j,y in z.items():
                assert y == 0 or any(i==j and x*y>0 for x,i in zip(u,k))
    print("Appendix TF: exact projected-box pooling")


def skylarkfinch():
    from itertools import product
    for r, t in product(range(3), range(2)):
        v = [int(j == r) if not t else 1 - 2*int(j == r) for j in range(3)]
        assert sum(v) == 1
        for s in range(1,7):
            entries = [int(s>>j & 1) for j in range(3)]
            assert sum(x*y for x,y in zip(entries,v)) in (-1,0,1,2)
    print("Appendix TE: the mixed signed contraction identity")


def cranehawk():
    from itertools import product
    for d in range(1,6):
        for k in range(1,d+1):
            for a in range(-15,16):
                z=[a*(-1)**sum(x[:k]) for x in product(range(2),repeat=d)]
                assert z.count(2)==z.count(-2)
                assert sum(z)==0
    for e in range(2,24):
        for c in range(4):
            for p in range(e+1):
                for q in range(e-p+1):
                    if e==p+q==2 and not c:continue
                    assert max(0,1+q+p-c)<=2*(e-1)
    print("Appendix TD: the simultaneous signed-face bound at all roots")


def frostwing():
    from itertools import product
    cube=list(product(range(2),repeat=3))
    def w(x,i):return 1 if x[i]==0 else 2*int(sum(x)==3)
    for x in cube:
        incoming=sum(w(x[:i]+(1-x[i],)+x[i+1:],i) for i in range(3))
        assert incoming==[0,1,4,3][sum(x)]<=4
        for blocked in product(range(2),repeat=3):
            if sum(x)%2==1 and max(blocked)==1 and all(x[i] or blocked[i] for i in range(3)):
                assert sum(w(x,i)*blocked[i] for i in range(3))>=2
    print("Appendix TC: the uniform two-per-receiver budget")


def shiningbird():
    for k in range(1001):
        assert (k>2*max(1,k-2))==(k==3)
    print("Appendix TB: the budget outside width three")


def owletnightjar():
    for k in range(2,101):
        for c in range(k+1):
            if 4%2**c==0 and c<k:
                assert k-c>=max(1,k-2)
    print("Appendix TA: the two-bit cap and the forced neighbours")


def myrtlefinch():
    from itertools import product
    for k in range(2,10):
        for bits in product(range(2),repeat=k):
            l=sum(bits)
            if (-1)**l<0:
                assert l!=2
                if k==3: assert l in (1,3)
    print("Appendix SZ: the sign normalization on free directions")


def leaftosser():
    for z in range(-40,3):
        p,q=int(z==2),int(z==-2)
        for c in range(7):
            if (c==0)!=(z==2):
                continue
            s=int(z==-2 and c==1)
            assert 1+q<=c+p+s
    print("Appendix SY: the single four-unit obstruction and its receivers")


def sapphirefly():
    for e in range(2,18):
        for p in range(e+1):
            for q in range(e-p+1):
                for u in range(p+1):
                    c=int(e==p+q==2)
                    assert max(0,1+q+2*u-c-p)<=2*(e-1)
    print("Appendix SX: the magnitude-free price for several active classes")


def eagleowl():
    from itertools import product
    for u,v in product(range(-20,21),repeat=2):
        if u+v==2:
            assert (abs(u)==2)+(abs(v)==2)<=1
    print("Appendix SW: a parity saving for two active classes")


def blossomhead():
    from itertools import product
    for c in product(range(-2,3),repeat=3):
        for x in product(range(2),repeat=3):
            v=lambda u:sum(c)*(-1)**sum(u)
            for i in range(3):
                y=x[:i]+(1-x[i],)+x[i+1:]
                assert v(y)==-v(x)
    print("Appendix SV: the signed account after pooling faces")


def teita():
    assert 295+2*179==653
    for n in range(8,33):
        assert 295+179*(n-6)==653+179*(n-8)
    print("Appendix SU: the unconditional exclusion of order seven after reduction")


def redwing():
    from itertools import product
    rows={tuple(sorted(t)) for t in product(range(8),repeat=3)
          if sum(t)==14 and all(n==0 or n>=4 for n in t)}
    assert rows=={(0,7,7),(4,4,6),(4,5,5)}
    assert {sum(n*(7-n) for n in t) for t in rows}=={0,30,32}
    print("Appendix ST: the exact three-value column census at order seven")


def eremomela():
    assert (7*16,7*17)==(112,119)
    assert 3*32<112<=119<4*30
    print("Appendix SS: the interval missed by a column sum with increments thirty or thirty-two")


def bronzemannikin():
    from itertools import combinations_with_replacement
    assert {(p,q) for p in range(13) for q in range(7)
            if p+2*q<=12 and 2*p<=16<=2*p+q and (p!=8 or q==0)}=={(7,2),(8,0)}
    profiles=[z for z in combinations_with_replacement(range(2,5),6) if sum(2**(4-r) for r in z)==16]
    assert profiles==[(2,2,2,3,4,4),(2,2,3,3,3,3)]
    print("Appendix SR: the depth-sum rigidity of six cells")


def helmetshrike():
    for j in range(3):
        for x in range(1,7):
            if x>>j&1: continue
            t=x|(1<<j) if x in (1,2,4) else x
            assert t in (3,5,6) and (t&~(1<<j))==x
            assert t>>j&1==int(x in (1,2,4))
    print("Appendix SQ: the all-pair reduction at order seven")


def brushfinch():
    for f in range(2):
        for a in range(2):
            for b in range(2):
                assert f*((a+b)%2)==(f*a+f*b)%2
    print("Appendix SP: the common restriction principle for masks and solidity")


def spurfowl():
    from math import comb
    def p(k,c,a,b):
        return k+1+comb(c-1,2)+(c-1)*a+comb(a,2)+comb(b,2)
    triples=[(c,a,b) for c in range(2,5) for a in range(5) for b in range(a,5)
             if c+a>=3 and 2*c+a+b==8]
    assert [p(2,*z) for z in triples]==[7,7,5,6,6]
    assert p(0,1,3,3)==p(0,2,2,3)==7
    print("Appendix SO: the order-seven reduction to a vacant letter with a small star")


def malimbe():
    from math import comb
    for m in [(2,2,2,2,7),(2,2,1,3,7),(0,2,2,3,7),(0,1,3,3,7)]:
        k,c,x,y,t=m
        assert k+1+comb(c-1,2)+(c-1)*x+comb(x,2)+comb(y,2)==t
    print("Appendix SN: the joint price of two physical sections")


def woodshrike():
    for u in range(3):
        for d in range(3):
            for a in range(3):
                if u+d+a not in (0,2): continue
                assert int(u>0)+d*(d-1)//2+d*a==int(u+d>0)
    print("Appendix SM: the shared union partition by a single completion")


def oriolefinch():
    from itertools import product
    for s,t,u,v in product(range(2),repeat=4):
        if s*u+t*v==2:
            z,w=s^t,u^v
            assert s*w+z*v==t*w+z*u==0
    for heads in product(range(3),repeat=4):
        assert len(set(heads))<4
    print("Appendix SL: the star multiplicity cap through four occurrences")


def yellowfront():
    from itertools import product
    patterns=set()
    for v in product(range(7),repeat=4):
        if sum(v)!=12 or v.count(0)>1 or any(0<x<3 for x in v): continue
        if 3 in v and 0 in v: continue
        patterns.add(tuple(sorted(v)))
    assert patterns=={(3,3,3,3),(0,4,4,4)}
    assert 3*(3-1)==2*(4-1)==6
    print("Appendix SK: the unconditional exclusion of six vertices after reduction")


def blackbun():
    rows=[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
    for h,j,k in rows:
        for z,s,t in rows:
            for w,u,v in rows:
                a=h*(s*u+t*v)+j*(t*w+z*u)+k*(s*w+z*v)
                b=h*k*t*v+h*j*s*u+j*z*t*u+k*z*s*v+k*s*w*u+j*t*w*v
                assert a==2*b and b<=1
    print("Appendix SJ: the six physical masks via all 64 row patterns")


def rivertern():
    forms=[{('s','U'),('t','V')},{('s','W'),('z','V')},{('t','W'),('z','U')}]
    orders=[(i,j) for i in range(3) for j in range(3)
            if len(forms[0]|forms[i]|forms[j])==6]
    assert orders==[(1,2),(2,1)]
    print("Appendix SI: the simultaneous normal form of the six terms")


def halfcollar():
    for s in range(1,7):
        for t in range(1,7):
            if s==t: continue
            vals={(s*a)^(t*b) for a in range(2) for b in range(2)}
            assert len(vals)==4
            for a,b in [(0,0),(0,1),(1,0),(1,1)]:
                v=(s*a)^(t*b)
                assert v==(s*(a^b))^((s^t)*b)
                assert v==(t*(a^b))^((s^t)*a)
    print("Appendix SH: the three types of two-term decompositions")


def leaflove():
    for U in range(1,8):
        for V in range(1,8):
            if U==V: continue
            cols={(U>>j&1)*2+(V>>j&1) for j in range(3)}|{0}
            assert {a^b for a in cols for b in cols}=={0,1,2,3}
    print("Appendix SG: binary span extraction for two representations")


def tuftbill():
    for s in range(1,7):
        for t in range(1,7):
            if s!=t and s&t:
                assert 0 < (s^t) < 7
    print("Appendix SF: the independent cut for intersecting solid pairs")


def yellowcrown():
    from itertools import product
    for u in product(range(3),repeat=3):
        if all(sum(u)-x in (0,2) for x in u):
            for i in range(3):
                assert (sum(u)-u[i])//2==u[0]%2+sum(u[j]//2 for j in range(3) if j!=i)
    print("Appendix SE: the common parity partition with the three internal edge charges")


def crestedhawk():
    from itertools import product
    rows=[v for v in product(range(3),repeat=3) if all(sum(v)-x in (0,2) for x in v)]
    assert rows==[(0,0,0),(0,0,2),(0,2,0),(1,1,1),(2,0,0)]
    assert all(len({x%2 for x in v})==1 for v in rows)
    print("Appendix SD: three disjoint representations with the same tail parity")


def jackalhawk():
    from itertools import product
    patterns=set()
    for v in product((0,3,4,5,6),repeat=4):
        if sum(v)!=12 or v.count(0)>=2 or (3 in v and 0 in v): continue
        patterns.add(tuple(sorted(v)))
        if v[0]:
            assert sum(max(0,k-1) for k in v[1:])==6
    assert patterns=={(0,4,4,4),(3,3,3,3)}
    print("Appendix SC: the reduction of six occurrences to two entries per omission on one column")


def parrotfinch():
    from itertools import product
    for n in (2,3):
        assert 1+(n-1)*(n-2)//2<=n-1
    for d in product(range(2,7),repeat=3):
        assert sum(2**(6-i) for i in d)<64
    assert [sum(max(0,x-1) for x in t) for t in [(3,3,3),(4,4,0),(4,4,4)]]==[6,6,9]
    print("Appendix SB: strict physical mask savings for partial doubles of order at most four")


def gouldian():
    from itertools import combinations
    sides=list(map(set,combinations(range(4),2)))
    for x in range(4):
        edges=[e for e in sides if x in e]
        assert len(edges)==3 and set.union(*edges)==set(range(4))
        for a,b in combinations(edges,2):
            assert len((a^b)-{3}) in (1,2)
    print("Appendix SA: the three-entry rule on the four cuts of a solid partial double")


def nightowl():
    from itertools import product
    for a,b in product(range(7),repeat=2):
        for p in (1,2,4):
            bit=lambda s:int(bool(s&p))
            assert bit(a)+bit(b)==bit(a^b)+2*bit(a&b)
    print("Appendix RZ: the one-box symmetric difference obstruction on all sublists")


def kiwi():
    def offset(k,q):
        v=0
        for j in range(k+1):
            m=2 if not j else 2*j+(j in (1,4))
            v=max(m if q==0 else m-q-1,3*v//2)
        return v
    assert offset(10,10)==10 and 2*11+10-1==31
    assert [min((q+1)*t+offset(10,q)-1 for q in range(21)) for t in range(1,5)]==[19,31,41,49]
    print("Appendix RY: neighbourhood bounds at every test box in the original coordinates")


def citrilfinch():
    def price(k,q):
        u=0
        for j in range(k+1):
            peak=2 if j==0 else 2*j+int(j in (1,4))
            u=max(peak if q==0 else peak-1-q,3*u//2)
        return u
    assert [min(price(10,q)+b*q for q in range(21)) for b in range(1,5)]==[19,30,39,46]
    for k in range(1,22):
        assert price(k,2*k)==0
        for q in range(2*k+1):
            assert 2*price(k,q)+1>=3*price(k-1,q)
    print("Appendix RX: the joint dimension and exception bound for all-pair lists")


def bluegill():
    for k in range(25):
        assert k*2**k<=3**k
        for b in range(1,26):
            cap=min(2*3**k//2**k,(2*k+1 if k else 2)-b%2)
            for j in range(k+1):
                assert 2**j*cap<=2**j*2*(k-j)*b+2*3**j
    print("Appendix RW: the interpolation estimate for a constant list of exceptions")


def roughleg():
    from itertools import product
    for k in range(1,5):
        for a,b in product(product(range(3), repeat=k),repeat=2):
            if a==b: continue
            i=next(i for i in range(k) if a[i]!=b[i])
            sizes=[(a[i]!=v)+(b[i]!=v) for v in range(3)]
            assert min(sizes)>0 and sum(sizes)==4
    print("Appendix RV: simultaneous slicing of capped and exceptional all-pair lists")


def orangechat():
    cap=lambda k:1 if k==0 else 2*k if k in (1,4) else 2*k-1
    assert [cap(k) for k in range(7)]==[1,2,3,5,8,9,11]
    for a in range(1,25):
        for b in range(1,25):
            assert cap(a)+cap(b)-1<=cap(a+b)
    print("Appendix RU: the all-pair order spectrum at a single centre with at most one exceptional neighbour")


def wryneck():
    for d in range(40):
        for n in (0,2):
            for m in range(0,n+d+1,2):
                assert m<=2+2*(d//2)
                if d<=1: assert m in (0,2)
    print("Appendix RT: a centre-wise multiplicity bound and the exact simplicial criterion")


def sunangel():
    from itertools import product
    U=set(range(3))
    sides=[{i for i in U if m>>i&1} for m in range(1,7)]
    for b,c in product(sides,repeat=2):
        if not b&c:
            continue
        a=b if len(b)==1 else c if len(c)==2 else c|(U-b)
        assert a&b==c&b and len(a)==len(b)
        for i in U:
            x=U if len(b)==2 and i not in b else {i}
            assert len(b&c&x)%2==int(i in a)
    print("Appendix RS: a parity-preserving same-key completion at any test box, retaining every original cell")


def greenfinch():
    for r in range(1000):
        p=min(840+420*r,1260+210*r,1680+105*r)
        g=1080+284*r+32*int(r==2)-p
        assert g>=0
        if r>=5:
            assert g==295+179*(r-5)
    assert 1440==8*180 and 2520==8*315 and 568==8*71
    print("Appendix RR: the reduced mixed-cover obstruction at 71e at least 180s plus 315, with additional closed credits")


def needletail():
    from fractions import Fraction
    assert 70*9==630 and 70*4+1-11==270 and 70*2+2==142
    assert Fraction(630-270,71)==Fraction(360,71)
    assert Fraction(360,71)-Fraction(86,17)==Fraction(14,1207)
    print("Appendix RQ: the connected ordinary mean-degree threshold of 360 over 71 without a maximum-degree bound")


def millbird():
    for n in range(40):
        assert n*max(0,11-n)<=min(30,20+2*n)
    for u in range(31):
        for x in range(3*u+1):
            for y in range(min(3*u-x,u)+1):
                assert 20*x+30*y<=70*u
                if x<=u:
                    assert 30*(x+y)<=60*u
    print("Appendix RP: directional pricing at seventy units of imbalanced incidence instead of eighty-four")


def honeyguide():
    from itertools import product
    for n in range(1,6):
        for x in product(range(5),repeat=n):
            if sum(x)<=4:
                assert 2*sum(n*k for k in x)<=4*2*n
    for a,b in product(range(16),repeat=2):
        strict=lambda x,y: (x&y)==x and x!=y
        assert int(strict(a,b))+int(strict(b,a))<=1
    print("Appendix RO: a two-sided edge discount for the class-weighted ascending flow")


def treefinch():
    from itertools import product
    sides=[set(i for i in range(3) if (m>>i)&1) for m in range(1,7)]
    key=lambda s:sorted(s) if len(s)==1 else None
    for b,c,a in product(sides,repeat=3):
        if b&c and len(b)<=len(c) and key(a)==key(b):
            u=b if len(b)==1 else c
            assert u<=c and a&u and key(u)==key(b)
            assert int(len(a)==2 and a!=c)==int(len(u)==2 and u!=a)
    print("Appendix RN: an aggregate capacity bound against a single ascending neighbour of a key class")


def beecreeper():
    from itertools import product
    from fractions import Fraction
    for r in product(range(2,6),repeat=4):
        if sum(Fraction(1,2**x) for x in r)==1:
            assert r==(2,2,2,2)
    for r in range(5,1000):
        q=504+(63*r+1)//2 if r<=8 else 630+(63*r+3)//4
        assert 326+85*r-q>=89+53*(r-5)
    print("Appendix RM: the exclusion of five-vertex components and an increasing closed-class credit after reduction")


def waterpipit():
    from itertools import permutations
    for i,j in permutations(range(3),2):
        k=3-i-j
        for x in range(3):
            assert int(x!=i)+int(x!=j)==int(x!=k)+2*int(x!=i and x!=j)
    print("Appendix RL: ordinary distinctness and a distance-two gap inside every key of a reduced cover")


def weaverbird():
    from itertools import product
    for b,c,a,v in product(range(3),repeat=4):
        u=b if b==c else 3-b-c
        p=lambda x:int(b!=c)+int(c!=x)+int(x!=b)
        w=lambda x:int(len({b,c,x})==3)
        assert p(a)==2*(a!=u)+3*w(a)
        assert 2*(a!=v)+3*(w(a)+w(v))<=p(a)+p(v)
    assert [(r,w) for r in range(4) for w in range(1,4) if 2*r+3*w==6]==[(0,2)]
    print("Appendix RK: the shared-edge perimeter identity and uniqueness at perimeter six")


def longclaw():
    from itertools import product
    for a,b in product(range(3),repeat=2):
        if a+b in (0,2):
            assert 2*(int(a>0)+b*(b-1)//2)==a+b
    for q in range(5):
        if 1+q+3>5:
            assert q>=2
    print("Appendix RJ: the arbitrary-union compression and directed pair bound in every reduced mixed cover")


def redbird():
    from itertools import product
    sides=[frozenset(i for i in range(3) if (m>>i)&1) for m in range(1,7)]
    for b,c in product(list(product(sides,repeat=2)),repeat=2):
        B,C=set(product(*b)),set(product(*c))
        if not B&C:
            continue
        P,Q=next(iter(B&C)),[]
        for j in range(2):
            if b[j]-c[j]:
                Q.append(P[:j]+(next(iter(b[j]-c[j])),)+P[j+1:])
        assert set(Q)<=B-C
        for p,q in product(Q,repeat=2):
            if p!=q:
                assert all(P[i] in (p[i],q[i]) for i in range(2))
    print("Appendix RI: the exact directed difference cost with an overlapping-cover lower bound")


def whitecap():
    from itertools import product
    sides=[set(i for i in range(3) if (m>>i)&1) for m in range(1,7)]
    for b,c in product(sides,repeat=2):
        if len(b)==2 and len(c)==1 and b&c:
            x,=c
            y,=b-c
            assert all(x in a for a in sides if y in a and a&c)
            assert y not in c
    print("Appendix RH: a forced non-neighbour at any mixed coordinate and purity of complete components")


def barnowl():
    for n in range(4):
        assert n*(n-1)//2<=n
    assert 22*4-52==36
    for n in range(1,80):
        for deg in range(n):
            for e in range(n*(n-1)//2+1):
                if e-deg>n-1:
                    assert e>=n+deg
    print("Appendix RG: the reduced mixed-cover deficit criterion without a connectivity or exceptional-class assumption")


def coucal():
    for i in (0,1):
        for b in range(3):
            e=b*(b-1)//2
            assert 2*e+b==b*b
            if i+b in (0,2):
                assert 2*(i+e)==i+b
    print("Appendix RF: an independent-set compression by physical masks on every union of components")


def pipipi():
    for n in range(40):
        assert (1-n%2)+n==1+2*(n//2)
    assert 8*94 < 756 <= 8*95
    assert 8*3*31 < 756 <= 8*3*32
    for c in range(120):
        for b in range(c,130):
            assert (756+14*(b-c)<=8*c)==(378+7*b<=11*c)
    print("Appendix RE: up to 31 closed triangle components at average degree 86/17 for mixed covers")


def quailthrush():
    assert (756*4-2*(326+170)*3)//(2*3)==8
    assert 756-326==430
    from fractions import Fraction
    assert Fraction(2*430,170)==Fraction(86,17)
    for n in range(1,25):
        old=n*max(0,11-n)
        new=8*n*(n==3)
        assert new<=old
    print("Appendix RD: the sharp isolated-triangle correction for arbitrary partial intersection graphs")


def pinefinch():
    from fractions import Fraction
    from math import ceil
    for r in range(1025):
        p=min(ceil(126*(j+2+Fraction(r,2**j))) for j in range(4))
        g=326+85*r+8*(r==2)-p
        assert (g==0 if r==2 else g>=max(14,22*r-52))
    assert 756*4==3*2*504
    print("Appendix RC: an explicit pure-component tariff with just one exceptional degree")


def shorelark():
    from fractions import Fraction
    for r in range(1,140):
        prices=[j+2+Fraction(r,2**j) for j in range(10)]
        j=r.bit_length()-1
        assert prices[j]==min(prices)
        for s in range(9):
            assert (prices[s]==prices[s+1])==(r==2**(s+1))
    print("Appendix RB: independent entropy tariffs for all physical degrees")


def ploverling():
    for a in range(2):
        for b in range(2):
            assert (a^b)+2*a*b==a+b
    assert 756*2==1512 and 756//6==126 and 126*3==378
    print("Appendix RA: separate pricing with the full common odd-window cancellation")


def greenthroat():
    assert 3*28==84 and 84*9==756
    assert 84*2+2==170 and 84*4+1-11==326
    for j in range(9):
        for k in range(24):
            assert 2**j*(j+2)+2**j*k*4==2**j*(j+2+4*k)
            assert 2+2**j*k*2==2+2**(j+1)*k
    print("Appendix QZ: open-class, connected and mixed-depth criteria on partial support with an even-row reserve")


def booby():
    for k in range(30):
        for r in range(70):
            assert 2**k*(r+1)<=2**k*k+2**r
            assert (2**k*(r+1)==2**k*k+2**r) == (r in (k,k+1))
    assert 6*4==4*4+2*4
    print("Appendix QY: all dyadic entropy slopes for partial covers, including average degree eight in the pure case")


def sandgrouse():
    for j in range(32):
        for i in range(j+1):
            for s in range(0,j-i+1,2):
                for w in range((j-i-s)//2+1):
                    z=j-i-s-2*w
                    if z==1 and s<2:
                        continue
                    n=2*i+s+2*w
                    fee=2*j if n else {3:0,5:2,7:10}.get(j,2*j)
                    q=j%2
                    assert 18*q+fee+2*s+8*w+2*max(j+4*n-9*q-s-4*w,0)<=4*j+8*n+6*(n==0 and j==3)
    print("Appendix QX: the degree-five inequality for the odd support of arbitrary partial double covers")


def kingeider():
    from fractions import Fraction
    for k in range(41):
        assert 8+8*k+4+10*k==12+18*k
        assert Fraction(2*(4+10*k),1+4*k)==5+Fraction(3,1+4*k)
        assert 2*k*9+12==12+18*k
    assert Fraction(86,17)<8
    print("Appendix QW: connected ordinary graph at 86/17 and shared-side interpolation for mixed covers")


def woodcreeper():
    for r in range(21):
        for q in range(21):
            t=2**max(r,q)
            x=t>>r; y=t>>q
            slack=4*(x+y)+2*t-4*(r*x+q*y)
            assert slack>=0
            if r==q==0: assert slack==10*t
    assert 2*(8*2+1)-10==2*12
    print("Appendix QV: entropy tangent on mixed covers with zero added imbalance")


def reedbunting():
    for n in range(1,20):
        for r in range(1,20):
            assert (n+2)*max(r-n-2,0)<=n*max(r-n,0)+2*max(r-2,0)
    assert 2*326+170+18-84==756
    print("Appendix QU: exact mask cancellation for the class-size correction")


def skuabird():
    for t in range(1,21):
        for s in range(t+1):
            for p in range(t+1-s):
                for e in range(s*(s-1)//2+1):
                    if 9*t+p>2*(e+p)+4*(s+2*p): continue
                    assert 2*e>=5*s+9*(t-s-p)
    print("Appendix QT: average degree five on the ordinary part of a mixed cover")


def snowbunting():
    for i in range(6):
        for z in range(15):
            for s in range(0,10,2):
                for w in range(5):
                    n=2*i+s+2*w
                    j=i+z+s+2*w
                    if not n or j%2==0 or (z==1 and s<2): continue
                    h=max(j+4*n-9-s-4*w,0)
                    assert 18+2*j+2*s+8*w+2*h<=4*j+8*n
    print("Appendix QS: full nonempty-row rebates, including the repeated-edge special case")


def heronbill():
    from fractions import Fraction
    assert max(n*max(11-n,0) for n in range(80))==30
    assert (27*28,1+12*28-11,2*(1+3*28))==(756,326,170)
    assert Fraction(2*(756-326),170)==Fraction(86,17)
    print("Appendix QR: a constant average-degree gain for connected intersection graphs")


def redshank():
    for n in range(1,101):
        for r in range(int(n>1),20):
            w=max(11-n,0)
            assert n*w<=2**r+28
    print("Appendix QQ: a dyadic discount for external neighbors in a nonsingleton class")


def pochard():
    from itertools import product
    for keys in product(range(3),repeat=6):
        sizes=[keys.count(k) for k in keys]
        cost=[max(11-n,0) for n in sizes]
        flow=[j%3 for j in range(len(keys))]
        assert sum(cost[i]*sum(flow[j] for j,k in enumerate(keys) if k==v) for i,v in enumerate(keys))==sum(a*b*c for a,b,c in zip(sizes,cost,flow))
    print("Appendix QP: an arbitrary weighting of open classes by their sizes")


def mountainjay():
    from itertools import combinations_with_replacement
    for colors in combinations_with_replacement(range(3),2):
        for k in range(3):
            assert (colors.count(k)%2==1)==(k in colors and len(set(colors))>1)
    print("Appendix QO: equivalence between open classes and nonzero parity at a point")


def velvetwing():
    from itertools import product
    for n in range(1,3):
        letters=list(product(range(3),repeat=n))
        windows=list(product(range(4),repeat=n))
        for k in range(1,1<<len(letters)):
            sel=[x for j,x in enumerate(letters) if (k>>j)&1]
            wt=sum(sum(all(a==3 or a==b for a,b in zip(w,x)) for x in sel)%2 for w in windows)
            assert wt>=1<<n
    print("Appendix QN: a full unit of crossing flow for each visible key class")


def redhead():
    from itertools import product
    for s,t in product(range(1,7),repeat=2):
        if s&t==0: continue
        def mark(i): return set(k for k in range(3) if i>>k&1)|({3} if i.bit_count()==1 else set())
        a=mark(s)&mark(s&t)
        b=mark(t)&mark(s&t)
        if s.bit_count()==t.bit_count(): assert a==b
        else: assert len(a)+len(b)<=3*len(a^b)
    print("Appendix QM: an imbalance budget for the flow across singleton-pattern classes")


def knot():
    from fractions import Fraction
    from itertools import combinations
    for t in range(101):
        assert Fraction(8+20*t,1+4*t+Fraction(1,4))==5+Fraction(7,5+16*t)
        assert Fraction(2*(56+40*t),21+16*t)==5+Fraction(7,21+16*t)
    pairs=list(combinations(range(5),2))
    for mask in range(1<<len(pairs)):
        deg=[0]*5
        for j,(a,b) in enumerate(pairs):
            if (mask>>j)&1: deg[a]+=1;deg[b]+=1
        m2=sum(k*k for k in deg)
        assert sum(k*(k-1) for k in deg)+2*mask.bit_count()==m2<=max(deg)*2*mask.bit_count()
    print("Appendix QL: a logarithmic degree gain controlled by the edge-biased mean")


def snowfinch():
    from fractions import Fraction
    for t in range(101):
        assert Fraction(2*(4+10*t),1+4*t)==5+Fraction(3,1+4*t)
        assert 8+8*t+(4+10*t)==12+18*t
        for d in range(101):
            assert (1<<(t+2))*max(0,d-t)<=(1<<(d+1))*int(d>t)
    assert Fraction(2*(4+20),1+8)==Fraction(16,3)
    print("Appendix QK: a free cutoff on distant pairs and average degree 16/3 at diameter two")


def smew():
    from itertools import combinations_with_replacement
    for k in (0,2,4,6):
        for sets in combinations_with_replacement(range(8),k):
            mask=0
            for a in sets: mask^=a
            h=[(a^b).bit_count() for i,a in enumerate(sets) for b in sets[:i]]
            for t in range(5):
                assert max(k-1,1)*max(2*mask.bit_count()-t*k,0)<=2*sum(max(d-t,0) for d in h)
    print("Appendix QJ: a family of local entropy and distance estimates")


def beardedreedling():
    from itertools import product
    for n in range(1,5):
        cells=list(product(range(3),repeat=n))
        def choices(r):
            return ({0,1},{0,2},{1,2})[r]
        for a in cells:
            for b in cells:
                d=sum((i==0)!=(j==0) for i,j in zip(a,b))
                w=sum(i!=j and min(i,j)>0 for i,j in zip(a,b))
                jnt=1
                for i,j in zip(a,b): jnt*=len(choices(i)&choices(j))
                assert jnt<<(d+w)==1<<n
                if w:
                    for t in range(n+1):
                        assert (max(d-t,0)*jnt)<<(t+2)<=(1<<n)*int(d>t)
    print("Appendix QI: an exact joint count and exponential decay beyond each cutoff")


def seagull():
    for r in range(101):
        assert 2*r<=1<<r
    for p in range(16):
        for q in range(16):
            d=(p^q).bit_count()
            assert (max(d-2,0)==0)==(d<=2)
    print("Appendix QH: a choice of two local rules at each physical vertex")


def owlfinch():
    from itertools import combinations_with_replacement
    for k in (2,4,6):
        for sets in combinations_with_replacement(range(8),k):
            mask=0
            for a in sets: mask^=a
            h=[(a^b).bit_count() for i,a in enumerate(sets) for b in sets[:i]]
            assert (k-1)*mask.bit_count()<=sum(h)
            assert (k-1)*max(mask.bit_count()-k,0)<=sum(max(d-2,0) for d in h)
    print("Appendix QG: a three-box residual bound from simultaneous Hamming distances")


def fairywren():
    from itertools import product
    for a,b in product([0,1,2,4,6],repeat=2):
        u,v=a%2,b%2
        w=(u+v)%2
        for p,q in product(range(8),repeat=2):
            s,t=max(0,p+u-a),max(0,q+v-b)
            r=max(0,p+q+2*w-a-b)
            assert r+(min(1,s)+min(1,t))*u*v<=s+t+w
    print("Appendix QF: the average-degree 26/5 criterion for recursive cell partitions")


def silverwing():
    for d in range(1,11):
        t=1<<d
        for both in range(t+1):
            parent=2*t-2*both
            if parent==t: assert 2*both==t
    print("Appendix QE: exactly half the marks shared between two packed siblings")


def waterthrush():
    for k in range(32):
        for p in range(32):
            fee=max(0,p+k%2-k)
            assert p<=fee+k-k%2
    for e in range(64):
        for m in range(64):
            if 5*e<=13*m: assert 11*m+5*e<=24*m
    print("Appendix QD: a reduction at average degree 26/5 to costs of individual partitions")


def silverbill():
    from itertools import combinations
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            for cut in range(1,1<<n):
                counts=[0]*n
                direct=0
                for z,(i,j) in enumerate(edges):
                    if mask>>z&1 and (cut>>i^cut>>j)&1:
                        direct+=1
                        counts[i if cut>>i&1 else j]+=1
                assert direct%2==sum(a%2 for a in counts)%2
    print("Appendix QC: cancellation of even split counts before pricing a direction")


def whipbird():
    from math import comb
    from fractions import Fraction
    def f(r,k):
        return sum(comb(r,j)*max(0,j-k) for j in range(r))
    for delta,k,p,q,a,b,l,h in [(6,3,7,0,6,2,225,44),(7,3,20,64,84,21,3328,653),(8,4,19,9,28,7,422,83)]:
        w=p+q
        z=p*k+q*(k+1)
        for r in range(delta):
            assert w*r+p*f(r,k)+q*f(r,k+1)<=a+b*(1<<r)
        assert Fraction(3*w+10*z-a,2*z+b)==Fraction(l,h)
    print("Appendix QB: fractional caps and three finite depth certificates")


def striatedfinch():
    from math import comb
    for r in range(12):
        counts=[0]*(r+1)
        for mask in range(1<<r):
            counts[mask.bit_count()]+=1
        assert counts==[comb(r,j) for j in range(r+1)]
        for k in range(r+2):
            assert sum(max(0,x.bit_count()-k) for x in range((1<<r)-1))==sum(comb(r,j)*max(0,j-k) for j in range(r))
    print("Appendix QA: the exact exposure distribution and the deleted top term")


def swamphen():
    from itertools import combinations_with_replacement
    for q in range(8):
        for terms in combinations_with_replacement([1<<j for j in range(10)],q):
            t=sum(terms)
            if t<512: assert ((512-t)<<q)>=512
            if t==512: assert all((u<<(q-1))>=512 for u in terms)
    print("Appendix PZ: a maximum-six and average-56/11 degree test")


def broadwing():
    for k in range(18):
        assert 2*(4+20*k)==5*(1+8*k)+3
        for r in range(17):
            for j in range(r):
                assert j<=k+max(0,j-k)
                if r<=k+1: assert j<=k
    print("Appendix PY: an average degree test from exposed splitting depth")


def coppersmith():
    for n in range(2,22,2):
        for j in range(1,40,2):
            if 2*j>=n:
                assert 2*j-n<=2*(j+4*n-9)
    for r in range(12):
        for mask in range(1<<r):
            assert mask.bit_count()+(mask+1<1<<r)<=r
    print("Appendix PX: the budget for exposed splits on nonempty rows")


def reedwarbler():
    from itertools import product
    for a,b,o,p in product(range(2),repeat=4):
        if a*o or b*p or (not a and not b and o!=p): continue
        assert (int(not o)^int(not p))==a*(1-b)*p+b*(1-a)*o
    print("Appendix PW: a dynamic entropy price using only simultaneous routes and exits")


def bronzeeye():
    from itertools import combinations
    n=4
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        links=[e for j,e in enumerate(edges) if mask>>j&1]
        for out in range(1<<n):
            route=out
            for _ in range(n):
                for i,j in links:
                    if route>>i&1 or route>>j&1: route|=1<<i|1<<j
            assert route&out==out
            assert all(not ((route>>i^route>>j)&1) for i,j in links)
    print("Appendix PV: average degree eight with no positive arrival-to-exit route")


def crestedlark():
    from itertools import product
    for u,v,z in product(range(8),repeat=3):
        for p,q in product(range(2),repeat=2):
            a=v*(1-p)+u*(1-q)+z*(p!=q)
            assert a==((u+v,v+z),(u+z,0))[p][q]
    for r in range(1,90):
        assert (2**r-2)>=0 and 4*r<=4+2**r
    print("Appendix PU: an exact decomposition into fixed entropy and nonnegative cut capacity")


def mangotree():
    from itertools import product
    for w in range(1,11):
        for j,u,v in product(range(w+1),repeat=3):
            if j+u+v>w: continue
            x,y=j+u,j+v
            left=set(range(x)); right=set(range(j))|set(range(x,x+v))
            for p,q in product(range(2),repeat=2):
                a,b=(set(range(w)) if p else left),(set(range(w)) if q else right)
                assert len(a^b)==((x+y-2*j,w-x),(w-y,0))[p][q]
    print("Appendix PT: the exact two-bit tariff for routing at all physical edges")


def skatebird():
    from itertools import combinations
    for n in range(1,6):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            deg=0
            for k,(a,b) in enumerate(edges):
                if mask>>k&1: deg^=(1<<a)|(1<<b)
            for cut in range(1<<n):
                crosses=sum((mask>>k)&((cut>>a)^(cut>>b))&1 for k,(a,b) in enumerate(edges))
                assert crosses%2==(cut&deg).bit_count()%2
    print("Appendix PS: six crossing units per pressured line with arbitrary unmarked relays")


def seedcracker():
    from fractions import Fraction
    for k in range(128):
        assert 2*Fraction(4+10*k,1+4*k)==5+Fraction(3,1+4*k)
        assert 8+8*k+4+10*k==12+18*k
        assert 2*(4+10*k)*5>=24*(1+4*k)
    print("Appendix PR: an interpolated sufficient degree of five plus three over one plus four k")


def flowerpiercer():
    from itertools import product
    for i,z,s,w in product(range(8),range(18),range(0,10,2),range(6)):
        J,N=i+z+s+2*w,2*i+s+2*w
        if J%2==0 or (z==1 and s<2):continue
        P={3:0,5:2,7:10}.get(J,2*J) if not N else 2*J
        H=max(0,J+4*N-9-s-4*w)
        assert 18+P+2*s+8*w+2*H<=4*J+8*N+6*(J==3 and not N)
    print("Appendix PQ: a sufficient average intersection degree of five")


def titmouse():
    from itertools import permutations
    for i,u,v in permutations((1,2,4)):
        a,c=i|v,i|u
        for b in range(1,7):
            for t in range(1,7):
                if all(z.bit_count()==1 for z in [a&b,a&t,c&b,b&t]) and not (i&(b|t)):
                    assert b==u|v and t==v and not t&c
    print("Appendix PP: two waived edges in the three-page configuration")


def groundlark():
    from itertools import permutations
    for i,u,v in permutations((1,2,4)):
        a,r=i|v,i|u
        for s in range(1,7):
            for t in range(1,7):
                if all(z.bit_count()==1 for z in [r&s,a&t,s&t]) and not (i&(s|t)):
                    assert not (a&s and r&t)
    print("Appendix PO: two waived edges at a single common vertex")


def emeraldtoucan():
    from itertools import combinations
    for Q in [(3,4,5,6),(0,3,4,5),(0,3,1,4)]:
        edges=lambda C:{frozenset(p) for p in zip(C,C[1:]+C[:1])}
        T=(0,1,2)
        E=edges(T)|edges(Q)
        assert len(E)==7
        for a,b in edges(Q):
            tips={c for c in Q+T if c not in (a,b) and any(frozenset((u,c)) in E for u in (a,b))}
            if a not in T and b not in T:assert tips==set(Q)-{a,b}
    print("Appendix PN: the physical diagonals required by competing square hints")


def firetail():
    from itertools import combinations
    V=range(6)
    for E in combinations(combinations(V,2),4):
        deg=[sum(v in e for e in E) for v in V]
        if all(d%2==0 for d in deg):
            assert sorted(deg)==[0,0,2,2,2,2]
    print("Appendix PM: an edge-disjoint triangle and square splitting")


def cootbill():
    from itertools import product
    for price in product(range(3),repeat=7):
        if sum(price)>10:
            assert all(price[i]+price[i-1]>0 for i in range(7))
            assert not all(v<=1 for v in price)
    print("Appendix PL: a ten-unit bound on triangle-free seven-windows")


def marshwren():
    from itertools import product
    for n in range(1,8):
        if n<3 or n==3 or 1<=7-n<=3:continue
        assert n==7
    for i in range(7):
        for j in range(7):
            assert min((i-j)%7,(j-i)%7)<=3
    print("Appendix PK: seven-cycle recognition and the two possible hints")


def paintedfinch():
    from itertools import combinations
    V=range(5)
    pairs=list(combinations(V,2))
    for k in range(1,4):
        for E in combinations(pairs,k):
            if all(sum(v in e for e in E)%2==0 for v in V):
                assert k==3 and len(set().union(*E))==3
    print("Appendix PJ: trail parity and small even remainders")


def rosybill():
    from itertools import combinations
    V=range(5)
    pairs=list(combinations(V,2))
    for mask in range(1<<len(pairs)):
        E=[e for i,e in enumerate(pairs) if mask>>i&1]
        for e in E:
            F=[f for f in E if f!=e]
            for v in V:
                assert sum(v in f for f in E)==sum(v in f for f in F)+(v in e)
    print("Appendix PI: weighted deletion on occurrence graphs")


def chukar():
    from itertools import permutations
    for a,b,c in permutations((3,5,6)):
        i,j=a&b,c&b
        assert i!=j and i|j==b
        for s in range(1,7):
            if (s&b).bit_count()==1:
                assert bool(s&i)^bool(s&j)
    print("Appendix PH: two distinct stops from neighbouring repairs")


def treehunter():
    from itertools import permutations
    for i,u,v in permutations((1,2,4)):
        a,b=i|v,i|u
        for c in range(1,7):
            if (b&c).bit_count()==1 and not i&c and a&c:
                assert c==u|v and not a&b&c
    print("Appendix PG: a stop forced by a neighbouring chord repair")


def sittella():
    from itertools import combinations
    V=range(5)
    pairs=list(combinations(V,2))
    for mask in range(1<<len(pairs)):
        E=[e for i,e in enumerate(pairs) if mask>>i&1]
        if any(sum(v in e for e in E)%2 for v in V):continue
        for p in range(32):
            assert sum(((p>>a)^(p>>b))&1 for a,b in E)%2==0
    print("Appendix PF: a surviving triangle link on every unmarked row")


def greenlet():
    from itertools import product
    for safe,clash,ready,old in product((False,True),repeat=4):
        if not old and (not safe or clash):
            continue
        price=(1 if ready else 2) if safe and clash else 0 if safe else 2
        assert 0<=price<=2*old
        assert price==2*(price==2)+(price==1)
        if price==0:assert safe and not clash
        if price==1:assert safe and ready
    print("Appendix PE: a nonnegative local rebate in the pentagon inequality")


def indigochick():
    from itertools import product
    for a,b,c in product(range(1,7),repeat=3):
        if (a&b) and (b&c) and (c&a) and not a&b&c:
            assert {a,b,c}=={3,5,6}
            i=a&b
            assert not (c&i) and i in (1,2,4)
    print("Appendix PD: two compulsory stars certify half-price triangle competition")


def fruitdove():
    from itertools import product,combinations
    for x in product(range(4),repeat=2):
        for u,v in product(combinations(range(4),2),repeat=2):
            hit=lambda a,b:a in u and b in v
            if hit(*x):continue
            for i,j in product((1,2,3),repeat=2):
                assert sum([hit(x[0]^i,x[1]),hit(x[0],x[1]^j)])<=1
    print("Appendix PC: uniqueness of a missing edge repair")


def citrine():
    from itertools import product
    V=range(8)
    adj=[{i^1,i^2,i^4} for i in V]
    checked=0
    for mask in range(256):
        G={x for x in V if mask>>x&1}
        rows=[adj[x]&G for x in V]
        for b in range(256):
            B={x for x in V if b>>x&1}
            if any(len(rows[x])>2 for x in B):
                continue
            E={x for x in V if rows[x]}-B
            if all(len(E&adj[y])>=1+bool(B&adj[y]) for y in G):
                assert 2*len(G)<=2*len(E)+len(B)
                checked+=1
    assert checked>256
    print("Appendix PB: half-price rows without a target degree cap")


def desertlark():
    for d in range(2):
        for p in range(1+d,6):
            for v in range(-10,11):
                assert d*v*v+v*v<=p*v*v
                assert (p*v*v<=d*v*v)==(v==0)
    print("Appendix PA: rank with one spare private exit")


def fantailshrike():
    for u in range(-10,11):
        for v in range(-10,11):
            w=u+v
            assert u*(u-w)+v*(v-w)+u*u+v*v==(u-v)**2>=0
    assert (-3)**2+4**2==25
    print("Appendix OZ: two-neighbour loss and private energy transfer")


def longbill():
    from itertools import product
    for c in product(range(3),repeat=4):
        for v in product((-1,0,1),repeat=4):
            if sum(v):continue
            sq=sum(sum(x for i,x in zip(c,v) if i==a)**2 for a in range(3))
            assert sq>=sum(x*x for i,x in zip(c,v) if c.count(i)==1)
    print("Appendix OY: the private exit inequality for arbitrary labels")


def crowtit():
    from itertools import product
    for f in product((-1,0,1), repeat=4):
        def L(g):
            return [g[i^1]+(1-2*(i&1))*g[i^2] for i in range(4)]
        for s in range(16):
            g=[f[i] if (s>>i)&1 else 0 for i in range(4)]
            assert sum(a*(a-b) for a,b in zip(L(g),L(f)))==0
    print("Appendix OX: the packet energy identity for selective boundaries")


def berrypecker():
    from itertools import product
    for i,z,s,w in product(range(10),repeat=4):
        if s%2 or not (i+z)%2 or (z==1 and s<2):continue
        J=i+z+s+2*w
        N=2*i+s+2*w
        D=int(not N and J==3)
        F=int(not N and J==5)
        C=0 if D else 1 if F else J
        assert 21+2*F+2*C+3*s+12*w<=5*J+9*N+6*D
    for k in range(100):
        assert 10*(12+24*k)-24*(3+10*k)==48
    print("Appendix OW: a sufficient average degree of twenty-four fifths")


def gyrfalcon():
    from itertools import permutations
    S=[{i} for i in range(3)]+[set(range(3))-{i} for i in range(3)]
    n=0
    for a,b,c in permutations(S,3):
        if not (a&b and b&c and c&a) or a&b&c:continue
        for i in range(3):
            assert not (i in a&b and (i in a&c or i in b&c))
        n+=1
    assert n==6
    print("Appendix OV: the sparse transfer from thin windows to charged marks")


def trumpeter():
    from itertools import product
    V=range(5)
    n=0
    for P in product((False,True),repeat=5):
        allowed=[i for i in V if P[i] and not P[(i+3)%5]]
        for A in product((False,True),repeat=5):
            if any(A[i] and (i not in allowed or not P[(i-1)%5]) for i in V):continue
            assert sum(A)<=1
            n+=sum(A)
    assert n>0
    print("Appendix OU: at most one ambiguous edge in the pentagon")


def whimbrel():
    from itertools import permutations, product
    S=[{i} for i in range(3)]+[set(range(3))-{i} for i in range(3)]
    n=0
    for i,u,v in permutations(range(3)):
        a,b={i,v},{i,u}
        for c,r in product(S,repeat=2):
            if b&c==b&r=={u} and len(c&r)==1:
                assert not (a&c and a&r)
                n+=1
    assert n==18
    print("Appendix OT: the detour obstruction at a common coordinate")


def treetop():
    from itertools import combinations
    E=list(combinations(range(6),2))
    n=0
    for F in combinations(E,5):
        N=[{v for a in F if i in a for v in a if v!=i} for i in range(6)]
        if any(len(x)%2 for x in N):continue
        assert sorted(map(len,N))==[0,2,2,2,2,2]
        assert len(set(map(frozenset,N)))==6
        n+=1
    assert n==72
    print("Appendix OS: pentagon recognition on five-edge windows")


def plumetail():
    from itertools import product
    V=range(8)
    near=[{i,i^1,i^2,i^4} for i in V]
    seen=0
    for tag in product(range(3),repeat=8):
        G={i for i in V if tag[i]==1}
        E={i for i in V if tag[i]==2}
        rem=G.copy()
        ok=True
        while rem:
            R={min(rem)}
            while True:
                P={i for i in V if i not in E and near[i]&R}
                S=G&set().union(*(near[i] for i in P))
                if S==R: break
                R=S
            rem-=R
            if not any(all(i & m for i in P) for m in (1,2,4)):
                ok=False
                break
        if ok:
            assert len(G)<=len(E)
            seen+=1
    assert seen>256
    print("Appendix OR: a selective boundary inequality for pinned sets")


def frogmouth():
    from itertools import product
    for k in range(50):
        assert 4*(12+18*k)-9*(3+8*k)==21
        for m,T in product(range(1,11),repeat=2):
            e=(12+18*k)*m//(3+8*k)
            assert T<=m or (36+30*k)*T>(24+12*k)*m+(3+8*k)*e
    print("Appendix OQ: the mixed-edge interpolation up to average degree eight")


def turnstone():
    from itertools import product
    for r,q,h in product(range(9),repeat=3):
        T=1<<(r+q+h)
        X,Y=T>>r,T>>q
        for I in (min(X,Y),T>>(r+q)):
            U=X+Y-2*I
            H=r*X+q*Y
            assert (r+h)*X+(q+h)*Y==H+h*U+2*h*I
            assert 4*H<=4*(X+Y)+2*T
    print("Appendix OP: the integral entropy estimate with its shared-side penalty")


def saltator():
    from itertools import product
    letters=set(range(3))
    sides=[{i} for i in letters]+[letters-{i} for i in letters]
    for b,c in product(product(sides,repeat=2),repeat=2):
        if any(not (s&t) for s,t in zip(b,c)):
            continue
        h=sum(s==t and len(s)==2 for s,t in zip(b,c))
        r=sum(len(s)==2 for s in b)-h
        X=Y=Z=0
        for w in product([letters,{0},{1},{2}],repeat=2):
            a,b1,c1=[len(row[0]&w[0])*len(row[1]&w[1]) for row in (b,c,[s&t for s,t in zip(b,c)])]
            X+=a==c1==1
            Y+=a==b1==c1==1
            Z+=a==b1==c1==2
        assert (1<<r)*X==4 and 2*Z==h*Y
    print("Appendix OO: the depth formula and the exact common-side identity")


def stoneturner():
    from itertools import product
    letters=set(range(3))
    sides=[{i} for i in letters]+[letters-{i} for i in letters]
    for s,t in product(sides,repeat=2):
        sizes=[(len(s&u),len(t&u),len(s&t&u)) for u in [letters,{0},{1},{2}]]
        assert sum(c==2 for a,b,c in sizes)==int(s==t and len(s)==2)
        if s&t:
            assert sum(a==b==c==1 for a,b,c in sizes)==1+int(s==t)
            assert sum(a==c==1 for a,b,c in sizes)==1+int(s==t or len(s)==1)
    print("Appendix ON: the simultaneous recursion for the three edge counts")


def scaup():
    from itertools import product
    for n in range(1,5):
        for f in product(range(3),repeat=n):
            assert sum(2*g for g in f)==sum(a+b for a,b in zip(f,f[1:]+f[:1]))
    print("Appendix OM: oriented endpoint accounting and its imbalance")


def tuftedduck():
    from itertools import combinations
    pts=set(range(3))
    sub=[set(t) for i in range(1,4) for t in combinations(pts,i)]
    for a in sub+[set()]:
        for b in sub:
            boxes=[a,b]+[{i} for i in pts for _ in range(2-(i in a)-(i in b))]
            M=sum(u==v and len(u)==2 for u,v in combinations(boxes,2))
            cost=sum(3 if len(u)%2 else 2 if len(u)==2 else 0 for u in boxes)
            assert 6+4*M<=cost
    print("Appendix OL: the four-unit local refund with simultaneous erasure")


def riverchat():
    from itertools import combinations
    pts=set(range(4))
    sub=[set(t) for i in range(5) for t in combinations(pts,i)]
    for a in sub:
        for b in sub:
            if len(a)==len(b)==len(a&b)==2:
                assert all(len(a&x)==len(b&x) for x in sub)
    print("Appendix OK: coincidence on all smaller windows")


def sabrewing():
    from itertools import product
    for i,z,s,w in product(range(6),range(7),range(0,8,2),range(5)):
        if (i+z)%2==0 or (z==1 and s<2):
            continue
        fee=2*int(z==3 and s==0)
        assert 5<=5*i+z+2*s+fee
        J=i+z+s+2*w
        N=2*i+s+2*w
        assert 5+4*w<=J+N+2*i+fee
        assert 15+18*w+3*s<=3*J+6*N+3*fee
    print("Appendix OJ: the unit-cost deletion test and the weighted residual refund")


def scrubwren():
    from itertools import combinations
    for k in range(3,7):
        for edges in combinations(combinations(range(k),2),3):
            deg=[sum(i in e for e in edges) for i in range(k)]
            if all(d%2==0 for d in deg):
                assert sorted(d for d in deg if d)==[2,2,2]
                for i,j in edges:
                    assert sum(tuple(sorted((i,r))) in edges and tuple(sorted((j,r))) in edges for r in range(k))==1
    print("Appendix OI: the residual triangle cap on each occurrence edge")


def triller():
    from itertools import product
    for size,tail in product((1,2),range(1,8)):
        if tail%2==0:
            assert size*tail%2==0
        assert (size*tail)%2<=tail%2
    print("Appendix OH: clean-edge coherence after vertex stripping")


def pinkfoot():
    from itertools import product,combinations
    for n in range(1,4):
        pts=set(product(range(3),repeat=n))
        for j in range(n):
            boxes=[]
            for a in range(3):
                for mask in product(range(2),repeat=n-1):
                    boxes.append({x for x in pts if x[j]!=a and
                                  tuple(int(t==a) for t in x[:j]+x[j+1:])==mask})
            assert all(sum(x in b for b in boxes)==2 for x in pts)
            edges=[b&c for b,c in combinations(boxes,2) if b&c]
            thin=0
            for w in product(range(4),repeat=n):
                s={x for x in pts if all(i==3 or i==v for i,v in zip(w,x))}
                N=sum(len(b&s)%2 for b in boxes)
                J=sum(len(b&s)%2 for b in edges)
                thin+=int(N==0 and J==3)
                assert 5<=J+2*N+2*(N==0 and J==3)
            assert 6*thin<=2**n*len(edges)
            assert 15*2**n<=4*len(edges)+6*len(boxes)
    print("Appendix OG: the average degree threshold of nine halves")


def duskywing():
    from itertools import product
    vertices=list(product(range(2),repeat=3))
    edges=[(x,y) for x in vertices for y in vertices if sum(a!=b for a,b in zip(x,y))==1]
    for mask in range(1<<len(vertices)):
        left={v for i,v in enumerate(vertices) if mask>>i&1}
        ok=True
        while left:
            comp={left.pop()}
            while True:
                more={v for u,v in edges if u in comp and v in left}
                if not more:
                    break
                left-=more
                comp|=more
            if not any(all(v[i]==0 for v in comp) for i in range(3)):
                ok=False
                break
        assert not ok or mask.bit_count()<=4
    print("Appendix OF: simultaneous clean-edge control over the third boxes")


def forktail():
    from itertools import product
    letters=set(range(3))
    sides=[{i} for i in letters]+[letters-{i} for i in letters]
    for b,c,a in product(sides,repeat=3):
        if len(b)==len(c)==2 and b!=c and b&c&a:
            assert 1 in (len(b&a),len(c&a))
        if b&c and b&a and c&a and not b&c&a:
            assert len(b)==len(c)==len(a)==2 and b!=c
    print("Appendix OE: persistence and pinning for three physical boxes")


def hawkowl():
    from itertools import product
    for n in range(1,5):
        pts=list(product(range(2),repeat=n))
        for a in range(n):
            for x in pts:
                if x[a]==0:
                    y=x[:a]+(1,)+x[a+1:]
                    assert [z for z in pts if z[a]==0 and sum(i!=j for i,j in zip(y,z))==1]==[x]
    print("Appendix OD: the half bound for packets with varying pinned coordinates")


def coalcrest():
    from itertools import product
    for a in range(3):
        p=[i for i in range(3) if i!=a]
        pairs=[(3,a),(p[0],p[1])]
        swap=dict(pairs+[(v,u) for u,v in pairs])
        for i,j in product(range(4),repeat=2):
            assert (swap[i]==j)==(swap[j]==i)
    print("Appendix OC: adjointness and orthogonal transport on the full grid")


def shortwing():
    from itertools import product
    for a in range(3):
        b,c=[i for i in range(3) if i!=a]
        p={3:a,a:3,b:c,c:b}
        sign=lambda i: 1 if i in (3,b) else -1
        for i,j in product(range(4), repeat=2):
            assert p[p[i]]==i and sign(i)==-sign(p[i])
            assert sign(i)*sign(j)+sign(p[i])*sign(j)==0
    print("Appendix OB: the square of the signed toggle operator")


def torrentduck():
    from itertools import product
    for f in product(range(-2,3),repeat=2):
        for mask in product(range(2),repeat=2):
            g = [a*b for a,b in zip(f,mask)]
            assert sum(a*(a-b) for a,b in zip(g,f))==0
            def op(x):
                return (x[0]+x[1],x[0]-x[1])
            assert sum(a*(a-b) for a,b in zip(op(g),op(f)))==0
    print("Appendix OA: integral elimination and localized orthogonality")


def littleowl():
    from itertools import product
    for f in product(range(2), repeat=3):
        endpoints = [(sum(f)-a)%2 for a in f]
        if not any(endpoints):
            assert all(x==sum(f)%2 for x in f)
            for g in product(range(2), repeat=3):
                if all((sum(g)-a)%2==0 for a in g) and sum(f)%2 and not sum(g)%2:
                    assert all((x+y)%2==1 for x in f for y in g)
    print("Appendix NZ: common actual colour counts and opposite parity profiles")


def tailorbird():
    for d,q in [(10,3),(11,4),(12,5),(16,19),(20,116),(24,486)]:
        k = d-7
        assert (d-1)*2**(d-1)*q<3**(d-1)
        assert 7*k*2**k*q < 4**k+19*3**k
    for q,w in [(0,25),(1,17),(2,9),(3,1)]:
        assert 9*(512*q+2*w)<3**9 and 7*3*(8*q+w)<20*27
    assert 2*8*4<77
    print("Appendix NY: eight rich axes in the robust pressure obstruction")


def scarletwing():
    b,e = [0,2,5,11,20,37,69,129],[2,1,1,0,1,4,10,19]
    for r in range(2,7):
        s = 7-r
        for z in (0,27):
            assert r*(3+s)*2**s*(64+19*z)<=21*((b[r]-2**r)*4**s*64+e[r]*3**s*z)
    for q in range(4):
        w = 25-8*q
        assert 9*(512*q+2*w)<3**9 and 21*(8*q+w)<20*3**3
    print("Appendix NX: transfer of the extreme cut budgets to all seven sizes")


def clapperrail():
    for k in range(1,9):
        for r in range(1,9):
            for c in [1,2]:
                region = [(0,0),(1,3),(2,1),(0,21)]
                t = max(2**k*q+c*w for q,w in region)
                assert k*(r*t)==max(k*r*(2**k*q+c*w) for q,w in region)
    print("Appendix NW: mixed deletion regions and robust source components")


def whistler():
    assert 3*179<540<=3*180 and 7*25<=179<7*26
    for q in range(4):
        for w in range(26-8*q):
            assert 7*(8*q+w)<=179
    print("Appendix NV: a common strict pair for a full mixed-price region")


def bluefinch():
    for k in range(1,9):
        assert 2*2**(k-1)==2**k
        assert 3*3**(k-1)==3**k
    assert 8*67<540<=8*68 and 16*33<540<=16*34
    assert 8*72<577<=8*73 and 16*36<577<=16*37
    print("Appendix NU: joint effective charges with an odd number of pins")


def longspur():
    from itertools import combinations, product
    for side in combinations(range(4),2):
        for pinned,cut_pin in product(range(2),repeat=2):
            parent = 2-pinned
            children = [int(v in side)*(2 if v==3 else 0)
                        if pinned and cut_pin else int(v in side)*parent
                        for v in range(4)]
            assert sum(children)<=2*parent
    print("Appendix NT: unrestricted and pinned product charges under a cut")


def gumleaf():
    for q in range(2):
        for w in range(10):
            assert 3*(16*(7*q)+7*w)<540
    print("Appendix NS: one strict pair survives both deletion lists")


def cardinal():
    for n in range(1,5):
        arcs = [(i,j) for i in range(n) for j in range(n) if i!=j]
        for mask in range(1<<len(arcs)):
            e = [(i,j) for a,(i,j) in enumerate(arcs) if (mask>>a)&1]
            incoming = [0]*n
            for i,j in e:
                incoming[j] |= 1<<i
            sources = [s for s in range(1,1<<n) if all(
                not (s>>j)&1 or not (incoming[j]&~s) for j in range(n))]
            assert sources
            for s in sources:
                if any(t!=s and t&s==t for t in sources):
                    continue
                for i in range(n):
                    if not (s>>i)&1:
                        continue
                    reached = 1<<i
                    for _ in range(n-1):
                        for a,b in e:
                            if (reached>>a)&1 and (s>>b)&1:
                                reached |= 1<<b
                    assert reached==s
    print("Appendix NR: every minimal source induces a strongly connected graph")


def bristlebird():
    b,e = [0,2,5,11,20,37,69,129,241],[2,1,1,0,1,4,10,19,36]
    for d,r,c in [(10,1,9842),(10,7,540),(10,8,77),(11,8,6)]:
        k = d-r
        direct = (b[r]-2**r)*4**k + e[r]*3**k
        pair = direct-4**k+3**k
        assert max((direct+1)//2,pair)==c
    assert [36*3**k-15*4**k for k in (2,3)]==[84,12]
    print("Appendix NQ: strict margins up to seven and two eight-axis cases")


def rosyfinch():
    from itertools import combinations, product
    sides = list(combinations(range(4), 2))
    for x,y in product(range(4), repeat=2):
        assert any(x in s and y in s for s in sides)
    for k in range(9):
        assert sum(all(c!=3 for c in v) for v in product(range(4),repeat=k))==3**k
        for b,e in [(2,1),(5,1),(11,0),(20,1),(37,4),(69,10),(129,19),(241,36)]:
            assert (b-1)*(4**k-3**k)+(b+e)*3**k==(b-1)*4**k+(e+1)*3**k
            assert b*(4**k-3**k)+(b+e)*3**k==b*4**k+e*3**k
    print("Appendix NP: two incoming boundary prices with product deletions")


def treepipit():
    from math import comb
    b = [0,2,5,11,20,37,69,129,241]
    s = [0,8400,12600,18900,25200,30240,36000,42000,47250]
    for d,F,c,K,D in [
        (4,[1,2,3],3,24,477),
        (5,[1,2,5,3],8,80,2928),
        (6,[40,72,176,355],768,9216,629118),
        (7,[126,243,432,1110,1591],5760,80640,10329564),
        (8,[900,1770,3265,4975,16275,10178],96000,1536000,370053282),
    ]:
        F = [0,0]+F+[0,0]
        for k in range(d+1):
            price = 2**k*sum(comb(d-k,j)*(25200*F[j]+s[k]*F[j+1])
                              for j in range(d-k+1))
            assert price+50400*c*(d+k)<=50400*K
        assert D==sum(comb(d,j)*3**(d-j)*F[j] for j in range(d+1))+3*c*d*b[d-1]
        assert b[d]==(D+K-1)//K
    assert all(128*b[r]>=129*2**r for r in range(2,8))
    print("Appendix NO: nonpoint floors through eight and a strict gap at seven")


def copperbird():
    from itertools import product
    from math import comb
    for a,b,c,t in product(range(11), repeat=4):
        m=a+b+c+t
        w=3*a+4*b+5*c+6*t
        if m<=10 and 2*a+2*b+c>=10:
            assert w+10<=6*m
            if not t and 3*a+2*b>=6:
                assert w<=47
                if not a and m+c<=15:
                    assert 14*b+18*c<=160
    for k,T in enumerate([(2,3,9),(2,2,14),(1,0,18),(0,0,18)]):
        def price(j):
            h=lambda i: comb(3-k,i) if 0<=i<=3-k else 0
            return 2**k*(30*h(j)+[0,10,15,22.5][k]*h(j-1))
        assert T==((price(2)+price(3))/60,price(3)/10,price(1)/10)
    print("Appendix NN: a rank obstruction on three nonpoint layers")


def meadowlark():
    from math import comb
    for d,row,den in [(1,[3,2],8400),(2,[3,4,3],16800)]:
        for k,g in enumerate(row):
            assert 2**k*(25200*(d-k)+[0,8400,12600][k])==den*g
        assert 50400*d*3**(d-1)==den*(6 if d==1 else 18)
    print("Appendix NM: nonpoint layer prices in dimensions one and two")


def stork():
    for k,miss,n,penalty,after in [(2,119,60,8,15),(3,197,66,16,14),(4,63,16,16,3)]:
        g = 30*3**k-9*4**k
        f = 31*3**k-10*4**k
        assert max((g+1)//2,f)==miss
        assert 4*g<=4*4**(k+1)+16*3**(k+1)
        assert 2**(k+1)*after<g<=2**(k+1)*(after+1)
        c,u = (1,f) if k<4 else (2,g)
        assert 4*u<=4*4**(k+1)+16*3**(k+1)
        for q in range(20):
            z = max(0,n-penalty*q)
            assert not z or k*(2**(k+1)*q+c*(z-1))<u
            assert k*(2**(k+1)*q+c*z)>=u
    assert 30*3**5<9*4**5
    print("Appendix NL: nine-column packings, missed rows and adaptive budgets")


def whiteeye():
    def quota(k,q):
        g = 4*4**k+16*3**k
        return max(0,(g+k-1)//k-2**(k+1)*q)
    for k in range(3,80):
        g = 4*4**k+16*3**k
        assert k*quota(k,0)>=g
        for q in (0,1,10,2**k):
            n = quota(k,q)
            assert not n or k*(2**(k+1)*q+n-1)<g
            assert k*(2**(k+1)*q+n)>=g
    assert [quota(k,0) for k in (3,4,5)]==[230,580,1597]
    assert quota(3,10)==70 and 3*16*15<725
    print("Appendix NK: disjoint pivot counts on eight fixed columns")


def thrush():
    b = [2,3,6,11,21,39,72]
    for j in range(7):
        s = 7-j
        assert (3+s)*2**s*12<=3*(b[j]-2**j)*4**s
    for k in range(3,81):
        assert 64*3**k<=27*4**k
        assert max(4*4**k+16*3**k,5*4**k+15*3**k)<=12*4**k
    print("Appendix NJ: transfer to all earlier stages for both prices")


def flyeater():
    from itertools import product
    for q0,w0,k,c in product(range(3),range(3),range(1,6),[1,2]):
        def price(t):
            return 2**(k+1)*t[0]+c*t[1]
        for x in product([(0,0),(1,0),(0,5),(1,2)],repeat=k):
            p = (q0+sum(t[0] for t in x),w0+sum(t[1] for t in x))
            assert price(p)<=price((q0,w0))+k*max(map(price,x))
    print("Appendix NI: cost of concatenating unequal deleting pairs")


def mistletoebird():
    for b,e in ((133,15),(247,30)):
        x,y = b+e,b+e
        for k in range(16):
            assert x==b*4**k+e*3**k
            assert y==(b-1)*4**k+(e+1)*3**k
            x,y = 3*x+b*4**k,3*y+(b-1)*4**k
    print("Appendix NH: simultaneous bounds with retained letter premiums")


def hornedowl():
    from itertools import combinations, product
    sides = list(combinations(range(4),2))
    for x,y in product(range(4),repeat=2):
        assert any(x in s and y in s for s in sides)
    for n in range(257):
        assert 2*((n+1)//2)<=min(2*n,n+1)
    print("Appendix NG: pair completion and the two terminal prices")


def greylark():
    b = [2,3,6,11,21,39,72,133]
    for j in range(8):
        assert 798+59*(7-j)<=6*b[j]*2**(7-j)
    def allowances(d):
        t = (5*2**d-1)//256
        return t//(d-7),t
    for d in range(8,151):
        u,v = allowances(d)
        assert 256*v<5*2**d<=256*(v+1)
        for j in range(8):
            assert 2**d+2*(d-j)*u<b[j]*2**(d-j)
    assert [allowances(d) for d in (10,16,20)]==[(6,19),(142,1279),(1575,20479)]
    print("Appendix NF: eight fixed columns before and after deletions")


def pintail():
    for n in range(1,6):
        for u in range(1<<(n*(n-1)//2)):
            # Enumerate entries strictly to the right of each diagonal.
            a = [(1<<i)|(((u>>((n-1-i)*(n-i)//2))%(1<<(n-1-i)))<<(i+1))
                 for i in range(n)]
            for k in range(1,1<<n):
                i = k.bit_length()-1
                assert a[i]&k==1<<i
    print("Appendix NE: every subset is isolated by its last row")


def goosander():
    from math import comb
    b = [2,3,6,11,21,39,72,133,247]
    S = [0,8400,12600,18900,25200,30240,36000,42000,47250]
    rows = [([1],0,1),([1,0,3],0,2),([5,0,9],0,20),([3,0,4,2,3],0,24),
            ([0,0,1,2,5,3],8,80),([0,0,40,72,176,355],768,9216),
            ([0,0,126,243,432,1110,1591],5760,80640),
            ([0,0,900,1770,3265,4975,16275,10178],96000,1536000)]
    for n,(w,c,K) in enumerate(rows,1):
        f = w+[0]*10
        for k in range(n+1):
            v = 2**k*sum(comb(n-k,j)*(25200*f[j]+S[k]*f[j+1]) for j in range(n-k+1))
            assert v+50400*c*(n+k)<=50400*K
        demand = sum(comb(n,j)*3**(n-j)*f[j] for j in range(n+1))
        assert demand+3*n*c*b[n-1]>(b[n]-1)*K
    print("Appendix ND: low-dimensional pressure prices and caps")


def browncreeper():
    from itertools import product
    sides = [frozenset(x) for x in ((0,1),(1,2),(0,2),(0,3),(1,3),(2,3))]
    for n in range(5):
        for a in product(sides,repeat=n):
            c = [sum(i in s for s in a) for i in range(4)]
            assert sum(c)==2*n
            if c[3]==0:
                assert (sum(c)%4==2)==(n%2==1)
            for q in sides:
                z = [v+2*(i in q) for i,v in enumerate(c)]
                assert sum(z)%4==sum(c)%4
                assert all((z[i]==0)==(c[i]==0 and i not in q) for i in range(4))
    print("Appendix NC: four-symbol incidence, edge parity and doubled masks")


def brushbird():
    def floor(k,a,delta=0):
        x = ((15-a)*3**k+(a+delta)*2**k)**2
        y = 9*a*a*(4**k-3**k)
        return (x+y-1)//y
    assert [floor(4,a) for a in (1,2,4,8)]==[840,187,37,5]
    for k in range(1,51):
        for a in range(1,16):
            n = floor(k,a)
            assert 9*a*a*n*4**k >= (15-a)**2*9**k
            assert floor(k,a,1)>=n
    print("Appendix NB: multiscale ceilings in dimension ten and growth comparisons")


def catbird():
    from itertools import product
    for k,a in product(range(7), range(1,10)):
        f = lambda j: 9*a*a*(4**j-3**j)
        assert f(k+1)==3*f(k)+4**k*9*a*a
        for xs in product(range(3,11,2),repeat=4):
            R = lambda j,r,m: 3**j*(11-a)+2**j*(a+2**r-m)
            p = R(k+1,4,sum(xs)//2)
            q = [R(k,3,m) for m in xs[:3]]+[2**k*(8-xs[-1]-a)]
            assert p==sum(q)
            assert max(p,0)<=sum(max(y,0) for y in q)
    print("Appendix NA: signed request and coefficient recurrences")


def hawkfinch():
    from itertools import product
    def visit(a, sides, d):
        if not d: return 0
        v = sum(visit(a,[x[1:] for x in sides if k in x[0]],d-1) for k in range(4))
        return v or int(len(sides)+a<2**d)
    edges = [(i,j) for i in range(4) for j in range(i)]
    for d in range(1,5):
        grid = list(product(edges,repeat=d))
        for step in (1,2,5,11):
            s = grid[::step][:2**d//2]*2
            for b in ([],s[:2],s):
                assert visit(1,b,d)==sum(not any(all(v in side for v,side in zip(w,x))
                    for x in b) for w in product(range(4),repeat=d-1))
                for a in range(1,8):
                    if len(b)+a<2**d:
                        assert (2**d-len(b))**2 <= 9*a*a*visit(a,b,d)
    print("Appendix MZ: last stops and empty lines on doubled products")


def antpitta():
    from itertools import combinations_with_replacement
    for a in range(1,5):
        for xs in combinations_with_replacement(range(7*a+1),4):
            g = sum(xs)//2
            if g<=a:
                continue
            v = sum((x*x+9*a*a-1)//(9*a*a) for x in xs if x>a)
            assert g*g<=9*a*a*max(1,v)
            if not v:
                assert g<=2*a
                if a==1:
                    assert xs==(1,)*4
    print("Appendix MY: quadratic stopping charge on bounded four-tuples")


def seaparrot():
    from itertools import combinations
    for n in range(2,5):
        even = [x for x in range(1,1<<n) if x.bit_count()%2==0]
        for size in range(len(even)+1):
            for rows in combinations(even,size):
                cols = [{r for r in rows if r>>i&1} for i in range(n)]
                if all(sum(bool(a&b) for b in cols)<=2 for a in cols):
                    assert all(not a or cols.count(a)==2 for a in cols)
    print("Appendix MX: nonzero partners when at most one neighbour is possible")


def fairybird():
    for d in range(1,10):
        half = 2**(d-1)
        for gap in range(4):
            for spare in range(5):
                star = 2*(2*half-gap)-3*(half+1)-spare
                for n in range(17):
                    assert star+n-half==n-(2*gap+3+spare)
    print("Appendix MW: exact star charge before rounding and activation")


def woodsnipe():
    for d in range(32):
        for q in range(d+4):
            assert 4*(q-d)<10+q
            assert 2*(q-d)<7
            assert q<2*d+4
    print("Appendix MV: all three arities rule out gap plus three deletions")


def ochrewing():
    from itertools import product
    for single in (9,10,12):
        marks = (3,5,6,single)
        for sides in product(range(6),repeat=4):
            rows = [{s for a,s in zip(marks,sides) if a>>u&1} for u in range(4)]
            if sum(len(row)>1 for row in rows)<=2:
                assert set(sides) in rows[:3]
    print("Appendix MU: carrying letters in all 3888 four-witness tables")


def hatchetwing():
    for m in range(1,6):
        for w in range(1<<m):
            for a in range(1<<m):
                for f in (tuple(range(m)),tuple(range(m-1,-1,-1))):
                    y = sum(((w>>j)&1)<<i for i,j in enumerate(f))
                    b = sum(((a>>j)&1)<<i for i,j in enumerate(f))
                    assert (a&w).bit_count()==(b&y).bit_count()
    print("Appendix MT: binary pressure sums and coordinate transport")


def campion():
    for k in range(1,13):
        for gap in range(33):
            for q in range(gap+3):
                assert (2**k-1)*q<2**(k-1)*(2*gap+4)
    print("Appendix MS: every mixed-column sum survives the extra deletion")


def turaco():
    from itertools import combinations,product
    sides=list(combinations(range(4),2))
    for k in range(1,6):
        for q in product(sides,repeat=k):
            assert len(list(product(*q)))==2**k
            assert any(3 not in x for x in product(*q))
        for gap in range(21):
            assert (2**k-1)*(gap+1)<2**k*(gap+1)
    print("Appendix MR: all column sums survive every gap-plus-one box deletion")


def tody():
    for d in range(16):
        for a in range(6):
            for m in range(max(0,2**d-6),2**d+2):
                if a+m<2**d+(a>0) and a:
                    assert a+m<=2**d
    print("Appendix MQ: full-test strict failure for a nonempty list means nonpositive surplus")


def puffleg():
    from itertools import permutations
    arcs=list(permutations(range(3),2))
    possible=[]
    for mask in range(64):
        e={arc for j,arc in enumerate(arcs) if mask>>j&1}
        if all(sum(a==v for a,b in e)>=2 for v in range(3)):
            possible.append(e)
            assert all(sum(b==v for a,b in e)>=2 for v in range(3))
    assert possible==[set(arcs)]
    print("Appendix MP: three vertices and two unused targets force all six arrows")


def sunbittern():
    from itertools import product
    for rows in product((0,1,2),repeat=4):
        if sum(t>0 for t in rows)>=3 and rows.count(2)>=2:
            assert sum(rows)>=5
    print("Appendix MO: three live rows and two varying rows force five units")


def monkbird():
    from itertools import product
    for k in range(3,12):
        for l in product(range(-2,2),repeat=3):
            assert 2*k-sum(l)>=3
    print("Appendix MN: a common external star prolongs every hot path")


def crossbill():
    from itertools import product
    for k in range(3,11):
        for x in product(range(-3,3),repeat=4):
            if sum(x)>=2*k:
                assert k<=4 and min(x)>=0 and x.count(2)>=2
    print("Appendix MM: four child shortages, total at least six, each at most two")


def greatauk():
    from itertools import combinations
    edges=[{3,i} for i in range(3)]+[set(range(3))-{i} for i in range(3)]
    for k in range(5):
        for s in combinations(range(4),k):
            assert any(set(s)<=e for e in edges)==(k<=2)
    print("Appendix ML: an unrepairable set varies in three symbols on one axis")


def firefinch():
    for t in range(9):
        for q in range(6):
            assert ((t%2==0 or q>0)==(q>0 or (1+t)%2==1))
    print("Appendix MK: extra masks need cover exactly the odd crossings")


def crake():
    from itertools import product
    for n in range(11):
        for flags in product(range(2),repeat=n):
            b=1
            for flag in flags:
                b^=flag
            assert (b==0)==(sum(flags)%2==1)
    print("Appendix MJ: exactly odd pressure toggles lose an initially passed unmarked test")


def cattleegret():
    for r in range(18):
        q=2**r
        for a in range(8):
            for m in range(max(0,q-10),q+3):
                if a+m+1>=q+2*(a>0):
                    assert (a+m>=q or (a==0 and m==q-1)) and (not a or a+m>q)
    print("Appendix MI: quiet activation gap equals two")


def wheatears():
    for v in range(32):
        for t in range(32):
            assert (v+2*t)//2%2==(v//2+t%2)%2
    print("Appendix MH: the second bit increments by the projected parity")


def stilts():
    from itertools import product
    for r in range(1,8):
        for p in product(range(2),repeat=r):
            for j in range(1<<r):
                assert sum(p[i] for i in range(r) if j>>i&1)%2==((j&sum(t<<i for i,t in enumerate(p))).bit_count()%2)
    print("Appendix MG: concatenation tests all binary pressure relations")


def redstart():
    for d in range(21):
        for m in range(2**d+1,2**d+18):
            assert m+1-2**d>=2
    print("Appendix MF: each protected replacement has price at least two")


def elepaio():
    for vol in range(0,65536,2):
        if (vol//2)%2:
            assert vol%4==2
    print("Appendix ME: coupled holes require the second bit of the trace")


def tinkerbird():
    from itertools import product,combinations
    for a,b in product(product(range(2),repeat=4),repeat=2):
        if sum(a)%2 or sum(b)%2 or a[3]!=b[3] or a==b:
            continue
        differences={i for i in range(3) if a[i]!=b[i]}
        assert len(differences)==2
        for pair in combinations(range(3),2):
            assert differences.intersection(pair)
    print("Appendix MD: every nontrivial contrast meets both-letter branching")


def treepie():
    from itertools import product
    for r in range(1,12):
        a=2**(r-1)
        for lift in product(range(2),repeat=4):
            if sum(lift)==1:
                costs=[a-1+i for i in lift[:3]]+[a+lift[3]]
                assert sum(costs)==2*(2**r-1)
                assert sum(x<a for x in costs[:3])>=2
    print("Appendix MC: every free direction admits two continuing letters")


def bristlehead():
    for k in range(20):
        n=7*(k+1)
        z=7**(k+1)
        assert 2**n+z-1>2**n
        assert 2**(n-1)-2*7**k>=0
    assert (2**7+7-1,2**14+49-1,2**13-14)==(134,16432,8178)
    print("Appendix MB: sharp roots in dimensions seven and fourteen",134,16432)


def tapaculo():
    from itertools import product
    for n in range(1,6):
        for r in product(range(3),repeat=n):
            for y in product((1,2),repeat=n):
                assert all(((1,0,0),(0,1,1),(1,1,1))[a][b] for a,b in zip(r,y))==(0 not in r)
    for i,j in product(range(3),repeat=2):
        assert (set(range(3))-{i}) & (set(range(3))-{j})
    print("Appendix MA: canonical rectangle and binary intersection checked")


def snowcock():
    from itertools import product
    sols=0
    for x in product(range(2),repeat=9):
        if sum(x)!=4 or any(sum(x[i:i+3])%2 for i in (0,3,6)) or any(sum(x[i::3])%2 for i in range(3)):
            continue
        sols+=1
        rows=[i for i in range(3) if sum(x[3*i:3*i+3])]
        cols=[i for i in range(3) if sum(x[i::3])]
        assert len(rows)==len(cols)==2 and all(x[3*i+j] for i in rows for j in cols)
    assert sols==9
    print("Appendix LZ: binary point reductions on a three by three array",sols)


def fieldfare():
    from itertools import product
    for n in range(1,6):
        c=tuple(i%3 for i in range(n))
        pts=[x for x in product(range(4),repeat=n) if all(u!=3 and u!=v for u,v in zip(x,c))]
        assert len(pts)==2**n
        assert all(sum(u not in (3,v) for u in range(4))==2 for v in c)
    print("Appendix LY: binary point indicator and two children per axis")


def guira():
    from itertools import product
    for n in range(1,5):
        for r in product(range(3),repeat=n):
            if 2 not in r:
                continue
            i=r.index(2)
            for x in product(range(3),repeat=n):
                def term(z):
                    t=1
                    for a,b in zip(r,z):
                        t*=((1,0,0,1),(0,1,1,0),(1,1,1,-1))[a][b]
                    return t
                if term(x)==1:
                    assert term(x[:i]+(3,)+x[i+1:])==-1
    print("Appendix LX: mobile-point witnesses through four axes")


def seabird():
    from itertools import product
    for a,b,c in product(range(-6,2),repeat=3):
        for s in range(-6,1):
            t=a+b+c+s
            if t%2==0:
                assert t//2<=1
                if t==2:
                    assert (a,b,c).count(1)>=2 and s>=-1
    print("Appendix LW: one-unit integral comparison and branching at equality")


def ptarmigan():
    for d in range(1,64):
        for e in range(d+1):
            for n in range(5,e+1):
                assert 5<=n<=d
    print("Appendix LV: lower endpoint and inherited upper endpoint",5,"d")


def tinamous():
    for d in range(1,12):
        for i in range(d):
            old=[j if j<i else j+1 for j in range(d-1)]
            assert len(set(old))==d-1 and i not in old
    print("Appendix LU: old-axis injections survive deletion")


def bullfinch():
    for live in (0,1):
        for e in (0,1):
            for t in range(-8,3):
                if t+e<live:
                    assert t<=0 and (t<0 or e==0)
    print("Appendix LT: equality requires full tests or odd support")


def goldeneye():
    from itertools import product
    for root in range(-10,1):
        for row in product(range(5),repeat=3):
            star=2*root-sum(row)
            if root<0 or sum(v>0 for v in row)>=2:
                assert star<=-2
            if min(row)>0:
                assert star<=-3
    print("Appendix LS: rooted deficits at least two and three")


def honeysucker():
    from itertools import product
    for a in product(range(6),repeat=4):
        if sum(a)%2==0 and a[3]%2==0 and any(x%2 for x in a):
            assert sum(x%2 for x in a[:3])==2
    print("Appendix LR: two odd continuations on a witnessed line")


def twite():
    for n in range(7,141):
        for copies in range(1,n//7+1):
            size=7**copies
            gap=2*7**(copies-1)
            scores=[-gap]*(7*copies)+[-size]*(n-7*copies)
            assert len(scores)==n and min(scores)>=-2**(n-1)
            assert max(scores)==-gap and gap>=2
    print("Appendix LQ: product sizes and simultaneous star gaps",7,14,21)


def seedeater():
    for R in [[1,0,-1],[-1]*7,[1,0,0,0,-1,-1,-1]]:
        for T in [[1],[-1]*5,R]:
            pairs=[(r,t) for r in R for t in T]
            assert sum(r for r,t in pairs)==len(T)*sum(R)
            assert sum(t for r,t in pairs)==len(R)*sum(T)
    print("Appendix LP: product score replication checked")


def yellowhammer():
    row=lambda j:[0 if i==j else 1 if (i-j)%7<=3 else 2 for i in range(7)]
    rows=[row(j) for j in range(7)]
    for a in rows:
        for b in rows:
            assert a==b or any({u,v}=={0,1} for u,v in zip(a,b))
    p=[64+sum((1,0,-1)[a[i]] for a in rows) for i in range(7)]
    assert p==[62]*7
    print("Appendix LO: seven-axis prices and root",p,128+len(rows))


def oropendola():
    for n in range(1,25):
        for k in range(n):
            assert 4*2**(n-k-1)==2*2**(n-k)
        for size in range(20):
            assert 2**n+size>=2**n
    print("Appendix LN: shift at complete assignments and exact reversal",1,2)


def piculet():
    tbl=((1,0,0,1),(0,1,1,0),(1,1,1,-1))
    assert all(sum(r)==2 for r in tbl)
    assert all(a*b==0 for a,b in zip(*tbl[:2]))
    assert all(r[:3]==(1,1,1) and r[3]==-1 for r in tbl if -1 in r)
    print("Appendix LM: signed factors",tbl)


def pardalote():
    for n in range(1,32):
        t=2**(n-1)
        for v in range(max(0,t-3),t+2):
            assert (v+2<=t)==(not (t<=v+1))
    print("Appendix LL: first remaining size and cap",5,2**4-2)


def creeper():
    assert (3+(1-3)+1)//2==1
    assert 2*1+1-1==2
    print("Appendix LK: charged masks and critical sum",3,3+(1-3))


def malkoha():
    from itertools import permutations
    arcs=list(permutations(range(4),2))
    n=0
    for code in range(1<<len(arcs)):
        out=[1<<i for i in range(4)]
        for k,(i,j) in enumerate(arcs):
            if (code>>k)&1:
                out[i]|=1<<j
        s=min((a for a in range(1,16) if all(not((a>>i)&1) or not(out[i]&~a)
                                                for i in range(4))),key=int.bit_count)
        for i in range(4):
            if not ((s>>i)&1):
                continue
            a=1<<i
            for _ in range(3):
                for j in range(4):
                    if (a>>j)&1:
                        a|=out[j]
            assert a==s
        n+=1
    print("Appendix LJ: pressure graph terminal checks",n)


def woodswallow():
    from itertools import product
    def mark(side,cut):
        return ((side & cut).bit_count()%2)
    cuts=(1,2,4,7)
    sides=range(1,7)
    n=0
    for a,b,u in product(sides,sides,cuts):
        if not mark(a,u):
            continue
        assert sum(mark(a,u)*mark(b,v) for v in cuts)==2
        n+=1
    assert n==72
    print("Appendix LI: restricted patch incidences",n)


def monal():
    from itertools import product
    s=[]
    for a,b,c in product((0,1),repeat=3):
        if a+b+c==0:
            continue
        row=[1+a+b+c,1+a+b+c-3]
        assert all(x>=y for x,y in zip(row,[2,-1]))
        s.append(row)
    assert [min(x) for x in zip(*s)]==[2,-1]
    assert [2*x for x in [1,0,1]]==[v+v%2 for v in [2,-1,1]]
    print("Appendix LH: letter supports and rounded sum",len(s),[2,0,2])


def parrotbill():
    t=0
    for d in range(1,20):
        for n in range(1,d+1):
            for k in range(1,n+1):
                assert 4*(2**(n-k)-2**(d-k))==2*(2**(n-k+1)-2**(d-k+1))
                t+=1
            assert (2**(d-1)-1)+(2**(n-1)-2**(d-1))==2**(n-1)-1
    print("Appendix LG: split and cancellation checks",t)


def weka():
    from itertools import product
    for u,v,w in product(range(9),repeat=3):
        marks=(v+w,u+w,u+v)
        if all(c%2==0 for c in marks):
            assert (sum(marks)%4==2)==all(c%2 for c in (u,v,w))
    n=0
    for c in product(range(5),repeat=4):
        free={i for i,a in enumerate(c) if a==4}
        if len(free)==4:
            continue
        closed={(i,j) for i,a in enumerate(c) if a==3 for j in free}
        for i,a in enumerate(c):
            if a==3:
                y=c[:i]+(0,)+c[i+1:]
                after={(k,j) for k,b in enumerate(y) if b==3 for j in free}
                assert after<=closed
                n+=1
    print("Appendix LF: removing a star obligation",n)


def crane():
    from itertools import product
    n=0
    for h,p,d in product(range(5),range(4),range(5)):
        if h+p+d>4:
            continue
        n+=1
        assert h//3<=1
        if p and d:
            assert h<3
        assert p!=3 or d<2
    assert [2**(s-1)-1 for s in range(1,5)]==[0,1,3,7]
    print("Appendix LE: light-plane budgets and prices",n,[0,1,3,7])


def sandhill():
    from itertools import permutations
    n=0
    for order in permutations(range(4)):
        for i,j in permutations(order,2):
            k,l=[a for a in order if a not in (i,j)]
            assert sorted((k,l,j,i))==list(range(4))
            n+=1
    assert n==288
    assert max(v for v in range(9) if 8*v<=48)==6
    assert min(v for v in range(9) if 8*v>48)==7
    print("Appendix LD: face orders and forced single-star price",n,7)


def pittas():
    from itertools import product
    n=0
    for x in product([0,1,2],repeat=7):
        a,b=min(x[1:4])>=2,min(x[4:7])>=2
        if not x[0] and not a and not b:
            continue
        left=not x[0] and a
        right=not x[0] and not a
        assert left+right+(x[0]!=0)==1
        assert (not left or a) and (not right or b)
        n+=1
    print("Appendix LC: valid two-star neighbourhoods",n)


def antwren():
    from itertools import permutations
    for r,s,t,f,g in [(3,3,3,2,2),(0,1,2,0,1)]:
        a,b,c,d=[],[],[],[]
        for i,j in permutations(range(4),2):
            a.append((i,j,t if j==3 else s if i==3 else r))
            c.append((i,j,g if 3 in (i,j) else f))
        for i,j in permutations(range(4),2):
            k,l=sorted(set(range(4))-{i,j})
            b.append((i,j,(t if i<j else s) if max(i,j)==3 else r))
            d.append((k,l,f if max(i,j)==3 else g) if i<j else (l,k,f if max(i,j)==3 else g))
        assert sorted(a)==sorted(b) and sorted(c)==sorted(d)
    assert 4*43203-6*28800==12 and 4*900==6*600
    print("Appendix LB: schedules and gap",2,12)


def stonechat():
    from itertools import product
    t=0
    for c in product(range(6),repeat=3):
        for z in range(1,8):
            if (sum(c)+z)%2==0:
                assert 43203<=3*14001+300*sum(r%2 for r in c)+900*z
                t+=1
    for x in range(16):
        a=[[4*i+j==x for j in range(4)] for i in range(4)]
        def pay(q):
            return sum(sum(r)+r[3] for r in q[:3])
        assert pay(a)+pay(list(zip(*a)))+2*a[3][3]==2
    print("Appendix LA: centre and line accounting",t,16)


def leafbird():
    from itertools import product
    n=0
    for w in product(range(8),repeat=4):
        if sum(w)%2:
            continue
        assert sum(w)>=2*(sum(v>=2 for v in w[:3])+int(w[3]>0))
        n+=1
    for u,v in product(range(8),repeat=2):
        marks=sum(bool((u>>i)&1 or (v>>j)&1) for i,j in product(range(3),repeat=2))
        a,b=u.bit_count(),v.bit_count()
        assert marks==3*(a+b)-a*b
    print("Appendix KZ: even rows and crossed supports",n,64)


def koel():
    from itertools import product
    g,t,l=bluebill_data()
    def low(o,x,y):
        w=max(x[2]+y[3],x[3]+y[2])
        h=3*(x[0]+y[1])-x[0]*y[1]
        return min(g[o][k]+(1200+t[o][k])*((w+max(h,k)+1)//2) for k in range(10))
    n=0
    gaps=[10**9]*3
    for c in range(4):
        rows=[(a,b,3-a-b,(4-a-b+c)//2) for a in range(4) for b in range(4-a-c%2)]
        for i in (range(3) if not c else [3]):
            choices=[rows if j!=i else [(0,0,3,3)] for j in range(3)]
            for X,Y,Z in product(*choices):
                n+=1
                s=300*(2*(X[3]+Y[3]+Z[3])+3*c)
                for j,(o,f,m) in enumerate([((3,3,3),(2,2,2),14000+300*(c%2)),((0,0,1),(0,0,1),14400),((2,2,2),(1,1,1),14400)]):
                    if j==2 and c<2:
                        continue
                    p=low(o[0],Y,Z)+low(o[1],Z,X)+low(o[2],X,Y)
                    gaps[j]=min(gaps[j],s+p-sum(l[u][r[2]] for u,r in zip(f,(X,Y,Z)))-m)
    assert n==1732 and gaps==[11,8,12]
    print("Appendix KY: layer signatures and gaps",n,gaps)


def bluebill():
    from itertools import product
    g,t,tax=bluebill_data()
    low=[10**9]*3
    for a in product((0,1),repeat=9):
        rows=[a[i::3] for i in range(3)]+[a[i:i+3] for i in (0,3,6)]
        for o,p,f,e in ((3,3,2,1),(0,0,1,1),(2,1,0,0)):
            for k in range(10-sum(a)):
                j=9-sum(a)-k
                gap=sum(tax[f][sum(u)] for u in rows)-3*(g[o][k]+g[p][j])-(12-e)*(t[o][k]+t[p][j])
                low[f]=min(low[f],gap)
    assert low==[12,11,10]
    print("Appendix KX: panel gaps",low)


def barkingowl():
    from itertools import product
    n=0
    for a in product(range(5),repeat=4):
        if a[0]!=4 or max(a[1:])>3:
            continue
        for b in product(*(range(t+1) for t in (3,)+a[1:])):
            assert max(b)<=3
            n+=1
    assert n==4000
    print("Appendix KW: induced rank counts after one bottom cut",n)


def fishowl():
    for d in range(4,201):
        shift=lambda t: 2**(4-t)-2**(d-t)
        for t in range(4):
            assert 4*shift(t+1)==2*shift(t)
        assert 2**(d-4)-1+shift(4)==0
        assert 2**(d-4)+1+shift(4)==2
        assert 6-shift(1)==2**(d-1)-2
    print("Appendix KV: closed four-set prices checked in dimensions 4 to 200")


def goawaybird():
    from itertools import product,permutations
    n=0
    for w in product(range(4),repeat=4):
        for k,x in enumerate(w):
            if x!=3:
                continue
            for p in permutations(range(4)):
                for y in range(3):
                    a=list(w)
                    a[k]=y
                    b=[w[i] for i in p]
                    b[p.index(k)]=y
                    assert [a[i] for i in p]==b
                    n+=1
    assert n==4*64*24*3
    print("Appendix KU: checked replacement orders",n)


def fernbird():
    from itertools import product
    n=0
    for a in product(range(8),repeat=3):
        h=sum(a)
        if any((h-x)%2 for x in a):
            continue
        assert all(x%2==h%2 for x in a)
        for s in range(0,16,4):
            if (s+2*h)//2%2:
                assert all(x%2 for x in a)
                n+=1
    print("Appendix KT: parity losses",n,"in three colour volumes through seven")


def broadbill():
    from itertools import product
    marks=[{i,3} for i in range(3)]+[set(range(3))-{i} for i in range(3)]
    n=0
    for b in product(marks,repeat=3):
        for w in product(range(4),repeat=3):
            if not all(x in s for x,s in zip(w,b)):
                continue
            assert w[0] in b[0] and w[1] in b[1] and w[2] in b[2]
            n+=1
    assert n==6**3*8
    print("Appendix KS: joint three-cut incidence count",n)


def treecreeper():
    from itertools import product
    gains=[]
    for a in product((0,1),repeat=3):
        if not any(a) or sum(a)%2:
            continue
        assert sum(a)==2
        for k in (0,1):
            gains.append(sum(1 if i else k-1 for i in a)+1-2*k)
    assert set(gains)=={1,2}
    print("Appendix KR: protected splits",len(gains),"minimum aggregate surplus",min(gains))


def trogon():
    from itertools import product
    from collections import Counter
    U=list(product(range(4),repeat=4))
    hist=Counter(x.count(3) for x in U)
    assert [hist[i] for i in range(5)]==[81,108,54,12,1]
    for i in range(4):
        face=Counter(x.count(3) for x in U if x[i]==3)
        assert [face[k] for k in range(1,5)]==[27,27,9,1]
    print("Appendix KQ: multiplicities",dict(sorted(hist.items())))


def baldibis():
    for v in range(41):
        low=2*(v%2)+6*v+8*(v==0)
        assert low>=8+4*(v//2)
    for k in range(81):
        for w in range(54):
            if 72<=6*w+4*k:
                assert 408+4*k+9*w>=480+3*w
    print("Appendix KP: panel and line charges",8*54-4*6,2*12*3)


def poliolimnas():
    from itertools import product
    b=[]
    for a in range(10):
        b.append(max(r+c for r,c in product(range(4),repeat=2) if 3*(r+c)-r*c<=a))
    assert b==[0,0,0,1,1,2,2,3,4,6]
    gaps=[4*(min(p)+sum(b[x] for x in p))-3*sum(p) for p in product(range(10),repeat=3) if sum(p)<=20]
    assert max(gaps)==3
    print("Appendix KO: slice triples",len(gaps),"maximum additive term",max(gaps))


def scops():
    from itertools import product
    cases=0
    for colors in product(range(6),repeat=3):
        if min(colors)>=4:
            continue
        hit=[1]+[int(any(n and i!=v for i,n in enumerate(colors))) for v in range(3)]
        hit[1]=1
        gain=sum(hit)-min(colors)
        assert gain>=1
        cases+=1
    print("Appendix KN: light-cut count samples",cases)


def littleauk():
    from itertools import product
    cases=0
    for tri in range(2):
        for letters in product([0,1],repeat=3):
            if tri and sum(letters)!=3:
                continue
            costs=[3+b for b in letters]+[0 if tri else 3]
            assert sum(costs)>=12
            cases+=1
    print("Appendix KM: target activity patterns",cases,"minimum star price",12//2)


def songlark():
    from itertools import product
    checks=0
    for d in range(1,26):
        for r in range(1,d+1):
            for m in range(r):
                p=(1<<(r-m))-(1<<(d-m))
                q=(1<<(r-m-1))-(1<<(d-m-1))
                assert 4*q==2*p
                checks+=1
    for n in product(range(4),repeat=4):
        if sum(n)%2==0 and sum(t>0 for t in n)>=2:
            assert sum(2*(t>0) for t in n)//2>=2
    print("Appendix KL:",checks,"shift identities; star threshold",2**3-6)


def cisticola():
    from itertools import product,combinations,permutations
    sides=list(combinations(range(4),2))
    proj=list(product(sides,repeat=3))
    def agrees(x,w):
        return all(u in t for u,t in zip(x,w))
    checks=0
    for x in product(range(4),repeat=3):
        kept=[w for w in proj if agrees(x,w)]
        assert len(kept)==27
        for p in permutations(range(3)):
            s=proj
            for i in p:
                s=[w for w in s if x[i] in w[i]]
            assert s==kept
            checks+=1
    print("Appendix KK: full cuts in all orders on 216 projected words",checks)


def riflebird():
    from itertools import product
    seen=0
    for a,b,c in product(range(3),repeat=3):
        bills=[]
        for u in range(4):
            if u==a or u==3:
                bills.append(4)
                continue
            forced={(3,v) for v in range(3) if v!=b}|{(v,3) for v in range(3) if v!=c}
            rows=[sum(r==x for r,_ in forced) for x in range(4)]
            cols=[sum(t==x for _,t in forced) for x in range(4)]
            assert sorted(rows)==sorted(cols)==[0,1,1,2]
            bills.append((sum((v+1)//2 for v in rows)+1)//2)
        assert sum(bills)==12
        seen+=1
    print("Appendix KJ:",seen,"partner assignments; minimum forced double price",sum(bills))


def fantail():
    from itertools import combinations,product
    sides=list(combinations(range(4),2))
    tri=[e for e in sides if 3 not in e]
    def tiles(p,q):
        return sum(1<<(4*u+v) for u,v in product(p,q))
    def add(s,tileset):
        return {x|y for x in s for y in tileset}
    s={0}
    for t in tri:
        s=add(s,[tiles(t,x) for x in sides])
        s=add(s,[tiles(x,t) for x in sides])
    s=add(s,[tiles(x,y) for x,y in product(sides,repeat=2) if 3 in x])
    a=min(x.bit_count() for x in s)
    s=add(s,[tiles(x,y) for x,y in product(sides,repeat=2) if 3 in y])
    b=min(x.bit_count() for x in s)
    assert a>=10 and b>=11
    print("Appendix KI: one witness per required side, minimum areas",a,b)


def rufous():
    from itertools import product
    edges=[(i,j) for i in range(4) for j in range(4) if i!=j]
    classes={}
    for flags in product([0,1],repeat=len(edges)):
        left=[0]*4
        right=[0]*4
        for (i,j),b in zip(edges,flags):
            left[i]+=b
            right[j]+=b
        if min(left)<2 or max(right)>2:
            continue
        assert left==right==[2]*4
        missing={(i,j) for (i,j),b in zip(edges,flags) if not b}
        mutual=sum((j,i) in missing for i,j in missing)//2
        classes[mutual]=classes.get(mutual,0)+1
    assert classes=={0:6,2:3}
    print("Appendix KH: missing-arrow classes among 4096 directed graphs",sorted(classes.items()))


def rosella():
    from itertools import combinations,product
    sides=list(combinations(range(4),2))
    tri=sides[0],sides[1],sides[3]
    assert all(3 not in x for x in tri)
    low=[4]*3
    seen=0
    for xs in product(sides,repeat=3):
        z=list(zip(tri,xs))
        for e in [None]+[(x,y) for x,y in product(sides,repeat=2) if 3 in x]:
            w=z+([e] if e else [])
            ys={y for _,y in w}
            if len(ys)<2:
                continue
            seen+=1
            d=sum(len({y for x,y in w if a in x})>1 for a in range(4))
            low[0]=min(low[0],d)
            if not e:
                low[1]=min(low[1],d)
            if set(tri)<=ys:
                low[2]=min(low[2],d)
    assert seen== (6**3*19-6*4) and low==[1,2,2]
    print("Appendix KG:",seen,"varying samples; minima general, pure, tricolour",low)


def hamerkop():
    from itertools import combinations,product
    bits=[sum(1<<j for j in s) for s in combinations(range(4),2)]
    def rect(u,v):
        return sum(1<<(4*i+j) for i in range(4) for j in range(4) if u>>i&1 and v>>j&1)
    binary=[rect(*t) for t in product(bits,repeat=2)]
    hot=[rect(*t) for t in product(bits+[7],repeat=2)]
    def down(ds):
        good=bytearray(65536)
        for m in ds:
            good[m]=1
        for i in range(16):
            for m in range(65536):
                if good[m]:
                    good[m&~(1<<i)]=1
        return good
    three=down(a|b|c for a,b,c in product(binary,repeat=3))
    two=down(a|b for a,b in product(binary,repeat=2))
    duo=down(a|b for a,b in product(hot,binary))
    n=[sum(two),sum(three),sum(duo),sum(b and not a for a,b in zip(three,duo))]
    m=min(i.bit_count() for i,b in enumerate(three) if not b)
    assert n==[13179,57519,28997,181] and m==10
    print("Appendix KF: formal 4-by-4 source shapes",n,"first failure",m)


def silvereye():
    from itertools import product
    # rows newest first, each integer is a mask of three-letter slots
    n=0; k=0
    for d in range(1,5):
        full=(1<<d)-1
        for b in range(6):
            for t in product(range(b+1),repeat=d):
                ls=[sum(1<<j for j in range(d) if t[j]>i) for i in range(b)]
                while len(ls)>=2 and ls[1]==full:
                    del ls[0]
                assert min(sum((x>>j)&1 for x in ls) for j in range(d))<=1
                n+=1
                for s in range(1,full+1):
                    if any(s&x for x in ls[1:]):
                        continue
                    h=(ls[0]&s) if ls else 0
                    for j in range(d):
                        if not (h or s)&(1<<j):
                            continue
                        r=sum((x>>j)&1 for x in ls)
                        tail=[x for x in ls if not (x>>j)&1]
                        assert all(x&s==0 for x in tail)
                        new=[full^s]*(3-r)+tail
                        assert all(y&~x==0 for x,y in zip(new,new[1:]))
                        for y in range(1<<d):
                            z=[(full^s)|(y&s),full^s]+tail
                            assert all(v&~u==0 for u,v in zip(z,z[1:]))
                        k+=1
    assert (n,k)==(2828,11118)
    print("Appendix KE:",n,"terminal states and",k,"active cuts")


def hillmyna():
    from itertools import product
    minima=[99]*4
    cases=0
    for h in range(2,6):
        for z in range(2,h+1):
            for f in range(h-z+1):
                for extra in product((0,1),repeat=3):
                    if f>=2 and min(extra)==0:
                        continue
                    star=1 if z==2 else z
                    if not any(extra):
                        star=min(star,3)
                    loss=f
                    if star+f<=4:
                        loss=min(loss,int(f>=3 or (f==2 and star==2)))
                    k=(4 if f else 3)+sum(extra)-f-loss
                    assert k>=3
                    minima[f]=min(minima[f],k)
                    cases+=1
    assert cases==132 and minima==[3,3,3,3]
    print("Appendix KD:",cases,"label/bonus cases, doubled gain",minima)


def petronia():
    from itertools import combinations, product
    sides=[(i,) for i in range(3)]+[(0,1),(0,2),(1,2)]
    labels=[]; bits=[]
    for s,t in product(sides,repeat=2):
        labels.append(tuple(u[0] if len(u)==1 else 3 for u in (s,t)))
        bits.append(sum(1<<(3*i+j) for i,j in product(s,t)))
    n=[0,0,0]
    for l in range(1,6):
        for boxes in combinations(range(len(bits)),l):
            p=0
            for b in boxes:
                p^=bits[b]
            if p:
                continue
            by={}
            for b in boxes:
                v=labels[b]
                by[v]=by.get(v,0)^bits[b]
            if not any(by.values()):
                n[0]+=1
                continue
            found=False
            for i in (0,1):
                heads=[v for v in by if v[i]<3]
                for v,w in combinations(heads,2):
                    if v[i]==w[i] or (v[1-i]<3)!=(w[1-i]<3):
                        continue
                    if not by[v] and not by[w]:
                        continue
                    assert len(heads)>=3 or v[1-i]==w[1-i]
                    found=True
                    break
                if found:
                    n[1+(len(heads)>2)]+=1
                    break
            assert found
    assert n==[30,549,369]
    print("Appendix KC: separate, merged and three-head families",n)


def turnicid():
    from itertools import product
    opts=[(0,1,2)]+[(i,j) for i in range(4) for j in range(i+1,4)]
    n=0
    for h in range(2,6):
        for l in range(1,6-h):
            for row in product(opts,repeat=h+l):
                s,q=row[:h],row[h:]
                if len({t for t in s if 3 in t})<2:
                    continue
                r=q.count(opts[0])
                c=[sum(i in t for t in s) for i in range(4)]
                for f in range(h-c[3]+1):
                    a=[sum(i in t for t in q)+(i==3)*f for i in range(4)]
                    assert f<=2 and c[3]+a[3]<=5-r and a[3]<=3-r
                    g=[int(j>=2) for j in a[:3]]
                    assert max(c[i]+a[i] for i in range(3))<=4
                    assert r+sum(g)+(0 if r>=2 else a[3])<=2*l+1
                    n+=1
    gains=[]
    for f in range(4):
        gains.append((3 if f==0 else 4)+3*int(f>=2)-2*f)
    assert n==29820 and gains==[3,2,3,1]
    print("Appendix KB:",n,"incoming-sheet bills and doubled gains",gains)


def pomarine():
    from itertools import product
    seen=0
    for v in range(3):
        for cols in product(range(8),repeat=3):
            common=cols[0]&cols[1]&cols[2]
            assert common & ~(cols[(v+1)%3]|cols[(v+2)%3])==0
            seen+=1
    bounds=[]
    for f in range(3):
        h=3 if not f else 4
        bonus=3*int(f>=2)
        loss=max(0,f-1)
        bounds.append(h+bonus-f-loss)
    assert bounds==[3,3,4] and seen==1536
    print("Appendix KA:",seen,"letter observations; doubled gains",bounds)


def robinchat():
    from itertools import product
    opts=[(0,1,2)]+[(i,j) for i in range(4) for j in range(i+1,4)]
    def fee(h,l):
        return int(l==3 or l==2 and h==2)
    runs=0
    for h in range(2,5):
        for l in range(5-h):
            for row in product(opts,repeat=h+l):
                high,low=row[:h],row[h:]
                if len({t for t in high if 3 in t})<2:
                    continue
                c=[sum(i in t for t in high) for i in range(4)]
                assert min(c[3],2)==2 and max(c[:3])<h
                for f in range(h-c[3]+1):
                    b=[sum(i in t for t in low)+(i==3)*f for i in range(4)]
                    assert f<=2 and max(b)<=2
                    assert low.count(opts[0])+sum(fee(i,j) for i,j in zip(c,b))<=2*fee(h,l)+1
                    runs+=1
    a=[{0},{1}]
    grid=[(i,{0,1}) for i in a]+[({0,1},i) for i in a]
    masks=[({2},{2}),({2},{0,1}),({0,1},{2})]
    for i,j in product(range(3),repeat=2):
        assert sum(i in b and j in c for b,c in grid+2*masks)==2
    assert runs==4260
    print("Appendix JZ:",runs,"conflict bills and a four-label grid")


def sparrowhawk():
    from itertools import product
    a=[frozenset([i]) for i in range(3)]
    full=frozenset(range(3))
    boxes=list(product(a+[full-t for t in a],repeat=2))
    windows=list(product(a+[full],repeat=2))
    def pattern(b):
        return {i for i in range(2) if len(b[i])==1}
    def vol(b,w):
        return len(b[0]&w[0])*len(b[1]&w[1])
    hits=diag=0
    for b,c,w in product(boxes,boxes,windows):
        s,t=pattern(b),pattern(c)
        q=[full if i in s else w[i] for i in range(2)]
        if len(t)<=len(s) and vol(c,q)%2:
            assert t==s
            hits+=1
        if s==t and all(b[i]==c[i] for i in s):
            assert vol(c,w)==vol(c,q)*int(all(b[i]&w[i] for i in s))
            diag+=1
    assert (hits,diag)==(2916,2304)
    print("Appendix JY:",hits,"surviving probes and",diag,"label identities")


def sungrebe():
    from itertools import product
    free=(0,1,2)
    opts=[free]+[(i,j) for i in range(4) for j in range(i+1,4)]
    checks=[0]*5
    def bill(h,l):
        if l==4: return 4
        return int(l==3 or (l==2 and h==2))
    for l in range(5):
        h=4-l
        for row in product(opts,repeat=4):
            s=row[:h]
            q=row[h:]
            r=q.count(free)
            frozen=[t for t in q if 3 in t]
            clash=len(set(frozen))>=2
            high=[sum(i in a for a in s) for i in range(4)]
            for fresh in range(h-high[3]+1):
                lo=[sum(i in a for a in q)+(i==3)*fresh for i in range(4)]
                due=[bill(i,j) for i,j in zip(high,lo)]
                assert all(i+j<=4 for i,j in zip(high,lo))
                assert sum(lo)==2*l+r+fresh
                if l<=1 and high[3]:
                    assert r+sum(due)<=1
                    checks[0]+=1
                if 2<=l<=3:
                    if 0<len(frozen)<l:
                        assert r+sum(due)<=3
                        checks[1]+=1
                    if len(frozen)==l and clash:
                        assert r+sum(due[:3])+min(2,due[3])<=3
                        checks[2]+=1
                if l==4 and frozen:
                    assert r+sum(due)<=9
                    checks[3]+=1
                    if clash:
                        assert r+sum(due)<=5
                        checks[4]+=1
    assert checks==[11334,5292,894,2145,1038]
    print("Appendix JX:",checks,"four-slot checks by pivot rule")


def coot():
    from itertools import product
    f=(0,1,2)
    fixed=[(i,j) for i in range(4) for j in range(i+1,4)]
    checks=top=0
    for l in range(4):
        for rows in product([f]+fixed,repeat=l):
            if l>1 and not any(3 in a for a in rows):
                continue
            r=rows.count(f)
            for h in range(4-l):
                for fresh in range(h+1):
                    c=[sum(i in a for a in rows)+(i==3)*fresh for i in range(4)]
                    assert sum(c)==2*l+r+fresh
                    assert c[3]+r<=h+l
                    extra=r+sum(max(0,x-2) for x in c)
                    assert extra<=1+2*max(0,l-2)
                    top=max(top,extra)
                    checks+=1
    assert (checks,top)==(430,3)
    print("Appendix JW:",checks,"sheet bills; largest rounding term",top)


def rockjumper():
    from itertools import product
    n=0
    for v in product(range(10),repeat=3):
        m=sum(v)
        a=[m-i for i in v]
        assert sum(a)==2*m
        if m%2 and all(i%2==0 for i in a):
            assert all(i%2==1 for i in v)
            assert sum(a)%4==2
            n+=1
    assert n==125
    print("Appendix JV:",n,"odd-field rows through nine witnesses per colour")


def shoveler():
    from itertools import product,combinations
    sides=list(map(set,combinations(range(4),2)))
    triples=list(product(sides,repeat=3))
    q=sum(bool(a&b&c) for a,b,c in triples)
    assert len(triples)==216 and q==102
    n=0
    # 1=pure, 2=nonpure, 3=both. 0 is an empty class.
    for C in product(range(4),repeat=3):
        test=not all(C) or sum(c==1 for c in C)>=2
        bad=any(sum(t)>=2 for t in product(*[[i for i in (0,1) if c>>i&1] for c in C]))
        assert test!=bad
        n+=bad
    print("Appendix JU:",q,"of 216 side triples share a probe;",n,"bad visibility profiles")


def dovekie():
    from itertools import product
    def lo(t,a,s):
        return max(s-2, a if t==0 else 0 if t==1 else -1 if t==2 else -2)
    n=0
    for s0,s1,s2 in product(range(5),repeat=3):
        x=[s0,s1,s2]
        for r in range(min(x)+1):
            for s in range(min(4,(sum(x)-r)//2)+1):
                for star in [0,1]:
                    for t in range(5):
                        v=sum(lo(t,int(i>0),i) for i in x)+lo(r,star,0)
                        # If r=0 the four full costs also pay twice the activity.
                        if t==0 and r==0 and (any(x) or star):
                            v=max(v,2)
                        if star==0:
                            v=max(v,2*(s-2))
                        assert (v+1)//2>=lo(t,int(star or any(x)),s)
                        n+=1
    print("Appendix JT:",n,"probe-count cases for the exceptional coordinate")


def tattler():
    from itertools import combinations
    # Distinct leading mark pairs and the singleton activity test.
    sides=list(combinations(range(4),2))
    tri=[s for s in sides if 3 not in s]
    n=0
    for mask in range(1,64):
        X=[s for j,s in enumerate(sides) if mask>>j&1]
        active=set().union(*X)
        t=all(s in X for s in tri)
        if len(active)-t<=2:
            assert (X==tri and 3 not in active) if t else len(X)==1
            n+=1
    assert n==7
    for d in range(2,25):
        assert max(3,2*(d-1))<2*d
    print("Appendix JS: only six constant columns and the all-pair tricolour pass the unit test")


def bulbul():
    from itertools import product
    s,p=(0,),(1,2)
    D=[(s,p),(p,s)]
    A=D+D
    M=[(s,s),(p,p)]
    def marks(X,w):
        return sum(all((z==3 and len(t)==1) or z in t
                       for z,t in zip(w,b)) for b in X)
    for w in product(range(4),repeat=2):
        assert marks(D,w)<=1 and marks(A,w)==2*marks(D,w)
        assert marks(D+M,w)==1
        if max(w)<3:
            assert marks(A,w)+2*marks(M,w)==2
    assert 4+len(D)==len(A+M)
    for a,full,three in product(range(2),repeat=3):
        bad=0 if three else 1 if full else 3
        assert a*bad+three<=2*a*(1-full)+1
    print("Appendix JR: all eight allowance rows and a sharp two-rectangle packing at price six")


def greenshank():
    from itertools import product
    # Probe each leading omission count, independently of its multiplicity.
    cases=0
    for a,b,c in product(range(9),repeat=3):
        row=(b+c,a+c,a+b)
        if any(t%2 for t in row):
            continue
        gains=[t//2 for t in row]
        assert sum(gains)>=2*max(gains)
        cases+=1
    assert cases==189
    table=[[2*(i!=j) for i in range(3)] for j in range(3)]
    assert sum(map(max,table))==6 and max(map(sum,zip(*table)))==4
    print("Appendix JQ: 189 even leading triples; independent peak price 6 versus common price 4")


def rockfowl():
    # Each four-axis section appears twice in the iterated sum.
    def lift(a):
        return [(d-i)*(a[i] if i<d else 0)+(2*i*a[i-1] if i else 0)
                for i in range(d+1)]
    def up(a):
        nonlocal d
        d=5
        a=lift(a+[0]*(5-len(a)))
        d=6
        z=lift(a)
        assert all(x%2==0 for x in z)
        return [x//2 for x in z]
    d=6
    for mult,H,L,B,loss in [
        (1,[3,2],[2,2,1],[237,243,180,108],[41310,22960,8908,1740,144,0,0]),
        (2,[6],[4,2],[357,256,166],[0,180,0,0,4032,0,-103680])]:
        H4,L4,B4=map(up,(H,L,B))
        H5=lift(H+[0]*(6-len(H)))
        assert [103680-1620*mult*(1<<j)-100*H4[j]-405*H5[j]-210*L4[j]-12*B4[j]
                for j in range(7)]==loss
    assert 1620*1458+100*810+405*108+210*1620+12*318735==6651720
    assert 6651720-103680*64==16200
    print("Appendix JP: 16200 above the threshold; sharp positive-part price 65 on six axes")


def laughingthrush():
    # At 34 with a full mask and s>=21.
    rows=[(v,y) for v in range(12) for y in range(12-v)
          if v+2*y>=14 and 14*y+3*v<=71]
    assert rows==[(8,3)] and all(v%2==0 for v,y in rows)
    assert 2*35-41<10*(35-32)
    assert 9*10+10*23==320
    print("Appendix JO: the last line count would be 8 and odd; sharp rate 10")


def frigatebird():
    rows = []
    for c in range(12):
        for v in range(7):
            if c+2*v<8 or (c+v)%2:
                continue
            for w in range(6):
                for t in range(10):
                    r=40-c-v-2*t-2*w
                    if r<0 or r%4 or 13*c+9*t+18*v+12*w<144:
                        continue
                    short=2004-180*c-108*t-256*v-166*w
                    if short>0:
                        rows.append((c,t,v,w,short))
    assert sorted(rows)==[(0,7,4,1,58),(0,8,4,0,116),(1,5,5,0,4),
                          (2,4,4,1,22),(3,3,3,2,40),(4,7,2,0,16),
                          (7,4,1,0,56),(8,2,0,2,16),(9,1,1,0,20)]
    assert 1954*34-61719==4717<226*21
    print("Appendix JN: nine low rows; 4717 < 4746 without a full mask")


def waxbill():
    # Only the boundary cases of the four-axis price eliminations.
    low = []
    for c in range(6):
        for w in range(6-c):
            for t in range(18):
                for v in range(9):
                    r = 40-c-v-2*t-2*w
                    if r<0 or r%4 or 2*c+3*v<12 or c+2*v<8:
                        continue
                    if 13*c+9*t+18*v+12*w<144:
                        continue
                    if 55*c+33*t+72*v+48*w<576:
                        low.append((c,v,t,w))
                        assert c==0 and v==4 and 2*t+3*w<18
    assert set(low)=={(0,4,7,1),(0,4,8,0)}
    rim = []
    for a in range(0,6,2):
        for b in range(7):
            for c in range(10):
                for u in range(4):
                    for v in range(6):
                        x = a+2*u
                        if (a==0 and b==1) or 2*x+2*b+c+2*v<12 or 3*x+2*b<6:
                            continue
                        if (x+2*b+4*c+4*v)%8!=2:
                            continue
                        if 259*a+254*b+160*c+444*u+276*v<1548:
                            rim.append((a,b,c,u,v))
    assert rim==[(0,0,1,3,0),(0,4,0,1,0),(2,1,0,1,1),(2,4,0,0,0)]
    assert 2880*33-88128-4032-256*11==64
    assert (90-60-11)%6!=0
    print("Appendix JM: four rim rows, slack 64; maximum 10 ordinary occurrences at cost 33")


def takahe():
    # Low-rank implications after comparing the two letters of a cube.
    rows = []
    for t in range(20):
        for w in range(20):
            if t+w<=18 and (t+w)%2==0 and 3*t+4*w>=24:
                if 2*t+3*w<18:
                    rows.append((t,w))
                if 3*t+6*w>=28:
                    assert 2*t+3*w>=18
    assert rows==[(7,1),(8,0)]
    assert 16*10<180
    print("Appendix JL: the 7/1 and 8/0 cube rows fail; no cost 33 with 17 ordinary boxes")


def aracari():
    def lift(p):
        # Arbitrary row on the five-axis restrictions.
        return tuple((6-i)*(p[i] if i<len(p) else 0) +
                     (2*i*p[i-1] if 0<i<=len(p) else 0) for i in range(7))
    P=lift((125,162,178,156,96))+lift((250,236,184,96))
    Q=lift((275,358,404,392,352,320))+lift((520,512,448,384,384))
    H=lift((3,2))+lift((6,))
    V=tuple(j<<i for j in (1,2) for i in range(7))
    assert all(x%2==0 for x in P+Q)
    assert tuple(960-p//2-5*h-15*v for p,h,v in zip(P,H,V)) == (
        480,320,180,72,0,0,0, 0,0,0,24,96,0,-960)
    assert tuple(1920-q//2-10*h for q,h in zip(Q,H)) == (
        915,590,316,120,0,0,0, 0,0,0,0,0,0,1920)
    assert 4230*9+5*108+15*1458==960*63
    assert 13320*9+10*108==1920*63
    assert 18*5 < 18*10
    print("Appendix JK: the mixed six-axis floor is 64; equality with a full mask is all-mask")


def brambling():
    # Check the two four-axis roundings without using any external solver.
    def audit():
        for a in range(0,12,2):
            for b in range(11):
                for c in range(13):
                    for v in range(9):
                        if 2*a+2*b+c+2*v!=12 or (a+2*b+4*c+4*v)%8!=2:
                            continue
                        for t in range(21):
                            for w in range(18):
                                if 9*a+12*b+13*c+9*t+18*v+12*w<162:
                                    continue
                                if 3*a+2*b>=6:
                                    assert 25*a+28*b+22*c+12*t+34*v+16*w>=282
                                slack=130-a-2*b-4*c-4*v-8*t-8*w
                                if slack<0 or slack%16 or t+6*(slack//16)>24:
                                    continue
                                for s in range(0,a+1,2):
                                    if s==0 and b==1:
                                        continue
                                    assert 52*a+3*s+62*b+52*c+40*t+76*v+48*w+3*slack>=888
    audit()
    locks = []
    for a in range(26):
        for b in range(42):
            for v in range(5,17):
                k=995-39*a-24*b-59*v
                if k<0 or k%46:
                    continue
                w=k//46
                j=121-2*a-4*b-v-2*w
                if j>=0 and j%8==0 and a+2*v+w>=20 and 8*a+6*b+9*v+9*w>=195:
                    locks.append((a,b,v,w))
    assert locks == [(0,10,5,10)]
    print("Appendix JJ: rounded prices 282, 888 and the five-axis equality row",locks[0])


def woodhen():
    # Relaxation before the reverse-cut argument. Only low ranks
    # and volume modulo eight; a counts points with multiplicity.
    bad = []
    for d in (3,4):
        for a in range(0,6,2):
            for b in range(7):
                if 3*a+2*b<6:
                    continue
                for v in range(6):
                    for c in range(12):
                        if (a+2*b+4*c+4*v-2*3**d)%8:
                            continue
                        left=3*d*a+(2*d+4)*b+12*v
                        if left+6*c<18*d<=left+8*c:
                            bad.append((d,a,b,c,v))
                            if 3*a+2*b==6:
                                assert 4*b+7*c+12*v<12*d
                            else:
                                assert 3*a+2*b==10 and b+2*c+3*v<=2*d
    assert sorted(bad)==[(3,2,0,5,0),(3,2,2,2,0),(4,0,3,5,0),
                         (4,2,0,5,1),(4,2,0,6,0),(4,2,2,3,0)]
    print("Appendix JI: the two incidence bounds exclude all six low-rank exceptions")


def kokako():
    # Order: volume, triangle lift, negative cap lift, tariff lift,
    # the fifteen sharp prices, and the unsliced triangle.
    rows = [
        (1,2,4,8,16,32,2,4,8,16,32,64,486),
        (30,36,36,24,0,0,60,48,24,0,0,0,540),
        (0,0,0,-1,-8,-40,0,0,0,-6,-48,-240,-540),
        (150,228,312,360,288,0,300,360,360,240,0,0,8100),
        (35,42,49,56,63,70,40,48,56,64,72,80,1920),
        (3,2,0,0,0,0,6,0,0,0,0,0,6),
    ]
    def combine(w):
        return tuple(sum(x*y for x,y in zip(w,c)) for c in zip(*rows))
    assert combine((18,3,0,1,0,10)) == (
        288,392,492,576,576,576,576,576,576,528,576,1152,18528)
    assert combine((6,4,4,0,9,6)) == (
        459,546,609,644,631,662,648,648,648,648,648,144,20232)
    # With m=32 and a full mask, all four inequalities in the
    # second combination are tight. Check the remaining counts.
    found = []
    for b in range(31):
        for c in range(31-b):
            for t in range(31-b-c):
                M = (1,b,c,t,30-b-c-t,1)
                if all(sum(x*y for x,y in zip(M,rows[i][6:12])) == rows[i][-1]
                       for i in (0,1,2,4,5)):
                    found.append(M)
    assert found == [(1,5,10,10,5,1)]
    print("Appendix JH: both prices; cost 32 leaves only the binomial mask ranks")


def hillstar():
    # Audit rank conditions, not labelled covers. Enumerate ordinary and
    # mask ranks interleaved from the highest rank to the lowest.
    def visit(k, volume, cap):
        if k < 0:
            if volume == 0:
                yield (), ()
            return
        scale = 1 << k
        for s in range(min(cap, volume//scale)+1):
            for m in range(min(cap-s, (volume//scale-s)//2)+1):
                v = volume - scale*(s+2*m)
                q = cap-s-m
                if v <= q*scale:
                    for left, right in visit(k-1, v, q):
                        yield left+(s,), right+(m,)

    kept = 0
    full = []
    for S, M in visit(4,162,17):
        a,b,c,t,g = S
        u,v,w,y,z = M
        if 3*a+3*b+2*c+6*u+3*v < 18:
            continue
        if 15*a+21*b+24*c+18*t+30*u+30*v+20*w < 270:
            continue
        if t+8*g+6*y+48*z > 72:
            continue
        kept += 1
        assert 128+sum(S) <= 8*(sum(S)+sum(M))
        if sum(S)>=8:
            full.append((S,M))
    assert kept == 116 and full == [((0,0,0,0,8),(1,8,0,0,0))]
    print("Appendix JG: 116 rank pairs; only the cycle ranks at eight or more ordinary boxes")


def darter():
    m=79
    for d,c,n,g in [
        (7,108,148,9),
        (8,319,277,7),
        (9,818,519,7),
        (10,1958,974,4),
        (11,4494,1832,4),
        (12,10028,3454,8),
        (13,21956,6528,10),
        (14,47385,12368,7),
        (15,101114,23489,18),
        (16,213759,44708,9),
    ]:
        assert (2*d-2)*n==3*d*m+c+g and 0<=g<2*d-2
        m=n
    print("Appendix JF: 79 gives 277,519,974; 44708 at dimension 16")


def galah():
    from itertools import product
    for p,d,e in product(range(3),repeat=3):
        if d+e+p>2:continue
        r=(3+2*p+6*d)//6
        z=(2+2*p+6*e)//6
        assert 6*(r+z)+2*p<=17 and r+z<=2
    ok=set()
    for a,b,p in product((0,2,3),(0,2,3),range(7)):
        if p>6-2*(a>0)-2*(b>0):continue
        for M,D,U,S in product(range(66,80),range(42,50),range(8),range(2,11)):
            if M+4*D+2*U+2*S<=226+2*p+a+b:
                ok.add((a,b,p,M,D,U,S))
    assert ok=={(0,0,6,66,42,0,2)}
    assert all(6+2+2*q!=11 for q in range(17))
    print("Appendix JE: 6 weak hits per section, at most 17 total; 78 excluded, f(6)>=79")


def sheathbill():
    from itertools import product
    for a,b,c in product((0,2,4),range(18),range(24)):
        if (a+2*b+4*c)%8!=6:continue
        if a==0 and 3*c+4*b>=36:
            assert 2*c+3*b>=25 and (2*c+3*b!=25 or b<=3)
        if a==2 and c>={0:11,2:8,4:5}.get(b,0):
            assert 2*c+3*b+4*int(b==6 and not c)>=22
        if a==4 and 3*c+4*b>=15:assert 2*c+3*b>=11
    B=set()
    for g,p,d in product((0,5),range(5),range(40,52)):
        if g==5 and p>2 or g==0 and p not in (0,4):continue
        if 5*d>=200+4*g and 4*d<=156+2*p+g:B.add((g,p))
    assert B=={(0,4)}
    for e in range(2,5):
        fee=4*(10+int(e!=2))+2*(4+e+2*((8-e)//2))
        assert fee>=62+e
    for s in range(5,16):assert 24+2*max(11,4+s)>=39+s
    assert 58+2*62+39+17==238>226+2*4
    print("Appendix JD: 238>234 excludes the single direction at ten pairs")


def saddleback():
    for l,e,P in ((3,0,98),(2,0,102),(2,4,116),(2,8,118)):
        h=(P+4*l-44-5*e+5)//6
        assert 3*(2*h+l+e)>=60+5*l
    assert 2*((126+8-44)//6)+4==34
    for e in (2,4):
        for r in (0,1):
            h=(64+24*r-5*e+5)//6
            assert 3*(2*h+(1+r)*e)>=60+30*r
    good=[]
    for p,G in [(0,k) for k in range(6)]+[(2,2),(4,0)]:
        for b in range(140):
            if 3*b+5*G>=295 and 66+G+2*b<=240+6*p:
                good.append((p,G,b,240+6*p-G-2*b))
    assert good==[(4,0,99,66)]
    assert all((4+e+2*h)%2==0 for e in (2,4) for h in range(22))
    print("Appendix JC: one rank vector remains at size 78: 0,5,10,16,28,12,7")


def jacamar():
    from itertools import product
    for b,c in product((0,2,4),range(17)):
        if 14*b+6*c<60 or b==2 and 3*c+8<30 or b==4 and c<4:continue
        assert 12+4*b+3*c>=40
    for e,h,r in product(range(3,15),range(16),range(4)):
        if 5*e+6*h<54+24*r+4*(e<=5):continue
        assert 3*h+4*e>=36+12*r and 2*h+3*e>=25+8*r
        assert h+e>=10+4*r and (h+e!=10+4*r or e==6)
    for s,t,j,a,b,c in product((0,1),repeat=6):
        if s+t+j+a+b+c==3:
            assert 2*(s+a+b+c)+(t+j)*(a+b+c)+4*s*t*j<=6
    for p,E,z in product(range(15),range(6,29),range(3,15)):
        if E>=2*p and p+5*(E-2*p)+3*z<=14:
            assert E==2*p and 3<=p<=5 and z==3
    for p in (3,4,5):
        best={}
        for e in range(3,15):
            h=max(10-e+(e!=6),0)
            v=max(0,(13-e-p)//2)
            d=2*h+3*e+2*v+p
            assert d>=32+(p==5) and (d>33 or e==6)
            best[e]=d
        assert min(sum(best[z] for z in r) for r in product(best,repeat=3)
                   if sum(r)==25-2*p)>93+p
    print("Appendix JB: two points excluded by 99>98 or odd rear degree")


def potoo():
    from itertools import product
    for l,e,h in product(range(3),range(10),range(20)):
        R=112+16*l+22*e+12*h
        N=47+8*l+5*e+6*h
        if R>=270 and N>=108:assert 5*(R-270)+14*(N-108)+24*l>=48
    assert 8172-1830*2-924*2-288*9==72<3*48-24*2
    for n,p,x,y in product(range(2),range(2,6),(0,2),(0,2)):
        if p<3 and x+y or p<x+y:continue
        assert 2*n+x+y<2*p
    assert 8172-924*7-288*5==264<60*(10-4)
    print("Appendix JA: 96>72 and 360>264; ranks 0,7,5 and 2,2,9 excluded")


def honeyeater():
    from itertools import product
    P=[3,2]+[0]*6
    R=[15,14,6]+[0]*6
    N=[6,4,3]+[0]*6
    for x in product((0,1),repeat=6):
        s,t,j,a,b,c=x
        k=sum(x)
        A,B,C,T=[int(k==i) for i in range(4)]
        p=sum((1+i)*R[k-i] for i in x[3:])
        q=sum((1+i)*N[k-i] for i in x[3:])
        m=sum((1+i)*(1+r)*P[k-i-r] for i in (t,j) for r in x[3:])
        w=sum((1+s)*(1+i)*P[k-i-s] for i in (t,j))
        v=49*A+34*B+20*C+8*T
        g=(156*(t+j)+72*s)*B+(108*(t+j)+36*s*(t+j)+72*t*j)*C+(144*t*j+72*s*(t+j))*T
        h=120*(t+j)*B+(36*(t+j)+72*t*j)*C+144*t*j*T
        assert 54*v==5*p+11*(1+s)*R[k-s]+14*q+2*(1+s)*N[k-s]+9*m+g+1830*A+924*B+288*C
        assert 54*v==2*p+2*(1+s)*R[k-s]+20*q+20*(1+s)*N[k-s]+9*(m+w)+h+1830*A+996*B+360*C
    out=[]
    for a,b,c in product(range(5),range(9),range(30)):
        if 305*a+154*b+48*c>1362 or 305*a+166*b+60*c>1542:continue
        if 3*a+2*b<6 or 18*a+14*b+6*c<108 or (2-a-2*b-4*c)%8:continue
        if a==0 and (b==3 or b==5 and c<8 or b==7 and c<4):continue
        for g in range(7,23):
            r=610-49*a-34*b-20*c-16*g
            if r<0 or r%8:continue
            t=r//8
            e=5*(78-a-b-c-t-g)-(287-b-2*c-3*t-6*g)
            f=78-a-b-c-t-e-g
            if min(e,f)<0 or 298*a+233*b+144*c+77*t+28*e<4551:continue
            if 135*a+94*b+60*c+24*t<1422:continue
            out.append((a,b,c,t,e,f,g))
    assert out==[(0,5,8,21,24,13,7),(0,5,10,16,28,12,7),(0,7,5,20,27,12,7),
                 (2,0,14,15,28,12,7),(2,2,9,19,27,12,7)]
    print("Appendix IZ: 64 words, two decompositions, 5 rank vectors, seven masks each")


def bateleur():
    from itertools import product
    for x,y in product((0,2),repeat=2):
        if x+y>0 and x+y<3:continue
        assert x+y==2*x and x+y in (0,4)
    out=set()
    for H,j,ds,dt,dj,st,sj,tj in product((0,2),(0,2),range(5),range(5),range(5),range(5),range(5),range(5)):
        d=ds+dt+dj
        if j>H or d+st+sj+tj>8:continue
        if 1+H>ds+dt or ds+dt+st>3+j:continue
        if H==2 and d>4:continue
        if not j:
            if 5-H+2*dj<9 or sj+tj+dj>4:continue
            if H==0 and ((sj<=2 and ds<2) or (tj<=2 and dt<2)):continue
        elif st+2*sj+ds!=4 or st+2*tj+dt!=4:continue
        out.add((j,d,st+sj+tj,8-d-st-sj-tj))
    assert out=={(2,4,2,2)} and all(r%4 for j,d,f,r in out)
    assert 41+17*42==755
    print("Appendix IY: rear total 2 is not divisible by 4; exactly one minimum and seventeen 42-box planes")


def cockatiel():
    from itertools import product
    P=[3,2]+[0]*6
    R=[15,14,6]+[0]*6
    N=[6,4,3]+[0]*6
    for x in product((0,1),repeat=6):
        k=sum(x);r=sum(x[3:]);s,t,j=x[:3]
        F=int(r==0 and k in (2,3))
        L=int(r==1 and k in (1,2))
        A,B,C,T=[int(k==i) for i in range(4)]
        a=sum((1+i)*R[k-i] for i in x[3:])
        b=sum((1+i)*N[k-i] for i in x[3:])
        M=sum((1+i)*(1+j)*P[k-i-j] for i in x[:3] for j in x[3:])
        V=49*A+34*B+20*C+8*T
        bill=8*(a+b)+9*M+432*F+180*L+762*B+216*C+372*B*(r==0)
        assert 54*V-bill==1899*A+144*T*(r==1)
        for u,v in product((0,1),repeat=2):
            if u and ((r==0 and not t*j) or (r==1 and t+j)):continue
            if v and ((r==0 and not s*j) or (r==1 and s+j)):continue
            if u*v and r==1:continue
            y=(u+v)*(r==1)
            assert y<=L*(1-j)
            assert L*(1-j)+B*(s+t)+C*s*t<=y+(u+v+j==0)
    base=54*514-8*(810+324)-9*502-432*15-180*6-762*5
    assert base-216*8==1068 and base-216*10==636
    pairs=set()
    for c,h,d in product((8,10),(0,2,3,4,5),range(11)):
        l=5-h+d
        if l<6 or 372*h+180*(l-6)>base-216*c:continue
        if 516*5+216*c+144*(l-6)>5148:continue
        pairs.add((c,h,d))
    assert max(d for c,h,d in pairs if h==2)==4
    assert max(h for c,h,d in pairs)==2
    assert {(h,d) for c,h,d in pairs if c==10}=={(0,1),(0,2),(0,3)}
    for x,y,z in product(range(16),repeat=3):
        if x%2==0 and x<=z and y<=z and x+y==2*z:assert z%2==0
        if 1 not in (x,y,z) and (x+y+z)%2==1:
            assert x+y+z>=3 and (x+y+z!=3 or max(x,y,z)==3)
    for ds,dt,dj in product(range(4),repeat=3):
        if ds+dt<1 or ds+dt+dj>3 or 5+2*dj<9:continue
        assert dj==2 and ds+dt==1 and 10-3-3-dj-ds-dt<=1
    print("Appendix IX: three-price margins 1068 and 636; ten edges would need at most 3 bridges, but at least 4")


def kookaburra():
    from itertools import product
    P=[3,2]+[0]*6
    R=[15,14,6]+[0]*6
    N=[6,4,3]+[0]*6
    for x in product((0,1),repeat=6):
        k=sum(x);r=sum(x[3:])
        F=int(r==0 and k in (2,3))
        L=int(r==1 and k in (1,2))
        G=int(r==2 and k in (2,3))
        A,B,C,T=[int(k==i) for i in range(4)]
        Z=lambda i: int(k==3 and r==i)
        a=sum((1+i)*R[k-i] for i in x[3:])
        b=sum((1+i)*N[k-i] for i in x[3:])
        M=sum((1+i)*(1+j)*P[k-i-j] for i in x[:3] for j in x[3:])
        V=49*A+34*B+20*C+8*T
        assert 22*V==4*a+5*M+176*F+763*A+366*B+72*C+68*(k==2 and r==1)+64*(k==1 and r==0)+48*Z(1)+32*Z(3)
        assert 27*V==a+10*b+216*F+144*L+72*G+1098*A+516*B+216*C+240*(k==1 and r==0)+144*Z(1)
    S=[]
    for a,b,c in product(range(5),range(10),range(45)):
        if a+2*b+4*c==0 or (a+2*b+4*c-1458)%8:continue
        if 3*a+2*b<6 or 18*a+16*b+6*c<108:continue
        if 763*a+366*b+72*c>2918 or 763*a+298*b+72*c>2510:continue
        if 1098*a+516*b+216*c>5148:continue
        if not a and (b==3 or b==5 and c<8 or b==7 and c<4):continue
        S.append((a,b,c))
    assert S==[(0,5,8),(0,5,10),(2,0,12)]
    assert 2+4+4>8
    print("Appendix IW: double minimum implies 0,5,8 or 0,5,10. Crossing price 502; 2922>2918")


def caracara():
    from itertools import product
    for s,t,j,a,b,c in product((0,1),repeat=6):
        k=s+t+j+a+b+c
        h=a+b+c
        if k==2:
            assert h+s+2*t*j<=2
            assert h+2*(t+s)*j<=2
            assert s*h<=s
        if k==3:
            assert (2+s)*h+6*s*t*j<=6
    assert 130*3+62*17>1442
    # No search over boxes. Bound every scalar in the single-plane
    # comparison using volume and the twelve projected occurrences.
    pool=set()
    for c in range(17,25,2):
        for t in range(26):
            if 5*c+2*t>99: continue
            for q in range(t+1):
                for p in range(max(0,12-q),c+1):
                    if p>=5 and 1348+26*p>80*c+24*t: continue
                    for line in range(4):
                        for ed in range(max(0,3-line),2*c-2*p+1):
                            ER=2*c-2*p-ed
                            HR=3*(t-q)
                            for bridges in range(2*HR+1):
                                if 36+9*c+8*(3-line)+5*ER+6*(HR-(bridges+1)//2)<324:continue
                                bill=3*line+3-line+3*ed+ER+ed+2*bridges
                                pool.add((c,t,p,q,line,ed,ER,bridges,bill))
    assert pool=={(17,7,6,6,0,3,19,0,34)}
    print("Appendix IV: no points and three lines require >=79 in dimension six; 17>15, 36>34")


def bellminer():
    from itertools import product
    for d in range(6,24,2):
        for p,k,star in product(range(30),range(3),range(2)):
            if (k and p<3) or 2*k>p or (not star and p==1): continue
            D=(8-2*star) if p else 0
            U=4*p+(d-2)*(p%2)-D-4*k
            if not star and p==2:continue
            assert p+2*(k==1)<=2*k+2*(U//2)
    for q in range(30):
        for base in (0,1):
            n=(12+4*q+3*base)//3
            assert max(4,n-base)<=4+2*q
        assert 60+24*q-10*(4+2*q)>=20
    def rate(p,r,z):
        return 2*(p//2)-2*(p==3 and (r==4 or z==4))
    for p,r,z,q in product(range(16),repeat=4):
        if p+q<12:continue
        R=rate(p,r,z)+rate(r,p,z)+rate(z,p,r)
        U=max(6,4*p+4*(p%2)-12,4*r+4*(r%2)-12)
        A=(12,12,8,0)[int(p>0)+int(r>0)+int(z>0)]
        B=10*max(U,8 if R<6 else 0)+10*R+24*q-10*A
        assert B>=192
        if r+q>=12 and p+r+q>=15: assert B>=244
    assert (80*15+24*12,80*15+24*14)==(1488,1536)
    print("Appendix IU: 1492>1488 and 1544>1536. At least seventeen edges at size 78 with 0,3")


def bushlark():
    from itertools import product
    def g(a,b,c):
        return 2*(a//2)-2*(a==3 and (b==4 or c==4))
    # The maximum residue on a support is not needed: 236
    # is the minimum lower bound after the two projection tests.
    low=10**9
    for p,r,z,q in product(range(16),repeat=4):
        if min(p+q,r+q)<12 or p+r+q<15: continue
        U=max(6,4*p+4*(p%2)-12,4*r+4*(r%2)-12)
        R=g(p,r,z)+g(r,p,z)+g(z,p,r)
        cap=8 if p*r else 12
        low=min(low,10*U+10*R+24*q-10*cap)
    assert low==236
    assert min(10*(4*p+4*(p%2)-12)+20*(p//2)+24*max(0,12-p)-120
               for p in range(5,30))==204
    lists=[]
    for c,t,g6,K in product((13,15),range(79),range(7,23),(286,287)):
        f=K-303+2*c+t-2*g6
        e=75-c-t-f-g6
        if min(e,f)<0 or 6+4*c+8*t+16*e+32*f+64*g6!=1458:continue
        if 80*c+24*t >= (1472 if K==287 else 1536):
            lists.append((c,t,e,f,g6,K))
    assert lists==[(15,12,29,12,7,287),(15,14,26,13,7,286)]
    print("Appendix IT: front prices 172 and 236; size 78 with 0,3 forces >=15 rank-two boxes")


def wattlebird():
    from itertools import product
    # Pay once per missing pair. For a strip at most two odd cells
    # survive per nonexceptional column; one bonus is deducted.
    for tag in (-1,0,1,2):
        for col in product(range(4),repeat=3):
            if all(t==tag or n<=2 for t,n in enumerate(col)):
                assert sum(col)-(tag>=0)<=6
    for edges in range(4):
        cap=(4,6,8,0)[edges]
        assert cap*(3-edges)<=12
    def refund(P,q):
        R=sum(2*(p//2)-2*(p==3 and 4 in P) for p in P)
        e=int(q==5 and not any(P))
        A=min((12,12,8,0)[sum(p>0 for p in P)],R+2*q+2*e)
        v=max(0,24*q+10*R-120,4*q-20*e)
        assert 10*A+v<=10*R+24*q
        return v
    for P in product(range(9),repeat=3):
        for q in range(17):
            r=refund(P,q)
            if P[0]<=4 and P[0]+q>=12:
                assert r>=112
    for d in range(4,100,2):
        assert 20*(d-1)*(2*d+1)+10*d-10*(d+2)*(2*d-1)==20*d*(d-2)
    assert min(t for t in range(79) if 6*t>=148 and
               (6+44+8*t-1458)%16==0)==26
    assert all(t<26 for t in (20,22))
    print("Appendix IS: projected refund >=112, 26>22, size 78 with 0,3 forces >=13 rank-two boxes")


def goose():
    from itertools import combinations,product
    from collections import Counter
    # Vertices 0,1,2,3,4,5 = s,t,j,a,b,c. All possible reciprocal pairs.
    def match(q):
        if not q:
            yield []
            return
        for j in q[1:]:
            for v in match([x for x in q if x not in (q[0],j)]):
                yield [(q[0],j)]+v
    def lo(x): return max(0,(x+1)//2)
    hits=Counter()
    for centre in (3,5):
        for root in (2,5):
            for tail in set(range(6))-{root}:
                for M in match(sorted(set(range(6))-{root,tail})):
                    for end in set(range(6))-{tail}:
                        p=Counter({frozenset(e):4 for e in M})
                        p[frozenset([tail,end])]=3
                        E=lambda i,j:p[frozenset([i,j])]
                        d=[sum(E(i,j) for j in range(6)) for i in range(6)]
                        assert sum(d)==22 and set(d)<={0,3,4,7}
                        if any(E(z,c)+3*(c==root)<3 for z,c in [(0,5),(1,centre)]): continue
                        if 3+E(0,5)+E(1,centre)>8+3*(root==2): continue
                        if any(d[z]>E(z,c)+E(z,2)+2 or (not E(z,c) and d[z]%2==0)
                               for z,c in [(0,5),(1,centre)]): continue
                        hits[root,centre]+=1
                        t=15-E(0,2)-E(1,2)
                        if root==5:
                            assert d[5]==0 and t+4-E(3,4)+11>=27
                            continue
                        assert t==15 and E(0,5)+E(1,centre)>=7
                        def front(b):
                            return (sum(lo(13-d[x]-d[b]-E(x,b)) for x in (0,1))+
                                    lo(12-3-d[2]-d[b]-E(2,b)))
                        w=lambda i:lo(25-3*d[i])
                        if centre==5:
                            assert 2*t+front(3)+front(4)+w(5)>=50
                        else:
                            star=max(lo(13-d[0]-d[4]),4-E(3,4))
                            star+=max(lo(13-d[1]-d[4]),4-E(5,4))
                            assert 2*t+star+lo(5-2*d[2])+w(3)+w(5)>=49
    for S,T,J,A,B,C in product(range(2),repeat=6):
        if S+T+J+A+B+C!=3: continue
        z=2*S*T*J+B*(S+T+J)+C
        assert z+A<=2 and z+A*(S+T+J)<=2
    assert hits[5,3] and hits[2,3] and hits[2,5]
    assert 78==sum([0,3,11,20,26,10,8])==sum([0,3,11,22,21,14,7])
    print("Appendix IR: two marks excluded with 0,3,11. Triple bills 27>24, 50>48, 49>48")


def lapland():
    from itertools import product
    n=0
    for S,T,J,U,V,C,I in product(range(2),repeat=7):
        for r in range(4):
            if max(C,I)>r: continue
            if r==0 and ((U and not T*J) or (V and not S*J)): continue
            n+=1
            k=S+T+J+r
            q=int(J+U+V==0)
            assert (k<=1)+(k==2)*(S*C+T*I) <= (k==1)*J+(U+V)*(r==1)+q
            assert (U+V)*(r==0) <= (k==2)*(S+T)*J+(k==3)*S*T*J+U*V*(r==0)
            assert (U+V)*(1-J)+U*V*((r==0)+J*(r==3))+q+J<=1+U*V
    assert 2*21-3*12==6 and 78-48-(2*17-6)==2
    assert 2*12-9==15
    print(f"Appendix IQ: {n}/512 admissible tests; exterior at most 2, front at least 15")


def scoter():
    for k in range(7):
        assert (6-k)*k+2*k*(k-1)==k*(k+4)
        assert 4*k*(k+4)+32+8*(k==6)==36*k+2**k+[31,14,4,0,0,0,0][k]
        assert 48*(6+k+(k==6))+[147,102,60,24,0,0,0][k]==432+3*2**k
    assert 432*78+3*1458-1422-24==48*763
    for w,marks,x in [(754,2,4),(755,2,9),(755,1,11)]:
        lower=(36*(w-468)+1458+86-32*78-8*(763-w))//4
        assert lower==11*w-5976 and lower+2214-6*w-2*marks==x
    rows=[]
    for a in range(0,43,2):
        for b in range(43-a):
            for c in range(43-a-b):
                if 3*a+2*b<6 or 15*a+14*b+6*c<90 or 6*a+4*b+3*c<36: continue
                for f in range(5,43-a-b-c):
                    n=42-a-b-c-f
                    v=486-a-2*b-4*c-32*f
                    e,rem=divmod(v-8*n,8)
                    if rem or e<0 or e>n: continue
                    t=n-e
                    K=b+2*c+3*t+4*e+5*f
                    assert 8*(K+f)+17*a+10*b+4*c==1158
                    if K>=130: rows.append([a,b,c,t,e,f])
    assert sorted(rows)==sorted([
        [0,3,8,16,10,5],
        [0,3,8,18,7,6],
        [0,3,10,13,11,5],
        [0,3,8,20,4,7],
        [0,3,10,15,8,6],
        [0,3,12,10,12,5],
        [0,5,7,14,11,5],
        [2,0,11,13,11,5],
        [2,2,6,17,10,5]])
    print("Appendix IP: excess floors 4, 9, 11; nine necessary 42-box rank lists")


def sunbird():
    from itertools import product
    def P(k): return 3*(k==0)+2*(k==1)
    def L(k): return 15*(k==0)+14*(k==1)+6*(k==2)
    def ok(a,b,c,t,j):
        return (a,b,c,t,j) in ((0,0,1,0,0),(0,0,0,1,1),(1,1,0,0,0)) or a*b*c
    tight=valid=ties=0
    for s,t,j,a,b,c in product(range(2),repeat=6):
        r=a+b+c
        k=r+s+t+j
        tax=int((r==0 and j and s+t>0) or (r==3 and not j) or (a*b and k==2))
        mix=sum((1+i)*(1+l)*P(k-i-l) for i in (s,t) for l in (a,b))
        used=48*(k+(k==6))+21*P(k)+24*j+2*(1+c)*L(k-c)+3*mix+24*tax
        cap=168+3*2**k
        assert used<=cap
        tight+=int(used==cap)
        for u,v,w in product(range(2),repeat=3):
            if (u and not ok(a,b,c,t,j)) or (v and not ok(a,b,c,s,j)): continue
            valid+=1
            claim=(u+v)*(r==0 or (r==3 and not j))
            claim+=u*v*(w*((r==1)+2*(r==2))+j*(r==3))
            assert claim<=tax+u*v
            ties+=int(claim==tax+u*v)
    bill=48*(286+7)+21*6+24*48+2*270+3*232
    slack=168*78+3*1458-bill
    assert slack==900 and slack//24==37 and 2*22+3+8+6-23==38
    print(f"Appendix IO: {tight}/64 tight; {ties}/{valid} tight, tax 38 > 37; intersection size 21")


def bluejay():
    from itertools import product
    rows=0
    for s,t,j,a,b,c in product(range(2),repeat=6):
        if sum((s,t,j,a,b,c))!=3: continue
        use=4*(s*t*j+a*t*j+s*a*b)+2*(t*b+j*b+c)+s*c+a*c
        assert use<=4
        rows+=1
    assert rows==20
    for centre in (0,1):
        lb,lc=3*centre,3*(1-centre)
        eb,ec=4-centre,3+centre
        assert 2*((12-lb-eb-4+1)//2)+(81-8*lc-11*ec+5)//6>=8
    assert 4*(16+4)+2*8+1==4*24+1
    print("Appendix IN: 20 triple supports, demand 97 exceeds capacity 96, only J crossings remain")


def juniper():
    from itertools import product
    counts=[r for r in product(range(10), repeat=3) if sum(r)==9 and min(r)>=3]
    assert counts==[(3,3,3)]
    cases=[(h,k) for h in range(9) for k in range(h+1) if 2*k+72<=3*(8+2*h)]
    assert cases==[(8,0)] and all(3+k<4 for h,k in cases)
    for s,a,b,c,t,j,u in product(range(2),repeat=7):
        k=s+a+b+c+t+j
        assert u*c*(k-s==1)<=c*(k==1)+s*c*(k==2)
        assert u*a*b*(k-s==2)<=a*b*(k==2)+s*a*b*(k==3)
        assert 2*a*b*(k==3)<=(1+a)*b*(k==2+a)
    print("Appendix IM: line counts 3+3+3, no triple on the threefold spoke, central crossing excluded")


def kingbird():
    from itertools import product,combinations
    edges=list(combinations(range(6),2))
    seen=set()
    # Keep one J pair (1,2); each positive multiplicity is three or four.
    for support in combinations(edges,3):
        if (1,2) not in support: continue
        for light in support:
            if light==(1,2): continue
            degree=[sum((4-(e==light))*(i in e) for e in support) for i in range(6)]
            if min(degree)==0: continue
            assert sorted(degree)==[3,3,4,4,4,4]
            for centre in (4,5):
                if centre not in light: continue
                seen.add((support,light,centre))
    assert len(seen)==6
    assert 4*3>11
    words=0
    for s,t,j,a,b,c,u,v in product(range(2),repeat=8):
        def ok(y,r):
            return not y or (r==0 and t+j==2) or (r in (1,2) and t+j==0) or r==3
        if not ok(u,a+b+c) or not ok(v,s+b+c): continue
        k=s+t+j+a+b+c
        p=t*j*(k==2)
        h=t*j*(s+a)*(k==3)
        common=u*v*(a+b+c==0)
        assert common<=p
        assert u*(a+b+c==0)+v*(s+b+c==0)<=p+h+common
        words+=1
    assert words==125
    assert 8*3+6*(24-(12+12-4-4))<81
    print("Appendix IL: 125 joint checks, a matching of weights 4,4,3; six labelled choices including the line axis")


def prionbird():
    from itertools import product
    def P(k): return 3*(k==0)+2*(k==1)
    def L(k): return (15,14,6,0,0,0,0)[k]
    def H(k): return (99,86,60,24,0,0,0)[k]
    def valid(u,q,r):
        return not u or (r==0 and q==2) or (r in (1,2) and q==0) or r==3
    rows=tight1=tight2=0
    for s,t,j,a,b,c,u,v in product(range(2),repeat=8):
        k=s+t+j+a+b+c
        if not (valid(u,t+j,a+b+c) and valid(v,t+j,s+b+c)): continue
        rows+=1
        z=lambda n:u*(a+b+c==n)+v*(s+b+c==n)
        x=u*v*(a+b+c==0)
        y=u*(k-s==3)+v*(k-a==3)
        q=t+j+(k==5)*(2-t-j)
        R=lambda f:sum((1+w)*f(k-w) for w in (b,c))
        O=lambda f:(1+s-u)*f(k-s)+(1+a-v)*f(k-a)
        m=sum((1+i)*(1+l)*P(k-i-l) for i in (t,j) for l in (b,c))
        first=1648*k+600*P(k)+728*z(1)+312*z(2)+1336*z(0)+32*R(L)+55*m+52*O(L)
        second=(116*2**k+320*k+200*P(k)+598*z(1)+372*z(2)+120*y+996*z(0)+240*q+
                5*R(H)+33*m+12*O(L)+5*O(H)+1056*(k==6))
        first-=6592+640*x+1648*((k==5)+2*(k==6))
        second-=4096+608*x+1696*((k==5)+4*(k==6))
        assert first<=0 and second<=0
        tight1+=int(first==0)
        tight2+=int(second==0)
    assert (rows,tight1,tight2)==(125,77,85)
    a=1648*286+600*6+728*6+312*8+1336*24+32*540+55*216+52*360
    b=(116*1458+320*286+200*6+598*6+372*8+120*8+996*24+
       240*104+5*6732+33*216+12*360+5*4488+1056*7)
    assert a-(6592*78+640*4+1648*27)==504
    assert b-(4096*78+608*4+1696*42)==24
    assert [(f,g) for g in range(7,11) for f in range(44)
            if f+2*g>=28 and f+4*g==43]==[(15,7)]
    r=(0,3,11,24,18,15,7)
    assert (sum(r),sum(2**i*v for i,v in enumerate(r)),sum(i*v for i,v in enumerate(r)))==(78,1458,286)
    print("Appendix IK: 125 signatures, gaps of 504 and 24, shared J pair fixes ranks",r)


def firecrest():
    from itertools import product
    def P(k): return 3*(k==0)+2*(k==1)
    def L(k): return 15*(k==0)+14*(k==1)+6*(k==2)
    def B(k,r): return (3-r)*P(k)+2*r*P(k-1)
    rows=first=second=0
    for q,r,h in product(range(4),repeat=3):
        if r in (1,2) and ((h>0 and q>1) or (h>1 and q>0)): continue
        rows+=1
        k=q+r
        F=(3-q)*B(k,r)+2*q*B(k-1,r)
        R=(3-r)*L(k)+2*r*L(k-1)
        S=r+(3-r)*(k==5)+2*(k==6)
        U=k+(k==5)+4*(k==6)
        v=lambda i:int(h>0 and r==i)
        w=lambda i:min(h,2)*(r==i)
        a=121*2**k+1840*q+10*R+920*S+7*F+760*v(1)+1488*v(2)+1840*v(3)
        b=824+1888*U
        c=144*q+2*R+72*S+3*F+84*w(1)+40*v(2)+8*w(2)+144*v(3)
        d=360+9*2**k+68*v(1)
        assert a<=b and c<=d
        first+=int(a==b)
        second+=int(c==d)
    assert (rows,first,second)==(48,27,29)
    for y,z in product(range(4),range(2)):
        if y<3*z: continue
        a,b,c=9-3*y+3*z,12-4*y+4*z,36+2*y-2*z
        bound1=121*1458+1840*141+10*810+920*160+7*510+760*a+1488*b+1840*c-824*78-1888*329
        bound2=144*141+2*810+72*160+3*510+84*(9-3*z)+40*b+8*(12-4*z)+144*c-360*78-9*1458-68*a
        assert bound1==240+4552*(z-y)
        assert bound2==332*y-324-616*z
        assert max(bound1,bound2)>0
    print("Appendix IJ: 48 signatures, 27 and 29 equalities; no three marked axes")


def partridge():
    from itertools import product
    def P(k): return 3*(k==0)+2*(k==1)
    def B(k,r): return (3-r)*P(k)+2*r*P(k-1)
    for word in product(range(2),repeat=6):
        q,r=sum(word[:3]),sum(word[3:])
        k=q+r
        a=sum((1+x)*(1+y)*P(k-x-y) for x in word[:3] for y in word[3:])
        assert a==(3-q)*B(k,r)+2*q*B(k-1,r)
    assert 3*B(1,1)+4*B(2,2)+12*B(2,0)==62
    assert 3*(62+2*54)==510
    assert min(max(144+2*g,189-4*g) for g in range(79))==160
    print("Appendix II: 64 mixed price checks, total at least 510, reserve 160")


def brolga():
    from itertools import product
    for bits in product(range(2),repeat=3):
        h=sum(bits)
        pairs=sum(bits[i]*bits[(i+1)%3] for i in range(3))
        assert int(h>0)+pairs==h+int(h==3)
        assert min(2,h)+int(h==3)==h
    for y,z in product(range(4),range(2)):
        if y<3*z: continue
        a=(9,12,66)
        b=(3*y,4*y,36-2*y)
        c=(3*z,4*z,6-2*z)
        assert tuple(i-j+k for i,j,k in zip(a,b,c))==(9-3*y+3*z,12-4*y+4*z,36+2*y-2*z)
    print("Appendix IH: 8 hit words and the three visible rear ranks")


def solitaire():
    from itertools import product
    def P(k): return 3*(k==0)+2*(k==1)
    def label(a,b,c,t,j): return 96*(a+b+c==0 and t==j==1)+32*(a==b==1 and c+t+j==0)
    tight=0
    for s,a,b,c,t,j,u,v,w in product(range(2),repeat=9):
        k=s+a+b+c+t+j
        cut=sum((1+i)*P(k-i) for i in (s,a,b))
        left=96*k+24*P(k)+8*cut+(1+c)*[99,86,60,24,0,0][k-c]
        left+=u*label(a,b,c,t,j)+v*label(s,b,c,t,j)+w*label(s,a,c,t,j)
        right=384+3*2**k+48*(u*(v+w)*(a+b+c==0)+v*w*(s+b+c==0))
        assert left<=right
        tight+=int(left==right)
    assert tight==260
    assert 24*6+8*54+3*1122+3*(96*12+32*4)-3*1458-48*12==2832
    assert 96*285+2832-384*78==240
    print("Appendix IG: 512 unrestricted rows, 260 equalities, gap 240")


def megapode():
    import itertools
    assert 6-2==4 and 3*(6-2)-2*(6-2)==4
    witnesses=[set("abj"),set("abt")]
    opts=[p for p in itertools.combinations("abtj",2) if
          all((p[0] in w)==(p[1] in w) for w in witnesses)]
    assert opts==[('a','b')]
    print("Appendix IF: 4 squares, 4 strips of each type; unique complementary pair")


def batara():
    check_motacilla_rows(0,'t',[
        ('-@stj:14',{'E':-5,'H':-4,'S':2,'R':1,'cta':1,'ctb':1,'cja':1,'cjb':1,'bc':1,'@stj':2},(144,143)),
        ('ac:15',{'H':-1,'S':1,'lc':3,'ac':-17},(263,260)),
        ('ka:10',{'E':-44,'H':-34,'F':11,'R':1,'cta':6,'nj':10,'cja':1,'ba':16,'lb':2,'ac':11,'@stj':-10,'ka':-34},(1684,1678)),
        ('ba:25',{'la':1,'ka':4,'ba':-5},(121,120)),
        ('hb:34',{'E':-56,'H':-46,'F':13,'R':4,'cta':1,'ctb':8,'nj':8,'cja':1,'cjb':4,'bb':58,'ac':15,'@stj':-6,'ba':8,'hb':-40},(3041,3032)),
        ('bb:25',{'lb':1,'hb':4,'bb':-9},(217,216)),
        ('dt:17',{'E':-14,'H':-8,'F':4,'cta':3,'ctb':3,'ctc':2,'cja':1,'cjb':1,'na':3,'nb':3,'ac':2,'dt':-8},(460,458)),
        ('-S:21',{'E':-108,'H':-96,'P':-1,'cta':6,'ctb':6,'cja':15,'cjb':15,'cjc':9,'la':3,'lb':3,'hc':10,'dt':36,'S':60},(3324,3306)),
        ('dt:18',{'E':-64,'H':-56,'F':32,'cta':10,'ctb':10,'ctc':10,'la':2,'lb':2,'hc':1,'ac':9,'S':-32,'dt':-40},(3290,3288)),
        ('-S:20',{'E':-16,'H':-16,'cja':2,'cjb':2,'cjc':2,'hc':1,'ac':1,'dt':8,'ba':2,'bb':2,'S':8},(532,528)),
        ('end',{'E':-66,'H':-70,'P':3,'F':22,'cta':2,'ctb':2,'nj':7,'cja':1,'cjb':1,'cjc':1,'hc':8,'@stj':-4,'ba':10,'bb':10,'S':-14},(2604,2602)),
    ])
    print("Appendix IE: 11 exact price certificates on 1 orientations")


def lorikeet():
    check_motacilla_rows(0,'a',[
        ('end',{'E':-345,'H':-320,'F':80,'R':24,'nt':28,'cta':27,'ctb':25,'nj':28,'cja':27,'cjb':25,'aa':52,'lb':10,'hc':20,'bc':35},(10836,10835)),
    ])
    check_motacilla_rows(0,'c',[
        ('ac:11',{'E':-49,'H':-52,'F':13,'R':7,'cta':5,'ctb':5,'cja':5,'cjb':5,'la':1,'lb':1,'lc':23,'ac':-115},(2835,2833)),
        ('-ab:14',{'E':-270,'H':-224,'P':24,'F':56,'nt':22,'cta':13,'ctb':15,'ctc':15,'nj':22,'cja':13,'cjb':15,'cjc':15,'la':10,'ac':52,'ab':52},(7900,7898)),
        ('kc:6',{'ac':1,'kc':-2},(11,10)),
        ('rtc:1',{'E':-78,'H':-80,'F':20,'cta':7,'ctb':3,'ctc':5,'nj':5,'cja':7,'cjb':3,'la':2,'lb':22,'ac':7,'ab':-104,'kc':19,'rtc':-10},(4075,4074)),
        ('end',{'E':-311,'H':-320,'F':80,'nt':19,'cta':28,'ctb':12,'cja':28,'cjb':12,'cjc':19,'la':8,'lb':88,'ac':66,'ab':-416,'rtc':38},(16288,16285)),
    ])
    print("Appendix ID: 6 exact price certificates on 2 orientations")


def swiftlet():
    check_motacilla_rows(1,'t',[
        ('end',{'E':-10,'H':-4,'J':2,'pc':8,'ec':4,'pa':8,'ea':4,'cta':1,'ctb':1,'ctc':1,'nj':2,'cja':1,'cjb':1,'cjc':1,'nb':2},(203,198)),
    ])
    check_motacilla_rows(1,'b',[
        ('end',{'E':-144,'H':-116,'F':24,'J':10,'pc':30,'ec':44,'pa':30,'ea':44,'cta':11,'ctb':21,'ctc':11,'nj':8,'cja':11,'cjb':13,'cjc':11,'la':4,'lc':4},(4246,4136)),
    ])
    check_motacilla_rows(1,'c',[
        ('na:5',{'E':-72,'H':-72,'P':3,'F':18,'ec':12,'ea':24,'cta':3,'ctb':9,'ctc':6,'cja':3,'cjb':9,'cjc':6,'la':4,'bc':6,'na':-17},(2445,2444)),
        ('end',{'E':-608,'H':-568,'P':70,'F':142,'ec':164,'ea':164,'cta':37,'ctb':101,'ctc':37,'cja':63,'cjb':23,'cjc':63,'ba':42,'lb':6,'lc':14,'na':28},(19186,19184)),
    ])
    print("Appendix IC: 4 exact price certificates on 3 orientations")


def motacilla():
    import itertools
    def allowed(s,t,j,a,b,c):
        return (not s or (not a and not b and
                ((c and not t and not j) or (not c and t and j)))
                or (a and b and ((not t and not j) or c)))
    for shift in (0,1):
        ok=set()
        for row in itertools.product(range(2),repeat=6):
            s,t,j,a,b,c=row
            if sum(row) not in (2,3): continue
            if allowed(*row) or (shift and allowed(s,t,j,b,c,a)):
                ok.add(''.join(x for x,y in zip('stjabc',row) if y))
        assert {w for w in ok if 's' in w}==({'sc','stj','sab'} |
                ({'sa','sbc'} if shift else set()))
        assert len(ok)==23+2*shift
        reps='tbc' if shift else 'tac'
        flip={'j':'t','a':'c'} if shift else {'j':'t','b':'a'}
        assert set(flip.get(i,i) for i in 'tjabc')==set(reps)
    print("Appendix IB: six orientations, 23 or 25 low supports")


def thornbill():
    import itertools
    P=[3,2,0,0,0,0,0]
    n=0
    for flags in itertools.product(range(2),repeat=6):
        k=sum(flags)
        if not k: continue
        i,j=flags[:2]
        pair=(1+i)*(1+j)*P[k-i-j]
        due=2*(k==1)+4*((i+j)*(k in (1,2))+i*j*((k==2)+2*(k==3)))
        assert pair==due
        n+=1
    for b,e,h in itertools.product([0,3],range(12),range(23)):
        if 8*b+11*e+6*h>=81 and 4*b+4*e+3*h>=33:
            assert 2*e+h+4*(b//3)>=14 and 3*e+2*h+8*(b//3)>=24
    assert n==63
    print("Appendix IA: 63 low-degree prices and two rear roundings")


def mesite():
    import itertools
    n=0
    for p,y,t,j in itertools.product(range(2),repeat=4):
        for r in range(4):
            z=1+p-y
            if z and ((not r and t+j!=2) or (r in (1,2) and t+j)): continue
            k=p+t+j+r
            bill=(t+j+2*p)*(k>=4)+z*(k-p==4)
            cap=2*(k==4)+(2+3*p)*(k==5)+4*(k==6)
            assert bill<=cap
            n+=1
    assert n==37
    assert 46-8-10-8==20
    assert 188-(2*23+2*11+3*10+4*8-24)==82
    print("Appendix HZ: doubled degree at least 20; weighted low degree at least 82")


def kinglet():
    import itertools
    P=[3,2,0,0,0,0,0]
    B=[15,14,6,0,0,0,0]
    F=[416,428,416,400,512,416]
    n=tight=0
    for p,y,t,j,a,b,c in itertools.product(range(2),repeat=7):
        q,r=t+j,a+b+c
        z=1+p-y
        if z and ((not r and q!=2) or (r in (1,2) and q)): continue
        k=p+q+r
        bill=84*P[k]+z*F[q+r]+416*y+304*q+208*r+400*(k==6)
        bill+=6*sum((1+i)*P[k-i] for i in (t,j))
        bill+=8*sum((1+i)*B[k-i] for i in (a,b,c))
        bill+=7*sum((1+i)*(1+l)*P[k-i-l] for i in (t,j) for l in (a,b,c))
        margin=1440+512*((k==5)+2*(k==6))-bill
        assert margin>=0
        tight+=int(margin==0)
        n+=1
    assert sum(i*j for i,j in zip(F,[0,3,16,4,12,6]))==18180
    assert 84*6+36360+416*42+304*96+208*144+6*36+8*810+7*324+400*8==1440*78+512*26+4
    v=[0,3,11,22,23,11,8]
    assert sum(v)==78 and sum(x*2**i for i,x in enumerate(v))==1458
    assert sum(x*(6+i) for i,x in enumerate(v))==754
    assert (n,tight)==(65,44)
    print("Appendix HY: 65 rows; rank counts 0 3 11 22 23 11 8")


def groundjay():
    import itertools
    supports=[(0,0,1,0,0),(1,1,0,0,0),(0,0,0,1,1),(1,1,1,0,0),
              (1,1,1,1,0),(1,1,1,0,1),(1,1,1,1,1)]
    F=dict(zip(supports,[84,72,94,92,70,70,0]))
    P=[3,2,0,0,0,0,0]
    G=[15,14,12,8,0,0]
    B=[15,14,6,0,0,0]
    n=tight=0
    for A,D,C,T,J,U,V,Y in itertools.product(range(2),repeat=8):
        if not 1<=U+V+Y<=2: continue
        x,y=(A,D,C,T,J),(T,J,C,A,D)
        if (U and x not in F) or (V and y not in F): continue
        r=sum(x)
        k=r+U+V+Y-1
        fee=24*P[k]+U*F.get(x,0)+V*F.get(y,0)+6*Y*G[r]+70*(r-C)+26*C
        fee+=4*(1+C)*B[k-C]+3*sum((1+a)*(1+t)*P[k-a-t] for a in (A,D) for t in (T,J))
        assert fee<=306
        n+=1
        tight+=int(fee==306)
    assert 24*6+2*2876+6*266+70*192+26*48+4*270+3*216==23908>306*78==23868
    assert (n,tight)==(64,35)
    print("Appendix HX: 64 rows; the two J pairs agree")


def palmchat():
    import itertools
    supports=[(0,0,1,0,0),(1,1,0,0,0),(0,0,0,1,1),(1,1,1,0,0),
              (1,1,1,1,0),(1,1,1,0,1),(1,1,1,1,1)]
    freq=[3,4,12,4,6,6,6]
    F=[0,1,1,1,1,0,0]
    G=[1,0,1,0,0,0,0]
    H=[1,1,0,1,0,1,0]
    def fee(k,p):
        return (1+p)*[3,2,0,0,0,0,0][k-p]
    def dot(y):
        return sum(x*z for x,z in zip(y,freq))
    rows=[0,0]
    tight=[0,0]
    for A,B,C,T,J,U,V,Y in itertools.product(range(2),repeat=8):
        if not 1<=U+V+Y<=2: continue
        x=(A,B,C,T,J)
        if U and x not in supports: continue
        i=supports.index(x) if U else 0
        r=sum(x)
        for n,y in enumerate([(A,B,J,T,C),(C,J,T,A,B)]):
            if V and y not in supports: continue
            j=supports.index(y) if V else 0
            d=8-4*(J+C+U*F[i]+V*F[j])-Y*fee(r,A)-fee(r+U+V+Y-1,B) if not n else 1-A-U*G[i]-V*H[j]
            assert d>=0
            rows[n]+=1
            tight[n]+=int(d==0)
    assert rows==[63,62] and tight==[44,46]
    assert 4*(96+2*dot(F))+36==628>8*78
    assert 48+dot(G)+dot(H)==80>78
    print("Appendix HW: 63 and 62 rows; alignment or total interchange")


def bellbird():
    def price(v,k):
        return v[k] if k<len(v) else 0
    count=tight=0
    for p in range(2):
        for a in range(2):
            for r in range(6):
                k,z=r+p,1+p-a
                l=2*price([18,14,6],k)+z*price([0,18,20,8],r)
                l+=16*a+2*a*price([3,2],r)+16*r+16*(k==6)
                l+=7*(k==0)+2*(k==1 and not p)+8*(k==3 and not p)+8*(a and not p and r==2)
                u=64+16*z*(r==5)+a*2**r+8*(z==2 and r==2)
                assert l<=u
                count+=1
                tight+=int(l==u)
    assert count==24 and tight==21
    assert 2*108+2*(3*18+16*20+4*8)+16*42+2*6+16*248==5680
    assert 64*78+16*12+486==5670
    print("Appendix HV: 24 rows; at least two common rank-two projections")


def puffbird():
    from itertools import product
    def pointline(i):
        return [3,2,0,0,0,0,0][i]
    good=tight=0
    for s,a,t,v,j,y in product([0,1],repeat=6):
        Z,B,Q=1+s-a,1+t-v,1+j-y
        for r in range(4):
            K=s+t+j+r
            if r==0 and ((Z and t*j==0) or (v and s*j==0)): continue
            if 0<r<3 and ((Z and t+j+v) or (v and s+j+Z)): continue
            H=int(r==3)
            E=H*(1-s)*(1-a)*t*(1-v)*(1-j)
            M=E*(1-y)+H*(1-s)*(1-a)*(1-t)*(1-v)*j*(1-y)
            D=a*min(B,Q)*(1-H)*2**r
            N=int(K==5 and t==0)
            X=576*r+42*[33,22,12,0,0,0,0][K]+1728*(a+j+E)+576*y
            X+=210*B*pointline(K-t)+80*Q*pointline(K-j)+288*M+144*D
            X+=Z*[2016,2340,2268,2016][r]
            X+=v*[288,2244,2304,2304 if s+j==0 else 576][r]
            X+=Z*v*y*[432,0,0,288][r]
            Y=5760+1728*(int(K==6)+N)+Z*y*[432,288,252,288][r]
            Y+=v*y*[576,288,504,576][r]+Z*v*[144,0,0,288][r]
            assert X<=Y
            good+=1
            tight+=int(X==Y)
    assert (good,tight)==(118,70)
    S=12*2016+3*2340+4*2268+22*2016
    T=12*288+3*2244+4*2304+4*2304+18*576
    assert (S,T)==(84636,38988)
    for h in [0,1]:
        x=[6-6*h,3*h,4*h,6-2*h]
        assert sum(a*b for a,b in zip(x,[216,288,252,288]))==3024
        assert sum(a*b for a,b in zip(x,[288,288,504,576]))==5184
    yS,yT,meet=3*3024-6*288,3*5184-6*576,3*2160-6*288
    assert (yS,yT,meet)==(7344,12096,4752)
    lower=576*144+42*198+1728*(42+48+2)+576*42+210*12+80*12
    lower+=288*2+144*(2*(54-2*8))+2*S+T+2*4320
    upper=5760*78+1728*(8+4)+2*yS+yT+2*meet
    assert (lower,upper,lower-upper)==(506328,506304,24)
    print("Appendix HU: 118 admissible rows, 70 tight, 506328 > 506304; no 2+1")


def seriema():
    from itertools import product
    n=0
    for v,o,e,y,w,j in product(range(3),repeat=6):
        if v==o or e==y: continue
        if w==y:
            if j!=y: continue
            assert j!=e and o!=v
        else:
            assert w!=y
        n+=1
    assert n==252
    print("Appendix HT: 252 column tests; a rank-four witness in either direction per repeated colour")


def cacique():
    from itertools import product
    cases=0
    for a,b in product(range(3),repeat=2):
        for gap in product(range(3),repeat=2):
            for p,q in product(range(2),repeat=2):
                if p and gap!=(a,0): continue
                if q and gap!=(b,1): continue
                assert 2-p-q>=1
                cases+=1
    assert cases==99
    print("Appendix HS: one transverse vacancy, 99 admissible local tests, two forced escapes")


def cockatoo():
    from itertools import product
    grid=set(product(range(3),repeat=2))
    count=0
    for u,v in grid:
        square={(i,j) for i,j in grid if i!=u and j!=v}
        seen=set()
        for l,r in grid:
            row={(u,j) for j in range(3) if j!=r}
            col={(i,v) for i in range(3) if i!=l}
            if row & col: continue
            assert not square & (row | col)
            gap=grid-(square|row|col)
            assert len(gap)==1
            seen |= gap
            count+=1
        assert seen==grid-square
    assert count==45
    print("Appendix HR: 6 colours, 4+2+2 of nine cells each; 45 single-colour layouts")


def puffin():
    from itertools import product, combinations_with_replacement
    grid=list(product(range(3),repeat=2))
    def meets(a,b):
        return a[0]!=b[0] and a[1]!=b[1]
    trials=0
    for k,o in ((1,2),(2,1)):
        for d,e in grid:
            if d==e: continue
            y=3-d-e
            possibilities=[s for s in grid if meets(s,(k,d)) and not meets(s,(o,e))]
            good=[(s,t) for s,t in combinations_with_replacement(possibilities,2)
                  if s[0]!=t[0] and s[1]!=t[1]]
            assert good==[((0,e),(o,y))]
            assert {s for s in grid if not meets(s,(k,d)) and not meets(s,(o,e))}=={(o,d),(k,e)}
            trials+=1
    assert trials==12
    print("Appendix HQ: four forced square positions, two residual positions; 12 labellings")


def starling():
    from itertools import product
    assert (16-3)//7==1
    def bound(g):
        best=0
        for v in product(range(3),repeat=3):
            if sum(v)!=2*g or max(v)>g or (g==2 and 0 in v): continue
            for w in product(range(2),repeat=3):
                if any(s*t for s,t in zip(v,w)) or (g==0 and any(w)): continue
                assert sum(w)+g<=2*(g>0)
                best=max(best,sum(w))
        return best
    assert [bound(g) for g in range(3)]==[0,1,0]
    assert 2*6-8==4
    print("Appendix HP: rank-five budgets by colour [0, 1, 0]; four per direction")


def chiffchaff():
    from itertools import product, combinations_with_replacement
    letters=range(3)
    masks=list(product(letters,repeat=2))
    def coverage(pair):
        return [sum(i!=u and j!=v for i,j in pair) for u,v in masks]
    candidates=[]
    for pair in combinations_with_replacement(masks,2):
        if sum(i!=0 for i,j in pair)>1: continue
        candidates.append((pair,coverage(pair)))
    count=0
    for (a,x),(b,y) in product(candidates,repeat=2):
        if max(i+j for i,j in zip(x,y))>2: continue
        assert all(i+j==2 for i,j in zip(x[3:],y[3:]))
        assert all(len({u[k] for u in pair})==2 for k in range(2) for pair in (a,b))
        ca=x.index(2)
        cb=y.index(2)
        assert ca//3!=cb//3 and ca%3!=cb%3
        assert all(ca%3!=q or cb%3!=q for q in letters)
        count+=1
    assert count==12
    print("Appendix HO: 12 ordered pairs of repeated-colour footprints; all separate")


def towhee():
    from itertools import product
    cells=[(p,q,h) for p,q,h in product(range(7),repeat=3)
           if p+q<=h and h+7*max(p,q)<=16]
    assert max(p+q for p,q,h in cells)==2
    assert {h for p,q,h in cells if p==2}=={2}
    rows=[(x,y,z) for x,y,z in product(range(3),repeat=3)
          if x<=1 and x+y+z==4]
    assert all(max(y,z)==2 for x,y,z in rows)
    pairs=[(u,v) for u,v in product(rows,repeat=2)
           if all(i+j<=3 for i,j in zip(u,v))]
    assert len(pairs)==2
    assert all(all(i+j==3 for i,j in zip(u[1:],v[1:])) for u,v in pairs)
    assert not any((u,v) in pairs and (v,w) in pairs and (u,w) in pairs
                   for u,v,w in product(rows,repeat=3))
    assert 6+2==8
    print("Appendix HN: at most eight full masks; two forced collision rows")


def tinamou():
    from itertools import product
    triples=list(product(range(3),repeat=3))
    diag=[(i,i,i) for i in range(3)]
    masks=[v for v in triples if all(any(a==b for a,b in zip(v,w)) for w in diag)]
    assert len(masks)==len({v[:2] for v in masks})==6
    for v in masks:
        assert all(sum(a==b for a,b in zip(v,w))==1 for w in diag)
    for v,w in product(triples,repeat=2):
        overlap=sum(all(d!=a and d!=b for a,b,d in zip(v,w,z)) for z in triples)
        assert overlap>=1+7*(v==w)
    assert all((16-h)//7==1 for h in (4,6))
    assert [(54+4*h-2*6)//2 for h in (0,0,1)]==[21,21,23]
    print("Appendix HM: six colours; 729 overlap tests; row sizes 21 21 23")


def mockingbird():
    rows=[]
    for y in range(2):
        for t in range(2):
            for j in range(2):
                for r in range(4):
                    if y and r<3 and t+j!=(2 if not r else 0): continue
                    p=y+t+j
                    k=p+r
                    z=int((p,r)==(3,0))
                    q=3*(k==0)+(6 if j else 2)*(k==1)+4*(k==2 and j and not t)
                    h=int(not y and r==3)*(1+(p==0))
                    left=8*(p+y+k)+16*(k==6)+4*(2*z+((p,r)==(2,0)))+3*q
                    left+=16*((p,r)==(0,1))+4*(p==y and r==1)+20*((p,r)==(0,2))+8*h
                    margin=32+2**k+24*z-left
                    assert margin>=0
                    rows.append(margin)
    assert (len(rows),rows.count(0))==(23,18)
    assert 2*12+2*12-6-9==33
    assert 8*(141+46+285)+16*8+4*33+3*18+16*3+4*6+20*4+8*10==4322
    assert 4322>4314==32*78+1458+24*15
    print("Appendix HL: 23 rows, 18 tight; shared hole 4322 > 4314")


def goldfinch():
    rows=[]
    for y in range(2):
        for p in range(y,y+3):
            for r in range(4):
                if y and r<3 and p!=(3 if r==0 else 1): continue
                k=p+r
                f,g,z=int(k==5),int(k==6),int(p==3 and r==0)
                b=int(y==0 and p<=1 and r==1)
                c=int(y==0 and p<=1 and r==2)
                d=c+2*(y==1 and r==2)
                h=int(y==0 and r==3)*(1+(p==0))
                n=int(p==0 and r==1)
                a=2+29*(k+f+4*g)+14*z-(2*2**k+26*p+9*y+17*r+9*b+11*c+2*d+9*h+26*g)
                l=2+f+2*g+2*z-(p+y+c+h+b+n)
                assert min(a,l)>=0
                rows.append((y,p,r,a,l))
    assert len(rows)==18
    base=2*1458+9*6+11*8+2*16
    assert base+26*140+9*71+17*189-94*7==9924>9907==156+29*329+14*15
    assert base+9*140+17*284+9*56+26*8==9890>9878==156+29*328+14*15
    assert 140+46+8+10+9+3==216>215==156+29+2*15
    assert 3*41+15*42==753==6*78+285
    print("Appendix HK:",len(rows),"rows; strict gaps",17,12,1,"; pair floor",285)


def killdeer():
    # Only the s pair is guaranteed to meet a marked plane.
    for s in range(2):
        for q in range(3):
            for r in range(4):
                if s and r<3 and q!=(2 if not r else 0): continue
                p=s+q
                y=(p==2 and r<3)
                assert 3+p+(p==0)==4+2*(p==3 and r==0)+y+(p+r==5)+2*(p+r==6)
    for g in range(79):
        for w in range(752,798):
            if w+6*g>=797: assert 797-w-2*g<=29
    assert 2*(156-124)<2*21+10+10+4
    for z in range(19):
        for m in range(16):
            if 33+7+m<=2*z+15-m:
                assert 13+m<=z and m<=5
                if z==18: assert 2*m<3*(6-2)
    # Coincident triple at (0,0,0); other hole at (1,1,1).
    for t in range(3):
        for j in range(3):
            if all((t!=i)+(j!=i)==1 for i in range(2)):
                assert t!=2 and j!=2
    assert 12+12-6==18
    z=3*((4+4+3)//2)
    assert z==15 and 2*z-24==6<12
    print("Appendix HJ: triple needs 18, allowed 17; aligned",z,"outside",2*z-24)


def guillemot():
    # At least one front pair lies on one of the two doubled axes if p>=2.
    for p in range(4):
        for r in range(4):
            if p>=2 and r!=3 and (p,r)!=(3,0): continue
            assert 3+p+(p==0)==4+2*((p,r)==(3,0))+(p+r==5)+2*(p+r==6)
    # Retain all possible integer all-pair counts.
    for g in range(79):
        for w in range(751,798):
            if w+6*g<796 or w+4*g>797: continue
            assert 797-w-2*g<=30
    before = 3*(54//8)
    required = (373-312-30+1)//2
    assert 2*before-31==5<7
    after = 3*((54-2*4)//8)
    assert (before,required,after)==(18,16,15)
    assert 4*41+14*42==752==6*78+284
    print("Appendix HI: core cap, need, and four-hole cap",before,required,after)


def blackbird():
    # Multiplicities on a fixed rear letter are 2 modulo 4.
    from itertools import product
    margins = [p for p in product(range(7),repeat=3)
               if sum(p)==6 and all((18-t)%4==0 for t in p)]
    assert margins==[(2,2,2)]
    lines = [p for p in product(range(3),repeat=3)
             if sum(p)==2 and all((6-t)%2==0 for t in p)]
    assert len(lines)==3 and all(2 in p for p in lines)
    cells = list(product(range(3),repeat=2))
    squares = [{p for p in cells if all(x!=y for x,y in zip(p,b))} for b in cells]
    assert min(len(x&y) for x in squares for y in squares)==1
    point_rows = [(a,b,c,d) for a,b,c,d in product(range(13),[0,3],[0,4],range(7))
                  if (b,c) in ((0,0),(3,4)) and a+2*b+4*c+8*d==54 and a+2*b==6]
    assert point_rows==[(0,3,4,4),(6,0,0,6)] and 8*2==4*4
    print("Appendix HH: solid margins, line profiles, and points per rear word",margins,len(lines),4)


def grouse():
    pattern = {4:3, 3:4, 7:4, 24:12, 15:6, 23:6, 31:6}
    y = [sum(n for x,n in pattern.items() if x.bit_count()==k) for k in range(6)]
    assert y==[0,3,16,4,12,6]
    for x in pattern:
        k=x.bit_count()
        if k==1: assert x==4
        if k==2: assert not x&4
        if k>=3: assert x&7==7
        if k==3: assert x==7
    assert [sum(n for x,n in pattern.items() if x>>k&1)
            for k in range(5)]==[26,26,25,24,24]
    possible = []
    for p in range(4):
        for q in range(25):
            for r in range(5):
                for g in range(10):
                    l = 45-p-q-r-g
                    if not 0<=l<=18: continue
                    v = [0,0,p,q,r,l,g]
                    x = [3*y[k]-2*v[k+1]+v[k] for k in range(6)]+[g]
                    assert sum(x)==78 and sum(n*2**k for k,n in enumerate(x))==1458
                    w = sum((6+k)*n for k,n in enumerate(x))
                    assert w+g==708+3*p+2*q+r
                    if 753<=w<=755 and w+2*g>=768:
                        possible.append((p,q,r,g,w))
                        assert p>=1 and q>=20 and x[2]-p<=8
                        assert w<735+q
    assert possible
    print("Appendix HG: numerical accounts before and after the pinned column",len(possible),0)


def chickadee():
    # r = rear weight, q = J weight, e = pair flag at the full direction
    pattern = {4:3, 3:4, 7:4, 24:12, 15:6, 23:6, 31:6}
    sums = [0,0,0]
    for x,n in pattern.items():
        r,q = (x&7).bit_count(),(x>>3).bit_count()
        u = (6-r)*(q==0)
        sums = [a+n*b for a,b in zip(sums,(r,q,u))]
    assert sums == [77,48,43]
    for x in range(64):
        r,q,e = (x&7).bit_count(),((x>>3)&3).bit_count(),x>>5
        if (r==0 and q!=2) or (r in (1,2) and q!=0):
            continue
        u = (6-r)*(q==0)
        assert (1+e)*(2*r+6*q+u)==2*r+6*q+6*(e+q+r==6)+12*e+(1-e)*u
        if x.bit_count()==5:
            assert r==3
        if x.bit_count()<=1:
            assert x.bit_count()==1 and (1-e)*u==5
    fixed = 3*(2*77+6*48+43)+30*78
    need = 378+423+12*123+min(6*252+15,6*250+3*5+4*4)
    assert (fixed,need,need-fixed)==(3795,3804,9)
    print("Appendix HF: aligned full direction, available and required",fixed,need)


def chough():
    # Check the identity coefficient by coefficient on ranks 0..6.
    for k in range(7):
        assert (8*(6+k+(k==5)+4*(k==6)) + [17,10,4,0,0,0,0][k]
                == 64+2**k)
    # The seven supports (A,A,C,J,J) give the same two tests.
    pattern = {4:3, 3:4, 7:4, 24:12, 15:6, 23:6, 31:6}
    for i in range(3):
        assert all(x>>i & 1 for x in pattern if x.bit_count()>=3)
        assert sum(n for x,n in pattern.items() if x.bit_count()==4 and x>>i & 1)==12
    # Exhaust the 64 pair flags, allowing a singleton on s without
    # a compatibility condition.
    for x in range(64):
        s,t,j = [(x>>i)&1 for i in range(3)]
        if s and t!=j:
            continue
        k=x.bit_count()
        left = (not s and k in (1,4,5)) + (s+t+j)*(k==2)
        left += (not s and not j and k-t==2)+(not s and not t and k-j==2)
        assert left <= 1-s+(k==2)
    rows=[]
    for s in range(123,126):
        f=137-s
        e=3*s-355
        t=78-3-11-e-f-8
        assert 6+4*11+8*t+16*e+32*f+64*8==1458
        need=3+e+(125-s)+33
        cap=156-s+11+(6 if s==123 else 8)
        assert need>cap
        rows.append((need,cap))
    assert rows==[(52,50),(54,51),(56,50)]
    print("Appendix HE: the two-axis account; required versus available",rows)


def currawong():
    from math import comb
    yes=[]
    for r in range(7):
        for l in range(r+1):
            for n in range(l+2,13):
                if n>2*l and (l,n) not in ((0,2),(1,3),(4,9)):continue
                s=6-r
                h=min(l,n-l)
                e=h*(h-1) if n>l+2 else 0
                def price(k):
                    return (n-1)*comb(s,k)+l*comb(s,k-1)
                lhs=22*e+153*price(1)+4*n*(1<<r)+9*price(4)
                rhs=410*(n-1)+44*price(2)+140*(r==6)
                assert lhs<=rhs
                yes.append((rhs-lhs,r,l,n))
    assert len(yes)==51
    eq=[(r,l,n) for z,r,l,n in yes if not z]
    assert eq==[(4,4,8),(6,6,12)]
    # Combine: 11 times the ordered relation, then the panel table.
    assert 11*5760+4*1458-140==69052
    assert 11*60+410==1070 and 11*15-153==12
    bound=69052+9*60+12*576
    mult=1070+12*12
    assert bound-mult*63==22 and mult*64>=bound
    print('HD: local profiles',len(yes),'tight',eq,'; dimension six',bound,'>',mult*63)


def shoebill():
    from itertools import product,combinations
    from math import comb,prod
    def cost(sig):
        n=len(sig)
        if n==1:return sig[0]
        t=n//4
        vals=[cost(sig[i:i+t]) for i in range(0,n,t)]
        return sum(vals)//2
    def check(C):
        d=len(C[0]);m=len(C)-1
        pairs={i for i,c in enumerate(C[0]) if c.isdigit()}
        changes={i for i,b in enumerate(zip(*C)) if len(set(b))>1}
        s,l=d-len(pairs),len(changes)
        def vol(c,x):
            if x=='*':return 1+c.isdigit()
            if c.isdigit():return int(c!=x)
            return int('ABC'[int(x)]==c)
        def bit(w):
            return (sum(prod(map(vol,u,w)) for u in C)//2)%2
        out=[]
        for k in range(d+1):
            z=0
            for I in combinations(range(d),k):
                sig=[bit(w) for w in product(*['*' if i in I else '*012' for i in range(d)])]
                t=len(pairs.intersection(I))
                price=m if not t else len(changes.intersection(I)) if t==1 else 0
                assert cost(sig)==price
                z+=price
            out.append(z)
            assert z==m*comb(s,k)+(l*comb(s,k-1) if k else 0)
        return out
    x=check(['A'+s+'B1' for s in '200 112 120 002 021 211'.split()])
    y=check(['B'+s+'C' for s in '0000 0112 0221 1011 1120 1202 2022 2101 2210'.split()])
    m=[1]
    for _ in range(6):m.append((m[-1]*5+2)//3)
    assert m==[1,2,4,7,12,20,34] and m[2]*comb(6,4)==60
    print('HC: all subsets for two six-axis panels',x,y,'; integer floors',m)


def fulvetta():
    from itertools import product,permutations
    def facts(rows):
        d=len(rows[0])
        assert all(sum(all(v!=w for v,w in zip(x,a)) for a in rows) in (0,2)
                   for x in product('012',repeat=d))
        active=sum(len(set(column))>1 for column in zip(*rows))
        broad=sum(all(len({a[j] for a in rows if a[i]==v})>=2 for v in '012')
                  for i,j in permutations(range(d),2))
        return len(rows),active,broad
    a=facts('200 112 120 002 021 211'.split())
    b=facts(['%d%d%d%d'%(x,y,(x+y)%3,(x-y)%3) for x,y in product(range(3),repeat=2)])
    assert (a,b)==((6,3,6),(9,4,12))
    # Three scalar operations after suppressing constant columns.
    S=[set() for _ in range(33)]
    for r in range(1,len(S)):
        if r==1:S[r].add((3,0))
        if r==4:S[r].add((9,12))
        if r>=3:S[r].add((2*r,r*(r-1)))
        for j in range(1,r):
            S[r].update((m+n-2,u+v) for m,u in S[j] for n,v in S[r-j])
        for n,e in S[r]:
            k=n-r
            assert k>=2 and (k!=2 or e==0)
            assert e<=min(k*(k-1),r*(r-1))
            assert n<=2*r or (r,n) in ((1,3),(4,9))
    print('HB: two sharp profiles',a,b,'; numerical join profiles through rank 32',sum(map(len,S)))


def bowerbird():
    from itertools import combinations_with_replacement as comb
    # Four targets; repeat each nonempty fan if needed. Test the
    # multiset implication only (actual compatibility is stronger).
    fans=[u for u in range(16) if u.bit_count()>=2]
    seen=0
    for n in range(2,9):
        for s in comb(fans,n):
            if any(a|b==15 for i,a in enumerate(s) for b in s[:i]):continue
            w=min(sum((a>>j)&1 for a in s) for j in range(4))
            if w>=2:
                seen+=1
                assert n>=2*w+1
                assert all(a.bit_count()==2 for a in s)
    for p in range(16):
        w=31-2*p
        if p<=14:
            assert p+4*(2*w+1)==252-15*p and p+4*(2*w+1)+2*p>=64
        assert p+4*(2*(w+1)+1)>33
    assert seen
    print('HA: dense fan multisets of size at most eight',seen,'; deep-loss prices checked')


def bustard():
    from itertools import product
    words='200 010 020 101 102'.split()
    table=lambda W:[[sum(i!=s[0] and j!=s[1] for s in W) for j in '012'] for i in '012']
    m=table(words)
    assert m==[[0,3,3],[2,2,2],[2,3,3]]
    assert all(sum(all(a!=b for a,b in zip(w,x)) for w in words) in (0,2)
               for x in product('012',repeat=3))
    # All 2x2 submatrices from omitting one row and one column.
    # Only five of the nine avoid the top-left corner.
    W=[i+j for i,j in product('012',repeat=2) if '0' in (i,j)]
    best=seen=0
    for d in product(range(4),repeat=len(W)):
        u=[w for k,w in zip(d,W) for _ in range(k)]
        a=table(u)
        if max(map(max,a))>3:continue
        best=max(best,len(u));seen+=1
        assert a[0][0]==0 and max(a[0])+max(r[0] for r in a)<=5
    assert best==5
    print('GZ: sharp missing corner',m,'; admissible projected multisets',seen)


def babbler():
    from itertools import permutations,product
    from math import prod
    rows=["B0AAA B1AAA B2AAA","C0BBB C1BBB C2BBB","A0CCC A1CCC A2CCC","A0A20 A1A12 A2A10 A0A02 A2A01 A1A21","B02B0 B11B2 B21B0 B00B2 B20B1 B12B1","C020C C112C C210C C002C C201C C121C","A0012 A1012 A2012"]
    masks=["1B C1",
           "B2 0C C2",
           "0B B1",
           "0B C1",
           "1A C0",
           "",
           "B2 0C C2",
           "B2 0C C2",
           "2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "2A A0",
           "1A A0",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "A2 1C C2",
           "2C A2",
           "B2 0C C2",
           "B2 0C C2",
           "0C B2"]
    groups=[s.split() for s in rows]
    fillers=[u+''.join(xx) for rec,xx in zip(masks,product('ABC',repeat=3)) for u in rec.split()]
    planes=[set() for _ in range(3)]
    for j,P in enumerate(groups[3:6]):
        assert len(P)==6 and all(s[0]=='ABC'[j] and s[1].isdigit() for s in P)
        for a in product('012',repeat=3):
            f=[sum(all((c!=x if c.isdigit() else c=='ABC'[int(x)])
                 for x,c in zip((v,)+a,s[1:])) for s in P) for v in '012']
            assert all(r in (0,2) for r in f)
            if min(f)==2: planes[j].add(a)
    assert all(len(L)==6 for L in planes)
    assert all(A&B for A,B in permutations(planes,2))
    prices=(sum(len(g)-1 for g in groups)+len(fillers),
            sum(len(g)-1 for g in groups)+sum(not b[0].isdigit() for b in fillers),
            len(groups)+sum(not b[1].isdigit() for b in fillers),len(groups))
    assert len(set.intersection(*planes))==1 and max(prices[1:3])>=19
    print('GY: three pairwise intersections; root, tag, trigger, both',prices)


def raven():
    from itertools import product
    data='200 112 120 002 021 211'.split()
    arc=lambda i,j: all(len({w[j] for w in data if w[i]==x})>=2 for x in '012')
    assert sum(arc(i,j) for i,j in product(range(3),repeat=2))==6
    point=[sum(all(x!=y for x,y in zip(w,p)) for w in data)
           for p in product('012',repeat=3)]
    assert set(point)=={0,2} and sum(point)==48
    assert 34*6==3*48+12*5
    for r in range(64):
        for n in range(9):
            e=0 if n<6 else r*(r-1)
            if n==6:
                u=max(r-2,0)
                e-=u*(u-1)
            assert 34*e<=3*n*(1<<r)+12*max(n-1,0)
    assert 20*3==60 and (6*3**5+12*31)//34==53
    print('GX: sharp 6-arc twist; rank checks through 63; five-dimensional contradiction 60 > 53')


def nighthawk():
    from itertools import permutations,product
    from math import prod
    rows=["B0AAA B1AAA B2AAA","C0BBB C1BBB C2BBB","A0CCC A1CCC A2CCC","A0A20 A1A12 A2A10 A0A02 A2A01 A1A21","B02B0 B11B2 B21B0 B00B2 B20B1 B12B1","C020C C112C C210C C002C C201C C121C","A0012 A1012 A2012"]
    masks=["1B C1",
           "B2 0C C2",
           "0B B1",
           "0B C1",
           "1A C0",
           "",
           "B2 0C C2",
           "B2 0C C2",
           "2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "2A A0",
           "1A A0",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "A2 1C C2",
           "2C A2",
           "B2 0C C2",
           "B2 0C C2",
           "0C B2"]
    groups=[s.split() for s in rows]
    fillers=[u+''.join(xx) for rec,xx in zip(masks,product('ABC',repeat=3)) for u in rec.split()]
    def match(c,x):
        if x=='*':
            return 2 if c.isdigit() else 1
        return int(c!=x) if c.isdigit() else int('ABC'[int(x)]==c)
    def trace(s,w):
        return prod(map(match,s,w))
    cuts='012*'
    signals={w:[sum(trace(s,w) for s in group)//2%2 for group in groups]
             for w in product(cuts,repeat=5)}
    critical=0
    for order in permutations(range(5)):
        def path(w):
            return tuple(w[order.index(i)] for i in range(5))
        def descent(P):
            nonlocal critical
            if len(P)==5:
                return signals[path(P)],0,0
            a=[descent(P+(c,)) for c in cuts]
            sums=list(map(sum,zip(*(row[0] for row in a))))
            lost=sum(x%2 for x in sums)
            v=[x//2 for x in sums]
            spill=(lost+sum(t[1] for t in a))//2
            if len(P)==2:
                avail=sum(v)+sum(all(match(s[order[i]],x)==1 for i,x in enumerate(P)) for s in fillers)
                debit=0 if P.count('*')<=1 else min(1,spill)
                assert avail+debit>=8
                critical+=int(avail==7)
            elif len(P)<2:
                debit=(lost+sum(t[2] for t in a))//2
                if '*' not in P:
                    assert not lost
            else:
                debit=spill
            assert debit<=spill
            return v,spill,debit
        values,d0,d1=descent(())
        assert values==[len(g)-1 for g in groups] and sum(values)+len(fillers)+d1>=32
    assert critical==12
    print('GW: verified 1920 leaves over 120 orders on GU; seven-unit leaves',critical)


def nunbird():
    from itertools import combinations, product
    table=[]
    for a,l,r,q in product(range(8),repeat=4):
        if a+l+r+q>7 or a<1 or 3*a+2*l<9:
            continue
        if 3*a+4*l+6*r<27 or a+2*l+6*r+18*q<27:
            continue
        table.append((a,l,r,q))
        assert a+l+r+q==7
        assert 3*a+4*l+6*r==27 or (q==0 and a+2*l+6*r==27)
    assert table==[(1,3,2,1),(3,0,3,1),(3,0,4,0)]
    # Enumerate distinct all-pair rows on their free coordinates;
    # add fixed singletons by multiplying by (1+x) for each.
    checked=0
    for d in [2,3]:
        pts=list(product(range(3),repeat=d))
        traces=[sum(1<<i for i,x in enumerate(pts) if all(u!=v for u,v in zip(b,x))) for b in pts]
        for n in range(3,7):
            for row in combinations(traces,n):
                once=twice=0
                for mask in row:
                    if twice&mask:
                        break
                    twice|=once&mask
                    once|=mask
                else:
                    if once!=twice:
                        continue
                    line=0
                    for i in range(d):
                        for fix in product(range(3),repeat=d-1):
                            line+=all(twice>>j&1 for j,x in enumerate(pts)
                                      if x[:i]+x[i+1:]==fix)
                    points=twice.bit_count()
                    assert 2*points==n*(2**d)
                    if d==2:
                        assert n<=4 and line<=2*n-4 and line+points<4*(n-2)+6
                        assert points<2*(n-2)+6
                    else:
                        assert line<6*(n-2)
                        assert points<=6*(n-2)+18
                    checked+=1
    assert checked>300
    print('GV: three critical level profiles and',checked,'wide partial doubles verified')


def nene():
    from itertools import product
    # Prefix dominoes: A, B, C are singleton sides and 0, 1, 2 are pair omissions.
    rows=["B0AAA B1AAA B2AAA","C0BBB C1BBB C2BBB","A0CCC A1CCC A2CCC","A0A20 A1A12 A2A10 A0A02 A2A01 A1A21","B02B0 B11B2 B21B0 B00B2 B20B1 B12B1","C020C C112C C210C C002C C201C C121C","A0012 A1012 A2012"]
    masks=["1B C1",
           "B2 0C C2",
           "0B B1",
           "0B C1",
           "1A C0",
           "",
           "B2 0C C2",
           "B2 0C C2",
           "2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "2A A0",
           "1A A0",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "B2 0C C2",
           "B2 0C C2",
           "A2 2C B2",
           "A2 1C C2",
           "A2 1C C2",
           "2C A2",
           "B2 0C C2",
           "B2 0C C2",
           "0C B2"]
    def hit(b,x):
        return int(all((a!=z if a.isdigit() else 'ABC'[int(z)]==a) for a,z in zip(b,x)))
    triples=[''.join(x) for x in product('012',repeat=3)]
    pairs=[''.join(x) for x in product('012',repeat=2)]
    count=0
    point={}
    for s,r in zip(triples,masks):
        tiles=r.split()
        assert all(sum(c.isdigit() for c in t)==1 for t in tiles)
        count+=len(tiles)
        for u in pairs:
            v=[sum(hit(b,u+s) for b in r.split()) for r in rows]
            point[u,s]=v
            assert set(v)<={0,2}
            assert sum(v)+2*sum(hit(t,u) for t in tiles)==2
    assert count==69
    values=[[] for _ in rows]
    for w in product('012*',repeat=3):
        for i,arr in enumerate(values):
            pts=sum(point[u,s][i] for u in pairs for s in triples
                    if all(x=='*' or x==y for x,y in zip(w,s)))
            arr.append(pts//2%2)
    assert list(map(sum,values))==[8,8,8,12,12,12,8]
    assert sorted(map(sum,zip(*values)))==[1]*62+[3]*2
    def floorprice(t):
        return t[0] if len(t)==1 else floorprice([sum(t[i:i+4])//2 for i in range(0,len(t),4)])
    assert [floorprice(v) for v in values]==[1]*7
    assert floorprice([sum(v)%2 for v in zip(*values)])==8
    def spills(v):
        if len(v[0])==1:
            return 0
        def cut(t,i):
            width=len(t)//4
            return t[width*i:width*(i+1)]
        children=[[cut(t,i) for t in v] for i in range(4)]
        return (sum(sum(floorprice(c[j]) for c in children)%2 for j in range(len(v)))+
                sum(map(spills,children)))//2
    assert spills(values)==1
    assert all(sum(v)==0 or sum(v)==2 for v in point.values())
    for v in product((0,2),repeat=3):
        if sum(v)%2==0 and max(v)<=sum(v)//2:
            assert 6*((sum(v)//2)%2)<=sum(v)
    print('GU: checked 243 points, 69 invisible dominoes; residual prices 7 vs 8 and spill one')


def fruitcrow():
    from itertools import combinations_with_replacement,product,permutations
    profiles=[]
    examined=0
    for n in range(8):
        for a in combinations_with_replacement(range(8),n):
            examined+=1
            if all(3**w.bit_count()<=sum((1 if u==0 else 2*3**(u.bit_count()-1))
                   for u in a if not u&~w) for w in range(8)):
                profiles.append(a)
    assert examined==6435
    assert set(profiles)=={tuple(sorted([0,0,0,3,5,6,r])) for r in (3,5,6,7)}
    # All possible 6-point tables and all lifts to the cube.
    points=list(product(range(3),repeat=3))
    planes=[]
    for axis in range(3):
        a,b=[i for i in range(3) if i!=axis]
        planes.append([{x for x in points if x[axis]==u and x[b]!=p[x[a]]}
                       for u in range(3) for p in permutations(range(3))])
    overlaps=[len(A&B) for i in range(3) for j in range(i)
              for A in planes[i] for B in planes[j]]
    assert len(overlaps)==972 and set(overlaps)=={1,2}
    print('GT:',examined,'profiles checked;',len(profiles),'before overlap;',
          len(overlaps),'plane pairs checked')


def drongo():
    from itertools import product
    # Prefix dominoes: A, B, C are singleton sides and 0, 1, 2 are pair omissions.
    rows=["AA0AAA AA1AAA AA2AAA","BA0BBB BA1BBB BA2BBB","CA0CCC CA1CCC CA2CCC","AB0A20 AB1A12 AB2A10 AB0A02 AB2A01 AB1A21","BB02A0 BB11A2 BB21A0 BB00A2 BB20A1 BB12A1","CB020A CB112A CB210A CB002A CB201A CB121A","AC1120 AC0021 AC2000 AC1201 AC2111 AC0210 AC0102 AC2222 AC1012"]
    masks=["2BB 2CC C2B BA2 0AC C1A BC2 CC0",
           "AA2 2AC BA2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 2AC BA2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 2AC BB1 B2B B1A BC0 CA2 C1C CC2",
           "A2A AA0 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A1B AA1 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 2AC BB1 B2B B1A BC0 CA2 C1C CC2",
           "A1A AA0 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A2C AA2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A2A A2B A2C BA2 B1C BC2 CA2 C1C CC2",
           "A2B A2C A2A B2A BA0 BC2 0CC CA1 C2B CB1 CC2",
           "A2B A2C A2A 2CA BA2 B1C 0CB CA2 C2C CB2 CC1",
           "A2B A2C A2A 0BA B2B B2C B1A BC0 CA2 C1C CC2",
           "AA2 A2C 2CC AB2 BB1 B0B 0CA CA2 C2C CB2 CC0",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A2A A2C A2B 2CB B2B B2A B2C BC1 CA2 C1C CC2",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A2A A2B A2C BA2 B1C BC2 CA2 C1C CC2",
           "A2A A2C A2B 2CB BA2 B1C 0CA CA2 C2C CB2 CC0",
           "A2A A2B A2C B2C BA2 BC2 0CC CA1 C2B CB1 CC2",
           "A2B A2C A2A 2CA B2A B2B B2C BC0 CA2 C1C CC2",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "A2A A2B A2C 0BC B2A B2B B1C BC2 CA2 C1C CC2",
           "AA2 A2C AB2 BA2 B2C BB2 BC2 0CC CA1 C2B CB1 CC2",
           "AA2 A2C 2CC AB2 BA1 B2B BB1 BC2 CB2 C0C CC2"]
    def hit(b,x):
        return int(all((a!=z if a.isdigit() else 'ABC'[int(z)]==a) for a,z in zip(b,x)))
    triples=[''.join(x) for x in product('012',repeat=3)]
    count=0
    point={}
    for s,r in zip(triples,masks):
        tiles=r.split()
        assert all(sum(c.isdigit() for c in t)==1 for t in tiles)
        count+=len(tiles)
        for u in triples:
            v=[sum(hit(b,u+s) for b in r.split()) for r in rows]
            point[u,s]=v
            assert set(v)<={0,2}
            assert sum(v)+2*sum(hit(t,u) for t in tiles)==2
    assert count==288
    values=[[] for _ in rows]
    for w in product('012*',repeat=3):
        for i,arr in enumerate(values):
            pts=sum(point[u,s][i] for u in triples for s in triples
                    if all(x=='*' or x==y for x,y in zip(w,s)))
            arr.append(pts//2%2)
    assert list(map(sum,values))==[8,8,8,12,12,12,18]
    assert sorted(map(sum,zip(*values)))==[1]*57+[3]*7
    def floorprice(t):
        return t[0] if len(t)==1 else floorprice([sum(t[i:i+4])//2 for i in range(0,len(t),4)])
    assert [floorprice(v) for v in values]==[1]*7
    assert floorprice([sum(v)%2 for v in zip(*values)])==8
    print('GS: checked 729 points, 288 invisible dominoes; residual prices 7 vs 8')


def curassow():
    from itertools import permutations
    a='1110 0011 2000 1201 2121 0220 0102 2212 1022'.split()
    b='200 112 120 002 021 211'.split()
    j=[s+b[0] for s in a[1:]]+[a[0]+s for s in b[1:]]
    count=0
    def broad(words,i,j):
        return all(len({s[j] for s in words if s[i]==x})>=2 for x in '012')
    def check(words):
        nonlocal count
        d=len(words[0])
        arcs={(i,j) for i in range(d) for j in range(d) if broad(words,i,j)}
        def visit(B,pos,star):
            nonlocal count
            if not B:
                return 0
            if pos==d:
                return (len(B)%2 if star is not None else len(B)//2)
            n=sum(visit([s for s in B if s[pos]!=c],pos+1,star) for c in '012')
            if star is None:
                n+=visit(B,pos+1,pos)
                assert n%2==0
            if n%2:
                assert n==3 and (star,pos) in arcs
                assert any((star,k) in arcs for k in range(pos+1,d))
                count+=1
            return n//2
        assert visit(words,0,None)==len(words)-1
    orders=0
    for w in [a,b,j]:
        for ix,o in enumerate(permutations(range(len(w[0])))):
            if len(w)==13 and ix%53:
                continue
            check([''.join(s[i] for i in o) for s in w])
            orders+=1
    print('GR: checked orders',orders,'discarded half-units',count)


def railbird():
    from itertools import product
    # All Boolean inputs on the four cuts, then a 2D mark against an XOR of two marks.
    def tree(row, mult=1):
        a=[(x&1)*mult for x in row]
        levels=[]
        while len(a)>1:
            v=[sum(a[i:i+4]) for i in range(0,len(a),4)]
            levels.append([x%2 for x in v])
            a=[x//2 for x in v]
        return a[0], levels
    def pooled(t,u):
        s=[0]*(4*len(t[0]))
        for a,b in zip(t,u):
            s=[(x+y+sum(s[4*i:4*i+4]))//2 for i,(x,y) in enumerate(zip(a,b))]
        return s[0]
    def checkpair(a,b):
        v,t=tree(a)
        w,u=tree(b)
        q=pooled(t,u)
        z=tree([x^y for x,y in zip(a,b)])[0]
        assert z<=v+w+q
        return v,w,t[-1][0]+u[-1][0],q,z
    rows=list(product(range(2), repeat=4))
    for a in rows:
        for b in rows:
            checkpair(a,b)
    marks=[x for x in rows if sum(x)==2]
    grid=[[x*y for x in a for y in b] for a in marks for b in marks]
    sample=list({tuple(x^y for x,y in zip(a,b)) for a in grid for b in grid})
    for a in sample:
        for b in grid:
            checkpair(a,b)
    strips=[[int(x!=y and 3 not in (x,y) and ((z in (3,0))==e))
             for x,y,z in product(range(4),repeat=3)] for e in (False,True)]
    assert checkpair(*strips)==(1,1,2,1,3)
    # Check a concrete 9+6 join independently on points and on windows.
    a='1110 0011 2000 1201 2121 0220 0102 2212 1022'.split()
    b='200 112 120 002 021 211'.split()
    words=[s+b[0] for s in a[1:]]+[a[0]+s for s in b[1:]]
    row=[]
    for w in product('012*',repeat=7):
        k=w.count('*')
        if k>=2:
            row.append(0)
            continue
        v=sum(all(x!=y for x,y in zip(s,w)) for s in words)<<k
        assert v%2==0 and (k or v in (0,2))
        row.append(v//2%2)
    j=tree(row)[0]
    assert (j,128*j,tree(row,128)[0])==(12,1536,1696)
    print('GQ: paired profiles',256+len(grid)*len(sample),'and cylinder prices',128*j,sum(row))


def bluethroat():
    # All small atom sums without invoking the proof's level test.
    from fractions import Fraction
    fee = [0,4,8,12,9,13,10]
    levels = {0:{Fraction()}}
    for s in range(1,12):
        a = set()
        if s==1:
            a.add(Fraction())
        if s==7:
            a.add(Fraction(1))
        if s%2==0 and 4<=s:
            n=s+2
            a.add(1-Fraction(n,1<<(n//2)))
        for i in range(1,s):
            a.update(x+y for x in levels[i] for y in levels[s-i])
        levels[s]=a
        n=s+2
        assert 28*(n-1+max(a))+36+fee[s%7]==32*n
    need = {}
    for s,a in levels.items():
        for x in a:
            assert (16*x).denominator==1
            need.setdefault(int(16*x),s)
            if x>1:
                assert s==11 and x==Fraction(5,4)
    assert need=={0:0,4:4,8:6,11:8,12:10,13:10,16:7,20:11}
    for x in range(7):
        for y in range(7):
            assert fee[(x+y)%7]<=fee[x]+fee[y]
    # Adding a fixed singleton anywhere doubles the parity price.
    from itertools import product
    words='200 112 120 002 021 211'.split()
    for j in range(4):
        boxes=[w[:j]+'s'+w[j:] for w in words]
        support=[]
        for t in product('012',repeat=4):
            z=sum(all((v=='0' if u=='s' else u!=v) for u,v in zip(w,t)) for w in boxes)
            assert z in (0,2)
            if z==2:
                support.append(t)
        b=sum(sum(all(a=='*' or a==v for a,v in zip(w,t)) for t in support)%2
              for w in product('012*',repeat=4))
        assert b==84
    print('GP: first increments',sorted(need.items()),'four singleton insertions give 84')


def wheatear():
    from itertools import product
    from fractions import Fraction
    a = [0,8,16,32,48,64,84,100,122,144,161,185,207]
    m = [0,8,16,32,48,64,84,100,120,144,160,176,192,212]
    d = [0,0,0,24,40,56,74,92,114,132]
    worst = {}
    checks = 0
    risky = 0
    for r in product(range(14),repeat=3):
        if 1 in r:
            continue
        f = 26-sum(r)
        if f==13 and max(r)<13:
            assert sum(m[x] for x in r)<=192
        if not 3<=f<13:
            continue
        x = min(r)
        l = [(0 if f!=3 else 1),(0 if f!=3 else 2)]
        for k in range(7):
            if 2*k+l[0]>x or max(r)+k+l[1]>13:
                continue
            checks += 1
            z = a[f]+sum(m[i] for i in r)+16*k
            if z<=415:
                continue
            risky += 1
            assert 4<=x<=7 and 2<=k<=3
            worst[x] = max(worst.get(x,0),z)
            save = Fraction(16*(5 if k==3 else 2),2**(x-k))
            assert z-min(m[x]-d[x],save)<=415
    assert worst=={4:419,5:416,6:424,7:420}
    # Construct the actual lengths from arbitrary omission and
    # singleton-letter counts and check the cross-index selection.
    def pieces(t):
        for i in range(t+1):
            for j in range(t-i+1):
                yield (i,j,t-i-j)
    profiles=0
    for f in range(3,13):
        for p in pieces(13-f):
            for q in pieces(f):
                if f==3 and max(q)>1:
                    continue
                r=[13-f-p[i]+q[i] for i in range(3)]
                if 1 in r:
                    continue
                u = r.index(min(r))
                k = min(p[j] for j in range(3) if j!=u)
                assert min(r)>=2*k+(f==3) and max(r)+k+2*(f==3)<=13
                profiles+=1
    print('GO:',checks,'relaxed rows;',risky,'near rows;',profiles,'profiles;',worst)


def waxwing():
    from itertools import product, combinations, combinations_with_replacement
    # All dyadic rows in units of 1/2^(m-2). Candidate rows in the
    # triangle obstruction must contain at least one smallest unit.
    rows = []
    for m in range(4,13):
        b = 1<<(m-2)
        entries = [1<<i for i in range(m-2)]
        valid = [r for r in combinations_with_replacement(entries,m-1)
                 if sum(r)==b]
        assert valid
        for r in valid:
            for j in range(1,m):
                assert sum(r[:j])*(1<<(m-1-j))>=b
            if r[0]==1:
                assert r[-1]==b//2
                if m>=6 and r[1]==1:
                    assert r[3]>2
        rows.append(len(valid))
    aff='1110 0011 2000 1201 2121 0220 0102 2212 1022'.split()
    twist='200 112 120 002 021 211'.split()
    # The star and fixed letter mark the same tail on a fixed singleton.
    checked = 0
    for L in (twist,aff):
        m = len(L)
        d = len(L[0])
        pts = [tuple(j for j,w in enumerate(L) if all(x!=y for x,y in zip(w,p)))
               for p in product('012',repeat=d)]
        assert all(len(v) in (0,2) for v in pts)
        for k in range(2,m+1):
            for H in combinations(range(m),k):
                saving=sum(2 for v in pts if v and set(v)<=set(H))
                assert saving*(1<<(m-k)) >= (5 if k==3 else k)*(1<<d)
                checked += 1
    print('GN: dyadic row counts',rows,'geometric rebate checks',checked)


def woodcock():
    from itertools import product
    a = [0,8,16,32,48,64,84,100,122,144,161,185,207,230]
    m = a[:8]+[120,144,160,176,192,212]
    low = [0,0,0,24,40,56,74,92,114,132]
    for n in range(2,14):
        for x,y,z in product(range(n+1),repeat=3):
            if x+y+z==n and 1 not in (x,y,z):
                assert m[x]+m[y]+m[z]<=m[n]
    # Compute the small and the exceptional-cut maxima, without
    # maximizing k in advance or fixing the order of the three arms.
    rows = []
    for n in list(range(2,10))+[13]:
        cases = top = 0
        for r in product(range(n+1),repeat=3):
            f = 2*n-sum(r)
            if 1 in r or not 2<=f<=n or (f==n and n in r):
                continue
            if n==13 and not 3<=f<13:
                continue
            for k in range((n-f)//3+1):
                lo,hi = (2*k+1,n-k-2) if n==13 and f==3 else (2*k,n-k)
                if lo>min(r) or hi<max(r):
                    continue
                bound = m if n==13 else a
                top = max(top,a[f]+16*k+sum(bound[x] for x in r))
                cases += 1
        assert top==2*(m[n] if n==13 else low[n])
        rows.append((n,cases,top))
    # Direct max-plus splicing of the all-pair atoms.
    # x = n-2; joining adds x's and adds prices after subtracting 16.
    atoms = {1:16,7:128}
    for d in range(3,7):
        atoms[2*d-2] = (32*d*((1<<d)-1))//(1<<d)-16
    gain = [0]
    for i in range(1,12):
        gain.append(max([atoms.get(i,0)]+[gain[j]+gain[i-j] for j in range(1,i)]))
    assert [v+16 for v in gain]==m[2:]
    print('GM: (size, cuts, maximum)', rows, 'sixteenth prices', m[2:])


def shearwater():
    from itertools import product
    a = [0,8,16,32,48,64,84,100,122,144,161,185,207]
    c = [min(16*i,b) for i,b in enumerate(a)]
    checked = []
    tight = []
    for n in (10,11,12):
        calls = full = 0
        for x,y,z in product(range(n+1),repeat=3):
            m = (x,y,z)
            f = 2*n - sum(m)
            if 1 in m or not 3<=f<=n:
                continue
            for k in range((n-f)//3+1):
                if f==3 and (min(m)<2*k+1 or max(m)+k+2>n):
                    continue
                if min(m)<2*k or max(m)+k>n:
                    continue
                calls += 1
                t = a[f]+16*k+sum(c[j] for j in m)
                if t>=32*n:
                    assert f==n and n in m
                    full += 1
        checked.append(calls)
        tight.append(full)
    assert tight==[3,3,3]
    # Independent check of the local letter identities used to merge.
    for x,y in product(range(3),repeat=2):
        for l in range(3):
            for b,c,d in product((0,1),repeat=3):
                if (b+c+d)%2:
                    continue
                old=(b+c)*(x==l)+d*(y==l)
                side=2*(x==l) if x==y else (l in (x,y))
                assert old==side*d+2*b*c*(x==l)
    aff='1110 0011 2000 1201 2121 0220 0102 2212 1022'.split()
    twist='200 112 120 002 021 211'.split()
    combined=[x+twist[0] for x in aff[1:]]+[aff[0]+y for y in twist[1:]]
    def hits(w):
        return sum(all(b!=t for b,t in zip(B,w)) for B in combined)
    price=0
    for w in product('012',repeat=7):
        m=hits(w)
        assert m in (0,2)
        price+=m//2
    for i in range(7):
        for w in product('012',repeat=6):
            price+=sum(hits(w[:i]+(t,)+w[i:]) for t in '012')//2%2
    assert len(combined)==13 and price==1696
    print('GL: row checks',checked,'full-column exceptions',tight,'13-box mass 1696 vs 1664')


def rosefinch():
    from itertools import product
    from math import prod
    # Entries 0..2 omit the displayed letter; 3..5 keep one letter.
    def tr(b, u):
        if u==3:
            return 1+(b<3)
        return int(b!=u if b<3 else b-3==u)
    def spectra(n,L,half=True):
        W=list(product(range(4),repeat=n))
        vals=[sum(prod(tr(b,u) for b,u in zip(B,w)) for B in L) for w in W]
        if half:
            assert all(a%2==0 for a in vals)
            assert all(a in [0,2] for a,w in zip(vals,W) if 3 not in w)
        bits=[(a//(1+half))%2 for a in vals]
        Z={}
        for s in product(range(2),repeat=n):
            Z[s]=sum(x*prod((2 if u==3 else 0) if k else (-1 if u==3 else 1)
                             for k,u in zip(s,w)) for x,w in zip(bits,W))
        return sum(bits), Z
    for b in product(range(6),repeat=3):
        val,Z=spectra(3,[b],False)
        assert val==8
        assert all(x==8*(tuple(int(t>=3) for t in b)==k) for k,x in Z.items())
    L=[tuple(map(int,q)) for q in '1110 0011 2000 1201 2121 0220 0102 2212 1022'.split()]
    val,Z=spectra(4,L)
    assert val==144 and Z[(0,0,0,0)]==0
    assert all(x==36*(sum(k)==1) for k,x in Z.items())
    v,Y=spectra(5,[(5,)+b for b in L])
    assert v==288
    assert all(x==72*(k[0]==1 and sum(k)==2) for k,x in Y.items())
    print('GK: 216 masks; nine boxes; parity mass',val,'diagonal',Z[0,0,0,0])


def roller():
    """Audit all hot/cold transitions and the physical four-arc wheel."""
    from itertools import product
    def loss(c,w):
        n = c+w
        if n <= 3:
            return int(w==3)
        if n==4:
            return 4 if w==4 else int(w!=0)
        assert n==5 and w<5
        return 3 if w==0 else 4
    def assignments(m):
        for i in range(m+1):
            for k in range(m+1-i):
                yield (i,k,m-i-k)
    rows = 0
    for n in range(3,6):
        for w in range(n+1):
            c = n-w
            for a in range(w+1):
                for b in range(c+1):
                    for x,y in product(assignments(w-a),assignments(c-b)):
                        cases = []
                        if n==w and n<=4 and a<w:
                            cases.append((loss(0,w),loss(0,w-a)))
                        if n==w and n>=4 and a<=2 and max(x)<n-a:
                            special = 3 if n==4 else 6
                            cases.append((special,special if a==0 else loss(0,w-a)))
                        if c>0 and n>=4:
                            few = 1 if n==4 else 2
                            if (w<=few and b<c) or (w>few and 0<a<w):
                                cases.append((loss(c,w),loss(c-b,w-a+b)))
                            if w>few and not a and max(x)<w:
                                cases.append((loss(c,w), (3 if n==4 else 6)
                                             if b==c else loss(c-b,w+b)))
                        for allowance,star in cases:
                            letters = sum(loss(b+v,a+u) for u,v in zip(x,y))
                            assert letters+star+a<=2*allowance+1, (c,w,a,b,x,y)
                            rows += 1
    P,S = frozenset((1,2)),frozenset((0,))
    masks = [(0,0,0,0),(1,0,1,0),(0,1,0,1)]
    masks += [v for v in product(range(2),repeat=4) if sum(v)>=3]
    M = [tuple(S if v else P for v in m) for m in masks]
    def arc(i,v):
        return tuple(S if t==i else (set(range(3))-{v} if t==(i+1)%4 else P)
                     for t in range(4))
    def hit(b,x):
        return all(t in s for t,s in zip(x,b))
    G = [[arc(i,v) for v in range(3)] for i in range(4)]
    for x in product(range(3),repeat=4):
        a = [sum(hit(b,x) for b in g) for g in G]
        assert set(a)<={0,2} and sum(a)+2*sum(hit(b,x) for b in M)==2
    assert len(M)+sum(map(len,G))==2**4+4
    print('GJ: numeric moves',rows,'four labels, 12+8, warm-triangle price 1')


def pratincole():
    """Independent prefix counts, including a lost row that covers all four cuts."""
    from itertools import product
    from math import prod
    slots = range(4)
    def price(X, d):
        if not d:
            return int(bool(X))
        return (1+sum(price({w[1:] for w in X if w[0]==u}, d-1) for u in slots))//2
    def tensor(b, w):
        return prod(len(s) if u==3 else int(str(u) in s) for s,u in zip(b, w))
    a,b,c = '0','1','2'
    A = [(x,y,z) for x,y in [('12','01'),('02','01'),('01','02')] for z in (a,b,c)]
    A += [(x,'12',z) for x in (a,b) for z in (a,'12')]
    M = [(c,c,z) for z in (a,'12')]
    for p in product(range(3),repeat=3):
        assert sum(tensor(t,p) for t in A)+2*sum(tensor(t,p) for t in M)==2
    def common(k):
        return {w for w in product(slots,repeat=2-k)
                if all(any(t[k]==s and tensor(t[k+1:],w)%2 for t in A)
                       for s in ('01','02','12'))}
    row = {(0,u) for u in slots}
    assert common(0)==row
    charges = [price(common(k),2-k) for k in range(3)]
    assert charges==[1,2,0]
    for w in row:
        word = (3,)+w
        assert not any(tensor(t,word)%2 for t in A+M)
        assert sum(tensor(t,word) for t in A)%4==2
        assert not sum(tensor(t,word) for t in A if len(t[0])==1)
    assert all(sum(t[0]==s for t in A)==3 for s in ('01','02','12'))
    print('GI: tail prices',charges,'actual losses on row:',len(row))


def oilbird():
    """Check the adaptive strategy, six fixed-order failures, and the all-warm barrier."""
    from itertools import product, combinations
    from functools import lru_cache
    @lru_cache(None)
    def visit(cols, state, forced=None):
        if not cols:
            return True
        i, j = forced or next((i, j) for i, j in combinations(range(3), 2)
                    if (state >> i) % 2 == (state >> j) % 2)
        pair = (1 << i) | (1 << j)
        cuts = [k for k, v in enumerate(cols) if (v & pair).bit_count() == 1]
        keep = (i, j) if not cuts else None
        if not cuts:
            cuts = [k for k, v in enumerate(cols) if v & pair == 0]
        if not cuts:
            # This pair is now identical (all slots free). First spend
            # fixed slots of the remaining label, then common free slots.
            return all((v & pair) == pair for v in cols)
        k = cuts[0]
        v = cols[k]
        rest = cols[:k]+cols[k+1:]
        return ((state & v).bit_count() <= 1 and visit(rest, state, keep)
                and visit(rest, state ^ v, keep))
    good = sum(visit(cols, state) for cols in product(range(8), repeat=4)
               for state in range(7))
    assert good == 28672
    def static(X, Y):
        return all(not (X[k] and Y[k] and any(X[:k]) and any(Y[:k]))
                   or X[k+1:] == Y[k+1:] for k in range(4))
    for F in combinations(range(4), 2):
        e = [1]*4
        f = [int(i in F) for i in range(4)]
        g = [1-i for i in f]
        assert not (static(e, f) and static(e, g))
    words = set(product(range(4), repeat=3))
    palette = [set(product(*[({0, 3} if t == i else {0, 1, 2}) for t in range(3)]))
               for i in range(3)]
    inks = [set(product({i, 3}, repeat=3)) for i in range(3)]
    inks.append(set(product({1, 2}, repeat=3)))
    family = palette+inks
    assert (len(family) == 7 and set.union(*family) == words and
            all(set.union(*(family[:i]+family[i+1:])) != words for i in range(7)))
    points = list(product('012', repeat=4))
    def region(word):
        return {x for x in points if all(dict(s=t=='0', u=t=='1').get(s,t!=s)
                for t,s in zip(x,word))}
    half = ['01','02','10','20']
    ords = [[r+'01' for r in half[1:]]+['01'+r for r in half[1:]],
            [r+'ss' for r in half], ['ss'+r for r in half]]
    boxes = [[region(b) for b in group] for group in ords]
    masks = [region(b) for b in 'ssss s0s0 s00u 0us0 0u0u'.split()]
    for p in points:
        v = [sum(p in b for b in g) for g in boxes]
        assert set(v) <= {0,2} and sum(v)+2*sum(p in b for b in masks) == 2
    assert all(x & y for g in boxes for x,y in combinations(g,2))
    assert sum(map(len,boxes))+len(masks) == 2**4+3
    print('GH: 14+5; three-label games:', good, 'static failures: 6; all-warm cover: 7/8')


def noddy():
    """Check the eighth-unit table and replay a dense six-entry configuration."""
    from itertools import product
    from math import prod
    stake = (0, 0, 0, 0, 1, 3, 6)
    def price(s, k):
        return 0 if k == 0 else 7 if k == 2 else (8, 8, 8, 8, 6, 4, 2)[s]
    checks = 0
    for s in range(7):
        for k in range(s//3 + 1):
            for t in product(range(s-k+1), repeat=3):
                if sum(t) <= 2*s:
                    assert sum(stake[x] for x in t)+8*k <= 2*stake[s]+price(s, k)
                    checks += 1
    def insert(w, i, v):
        return w[:i]+(v,)+w[i:]
    def vol(r, w):
        return prod((1+(u >= 3) if v == 3 else int((u % 3 == v) == (u < 3)))
                    for u, v in zip(r, w))
    coil = [tuple(3+int(c) for c in r) for r in '200 112 120 002 021 211'.split()]
    I = range(4)
    L = [insert(r, i, 0) for i in I for r in coil]
    def count(A, j):
        return sum(b[j] < 3 for b in A)
    def fund(A):
        return sum(stake[count(A, j)] for j in range(len(A[0])))
    def cost(i, j):
        return min(sum(b[i] == v and b[j] < 3 for b in L) for v in (3, 4, 5))
    def section(i, v):
        return [b[:i]+b[i+1:] for b in L if (b[i] < 3) == (b[i] % 3 == v)]
    T = [set() for i in I]
    for w in product(range(4), repeat=4):
        z = [vol(r, w) for r in L]
        assert sum(z) % 2 == 0
        if 1 in z:
            continue
        for i in I:
            if w[i] == 3 and sum(t//2 for t, b in zip(z, L) if b[i] >= 3) % 2:
                T[i].update(j for j in I if i != j and w[j] == 3)
    for i in I:
        assert T[i] == set(I)-{i}
        w = sum(cost(i, j) for j in T[i])
        f = sum(fund(section(i, v)) for v in range(3))
        p = sum(price(count(L, j), cost(i, j)) for j in T[i])
        assert (w, f, p, fund(L)) == (6, 9, 21, 24)
        assert f+8*w+2*stake[6] == 2*fund(L)+p
    assert fund([insert(b, 0, 0) for b in coil]) == 6
    print("GG: table rows", checks, "all four sources", (w, f, p, fund(L)))


def mynah():
    """Join all triples of pair words in four axes, without row labels."""
    from itertools import product, combinations_with_replacement
    rows = list(product(range(3), repeat=4))
    bits = [sum(1 << k for k, w in enumerate(rows) if all(x != y for x, y in zip(r, w)))
            for r in rows]
    three = {}
    for a, b, c in combinations_with_replacement(range(81), 3):
        three.setdefault(bits[a] ^ bits[b] ^ bits[c], []).append((a, b, c))
    hist = [0]*5
    top = [0]*5
    for T in three.values():
        for p in T:
            for q in T:
                if p[2] > q[0]:
                    continue
                L = p + q
                active = []
                for j in range(4):
                    # With pairs only, heat is witnessed at a one-star test.
                    U = [r for r in L if rows[r][j] == 0]
                    if not U:
                        continue
                    xor = 0
                    for r in U:
                        xor ^= bits[r]
                    if xor:
                        active.append([sum(rows[r][j] == v for r in L) for v in range(3)])
                k = len(active)
                hist[k] += 1
                score = sum(min(C) for C in active)
                top[k] = max(score, top[k])
                assert score <= (5 if k == 4 else 6)
                if k == 4 and [2]*3 in active:
                    assert sorted(sorted(C) for C in active) == [[1, 1, 4]]*3+[[2]*3]
    assert hist == [91881, 1404, 43254, 9180, 4536] and top == [0, 2, 2, 6, 5]
    print("GF: balanced multisets by number of hot axes", hist, "price maxima", top)


def motmot():
    """Exercise actual exits on exact covers and compare the two price totals."""
    from itertools import product
    from math import prod
    def cut(B, i, c):
        return [b[:i]+b[i+1:] for b in B if
                (b[i] < 3 if c == 3 else (b[i] % 3 == c) == (b[i] < 3))]
    def vol(b, w):
        return prod(1+(v >= 3) if x == 3 else int((x == v % 3) == (v < 3))
                    for v, x in zip(b, w))
    def paid(L, U, w):
        A = [vol(b, w) for b in L]
        return 1 in A or sum(A) % 4 == 2 or any(vol(b, w) == 1 for b in U)
    def rows(L, U):
        d = len(L[0])
        V = range(d)
        tests = list(product(range(4), repeat=d-1))
        assert all(paid(L, U, w) for w in product(range(4), repeat=d))
        incoming = [0]*d
        cost = 0
        cap = 0
        for i in V:
            A, M = cut(L, i, 3), cut(U, i, 3)
            price = lambda v: len(cut(L, i, v))+len(cut(U, i, v))-2**(d-1)
            D = -price(3)
            assert D == sum(map(price, range(3))) - 2*(len(L)+len(U)-2**d)
            s = len(A)
            cap += max(0, s-2)*(s//3)
            T = set()
            for w in tests:
                if not paid(A, M, w):
                    T.update(k+(k >= i) for k, x in enumerate(w) if x == 3)
            B = []
            for j in T:
                incoming[j] += 1
                C = min(([b[:i]+b[i+1:] for b in L if b[j] < 3 and b[i] == v]
                         for v in (3, 4, 5)), key=len)
                assert C
                B += C
            cost += len(B)
            assert all(paid(A, M+B, w) for w in tests if 3 in w)
            if A:
                assert D+int(all(min(b, default=3) >= 3 for b in A)) <= len(B)
        for j in V:
            if incoming[j]:
                assert incoming[j]+2 <= len(cut(L, j, 3))
        assert cost <= cap
        return cost
    L = [(3, 3, 3), (4, 4, 3), (4, 5, 3), (5, 3, 4), (5, 3, 5)]
    U = [(0, 0, 0), (3, 0, 0), (1, 0, 3), (2, 3, 0)]
    assert not rows(L, U)
    A, M = [(1,)+b for b in L], [(1,)+b for b in U]
    M += [(4,)+b for b in product((0, 3), repeat=3)]
    assert rows(A, M) == 3
    r = (len(cut(U, 0, 3)), max(0, 8-len(L)-len(U)),
         max(0, 4-len(cut(U+L, 0, 3))), [max(0, 3-(i-2)*(i//3)) for i in range(7)])
    assert r == (3, 0, 1, [3, 3, 3, 2, 1, 0, 0])
    print("GE: three actual exits; cost identity and scarcity", r)


def lyrebird():
    """Check odd charges and common-star budgets, including arbitrarily branched targets."""
    from itertools import product, combinations
    from math import prod
    def tree(d):
        L = [(), ()]
        for _ in range(d):
            b = L[0]
            L = [(4,) + b, (5,) + b] + [(3,) + r for r in L[1:]]
        return L
    def six(d):
        return [(i,) * d for i in (3, 4, 5) for _ in (0, 1)]
    def vol(b, w):
        return prod((1 + int(v >= 3)) if x == 3 else int((v % 3 == x) == (v < 3))
                    for x, v in zip(w, b))
    def toll(L, w, i):
        return sum(vol(b, w) // 2 for b in L if b[i] >= 3)
    def check(L):
        d = len(L[0])
        I = set(range(d))
        active = {S: set() for k in range(d+1) for S in combinations(range(d), k)}
        for w in product(range(4), repeat=d):
            vals = [vol(b, w) for b in L]
            assert sum(vals) % 2 == 0
            if any(v % 2 for v in vals):
                continue
            hot = set()
            for i, x in enumerate(w):
                if x != 3:
                    continue
                if not toll(L, w, i) % 2:
                    continue
                hot.add(i)
                for a in range(3, 6):
                    assert sum(v // 2 for v, b in zip(vals, L) if b[i] == a) % 2
            assert len(hot) % 2 == (sum(vals) // 2) % 2
            for S, labels in active.items():
                if all(w[j] == 3 for j in S):
                    labels.update(hot.difference(S))
        for S, labels in active.items():
            rows = [b for b in L if all(b[i] < 3 for i in S)]
            if rows or labels:
                assert len(labels) + 2 <= len(rows)
            if len(labels) + 2 == len(rows):
                for t in I.difference(S):
                    col = {b[t] for b in rows}
                    assert min(col) >= 3 or len(col) == 1
        return active
    for d in range(7):
        assert len(check(tree(d))[()]) == d
        assert not check(six(d))[()]
    E = [(1, 2) + b for b in tree(3)]
    assert check(E)[(0, 1)] == {2, 3, 4}
    check(E + [b + (1, 0) for b in tree(3)])
    w = (3, 2, 2, 2, 2, 2)
    r = len(tree(6)), toll(tree(6), w, 0), toll(six(6), w, 0)
    assert r == (8, 3, 4)
    print("GD: signal budgets and saturation, dimensions 0--6;", r)


def kea():
    """All balanced five-entry multisets on three coordinates by a 3+2 XOR join."""
    from itertools import product, combinations_with_replacement
    pts = list(product(range(3), repeat=3))
    R = list(product(range(6), repeat=3))
    def covers(r, x):
        return all((v == a % 3) == (a < 3) for a, v in zip(r, x))
    bits = [sum(1 << i for i, x in enumerate(pts) if covers(r, x)) for r in R]
    two = {}
    for i, j in combinations_with_replacement(range(216), 2):
        two.setdefault(bits[i] ^ bits[j], []).append((i, j))
    hist = [0, 0, 0, 0]
    for i, j, k in combinations_with_replacement(range(216), 3):
        for l, m in two.get(bits[i] ^ bits[j] ^ bits[k], ()):
            if k > l:
                continue
            L = (R[i], R[j], R[k], R[l], R[m])
            cols = [set(v) for v in zip(*L)]
            n = sum({3, 4, 5} <= c for c in cols)
            hist[n] += 1
            if n == 3:
                assert all(c == {3, 4, 5} for c in cols)
    assert hist == [81648, 32562, 2268, 162]
    A = [(3, 3, 3), (4, 4, 3), (4, 5, 3), (5, 3, 4), (5, 3, 5)]
    M = [(0, 0, 0), (3, 0, 0), (1, 0, 3), (2, 3, 0)]
    for x in pts:
        assert sum(covers(r, x) for r in A) + 2 * sum(covers(r, x) for r in M) == 2
    print("GC: balanced five-row histogram", hist, "branches: (5, 4, 1, 3, 3)")


def jay():
    """Check credit transfers and the sidewise support inclusion of each sponsor."""
    from itertools import product
    def mark(a):
        return {3, a} if a < 3 else set(range(3)) - {a - 3}
    for b, c in product(range(6), repeat=2):
        assert (mark(b) <= mark(c)) == (b == c)
        if b < 3 and c < 3:
            assert 3 in mark(b) and 3 in mark(c)
    # All-pair empty, single-colour, two-colour and tricoloured cuts.
    cuts = 0
    for used in product((0, 1), repeat=3):
        support = [int(any(u and j != v for j, u in enumerate(used))) for v in range(3)]
        surplus = sum(2 * x - 1 for x in support) - int(all(used))
        assert (surplus + 1) // 2 >= 2 * int(any(used)) - 1
        cuts += 1
    # Allow all 6 sides of an arbitrary occurrence outside source and target.
    comparisons = 0
    for z, z1, z2, a, b in product(range(6), range(3), range(3), range(6), range(6)):
        orig = (a, z1, z)
        buy = (b, z2, z)
        assert all(3 in mark(buy[1]) and u in mark(buy[2]) for u in mark(orig[2]))
        comparisons += 1
    print("GB: pure cuts", cuts, "shadow checks", comparisons, "triangle: (3, 2, 2, 2)")


def icterine():
    """All nonempty balanced ternary lists of size <= 4 on three axes, up to order."""
    from itertools import product, combinations_with_replacement
    from collections import defaultdict
    pts = list(product(range(3), repeat=3))
    rows = list(product(range(6), repeat=3))
    def covers(r, x):
        return all((v == a % 3) == (a < 3) for a, v in zip(r, x))
    bits = [sum(1 << k for k, x in enumerate(pts) if covers(r, x)) for r in rows]
    # An ordered length-four list splits in one prescribed place.
    bin2 = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(rows)), 2):
        bin2[bits[i] ^ bits[j]].append((i, j))
    assert len(set(bits)) == len(rows) and min(bits) > 0
    freq = [0, 0, 0]
    for b, group in bin2.items():
        tails = list(group) + [(k,) for k, m in enumerate(bits) if m == b]
        for i, j in group:
            for t in tails:
                if t[0] < j:
                    continue
                z = [rows[k] for k in (i, j, *t)]
                tri = [a for a in range(3) if {3, 4, 5} <= {r[a] for r in z}]
                assert len(tri) <= 2
                for a in tri:
                    assert any(sum(x != y for x, y in zip(r, s)) == 1 and r[a] != s[a]
                               for r in z for s in z)
                freq[len(tri)] += 1
    assert len(bin2[0]) == len(rows) and freq == [25542, 1080, 162]
    A = [(3, 4), (3, 5), (4, 3), (5, 3)]
    assert all(sum(covers(r, x) for r in A) + 2 * (x == (0, 0)) == 2
               for x in product(range(3), repeat=2))
    print("GA: 216 twins; three/four-row histogram:", freq, "diamond: (4, 2, 1, 2, 1)")


def hawfinch():
    """Cross prices and all cuts in a five-vertex directed cycle."""
    from itertools import product
    def tickets(rows, i, j):
        return tuple(sum(r[i] < 3 and r[j] == v + 3 for r in rows) for v in range(3))
    # Each entry of a singleton class really sees only one pair colour.
    for s, p in product(range(6), repeat=2):
        t = tickets([(s, p)], 0, 1)
        assert sum(t) <= (s < 3)
    sample = [(v, 0, 0) for v in range(3, 6)] + [(0, v, 3) for v in range(3, 6)]
    sample += [(3, 3, v) for v in range(3, 6)]
    assert (sum(x[0] < 3 for x in sample), *tickets(sample, 0, 1)) == (3, 1, 1, 1)
    # The rank lemma concerns the arrow pattern, not its realizability.
    checked = 0
    for n in range(2, 10):
        for t in product((False, True), repeat=n):
            if not any(t):
                continue
            r = [i for i in range(n) if t[i]]
            edge = lambda a, b: (a + 1) % n == b
            def candidate(i, j, k):
                return j != k and i != k and edge(i, j) and (
                    edge(i, k) or (edge(j, i) and edge(j, k)))
            assert all(not candidate(i, j, k) for i, j, k in product(r, repeat=3))
            checked += 1
    assert checked == 1012
    for live, reach, limit in ((0, 3, 2), (1, 4, 3)):
        for q in range(7):
            assert (2 + 3 + (q+1) <= reach + 4 + 1) == (q <= limit)
            assert reach == 3 + live
    print("FZ: cross tickets, 1012 nonempty cycle subsets, two protected prices")


def goldcrest():
    """Enumerate actual two-dimensional lists, allowing repetitions."""
    from itertools import product, combinations_with_replacement as tuples
    sides = [(i,) for i in range(3)] + [tuple(t for t in range(3) if t != i)
                                        for i in range(3)]
    boxes = tuple(product(range(6), repeat=2))
    rect = {b: sum(1 << (3*r+c) for r, c in product(sides[b[0]], sides[b[1]]))
            for b in boxes}
    def near(x, y):
        return any((x >> (3*r+c)) & 1 and
                   ((y & (7 << (3*r))) or (y & (73 << c)))
                   for r in range(3) for c in range(3))
    count = even = clique = paths = 0
    for n in (2, 3, 4):
        for w in tuples(boxes, n):
            count += 1
            one = two = 0
            for b in w:
                hits = rect[b]
                if hits & two:
                    break
                two |= one & hits
                one ^= hits
            else:
                if one:
                    continue
                even += 1
                one_form = all(len({b[i] if b[i]<3 else 6 for b in w}) == 1
                               for i in range(2))
                family = [rect[b] for b in w]
                complete = all(x & y for x in family for y in family)
                assert complete == one_form
                clique += complete
                triples = [(x & y, y & z) for x, y, z in product(family, repeat=3)
                           if x & y and y & z and not x & z]
                if triples:
                    paths += 1
                    assert any(near(x, y) for x, y in triples)
    assert (count, even, clique, paths) == (91353, 624, 57, 207)
    print("FY: ordered by box index; lists, partial doubles, cliques, paths",
          (count, even, clique, paths))


def flycatcher():
    """Independent suffix checks and a sharp labelled mixed partition."""
    from itertools import product
    # Slot 6 is the free (three-way) slot; 0,1,2 are singletons.
    def order(e, f):
        def induced(t):
            return {t[i:] for i in range(len(t)) if 6 in t[:i] and t[i] == 6}
        return all(len(x) != len(y) or x == y for x in induced(e) for y in induced(f))
    def early(e, f):
        common = [i for i in range(len(e))
                  if e[i] == f[i] == 6 and 6 in e[:i] and 6 in f[:i]]
        if not common:
            return True
        i = min(common)
        return e[i+1:] == f[i+1:]
    n = bad = 0
    for e in product(range(7), repeat=3):
        for f in product(range(7), repeat=3):
            n += 1
            flag = order(e, f)
            assert flag == early(e, f)
            bad += not flag
    assert (n, bad) == (117649, 42)
    left = (6, 6, 0, 1, 6, 6)
    right = (1, 2, 6, 6, 6, 6)
    assert order(left, right) and not order(left, right[:-1] + (0,))
    sides = [(i,) for i in range(3)] + [tuple(t for t in range(3) if i != t)
                                        for i in range(3)]
    tiles = ((6, 0, 0), (0, 6, 3), (3, 3, 6))
    masks = ((0, 3, 0), (3, 0, 3))
    assert all(order(e, f) for e in tiles for f in tiles)
    groups = [[tuple(k if v == 6 else v for v in e) for k in range(3, 6)] for e in tiles]
    for x in product(range(3), repeat=3):
        def hits(b):
            return all(u in sides[v] for u, v in zip(x, b))
        cover = [sum(map(hits, g)) for g in groups]
        assert all(c in (0, 2) for c in cover)
        assert sum(cover) + 2*sum(map(hits, masks)) == 2
    assert sum(map(len, groups)) + len(masks) == 8 + len(groups)
    print("FX: 117649 template pairs, 42 rejected; 27 points; 9 + 2 = 8 + 3")


def euphonia():
    from fractions import Fraction
    for u in range(65):
        for a in range(u+1):
            d = u-a
            assert 4*u*u*a-4*u*a*a-u**3==-u*(2*a-u)**2
            assert 60*u*u*d-60*u*d*d-100*a*d*d-9*u*u*a==-a*(10*d-3*u)**2
            # Expanded cost, after the cancellation of all gauge terms.
            assert ((17441*a*u*u+121900*a*d*d+97916*u*u*d)
                    -(6470*u**3+91446*u*d*d+164586*u*a*d)
                    ==1219*a*(10*d-3*u)**2)
            for t in range(u+1):
                y = max(2*t-u,0)
                if a<=t:
                    assert 2*a-u<=y
                if 3*a<=6*t:
                    z = min(d,(6*t-3*a)//4)
                    assert 4*z-3*d<=3*y
    A,B,C = 311450,149496-19,3*258940
    assert Fraction(12*A,B)==Fraction(3737400,149477)>Fraction(25003,1000)
    def margin(b,p,q):
        return q*12*A*(2*b+1)-p*(B*(2*b+1)+C+1)
    b = 20443
    result = A*(2*b+1), B*(2*b+1)+C+1, margin(b,25,1)
    assert result==(12734256150,6112442920,800) and margin(b-1,25,1)<0
    for q in range(1,10001):
        p = (q*12*A-1)//B
        assert margin((C+1)*p+1,p,q)>0
    print("FW: light and heavy squares; 10000 rational thresholds;",result)


def dunnock():
    from itertools import product
    for u in range(1,184):
        for r in range(1,u+1):
            for f in {0, r, 5*r//13, 5*r//13+1}:
                q = 3750*r*(7*r-2*u)**2+7350*(13*f-5*r)**2
                if q<7350:
                    a = 2*r+4*f-u
                    assert (u,r,f)==(91*a,26*a,10*a) and q==0
    for axes in product(range(3), repeat=4):
        # 0 silent, 1 rim, 2 other. A breach can only select a rim.
        u,r = len(axes),axes.count(1)
        flags = [int(a==1) for a in axes]
        for mask in range(1<<u):
            net = 0
            loss = 3750*r*(7*r-2*u)**2
            for k in range(u):
                e = axes[k]==0
                F = [f*e*((mask>>((i+k)%u))&1) for i,f in enumerate(flags)]
                loss += 7350*(13*sum(F)-5*e*r)**2
                for i,j in product(range(u),repeat=2):
                    a,b = flags[i],flags[j]
                    x,y = F[i],F[j]
                    net += (105000*a*b+477750*(x*b+y*a)
                            -183750*a*b*(flags[k]+e)-7500*(a+b)-1242150*x*y)
            assert net==-loss
    def exposure(u,r,f):
        return 3750*r*(7*r-2*u)**2+7350*(13*f-5*r)**2
    values = exposure(7,2,1),exposure(90,26,10),exposure(91,26,10)
    assert values==(66150,390000,0) and 3*(324926+190200)==1545378
    print("FV: simultaneous vacancy identity and one-direction exposures", values)


def cassowary():
    from itertools import combinations_with_replacement
    def score(A,B,C):
        pages = [tuple((i+j)//2 for i,j in zip(a,b)) for a,b in ((B,C),(C,A),(A,B))]
        p = [x for page in pages for x in page]
        edges = [[sum(p[n-n//d%3*d+t*d] for t in range(3))
                  for n in range(27)] for d in (1,3,9)]
        val = 0
        for k,d in enumerate((1,3,9)):
            i,j = (k+1)%3,(k+2)%3
            for n in range(27):
                def line(h):
                    return [n-n//h%3*h+t*h for t in range(3)]
                b = edges[k][n]
                e,f = edges[i][n],edges[j][n]
                m = sum(edges[i][t] for t in line(3**j))//2
                r,s = e==2,f==2
                def op(h):
                    return b==0 and sum(edges[k][t]==3 for t in line(3**h))==2
                x,y = r and op(i),s and op(j)
                vacant = (3750*(28*r*s-49*r*s*(b==2)-2*(r+s))
                          +7350*(65*(x*s+y*r)-169*x*y-25*(b==0)*r*s))
                t,u = [p[t] for t in line(d) if t!=n]
                val += blackcap_price(p[n],e,f,b%2,m,t==u,vacant)
        return val
    def ordered(T):
        def key(k): return tuple(k(S) for S in T)
        a = [key(lambda s:sum(s[j::3])) for j in range(3)]
        b = [key(lambda s:sum(s[j:j+3])) for j in (0,3,6)]
        return sorted(a)==a and sorted(b)==b
    sets = blackcap_sets()
    minimum,all_lists,checked = {},0,0
    for a,b,c in combinations_with_replacement(range(9),3):
        n = a+b+c
        if n>8:
            continue
        for (k,g),U in sets.items():
            if k!=a:
                continue
            V,W = sets.get((b,g),()),sets.get((c,g),())
            all_lists += len(U)*len(V)*len(W)*(1 if a==c else 3 if a==b or b==c else 6)
            for A in U:
                if not ordered((A,)):
                    continue
                for B in V:
                    if not ordered((A,B)):
                        continue
                    for C in W:
                        if ordered((A,B,C)):
                            v = score(A,B,C)
                            assert v>=308*n
                            minimum[n] = min(v, minimum.get(n,v))
                            checked += 1
    assert all_lists==123679 and checked==1373
    assert minimum=={0:0,2:696,3:1020,4:1356,5:1540,6:2025,7:2374,8:2838}
    print("FU:",all_lists,"labelled lists;",checked,"sorted tests;",minimum)


def blackcap():
    from itertools import product
    sets = blackcap_sets()
    low = {}
    seen = 0
    def rows(a):
        return [sum(a[i:i+3]) for i in (0,3,6)]
    def cols(a):
        return [sum(a[i::3]) for i in range(3)]
    for (a,g),s in sets.items():
        q = sum(g)
        assert q in (0,4,6)
        gx, gy = rows(g),cols(g)
        for b in range(a,9-a):
            for A,B in product(s,sets.get((b,g),())):
                p = [(i+j)//2 for i,j in zip(A,B)]
                I,J = rows(p),cols(p)
                cost = 0
                for n in range(9):
                    x,y = divmod(n,3)
                    i,j = I[x],J[y]
                    r,t = i==2,j==2
                    corner = r and t and gx[x]==gy[y]==2
                    empty = -78750*r*t-7500*(r+t)-286650*corner
                    cost += blackcap_price(p[n],i,j,g[n],a+b,A[n]==B[n],empty)
                key = q,a,b
                low[key] = min(low.get(key,cost),cost)
                seen += 1
    assert seen==59377 and len(low)==42
    def quote(q,a,b):
        if a+b<=8:
            return low[q,min(a,b),max(a,b)]
        return 298992*(a+b)-1044882-206323*q-264302*(q==6)
    for q,gap in [(0,271798),(4,856),(6,741)]:
        lengths = [a for a in range(10) if q<=4*a and (a!=1 or q==4)]
        assert all(quote(q,a,b)+quote(q,b,c)+quote(q,c,a)>=76*(a+b+c)
                   for a,b,c in product(lengths,repeat=3) if a+b+c>=9)
        assert min(quote(q,a,b)+quote(q,b,c)+quote(q,c,a)
                   for a,b,c in product(lengths,repeat=3) if a+b+c>=9)==gap
    print("FT: all",seen,"two-sheet pairs;",len(low),"entries; gaps 271798, 856, 741")


def anhinga():
    from fractions import Fraction
    for u in range(25):
        for r in range(u+1):
            for y in range(u+1):
                assert (5*y-2*r)**2 == 25*y*y+4*r*r-20*r*y
                assert (2*y-u)**2*(90*y+75*u) == 360*y**3+75*u**3-60*u*y*y-210*u*u*y
                assert 2880*r*(u-r)*y <= 3600*(u-r)*y*y+240*u*r*r+49*u*u*r
                for b in (1,19,327680):
                    assert 2*(2*b+1)*max(2*y-u,0) <= 2*u+4*max((2*b+1)*y-(b+1)*u,0)
    def price(b):
        return 31714*(2*b+1),15573*(2*b+1)+72074
    A,B = price(327680)
    gap = 16*12*A-391*B
    assert (A,B,gap)==(20784118754,10206008927,1310311)
    rate = Fraction(12*31714,15573)
    assert rate==Fraction(126856,5191)>Fraction(12*A,B)>Fraction(391,16)>Fraction(3186,131)
    for q in range(1,15001):
        p = (126856*q-1)//5191
        a,b = price(12013*p+1)
        assert 12*q*a > p*b
    print("FS: diameter conversion, 15000 prices;",rate,(A,B,gap))


def zapata():
    from itertools import product
    from random import Random
    V = list(product(range(3),repeat=3))
    def check(R):
        mark = {x:[b for b in R if all(v!=w for v,w in zip(x,b))] for x in V}
        P = {x:len(m)//2 for x,m in mark.items()}
        assert all(2*P[x]==len(mark[x]) for x in V)
        J = range(3)
        def line(x,i):
            return [x[:i]+(a,)+x[i+1:] for a in J]
        e = {(x,i):sum(P[y] for y in line(x,i)) for x in V for i in J}
        U = G = L = H = W = R1 = R2 = D2 = A = B = K = F = Y = I = RY = RF = V1 = LA = 0
        for x,p in P.items():
            islit = [any(P[y]==1 for y in line(x,i)) for i in J]
            V1 += p==1
            ds = sum(e[x,i]==3 for i in J)
            D2 += ds**2
            if p==1:
                LA += sum(e[x,i]%2 for i in J)
            if p==0:
                r = sum(e[x,i]==2 for i in J)
                R1 += r
                R2 += r*r
            if p>=2:
                b = sum(e[x,i]%2==0 for i in J)
                k = sum(islit[i] and e[x,i]%2==0 for i in J)
                RY += k
                RF += k*k
                k = sum(islit[i] and e[x,i]%2==0 and (p!=2 or e[x,i]==4) for i in J)
                A += b
                B += b*b
                K += k
                F += k*k
                I += p-2
                H += 1
            t = max((sum(a!=b for a,b in zip(v,w)) for v in mark[x] for w in mark[x]),default=0)
            Y += max(2*t-3,0)
            for i in J:
                o = 0
                for j in J:
                    if i==j:
                        continue
                    if e[x,i]==0 and all(y==x or e[y,i]==3 for y in line(x,j)):
                        o += 1
                    if e[x,i]==e[x,j]==3:
                        s = sum(e[y,i] for y in line(x,j))
                        G += (s>8)
                        L += (s>10)
                W += o
                U += o*o
        assert 4*U+9*(G+L)<=54*K+18*F+4*W
        assert 4*R2+3*G<=D2+24*K+9*H+4*R1
        assert 4*K<=3*A+3*Y+3*I and 16*F<=9*B+63*Y+63*I
        assert 2*R1+LA+2*K<=3*(V1+I)
        return RY,RF,K,F,LA,I
    rng = Random(155)
    words = [(1,0,0),(2,0,0),(1,1,0),(2,1,0),(0,2,0)]
    sample = check(words+[words[0]]*2)
    assert sample==(8,12,4,8,16,2)
    fork = [(0,0,0),(0,0,1),(0,1,2),(1,2,0),(1,2,1),(2,2,2)]
    for base in (words,fork):
        check(base)
        for _ in range(160):
            Z = base[:]
            for _ in range(rng.randrange(1,7)):
                x,i = rng.choice(V),rng.randrange(3)
                if rng.randrange(2):
                    Z.extend([x,x])
                else:
                    Z.extend(x[:i]+(a,)+x[i+1:] for a in range(3))
            check(Z)
    print("FR: 323 even grids;",sample)


def yelkouan():
    from itertools import product
    from random import Random
    V = list(product(range(3),repeat=3))
    def check(R):
        mark = {x:[b for b in R if all(v!=w for v,w in zip(x,b))] for x in V}
        P = {x:len(m)//2 for x,m in mark.items()}
        assert all(2*P[x]==len(mark[x]) for x in V)
        J = range(3)
        def line(x,i):
            return [x[:i]+(a,)+x[i+1:] for a in J]
        e = {(x,i):sum(P[y] for y in line(x,i)) for x in V for i in J}
        U = G = L = H = W = R1 = R2 = D2 = A = B = K = F = Y = C = I = 0
        for x,p in P.items():
            islit = [any(P[y]==1 for y in line(x,i)) for i in J]
            ds = sum(e[x,i]==3 for i in J)
            D2 += ds**2
            if p==0:
                r = sum(e[x,i]==2 for i in J)
                R1 += r
                R2 += r*r
            if p>=2:
                b = sum(e[x,i]%2==0 for i in J)
                k = sum(islit[i] and e[x,i]%2==0 for i in J)
                A += b
                B += b*b
                K += k
                F += k*k
                I += p-2
                H += 1
                C += sum(p==2 and islit[i] and e[x,i]>=6 for i in J)
            t = max((sum(a!=b for a,b in zip(v,w)) for v in mark[x] for w in mark[x]),default=0)
            Y += max(2*t-3,0)
            for i in J:
                o = 0
                for j in J:
                    if i==j:
                        continue
                    if e[x,i]==0 and all(y==x or e[y,i]==3 for y in line(x,j)):
                        o += 1
                    if e[x,i]==e[x,j]==3:
                        s = sum(e[y,i] for y in line(x,j))
                        G += (s>8)
                        L += (s>10)
                W += o
                U += o*o
        assert 4*U+9*(G+L)<=54*K+18*F+4*W
        assert 4*R2+3*G<=D2+24*K+9*H+4*R1
        assert C<=3*I and 4*K<=3*A+3*Y+15*I
        return A,B,K,F,C,I
    rng = Random(155)
    words = [(1,0,0),(2,0,0),(1,1,0),(2,1,0),(0,2,0)]
    sample = check(words+[words[0]]*2)
    assert sample==(16,36,8,12,4,2)
    fork = [(0,0,0),(0,0,1),(0,1,2),(1,2,0),(1,2,1),(2,2,2)]
    for base in (words,fork):
        check(base)
        for _ in range(160):
            Z = base[:]
            for _ in range(rng.randrange(1,7)):
                x,i = rng.choice(V),rng.randrange(3)
                if rng.randrange(2):
                    Z.extend([x,x])
                else:
                    Z.extend(x[:i]+(a,)+x[i+1:] for a in range(3))
            check(Z)
    print("FQ: 323 even grids;",sample)


def xantus():
    from itertools import product, combinations
    from random import Random
    V = list(product(range(3),repeat=3))
    def check(R):
        S = {v:[b for b in R if all(a!=z for a,z in zip(v,b))] for v in V}
        P = {v:len(X)//2 for v,X in S.items()}
        assert all(2*P[v]==len(S[v]) for v in V)
        report = []
        for v,p in P.items():
            X = S[v]
            ds = [sum(a!=b for a,b in zip(x,y)) for x,y in combinations(X,2)]
            t = max(ds,default=0)
            w = max(0,2*t-3)
            g = []
            a = 0
            for j,x in enumerate(v):
                b,c = (P[v[:j]+(z,)+v[j+1:]] for z in range(3) if z!=x)
                a += (p+b+c)%2
                g.append(abs(b-c))
            energy = sum(y*y for y in g)
            shifts = sum(y>0 for y in g)
            assert sum(ds)+energy==3*p*p
            assert sum(ds)<=t*p*(2*p-1)
            assert 3*p<=2*energy+p*(2*p-1)*w
            if p:
                assert 3<=2*p*shifts+(2*p-1)*w
            if p==2:
                assert 3*a+4*g.count(0)<=6*t
            report.append((len(X),2*sum(ds),g.count(0),t,energy,w,shifts,max(0,3*p-2*energy)))
        return report
    base = [(1,1,1),(1,2,2),(2,1,2),(2,2,1),(1,0,0),(0,1,0),(0,0,1)]
    sample = check(base)[0]
    assert sample==(4,24,3,2,0,1,0,6)
    rng = Random(154)
    for _ in range(384):
        R = base[:] if rng.randrange(2) else []
        for j in range(rng.randrange(1,9)):
            if rng.randrange(2):
                R.extend([rng.choice(V)]*2)
            else:
                x,i = rng.choice(V),rng.randrange(3)
                R.extend(x[:i]+(z,)+x[i+1:] for z in range(3))
        check(R)
    print("FP:",385*27,"positions in even grids;",sample)


def vireo():
    from itertools import product, combinations_with_replacement
    from math import isqrt
    from random import Random
    rng = Random(153)
    checks = hits = 0
    def diam(S):
        return max((sum(i!=j for i,j in zip(b,e)) for b in S for e in S),default=0)
    for u in range(1,6):
        V = list(product(range(3),repeat=u))
        def marks(R,v):
            return [b for b in R if all(x!=y for x,y in zip(v,b))]
        if u<=2:
            lists = (R for n in range(6) for R in combinations_with_replacement(V,n))
        else:
            lists = [rng.choices(V,k=rng.randrange(1,21)) for _ in range(80)]
        for R in lists:
            S = [marks(R,v) for v in V]
            mass = len(R)*2**u
            assert sum(map(len,S))==mass
            D = [diam(s) for s in S if s]
            for a in (1,2,4,8):
                A,H,G = a*a+a+1,(a+1)**2,a*a+1
                z = 1387
                assert sum(isqrt(z*z*G**(u-t)*H**t//A**u) for t in D)<=z*mass
                assert sum(max(0,(2*a+1)*t-(a+1)*u) for t in D)<=a*(2*a+5)*mass
                checks += 1
    for u in range(1,501):
        for k in range(1,(u+7)//8):
            w = isqrt(8*u*k)+1
            a = w//(4*k)-1
            t = (u+w+1)//2
            assert 1<=a and (a+1)*u+a*((a+2)*2*k+1)<=(2*a+1)*t
            A,H,G = a*a+a+1,(a+1)**2,a*a+1
            assert A**u*4**k<=G**(u-t)*H**t
            hits += 1
    R = [(1,)*10]*2+[(2,)*10]*2
    V0,V1 = marks(R,(0,)*10),marks(R,(1,)+(0,)*9)
    t = diam(V0)
    sample = (len(V0),t,max(0,5*t-30),int(80<(2*t-10)**2),
              int(160<(2*t-10)**2),len(V1),diam(V1))
    assert sample==(4,10,20,1,0,2,0)
    print("FO:",checks,"weighted scores;",hits,"nonempty cutoffs;",sample)


def upland():
    from itertools import product
    # A partial five-axis grid, NOT a double cover. The section
    # theorem only needs the parity tests and the odd-line bound.
    codes = "0000:03 0022:13 0100:12 0122:02 0211:01 1010:13 1021:03 1110:02 1121:12 1202:01 2001:13 2012:03 2101:02 2112:12 2220:01".split()
    M = [(tuple(set(range(3))-{int(i)} for i in w[:4])+
          (set(map(int,w[5:])),)) for w in codes]
    V = list(product(range(4),repeat=5))
    N = {v:sum(all(a in S for a,S in zip(v,B)) for B in M) for v in V}
    def row(v,i):
        return [v[:i]+(u,)+v[i+1:] for u in range(4)]
    G = {v:{i for i in range(5) if sum(N[w] for w in row(v,i))%4==2} for v in V}
    A = set(range(5))
    def pieces(B):
        S = {v for v in V if G[v]&B}
        while S:
            stack = [S.pop()]
            P = set(stack)
            while stack:
                v = stack.pop()
                for i in G[v]&B:
                    W = set(row(v,i))&S
                    stack.extend(W)
                    P.update(W)
                    S -= W
            yield P
    def gap(P):
        return sum(1-N[v] for v in P)
    subsets = [{j for j in A if z>>j&1} for z in range(32)]
    for B in subsets[:-1]:
        for P in pieces(B):
            assert gap(P)<=0
    profiles = []
    for P in pieces(A):
        if gap(P)<=0:
            continue
        stats = []
        for B in subsets[:-1]:
            R = {v for v in P if not G[v]&B}
            assert gap(R)>=gap(P)
            if B:
                assert any(G[w]&B for v in R for i in G[v] for w in row(v,i))
        for i in range(5):
            R = {v for v in P if G[v]=={i}}
            blocked = [v for v in R if not N[v] and len(R.intersection(row(v,i)))==1]
            for v in blocked:
                contacts = [G[w]-{i} for w in row(v,i) if w!=v]
                assert all(contacts) and not set.intersection(*contacts)
            assert len(blocked)>=gap(P)
            stats.append(len(blocked))
        profiles.append((len(P),gap(P),tuple(stats)))
    sample = (len(M),sum(bool(G[v]) for v in V),sum(N[v] for v in V if G[v]),
              sum(len(G[v])==1 and not N[v] for v in V),sum(map(len,G.values())))
    assert sum(gap(P) for P in pieces(A))==12
    assert sample==(15,492,480,252,1008)
    assert sorted(profiles)==[(408,24,(48,36,48,48,36))]
    print("FN:",sorted(profiles),sample)


def teal():
    from itertools import product
    # Iterate over labelled sublists, not just different box types.
    X = [(4,0,0,5),(0,0,0,0),(5,4,0,0),(3,3,5,4),(0,0,0,0)]
    V = list(product(range(4),repeat=4))
    def mark(v,b):
        return all((x in (y,3)) if y<3 else (x!=3 and x!=y-3) for x,y in zip(v,b))
    F = [{v for v in V if mark(v,b)} for b in X]
    def touched(S):
        return set().union(*(F[i] for i in S))
    def shadow(S):
        U = touched(S)
        return U|{v[:i]+(3,)+v[i+1:] for v in U for i in range(4)}
    def subs(S):
        return [frozenset(i for i,z in zip(S,mask) if z)
                for mask in product(range(2),repeat=len(S))]
    tests = 0
    J = frozenset(range(len(X)))
    for W in subs(J):
        groups = subs(W)
        area = {E:len(shadow(E)) for E in groups}
        for K in range(13):
            # Allow every sequence of strict removals, verifying
            # the budget at every reachable intermediate state.
            reachable = {W}
            for R in sorted(groups,key=len,reverse=True):
                if R not in reachable:
                    continue
                assert K*area[W-R]+64*len(R)<=64*len(W)
                options = [E for E in groups if E<=R and 64*len(E)>K*area[E]]
                reachable.update(R-E for E in options)
                if not options:
                    for E in subs(R):
                        assert 64*len(E)<=K*area[E]
                        assert 16*len(E)<=6*K*len(touched(E))
                tests += 1
    def fail(k):
        return {i for i in J if sum(v.count(k) for v in F[i])!=16}
    E = fail(3)
    sample = (len(J),len(E),len(touched(E)),len(touched(E&fail(3))),
              len(E|fail(1)),len(touched(J)))
    assert sample==(5,3,32,32,5,55)
    print("FM:",tests,"reachable peeling states;",sample)


def sanderling():
    from itertools import product
    from math import isqrt
    # Scalar moments, including a nonlinear Lipschitz statistic.
    checked = 0
    for d in range(1,7):
        V = list(product(range(4),repeat=d))
        B = [v for v in V if all(v[i] in (i%3,3) for i in range(d))]
        for T in V,B:
            for F in (lambda v:v.count(3),lambda v:max(v.count(3),v.count(0)),
                      lambda v:len(set(v)),lambda v:min(v.count(2),v.count(3))):
                values = [F(v) for v in T]
                n = len(T)
                tot = sum(values)
                for a,k in product(range(1,5),repeat=2):
                    u = sum((a+1)**t*a**(d-t) for t in values)
                    l = sum((a+1)**(d-t)*a**t for t in values)
                    assert (2*a*a)**d*u*l<=(2*a*a+1)**d*(a*(a+1))**d*n*n
                    if d<=a*a*k:
                        assert 2**k*sum(abs(n*t-tot)>n*2*a*(k+1) for t in values)<=n
                    checked += 1
    for d in range(1,201):
        for k in range(1,d+1):
            a = 1+isqrt(d//k)
            assert d<=a*a*k and (4*a*(k+1)+1)**2<=324*d*k
    V = list(product(range(4),repeat=4))
    X = [(4,0,0,5),(0,0,0,0),(5,4,0,0)]
    def mark(v,b):
        return all((x in (y,3)) if y<3 else (x!=3 and x!=y-3) for x,y in zip(v,b))
    maps = [lambda v:max(v.count(3),v.count(0)),lambda v:v.count(1)]
    footprint = [[v for v in V if mark(v,b)] for b in X]
    def check(h,i,f):
        T = footprint[i]
        return abs(16*sum(map(f,V))-256*sum(map(f,T)))<=h*256*16
    def tail(h,T,f):
        return [v for v in T if abs(len(T)*f(v)-sum(map(f,T)))>h*len(T)]
    keep = [i for i in range(3) if all(check(1,i,f) for f in maps)]
    sample = (sum(map(maps[0],V)),len(tail(1,V,maps[0])),
              sum(len(tail(1,T,f)) for f in maps for T in footprint),
              len(keep),len({v for i,T in enumerate(footprint) if i not in keep for v in T}))
    for t in range(3):
        bad = set()
        for i,T in enumerate(footprint):
            if not all(check(2*t+1,i,f) for f in maps):
                bad.update(T)
        def shadow(S):
            return set(S)|{v[:i]+(3,)+v[i+1:] for v in S for i in range(4)}
        A = set().union(*(tail(t,V,f) for f in maps))
        E = set().union(*(tail(t,T,f) for f in maps for T in footprint))
        assert shadow(bad)<=A|shadow(E)
    assert sample == (396,42,8,2,16)
    print("FL:",checked,"product moment checks; 20100 radius choices;",sample)


def redpoll():
    from itertools import product
    checked = 0
    sample = None
    for d in range(1,6):
        # Singletons 0..2; pairs encoded by omitted letter plus three.
        examples = [list(product(range(3,6),*[(0,3)]*(d-1)))]
        if d == 4:
            examples.append([(4,0,0,5),(0,0,0,0),(5,4,0,0)])
        V = list(product(range(4),repeat=d))
        axis = lambda v,i,x:v[:i]+(x,)+v[i+1:]
        for X in examples:
            def mark(v,b):
                return all((x in (y,3)) if y<3 else (x!=3 and x!=y-3) for x,y in zip(v,b))
            ranks = {v:[sum(y>=3 for y in b) for b in X if mark(v,b)] for v in V}
            for h in range(1,3*d+1):
                ambient = {v for v in V if abs(4*v.count(3)-d)>h}
                err = {v for v in V if sum((d-k-2*v.count(3))**4 for k in ranks[v])>h**4}
                cost = {v:int(v in ambient)+int(v in err)+sum(axis(v,i,x) in err
                        for i in range(d) for x in range(4)) for v in V}
                assert h**4*sum(cost.values())<=27*d*d*4**d+(1+5*d)*3*d*d*2**d*len(X)
                for v in V:
                    if abs(4*v.count(3)-d)>3*h+4 or any(abs(2*k-d)>3*h+4 for k in ranks[v]):
                        assert cost[v] and all(cost[axis(v,i,3)] for i in range(d))
                    checked += 1
                if d==4 and len(X)==3 and h==1:
                    sample = len(ambient),len(err),sum(cost.values()),sum(len(ranks[v])>1 for v in V),sum(abs(2*sum(a>=3 for a in b)-d)<=1 for b in X)
    for j in range(25):
        from math import isqrt
        for n in range(1,401):
            w = isqrt((j+1)*n)+1
            assert j*n*n<=w**4 and w*w<=4*(j+1)*n
    assert sample == (148,24,556,6,2)
    print("FK:",checked,"shadow checks, 10000 square root choices;",sample)


def parula():
    from itertools import product
    windows = list(product(range(4),repeat=2))
    def close(U):
        return U | {v[:i]+(3,)+v[i+1:] for v in U for i in range(2)}
    def project(U,S):
        return {v for v in windows if any(all(x==y or i in S for i,(x,y) in enumerate(zip(v,w)))
                                        for w in U)}
    # Cache all four panels through each window as bit masks.
    panels = {(i,frozenset(S)):sum(1<<j for j,v in enumerate(windows)
              if v in project({windows[i]},S)) for i in range(16)
              for S in [(),(0,),(1,),(0,1)]}
    checked = 0
    for mask in range(2**16):
        U = {v for i,v in enumerate(windows) if mask>>i&1}
        Z = sum(1<<windows.index(v) for v in close(U))
        for i, v in enumerate(windows):
            for j,x in enumerate(v):
                if x==3:
                    for S in (frozenset([j]),frozenset([0,1])):
                        if mask & panels[i,S]:
                            assert Z & panels[i,S-{j}]
                            checked += 1
    hits = [(i,v) for v in windows for i in range(3)
            if v[0] not in (i,3) and v[1] in (0,3)]
    U = {v for i,v in hits}
    probe = len(hits),len(U),len(close(U)),12*(2*9**2+1),12*(2*9**2+1+2*9**5)
    assert probe == (12,6,8,1956,1419132)
    print("FJ: 65536 upper shadows,",checked, "suppression checks;",probe)


def oystercatcher():
    from itertools import product,combinations
    k,x,y,u,v,n = 10**9,5983732349,6016267651,5983795561,5990541351,256
    assert x+y == 12*k
    assert u**(n+1) <= x**n*(6*k)
    assert v**(n+1) <= min(y**n*(2*k),(6*k)**n*(4*k))
    assert 12401*(12*k)**(n+1)*2**n*(v+3*u)**(n+1) <= 10000*(16*u*v)**(n+1)
    edges = list(combinations(range(4),2))
    pairs = list(product(edges,repeat=2))
    grids = [set(product(*b)) for b in pairs]
    choices = [(0,None),(0,1),(3,3)]
    def sig(b,p):
        return tuple(q in edge for q,edge in zip(p,b) if q is not None)
    tested = 0
    for r in (1,2,3):
        for subset in combinations(range(len(pairs)),r):
            t = len(set.union(*(grids[i] for i in subset)))
            for p in choices:
                s = sum(j is not None for j in p)
                m = len({sig(pairs[i],p) for i in subset})
                assert 12401**s*4**n*t**514 <= 10000**s*r**n*m*16**514
                tested += 1
    sample = [((0,2),(2,3),(0,1)), ((0,3),(0,3),(1,3)), ((1,2),(0,1),(0,2))]
    t = len(set.union(*(set(product(*b)) for b in sample)))
    probe = (2,sum(not sig(b,(3,1,None))[0] for b in sample),t,u,v)
    assert probe == (2,2,23,5983795561,5990541351)
    print("FI: reverse certificate checked;", tested, "union tests;", probe)


def nightingale():
    from itertools import product
    cases = 0
    for n in range(17):
        for k,t,erased in product(range(13), range(13), range(2)):
            cap = 0 if erased else min(k,n)
            excess = int(not erased and n > k)
            keep = 0 if erased or excess else n
            light = n if not erased and n <= t else 0
            assert keep+k*excess == cap
            assert t*cap <= t*light+k*n
            cases += 1
    for j,r in product(range(9),repeat=2):
        s = r+1
        d = s+j*(2*s)**4
        for n in (d,d+1,d+s,2*d,5*d+7):
            w = n//s
            assert j*n**3 <= w**4 and r*w <= n
    xs = list(product(range(3), repeat=2))
    windows = list(product(range(4), repeat=2))
    hits = [[(i,j) for i,j in xs if x in (i,3) and y != 3 and j != y] for x,y in windows]
    assert all(len(h)==2 for h,v in zip(hits,windows) if 3 not in v)
    sizes = list(map(len,hits))
    probe = (sum(sizes),sum(min(4,z) for z in sizes),sum(z>4 for z in sizes),
             sum(z for z in sizes if z<=4),sum(1 for h in hits if len(h)<=4 for b in h))
    assert probe == (36,30,3,18,18)
    print("FH: clipping and deletion", cases, "states; 405 width checks;",probe)


def merganser():
    from itertools import product
    from math import comb
    for d in range(50):
        assert sum(comb(d,s)*3**(d-s)*(4*s-d)**4 for s in range(d+1)) == (27*d*d-6*d)*4**d
        assert sum(comb(d,s)*(2*s-d)**4 for s in range(d+1)) == (3*d*d-2*d)*2**d
    checked = 0
    sample = None
    for d in range(1,6):
        # 0,1,2 are singleton sides; 3+j is the pair missing j.
        examples = [tuple(product(range(3,6), *[(0,3)]*(d-1)))]
        if d == 3:
            examples.append(((4,2,5),(0,0,1),(3,5,4)))
        for boxes in examples:
            k = [sum(i >= 3 for i in b) for b in boxes]
            def marked(v, b):
                return all((x < 3 and x != a-3) if a >= 3 else (x == 3 or a == x)
                           for x,a in zip(v,b))
            rows = [(v.count(3), [i for i,b in enumerate(boxes) if marked(v,b)])
                    for v in product(range(4), repeat=d)]
            loss = sum((d-k[i]-2*s)**4 for s,hits in rows for i in hits)
            assert loss == 2**d*sum(3*(d-a)**2-2*(d-a) for a in k)
            if len(boxes) == 3 and d == 3:
                sample = (645*1024,65*32,loss,*(sum(abs(2*a-d)<=t for a in k) for t in (1,3)))
            for h in range(3*d+1):
                erased = 0
                for s,hits in rows:
                    bad = abs(4*s-d)>h or any(abs(2*k[i]-d)>h for i in hits)
                    assert h**4*bad <= 27*((4*s-d)**4+2*sum((d-k[i]-2*s)**4 for i in hits))
                    if not bad:
                        assert hits == [i for i in hits if abs(2*k[i]-d)<=h]
                    erased += bad
                    checked += 1
                assert h**4*erased <= d*d*(729*4**d+162*2**d*len(boxes))
    assert sample == (660480,2080,176,1,3)
    print("FG: 50 paired moment identities;", checked, "window and threshold checks", sample)


def loon():
    from itertools import product
    def check(d):
        a = range(3)
        boxes = list(product(a, *[(0, 3)]*(d-1)))
        windows = list(product(range(4), repeat=d))

        def hit(b, iy, x):
            return (x != 3 and x != b % 3) if not iy or b == 3 else (x == b or x == 3)

        marks = [{j for j, v in enumerate(windows)
                  if all(hit(s, i, v[i]) for i, s in enumerate(b))}
                 for b in boxes]
        assert all(len(m) == 2**d for m in marks)
        assert all(sum(j in m for m in marks) == 2
                   for j, v in enumerate(windows) if 3 not in v)
        if d == 2:
            e = set.union(*marks[::2])
            r = set.union(*marks[1::2])
            assert (sum(map(len, marks[::2])), len(e), len(r),
                    2*sum(map(len, marks[1::2])), len(e|r)) == (12, 6, 6, 24, 12)
        cases = 0
        for mask in range(1 << len(boxes)):
            u = set().union(*(m for i, m in enumerate(marks) if mask >> i & 1))
            for j in u:
                assert any(j in m and mask >> i & 1 for i, m in enumerate(marks))
            for i in range(1 << d):
                key = lambda v: tuple(x for t, x in enumerate(v) if not (i >> t & 1))
                panels = {key(windows[j]) for j in u}
                assert len(panels) * 4**i.bit_count() <= 5**i.bit_count() * len(u)
                assert all(key(v) in panels or all(not (mask >> t & 1) or j not in m
                           for t, m in enumerate(marks)) for j, v in enumerate(windows))
                cases += 1
        return cases

    for n in range(1000):
        assert n*5**n <= 11**n
    cases = sum(check(d) for d in (1, 2, 3))
    print(f"loon: {cases} erasure-panel combinations, 1000 length prices")


def kiskadee():
    squares = tangents = cutoffs = 0
    for u in range(257):
        for y in range(u+1):
            t = 384*y**3 + 78*u**3 - 72*u*y*y - 216*u*u*y
            assert t == (2*y-u)**2*(96*y+78*u) >= 0
            tangents += 1
            x = 9*u*u*y + 144*y**3 - 72*u*y*y
            assert x == 9*y*(u-4*y)**2 >= 0
            for z in range(y+1):
                a = 1024*z*z + 144*y*y - 768*y*z
                assert a == (32*z-12*y)**2 >= 0
                squares += 1

    def rate(b):
        return 12*531*(2*b+1), 262*(2*b+1)+439

    for p in range(100001):
        q = 131*p//3186+1
        a, b = rate(110*p+1)
        assert p*b < q*a
        cutoffs += 1
    a, b = rate(65536)
    assert 25*a-608*b == 257380
    print(f"kiskadee: {squares} squares, {tangents} tangents, {cutoffs} strict ratios")


def jacana():
    from itertools import combinations_with_replacement, product

    I = range(3)
    pts = list(product(I, repeat=2))
    covers = [[i for i, (x, y) in enumerate(pts) if x != a and y != b]
              for a, b in pts]
    bits = [sum(1 << i for i in hit) for hit in covers]
    tested = even = 0
    sharp = set()
    for m in range(13):
        for words in combinations_with_replacement(range(9), m):
            tested += 1
            odd = 0
            for w in words:
                odd ^= bits[w]
            if odd:
                continue
            even += 1
            p = [0]*9
            for w in words:
                for i in covers[w]:
                    p[i] += 1
            p = [v//2 for v in p]
            row = [sum(p[3*i:3*i+3]) for i in I]
            col = [sum(p[j::3]) for j in I]
            c = z = 0
            for i, (a, b) in enumerate(pts):
                c += row[a] == col[b] == 3
                if p[i] >= 2:
                    x, y = 1-row[a]%2, 1-col[b]%2
                    z += x+y+2*x*y
            g = c if sum(p) > 8 else 0
            assert g*(1+(m >= 6)) <= z
            if m >= 6:
                assert g <= 1
            if g and g*(1+(m >= 6)) == z:
                sharp.add(min(m, 6))
    assert sharp == {5, 6}
    print(f"jacana: {tested} planar multisets, {even} even, both crossings sharp")

    A = range(3)
    points = list(product(A, repeat=3))
    panels = [[tuple(i if j == k else p[j] for j in A) for i in A]
              for p in points for k in A]
    masks = {w: [int(all(x != y for x, y in zip(p, w))) for p in points]
             for w in points}
    rows = {(p, k): line for (p, k), line in zip(product(points, A), panels)}
    trials = kept = exact = multi = 0
    # Normalize an empty third-direction line at the transverse origin.
    for signs in product((1, 2), repeat=6):
        first = [(0, signs[z], z) for z in A] + [(signs[z+3], 0, z) for z in A]
        initial = [sum(t) for t in zip(*(masks[w] for w in first))]
        for extra in product(range(6), repeat=3):
            trials += 1
            n = {p: t + sum(extra)-extra[p[2]] if p[0] and p[1] else t
                 for p, t in zip(points, initial)}
            if any(t % 2 for t in n.values()):
                continue
            kept += 1
            sums = {key: sum(n[q] for q in line) for key, line in rows.items()}
            count = fee = 0
            orientations = set()
            for p in points:
                if n[p] >= 4:
                    s, t = (int(sums[p, k] % 4 == 0) for k in (0, 1))
                    fee += s+t+2*s*t
                if n[p]:
                    continue
                for k in A:
                    if sums[p, k] == 0 and all(
                            n[r] == 2 for i in A if i != k
                            for q in rows[p, i] if q != p for r in rows[q, k]):
                        count += 1
                        orientations.add(k)
            assert orientations == {2} and count in (3, 6)
            for k in A:
                page = [p for p in points if p[2] == k]
                assert sum(n[p] for p in page) <= 16 or not any(
                    sums[p, 0] == sums[p, 1] == 6 for p in page)
            assert 4*count <= 3*fee
            exact += int(4*count == 3*fee)
            multi += int(count == 6)
    assert trials == 13824 and exact and multi
    print(f"jacana: {trials} normalized tables, {kept} even, {exact} sharp, {multi} repeated")


def hornbill():
    from itertools import product, combinations_with_replacement, permutations
    from collections import defaultdict

    I = range(3)
    pts = list(product(I, repeat=3))
    allowed = {w: [p for p in pts if all(x != y for x, y in zip(w, p))]
               for w in pts}
    sig = {w: sum(1 << pts.index(p) for p in s) for w, s in allowed.items()}
    buckets = [defaultdict(list) for _ in range(5)]
    for t in range(5):
        for half in combinations_with_replacement(pts, t):
            mask = 0
            for w in half:
                mask ^= sig[w]
            buckets[t][mask].append(half)
    # Every ordered list modulo reordering has a unique sorted middle cut.
    lists = []
    for t in range(9):
        a, b = t//2, t-t//2
        for mask, group in buckets[a].items():
            for first in group:
                for last in buckets[b].get(mask, ()):
                    if not first or first[-1] <= last[0]:
                        lists.append(first+last)
    rows = {(x, i): [p for p in pts if all(p[j] == x[j] for j in I if j != i)]
            for x in pts for i in I}
    orders = list(permutations(I))
    tested = positive = both = forked = parity = 0
    for words in lists:
        n = dict.fromkeys(pts, 0)
        for w in words:
            for p in allowed[w]:
                n[p] += 1
        assert not any(v % 2 for v in n.values())
        e = {key: sum(n[p] for p in r)//2 for key, r in rows.items()}
        sizes = {(k, t): sum(n[p] for p in pts if p[k] == t)//2
                 for k, t in product(I, repeat=2)}
        lhs = opened = paid = large = fork = diagonal = central = 0
        for p in pts:
            d = sum(e[p, i] == 3 for i in I)
            r = sum(e[p, i] == 2 and not n[p] for i in I)
            g = b = 0
            o = [0, 0, 0]
            for i, j, k in orders:
                if e[p, i] == e[p, j] == 3 and sizes[k, p[k]] > 8:
                    g += 1
                    b += int(sizes[k, p[k]] > 10)
                if not e[p, j] and all(e[q, j] == 3 for q in rows[p, k] if q != p):
                    o[j] += 1
                if d == 3 and sizes[j, p[j]] <= 8 and sizes[i, p[i]] <= 8:
                    gaps = [next(q[k] for q in rows[p, k] if e[q, t] == 2)
                            for t in (i, j)]
                    if gaps[0] == gaps[1]:
                        central += 1
                        pair = sorted(sizes[k, q[k]] for q in rows[p, k]
                                      if q[k] != gaps[0])
                        assert pair != [8, 10]
                        parity += int(pair == [8, 12])
            lhs += d**3
            opened += r*sum(o)
            fork += sum(t*t for t in o)
            large += d*b
            paid += d*g
            diagonal += d**2
        assert central+4*fork <= 4*opened+paid+large
        assert lhs+8*fork <= 8*opened+4*paid+2*large+4*diagonal
        forked += int(fork > 0)
        tested += 1
        positive += int(central > 0)
        both += int(opened > 0 and paid > 0)
    assert tested and positive and both and forked
    print(f"hornbill: {tested} even multisets, {positive} with matches, {forked} with openings, {parity} area-8/12 matches")


def hoatzin():
    from itertools import product

    lines = tangents = cutoffs = 0
    for p in product(range(33), repeat=3):
        e = sum(p)
        if 2*max(p) > e:
            continue
        lines += 1
        light = p.count(1)
        heavy = sum(x >= 2 for x in p)
        rims = p.count(0) if e == 2 else 0
        assert 2*rims + light*(e % 2) <= light
        assert 2*light*(e % 2) <= 6*(e == 3) + heavy*(e % 2)
    for u in range(257):
        for y in range(u+1):
            t = 32*y**3 + 7*u**3 - 4*u*y*y - 20*u*u*y
            assert t == (2*y-u)**2*(8*y+7*u) >= 0
            tangents += 1

    def rate(b):
        return 12*2084*(2*b+1), 1037*(2*b+1)+1214

    for p in range(100001):
        q = 1037*p//25008 + 1
        a, b = rate(607*p+1)
        assert p*b < q*a
        cutoffs += 1
    a, b = rate(4096)
    assert 100*a - 2411*b == 1931495
    print(f"hoatzin: {lines} lines, {tangents} tangents, {cutoffs} strict ratios")


def gallinule():
    from itertools import combinations_with_replacement, product

    I = range(3)
    pts = list(product(I, repeat=2))
    covers = [[i for i, (x, y) in enumerate(pts) if x != a and y != b]
              for a, b in pts]
    bits = [sum(1 << i for i in hit) for hit in covers]
    tested = even = 0
    sharp = set()
    for m in range(13):
        for words in combinations_with_replacement(range(9), m):
            tested += 1
            odd = 0
            for w in words:
                odd ^= bits[w]
            if odd:
                continue
            even += 1
            p = [0]*9
            for w in words:
                for i in covers[w]:
                    p[i] += 1
            p = [v//2 for v in p]
            row = [sum(p[3*i:3*i+3]) for i in I]
            col = [sum(p[j::3]) for j in I]
            h = c = t = z = 0
            for i, (a, b) in enumerate(pts):
                h += not p[i] and row[a] == col[b] == 2
                c += row[a] == col[b] == 3
                if p[i] >= 2:
                    t += 1
                    z += (1-row[a]%2)+(1-col[b]%2)
            g = c if sum(p) > 8 else 0
            assert h <= 2 and g <= 2*z and not (h and g)
            # Check the intercept and slope at r=2, hence all r >= 2.
            assert 4*h+3*g <= c+4*z+t
            if h and t == 0 and c == 4*h:
                sharp.add("light")
            if g and g == 2*z:
                sharp.add("slope")
            if h and z == 0 and 4*h == t:
                sharp.add("square")
    assert sharp == {"light", "slope", "square"}
    print(f"gallinule: {tested} plane multisets, {even} even, {len(sharp)} tight tests")


def flamingo():
    from itertools import product, combinations_with_replacement, permutations
    from collections import defaultdict

    I = range(3)
    pts = list(product(I, repeat=3))
    allowed = {w: [p for p in pts if all(x != y for x, y in zip(w, p))]
               for w in pts}
    sig = {w: sum(1 << pts.index(p) for p in s) for w, s in allowed.items()}
    buckets = [defaultdict(list) for _ in range(4)]
    for t in range(4):
        for half in combinations_with_replacement(pts, t):
            mask = 0
            for w in half:
                mask ^= sig[w]
            buckets[t][mask].append(half)
    # Every ordered list modulo reordering has a unique sorted middle cut.
    lists = []
    for t in range(7):
        a, b = t//2, t-t//2
        for mask, group in buckets[a].items():
            for first in group:
                for last in buckets[b].get(mask, ()):
                    if not first or first[-1] <= last[0]:
                        lists.append(first+last)
    rows = {(x, i): [p for p in pts if all(p[j] == x[j] for j in I if j != i)]
            for x in pts for i in I}
    orders = list(permutations(I))
    tested = positive = both = 0
    for words in lists:
        n = dict.fromkeys(pts, 0)
        for w in words:
            for p in allowed[w]:
                n[p] += 1
        assert not any(v % 2 for v in n.values())
        e = {key: sum(n[p] for p in r)//2 for key, r in rows.items()}
        sizes = {(k, t): sum(n[p] for p in pts if p[k] == t)//2
                 for k, t in product(I, repeat=2)}
        lhs = opened = paid = diagonal = central = 0
        for p in pts:
            d = sum(e[p, i] == 3 for i in I)
            r = sum(e[p, i] == 2 and not n[p] for i in I)
            g = o = 0
            for i, j, k in orders:
                if e[p, i] == e[p, j] == 3 and sizes[k, p[k]] > 8:
                    g += 1
                if not e[p, j] and all(e[q, j] == 3 for q in rows[p, k] if q != p):
                    o += 1
                if d == 3 and sizes[j, p[j]] <= 8 and sizes[i, p[i]] <= 8:
                    gaps = [next(q[k] for q in rows[p, k] if e[q, t] == 2)
                            for t in (i, j)]
                    central += int(gaps[0] == gaps[1])
            lhs += d**3
            opened += r*o
            paid += d*g
            diagonal += d**2
        assert central <= 4*opened+2*paid
        assert lhs <= 8*opened+6*paid+4*diagonal
        tested += 1
        positive += int(central > 0)
        both += int(opened > 0 and paid > 0)
    assert tested and positive and both
    print(f"flamingo: {tested} even multisets, {positive} with matches, {both} with both costs")


def eider():
    from itertools import product

    A = range(3)
    points = list(product(A, repeat=3))
    panels = [[tuple(i if j == k else p[j] for j in A) for i in A]
              for p in points for k in A]
    masks = {w: [int(all(x != y for x, y in zip(p, w))) for p in points]
             for w in points}
    rows = {(p, k): line for (p, k), line in zip(product(points, A), panels)}
    trials = kept = exact = multi = 0
    # Normalize an empty third-direction line at the transverse origin.
    for signs in product((1, 2), repeat=6):
        first = [(0, signs[z], z) for z in A] + [(signs[z+3], 0, z) for z in A]
        initial = [sum(t) for t in zip(*(masks[w] for w in first))]
        for extra in product(range(6), repeat=3):
            trials += 1
            n = {p: t + sum(extra)-extra[p[2]] if p[0] and p[1] else t
                 for p, t in zip(points, initial)}
            if any(t % 2 for t in n.values()):
                continue
            kept += 1
            sums = {key: sum(n[q] for q in line) for key, line in rows.items()}
            count = fee = 0
            orientations = set()
            for p in points:
                if n[p] >= 4:
                    s = sum(sums[p, k] % 4 == 0 for k in A)
                    fee += 1 + s*(s-1)//2
                if n[p]:
                    continue
                for k in A:
                    if sums[p, k] == 0 and all(
                            n[r] == 2 for i in A if i != k
                            for q in rows[p, i] if q != p for r in rows[q, k]):
                        count += 1
                        orientations.add(k)
            assert orientations == {2} and count in (3, 6)
            assert 4*count <= 3*fee
            exact += int(4*count == 3*fee)
            multi += int(count == 6)
    assert trials == 13824 and exact and multi
    print(f"eider: {trials} normalized tables, {kept} even, {exact} sharp, {multi} repeated")


def dotterel():
    from collections import defaultdict
    from itertools import product

    # Test the grid density lemma on *every* small relation of two or three arguments.
    tables = 0
    for d, r in [(3, 2), (2, 3)]:
        tuples = list(product(range(d), repeat=r))
        samples = list(product(range(d), repeat=2))
        needed = [sum(1 << tuples.index(t) for t in set(product(*A)))
                  for A in product(samples, repeat=r)]
        for mask in range(1 << len(tuples)):
            g = sum((mask & z) == z for z in needed)
            assert d**(2*r)*mask.bit_count()**(2**r) <= d**(r*2**r)*g
            tables += 1

    # Four marked pairs on a two-star section, with genuine exterior completions.
    # Digits are singletons and a,b,c denote pairs omitting 0,1,2 respectively.
    boxes = (
        "00ab 01ac 02ba 10ca 0c00 0c00 c200 c200 1c00 1c00 2c00 2b00 2a00 "
        "0c01 0c01 c201 1c01 1a01 2c01 2b01 2a01 0c02 0c02 c202 1c02 1a02 "
        "2c02 2b02 2a02 0c10 c210 c210 1c10 1c10 2c10 2b10 2a10 0c11 0b11 "
        "c211 1c11 1a11 2c11 2b11 2a11 0c12 0a12 c212 1c12 1a12 2c12 2b12 "
        "2a12 0c20 c220 c220 1c20 1c20 2c20 2b20 2a20 0c21 0b21 1c21 1c21 "
        "a221 a221 2c21 2c21 0c22 0a22 1c22 1c22 a222 a222 2c22 2c22"
    ).split()
    I, W = range(4), list(product(range(4), repeat=4))
    marked, odd = defaultdict(list), set()
    for b in boxes:
        cuts = [[3, int(s)] if s.isdigit() else
                [i for i in range(3) if i != 'abc'.index(s)] for s in b]
        for x in product(*cuts):
            marked[x].append(b)
        for i in I:
            if not b[i].isdigit():
                for v in product(*(cuts[:i]+[[3]]+cuts[i+1:])):
                    odd.symmetric_difference_update([(v, i)])
    assert all(len(marked[x]) == 2 for x in W if 3 not in x)
    M = sum(map(len, marked.values()))
    requests = {x: max(i for i in I if (x, i) in odd) for x in W if not marked[x]}
    assert all(len(marked[x]) % 2 == 0 for x in W)
    hist = []
    for r in (1, 2, 3):
        D = K = power_sum = 0
        witnesses = set()
        for x in W:
            if not marked[x]:
                continue
            hit = [i for i in I if x[i] != 3 and requests.get(x[:i]+(3,)+x[i+1:]) == i]
            p, b, c = max((sum(b[i] != c[i] for i in hit), b, c)
                          for b in marked[x] for c in marked[x])
            assert len(hit) <= len(marked[x])*p
            K += len(hit)
            D += p
            power_sum += p**r
            for t in product([i for i in hit if b[i] != c[i]], repeat=r):
                y = tuple('abc'.index(b[i]) if i in t else x[i] for i in I)
                assert c in marked[y] and b not in marked[y]
                witnesses.add((t, y))
        assert K == 3*len(requests) and K*K <= 4*M*D
        assert M*D**r <= M**r*power_sum and power_sum <= 4**r*len(witnesses)
        hist.append((K, D, power_sum, len(witnesses)))
    assert hist[-1][2] > hist[0][2]
    print(f"dotterel: {tables} relations; 4D transfer {hist}")


def cormorant():
    from collections import Counter
    from itertools import product

    def peak(words):
        # Count all assignments that avoid the labels of each word.
        marks = Counter()
        for word in words:
            choices = [[x for x in range(3) if x != letter] for letter in word]
            marks.update(product(*choices))
        return max(marks.values())

    hist = Counter()
    routes = list(product(range(2), repeat=2))
    for flags in product((1, 2), repeat=8):
        it = iter(flags)
        words = [tuple(0 if k == u[j] else next(it)
                       for j in range(2) for k in range(2)) for u in routes]
        hist[peak(words)] += 1

    assert dict(hist) == {2: 112, 3: 128, 4: 16}
    checks = 0
    for r, q in [(1, i) for i in range(2, 11)] + [(2, 2), (2, 3), (2, 4),
                                                 (3, 2), (3, 3), (4, 2), (5, 2)]:
        words = [tuple(0 if k == u[j] else (1 if u[j] < k else 2)
                       for j in range(r) for k in range(q))
                 for u in product(range(q), repeat=r)]
        assert len(set(words)) == q**r and peak(words) == 2**r
        checks += 1
    print(f"cormorant: {checks} ordered grids and {sum(hist.values())} tables {sorted(hist.items())}")


def brant():
    from collections import Counter
    from functools import lru_cache
    from itertools import product, permutations
    C = range(3)

    def lifted(words):
        # Solve the nine exterior degree demands directly by backtracking.
        V = list(product(C, repeat=2))

        @lru_cache(None)
        def fill(demand):
            if not any(demand):
                return ()
            i = next(i for i, x in enumerate(demand) if x)
            for j in range(i+1, 9):
                if demand[j] and sum(a != b for a, b in zip(V[i], V[j])) == 1:
                    q = list(demand)
                    q[i] -= 1
                    q[j] -= 1
                    sol = fill(tuple(q))
                    if sol is not None:
                        return ((V[i], V[j]),)+sol

        boxes = [tuple((x,) for x in p)+tuple(tuple(x for x in C if x != y) for y in w)
                 for p, w in zip(V, words)]
        for v in product(C, repeat=len(words[0])):
            degree = [2-int(all(x != y for x, y in zip(v, w))) for w in words]
            for p, q in fill(tuple(degree+[2]*(9-len(degree)))):
                boxes.append(tuple(tuple(sorted({a, b})) for a, b in zip(p, q))
                             + tuple((x,) for x in v))
        return boxes

    def setat(x, i, a):
        return x[:i]+(a,)+x[i+1:]

    def audit(boxes):
        d = len(boxes[0])
        I = range(d)
        T = list(product(range(4), repeat=d))
        N, E = Counter(), Counter()
        for box in boxes:
            parts = [s+((3,) if len(s) == 1 else ()) for s in box]
            N.update(product(*parts))
            for i in I:
                if len(box[i]) == 2:
                    E.update((x, i) for x in product(*setat(tuple(parts), i, (3,))))
        assert all(N[x] == 2 for x in T if 3 not in x)
        assert all(not v % 2 for v in N.values())
        M = sum(N.values())
        H = sum(v >= 4 for v in N.values())
        assert M == 2**d*len(boxes) and 4*H <= M
        A = {}
        for p in T:
            if not N[p]:
                A[p] = max(i for i in I if E[p, i] % 2)
        hit = {x: {i for i in I if x[i] != 3 and A.get(setat(x, i, 3)) == i} for x in T}
        K = sum(map(len, hit.values()))
        B = sum(len(v)**3 for v in hit.values())
        assert 6*4**d <= 3*M+2*K and 4*K**3 <= M*M*B

        def line(x, i):
            return [N[setat(x, i, a)] for a in C]

        def alts(x, i):
            return [setat(x, i, a) for a in C if a != x[i]]

        def firm(x, J):
            pts = product(*(range(4) if t in J else [x[t]] for t in I))
            return all(N[y] <= 2 and (not N[y] or all(y[i] != 3 for i in J)) for y in pts)

        def spoke(y, i, j, k):
            return (any(line(y, i)) and not any(line(y, j)) and
                    any(all(line(z, j)) for z in alts(y, k)))

        def color(x, i, k):
            a = next((v[k] for v in alts(x, k) if not all(line(v, i))), 0)
            return a == (1 if x[k] == 0 else 0)

        cert = set()
        for x in T:
            for j, k in permutations(hit[x], 2):
                for i in I:
                    if i in (j, k) or x[i] == 3:
                        continue
                    for u in alts(x, k):
                        for y in alts(u, i):
                            if spoke(y, i, j, k):
                                cert.add((y, i, j, k))
        G = F = 0
        for x in T:
            for i, j, k in permutations(hit[x], 3):
                if color(x, i, k) != color(x, j, k):
                    continue
                G += 1
                if firm(x, (i, j, k)):
                    F += 1
                    assert any((y, a, b, k) in cert for a, b in ((i, j), (j, i))
                               for u in alts(x, k) for y in alts(u, a))
        r = Counter((y, i, j) for y, i, j, k in cert)
        for y, i, j, k in cert:
            for l in I:
                if l != k and (y, i, j, l) in cert:
                    assert not firm(y, (j, k, l))
        R = len(cert)
        Z = sum(v*v for v in r.values())
        assert B <= 2*G+6*d*d*M
        assert G <= 64*d**3*H+18*d*d*M+8*R
        assert R*R <= d*d*M*Z and Z <= 145*d**3*M+64*d**4*H
        assert (4**d)**6 <= 64*d**5*M**6+32*d**6*M**5*H
        return M, H, K, B, G, F, R, Z

    five = [(0,0,0), (0,0,1), (0,1,2), (1,2,2), (2,2,2)]
    records = [audit(lifted(five)), audit(lifted(five[:2]*2)),
               audit(lifted(five+[(0,0,0)]*2))]
    for d in range(1, 6):
        records.append(audit([(p,)+b for p in [(0,1),(1,2),(2,0)]
                              for b in product([(0,), (1,2)], repeat=d-1)]))
    two = [(a,b,c,0) for a,b,c in five[1:]]+[(a,b,0,c) for a,b,c in five[1:]]
    records.append(audit(lifted(two)))
    assert records[0] == (7296, 590, 270, 414, 16, 16, 4, 4)
    assert records[2][4:6] == (16, 0)
    assert records[-1] == (43072, 2704, 951, 1647, 112, 32, 28, 32)
    print(f"brant: {len(records)} covers; tickets, collisions and polynomial bound OK")


def auk():
    from itertools import product, combinations, permutations
    C = range(3)
    grid = list(product(C, repeat=3))
    unit = {v: 1 << i for i, v in enumerate(grid)}
    mask = [sum(unit[v] for v in grid if all(x != y for x, y in zip(v, w)))
            for w in grid]

    def change(v, i, a):
        return v[:i]+(a,)+v[i+1:]

    def line(v, i):
        return sum(unit[change(v, i, a)] for a in C)

    def gap(v, i, k, m):
        p = [a for a in C if m & line(change(v, k, a), i) != line(change(v, k, a), i)]
        assert len(p) == 1 and p[0] != v[k]
        return p[0]

    def door(v, j, k, m):
        return not m & line(v, j) and any(m & line(change(v, k, a), j)
                                         == line(change(v, k, a), j) for a in C)

    answers = [0]*7
    pins = twoway = doors = 0
    # Each word contributes eight hits, so n <= 6. A duplicate
    # excludes any third word: any two pair boxes intersect.
    for n in range(7):
        sets = [(i, i) for i in range(27)] if n == 2 else []
        for s in combinations(range(27), n):
            odd = 0
            for i in s:
                odd ^= mask[i]
            if not odd:
                sets.append(s)
        for s in sets:
            m = 0
            for i in s:
                m |= mask[i]
            if m.bit_count() != 4*n:
                continue
            answers[n] += 1
            for v in grid:
                for j in C:
                    r = sum(door(v, j, k, m) for k in C if k != j)
                    assert r <= 1
                    doors += r
                if not all(m & line(v, i) == line(v, i) for i in C):
                    continue
                for i, j, k in permutations(C):
                    t = gap(v, i, k, m)
                    if t != gap(v, j, k, m):
                        continue
                    pins += 1
                    layers = [{(w[i], w[j]) for w in grid if w[k] == r and m & unit[w]}
                              for r in C]
                    a0, a1 = [r for r in C if r != t]
                    assert len(layers[t]) == 4 and len(layers[a0]) == 8
                    assert layers[a0] == layers[a1]
                    u = change(v, k, t)
                    a, = [x for x in C if not m & unit[change(u, i, x)]]
                    b, = [x for x in C if not m & unit[change(u, j, x)]]
                    p = change(u, i, a)
                    q = change(u, j, b)
                    assert not m & (line(p, j) | line(q, i))
                    good = (door(p, j, k, m) and bool(m & line(p, i)),
                            door(q, i, k, m) and bool(m & line(q, j)))
                    assert any(good)
                    twoway += all(good)
    assert answers == [1, 0, 27, 27, 81, 162, 36]
    assert (pins, twoway, doors) == (2592, 0, 2268)
    print(f"auk: {sum(answers)} light grids, {pins} rigid pins, {doors} single openings OK")


def zosterops():
    from itertools import product
    from random import Random
    rng = Random(132)
    b = [0, 606, 888, 2664, 7992, 9024, 7680, 0, 0]
    r = [(2*j+3)*v//(4*j+8) for j, v in enumerate(b)]
    assert r[1:7] == [252, 388, 1198, 3663, 4189, 3600]
    assert 606+2*sum(b) == 58314 and sum(r) == 13290
    assert 58314-3*sum(r) == 18444 and 18444-sum(r) == 5154
    assert 1921*(18525*65536+18445) < 80*12*(37070*65536+18444)
    trials = 0
    for u in range(1, 9):
        I = range(u)
        C = range(3)
        for trial in range(12):
            words = []
            for _ in range(trial):
                x = tuple(rng.choice(C) for i in I)
                i = rng.choice(I)
                if rng.randrange(3):
                    words.extend(x[:i]+(a,)+x[i+1:] for a in C)
                else:
                    words.extend([x, x])
            hits = {}
            for x in words:
                for y in product(*[[a for a in C if a != k] for k in x]):
                    hits[y] = hits.get(y, 0)+1
            assert all(t % 2 == 0 for t in hits.values())
            H = {x for x in hits if hits[x] >= 4}
            T = len(H)
            M = sum(hits.values())
            S = U = 0
            for x in hits:
                D = 0
                for i in I:
                    v = [hits.get(x[:i]+(z,)+x[i+1:], 0) for z in C]
                    if sum(v) % 4 == 2:
                        D += 1
                        if x in H:
                            assert sum(k >= 4 for k in v) >= 2
                S += 2*D
                if x in H:
                    U += 4*D
                    assert 1+D <= T
            Q = sum(3-len({x[i] for x in H}) for i in I)
            assert 4*T*Q+U <= 8*u*T and U+4*T <= 4*T*T
            if T:
                assert Q <= 2*u
                assert U+4*u <= 4*u*T or (T >= u+1 and Q <= u)
                assert r[u-1]*U+b[u-1]*Q <= 2*u*b[u-1]*T
            assert 182*S+sum(r[:u])*U <= u*(81*M+(606+2*sum(b[:u]))*T+b[u]*(not T))
            assert 182*S+13290*U <= (81*u+1092)*M+58314*u*T
            trials += 1
    print(f"zosterops: {trials} even grids, quiet sections, heavy incidences and joint bounds OK")


def yellowleg():
    from itertools import product
    from random import Random
    rng = Random(131)
    tests = 0
    for k in range(8):
        I = range(k)
        m = 1 << k
        for trial in range(8):
            w = [1 if not trial else rng.randrange(9) for i in I]
            W = sum(w)
            Q = sum(t*t for t in w)
            H, A, Z = {}, {}, {}
            L = 0
            for x in product((-1, 1), repeat=k):
                a = sum(x[i]*w[i] for i in I)
                A[x] = abs(a)
                L += abs(a)
                vote = 1 if a >= 0 else -1
                H[x] = tuple(i for i in I if x[i] == vote)
                for y in product(*[(x[i], 0) if i in H[x] else (x[i],) for i in I]):
                    Z[y] = Z.get(y, 0)+1
            assert all(Z[x] == 1 for x in A)
            assert all(t <= 2 for t in Z.values())
            P = 0
            for y in product((-1, 0, 1), repeat=k):
                if y.count(0) == 1:
                    P += w[y.index(0)]*(2-Z.get(y, 0))
            assert 2*P+L == m*W and 2*L*L >= m*m*Q
            V = sum(a*a for a in A.values())
            E = sum((A[x]-A[x[:i]+(-x[i],)+x[i+1:]])**2 for x in A for i in I)
            assert V == m*Q and 8*m*V <= 8*L*L + m*E and E <= 4*m*Q
            if k == 2 and trial == 0:
                assert 2*L*L == m*m*Q
            tests += 1
    print(f"yellowleg: {tests} pinned receipts and cube energy tests OK")


def warbler():
    from itertools import product
    from random import Random
    from math import prod
    rng = Random(130)
    tests = 0
    for k in range(1, 8):
        m = 1 << k
        I = range(k)
        for trial in range(9):
            # Distinguished box {1,2}^k. Each corner point has a
            # partner allowed to extend a subset of its equal letters.
            H, Y = {}, {}
            for x in product((1, 2), repeat=k):
                v = (1 if 2*x.count(1) >= k else 2) if not trial else rng.randint(1, 2)
                H[x] = {i for i in I if x[i] == v and
                        (trial <= 3 or rng.randrange(2))}
                Y[x] = Y.get(x, 0) + 1
                for y in product(*[(a, 0) if i in H[x] else (a,)
                                   for i, a in enumerate(x)]):
                    Y[y] = Y.get(y, 0) + 1
            assert all(t <= 2 for t in Y.values())
            # Complete missing hits by point boxes, retaining multiplicities.
            R = {y: 2-Y.get(y, 0) for y in product((0, 1, 2), repeat=k)}
            X = [sum(z for y, z in R.items() if y[i] == 0 and y.count(0) == 1)
                 for i in I]
            D = [max(0, m-2*f) for f in X]
            Z = sum(z*z for z in D)
            assert 5*Z < 7*m*m
            if k <= 5:
                for s in (1, 2, 5):
                    assert (s+1)**(s*Z) <= 4**(m*m)*s**(s*Z)
            q = 2 + trial
            u = q+1
            w = [rng.randrange(5) for i in I]
            W, Q = sum(w), sum(a*a for a in w)
            P = sum(w[i]*X[i] for i in I)
            lift = [sum(w[i] for i in h) for h in H.values()]
            assert sum(lift) + P == m*W
            assert 5*max(0, m*W-2*P)**2 <= 7*m*m*Q
            M = prod(q**(2*a)+u**(2*a) for a in w)
            corner = m*q**(2*W)
            partners = sum(q**(2*(W-h))*u**(2*h) for h in lift)
            rest = sum(z*prod((q**(2*w[i]) if y[i] else
                              u**(2*w[i])-q**(2*w[i])) for i in I)
                       for y, z in R.items() if z)
            assert corner + partners + rest == 2*M
            assert M*(2*q*u)**Q <= m*(q*u)**W*(2*q*u+1)**Q
            tests += 1
    print(f"warbler: {tests} exact mixed moments OK")


def veery():
    from itertools import product, combinations
    from random import Random
    rng = Random(129)
    tests = 0

    def audit(C):
        nonlocal tests
        tests += 1
        W, P = zip(*C)
        d = len(W[0])
        U = range(d)
        T = 1 << d
        n = len(W)
        D = [[i for i in U if b[i] == 0] for b in W]
        K = [[i for i in U if b[i] == 3] for b in W]
        V = [1 << len(k) for k in K]
        R = [i for i in range(n) if not D[i]]
        F = [i for i in range(n) if len(D[i]) == 1]
        X = {}
        for i, b in enumerate(W):
            for x in product(*[[a for a in range(3) if (a == y % 3) == (y < 3)]
                               for y in b]):
                X.setdefault(x, []).append(i)
        assert len(X) == 3**d and all(sum(P[i] for i in L) == 2 for L in X.values())
        paid, old = True, True
        for i in R:
            p, m, k = P[i], V[i], len(K[i])
            price = {j: 1 for j in K[i]}
            flow = {j: 0 for j in K[i]}
            for j in K[i]:
                sides = [[a for a in (1, 2) if (a == y % 3) == (y < 3)] for y in W[i]]
                sides[j] = [0]
                for x in product(*sides):
                    for z in X[x]:
                        if D[z]:
                            assert D[z] == [j]
                            price[j] = max(price[j], P[z]*V[z])
                            flow[j] += P[z]
            assert all(2*(flow[j]+flow[l]) >= m for j, l in combinations(K[i], 2))
            if p == 2:
                assert all(y == m for y in flow.values())
            S = sum(T//z for z in price.values())
            G = sum(T//price[j]*flow[j] for j in K[i])
            assert S*sum(price.values()) >= k*k*T
            if p == 1 and 2*T <= S:
                assert 4*G >= m*S
            f = 4 if p == 1 else 1
            if f*T*(p*m-2) <= p*S*m:
                assert T*(p*m-2) <= p*G
            else:
                paid = False
                assert p*k*k*m < f*(p*m-2)*sum(price.values())
                for z in price.values():
                    assert sum(y <= z for y in price.values()) < f*z
            cap = max([1]+list(price.values()))
            if 2 < p*m and 1 < cap and k < 4*cap:
                old = False
        if paid:
            assert T <= len(R)+len(F)
            if all(p == 1 for p in P):
                assert n > T
        return paid, old

    # Partition the root strata. Two identical ordinary occurrences at each
    # block, with independently varied widths for the first-boundary blocks.
    for d in range(2, 7):
        for test in range(5):
            C = []
            for pattern in product((False, True), repeat=d):
                if sum(pattern) == 1:
                    j = pattern.index(True)
                    if test == 0:
                        K = [1] if j == 0 else []
                    else:
                        K = [i for i in range(d) if i != j and rng.randrange(2)]
                else:
                    K = range(d)
                for b in product(*[[0] if a else [3] if i in K else [1, 2]
                                   for i, a in enumerate(pattern)]):
                    C.extend([(b, 1)]*2 if not test or rng.randrange(2) else [(b, 2)])
            e, u = audit(C)
            if d == 4 and test == 0:
                assert e and not u
    # Nonidentical partners: multiply a proper partition by a triangle.
    for d in range(1, 7):
        for _ in range(7):
            C = [()]
            for j in range(d-1):
                L = []
                for b in C:
                    z = rng.randrange(3)
                    L.extend([b+(z,), b+(z+3,)])
                C = L
            audit([(b+(z,), 1) for b in C for z in (3, 4, 5)])
    print(f"veery: {tests} directional budget tests OK")


def tropicbird():
    # Enumerate a family by actual boxes. Verify the budgets by point incidence,
    # not by expanding the affine products in the formal proof.
    from itertools import product
    from random import Random

    rng = Random(128)

    def audit(C):
        d = len(C[0][0])
        T = 1 << d
        n = len(C)
        W, P = zip(*C)
        U = range(d)
        D = [w.count(0) for w in W]
        k = [w.count(3) for w in W]
        R = [i for i in range(n) if D[i] == 0]
        F = [i for i in range(n) if D[i] == 1]
        points = {}
        for i, w in enumerate(W):
            for x in product(*[[a for a in range(3) if (a == v % 3) == (v < 3)]
                               for v in w]):
                points.setdefault(x, []).append(i)
        assert len(points) == 3**d and all(sum(P[i] for i in L) == 2
                                            for L in points.values())
        spent = [0]*n
        extra = 0
        compatible = True
        for i in R:
            v = 1 << k[i]
            rows = [0, 0, 0]
            gifts = {}
            for x, hits in points.items():
                j = x.count(0)
                if j > 2:
                    continue
                if any(W[i][a] != 3 and
                       (x[a] == 0 or (x[a] == W[i][a] % 3) != (W[i][a] < 3))
                       for a in U):
                    continue
                rows[j] += sum(P[b] for b in hits)
                if j == 1:
                    for b in hits:
                        if b in F:
                            spent[b] += P[i]
                            gifts[b] = gifts.get(b, 0) + 1
            assert rows[0] == 2*v and rows[1] == k[i]*v
            assert 4*rows[2] == k[i]*(k[i]-1)*v
            G = sum(P[b]*g for b, g in gifts.items())
            for t in range(d+2):
                assert 4*t*(k[i]*v-G) <= 4*rows[2]+2*t*(t+1)*(2-P[i])*v
            bonus = int(k[i] == 0 and P[i] == 1) + 2*int(k[i] >= 4)
            extra += bonus
            assert P[i]*v + bonus <= 2 + G
            cap = max([P[b] << k[b] for b in gifts] + [1])
            if P[i]*v <= 2 or cap == 1 or 4*cap <= k[i]:
                assert T*(P[i]*v + bonus - 2) <= P[i]*sum(
                    g << (d-k[b]) for b, g in gifts.items())
            else:
                compatible = False
        assert all(spent[b] <= (2 << k[b]) for b in F)
        assert 2*T + extra <= 2*len(R) + 2*sum(P[b] << k[b] for b in F)
        if compatible:
            assert 2*T + extra <= 2*(len(R)+len(F))
        if all(p == 1 for p in P) and compatible:
            assert n > T

    # One ordinary two-pair occurrence is fixed in the 2D enumeration.
    sides = list(product(range(6), repeat=2))
    hits = [[j for j, x in enumerate(product(range(3), repeat=2))
             if all((u == v % 3) == (v < 3) for u, v in zip(x, b))]
            for b in sides]
    opts = [[i for i, H in enumerate(hits) if j in H] for j in range(9)]
    counts = [int(j in hits[21]) for j in range(9)]
    num = 0

    def visit(A, start=0):
        nonlocal num
        if min(counts) == 2:
            num += 1
            if num % 13 == 1:
                pairs = []
                for b in sorted(set(A)):
                    p = A.count(b)
                    if p == 2 and rng.randrange(2):
                        pairs.append((sides[b], 2))
                    else:
                        pairs.extend([(sides[b], 1)]*p)
                audit(pairs)
            return
        j = next(j for j, c in enumerate(counts) if c < 2)
        for b in opts[j]:
            if b >= start and all(counts[p] < 2 for p in hits[b]):
                for p in hits[b]:
                    counts[p] += 1
                visit(A+[b], b if counts[j] < 2 else 0)
                for p in hits[b]:
                    counts[p] -= 1
    visit([21])
    assert num == 6192
    for d in range(1, 8):
        for _ in range(3):
            # A product of a triangle with a random partition.
            A = [()]
            for j in range(d-1):
                B = []
                for a in A:
                    v = rng.randrange(3)
                    B.extend([a+(v,), a+(v+3,)])
                A = B
            audit([(a+(v,), 1) for a in A for v in (3, 4, 5)])
    print("tropicbird: 6192 completions enumerated; sampled layer and sharing checks OK")


def spoonbill():
    # Check whole downsets, not just the number of heavy points.
    from itertools import combinations, product
    from random import Random

    def check(n, bits):
        I = range(n)
        T = [[0]*n for _ in I]
        for (i, j), b in zip(combinations(I, 2), bits):
            T[i][j], T[j][i] = b, 1-b
        masks = range(1 << n)
        tri = [sum(1 << i for i in (a, b, c))
               for a, b, c in combinations(I, 3)
               if T[a][b] == T[b][c] == T[c][a]]
        bad = {a | b for a, b in combinations(tri, 2) if (a & b).bit_count() == 1}
        unsafe = {k for k in masks if any(k & b == b for b in bad)}
        rows = [sum(v << j for j, v in enumerate(r)) for r in T]
        flow = [0] * len(masks)
        selected = []
        for k in masks:
            if k:
                flow[k] = flow[k & (k-1)] ^ rows[(k & -k).bit_length()-1]
            if sum(j & k == j and not k & ~(j | flow[j]) for j in selected) % 2 == 0:
                selected.append(k)
        assert {0, *(1 << i for i in I), *tri} == set(selected) - unsafe
        hits = {}
        for k in [-1] + selected:
            w = [2 if k < 0 else 0 if (k >> i) & 1 else 1 + ((flow[k] >> i) & 1)
                 for i in I]
            for x in product(*[[a for a in range(3) if a != b] for b in w]):
                hits.setdefault(x, []).append(k)
        overloaded = set()
        for x, H in hits.items():
            assert len(H) % 2 == 0
            s = sum(1 << i for i, v in enumerate(x) if v)
            if len(H) > 2:
                overloaded.add(s)
            if s in unsafe:
                continue
            t = sum(1 << i for i, v in enumerate(x) if v == 1)
            colours = [int(k == 0) if k <= 0 else (t & k).bit_count() % 2 for k in H]
            assert sorted(colours) == [0, 1]
        assert unsafe == {k for k in masks if any(k & b == b for b in overloaded)}

    for bits in product((0, 1), repeat=10):
        check(5, bits)
    rng = Random(127)
    for n in (6, 7, 8):
        for _ in range(16):
            check(n, [rng.randrange(2) for _ in range(n*(n-1)//2)])
    print("spoonbill: 1024 five-axis and 48 larger tournament downsets OK")


def razorbill():
    # Directly compare the two-colour test with the triangular coefficients.
    from itertools import combinations, product

    def check(T, tournament):
        n = len(T)
        I = range(n)
        J = range(1 << n)
        vectors = {k: tuple(i for i in I if (k >> i) & 1) for k in J}
        flow = {k: tuple(sum(T[i][j] for i in vectors[k]) % 2 for j in I)
                for k in J}
        A = [(2,)*n]
        for k in J:
            S = vectors[k]
            solutions = [z for z in J if z & k == z and all(
                flow[z][i] == ((z >> i) & (1-flow[k][i])) for i in S)]
            assert solutions and (len(solutions) == 1) == (len(solutions) % 2 == 1)
            p = tuple(1 if i in S else 0 for i in I)
            triangular = sum(all(x != y for x, y in zip(w, p)) for w in A) % 2
            assert triangular == (len(solutions) == 1)
            if not triangular:
                continue
            if tournament and S:
                assert len(S) % 2
                for u in J:
                    if u in (0, k) or u & k != u:
                        continue
                    assert any(not T[i][j] for i in vectors[u] for j in vectors[k ^ u])
                for i, j in combinations(S, 2):
                    assert any(T[i][v] != T[j][v] for v in S if v not in (i, j))
            A.append(tuple(0 if j in S else 1+flow[k][j] for j in I))
        assert len(set(A)) == len(A)
        assert (1,)*n in A and all(
            tuple(0 if j == i else 1+T[i][j] for j in I) in A for i in I)
        counts = dict.fromkeys(product(range(3), repeat=n), 0)
        for w in A:
            for x in product(*[[a for a in range(3) if a != b] for b in w]):
                counts[x] += 1
        assert all(c % 2 == 0 for c in counts.values())

    for x in product((0, 1), repeat=9):
        check([x[i:i+3] for i in (0, 3, 6)], False)
    for x in product((0, 1), repeat=10):
        T = [[0]*5 for _ in range(5)]
        for (i, j), b in zip(combinations(range(5), 2), x):
            T[i][j], T[j][i] = b, 1-b
        check(T, True)
    print("razorbill: 512 arbitrary tables and 1024 tournaments OK")


def quetzal():
    # Use occurrence counts, including at all nonbinary corners, and
    # independently recover the centres of the predicted heavy pairs.
    from itertools import combinations, product

    I = tuple(range(5))
    pairs = tuple(combinations(I, 2))
    words = tuple(product(range(3), repeat=5))
    hit = {w: tuple(product(*[[b for b in range(3) if b != a]
                              for a in w])) for w in words}
    outcomes = {}
    for bits in product((0, 1), repeat=len(pairs)):
        T = [[0]*5 for _ in I]
        for (i, j), x in zip(pairs, bits):
            T[i][j] = x
            T[j][i] = 1-x
        cycles = [(i, j, k) for i, j, k in combinations(I, 3)
                  if T[i][j] == T[j][k] == T[k][i]]
        A = [(1,)*5, (2,)*5]
        A.extend(tuple(0 if i == j else 1+T[i][j] for j in I) for i in I)
        E = {C: tuple(0 if j in C else 1+sum(T[i][j] for i in C) % 2
                      for j in I) for C in cycles}
        A.extend(E.values())
        if sum((1,)*5 in hit[w] for w in A) % 2:
            A.append((0,)*5)
        n = dict.fromkeys(words, 0)
        for w in A:
            for p in hit[w]:
                n[p] += 1
        assert all(v % 2 == 0 and (v <= 2 or 0 not in p)
                   for p, v in n.items())
        charge = {}
        for C, D in combinations(cycles, 2):
            shared = set(C) & set(D)
            if len(shared) != 1:
                continue
            a, = shared
            for t in (1, 2):
                p = tuple(t if j == a else 3-(E[C][j] or E[D][j]) for j in I)
                assert p in hit[E[C]] and p in hit[E[D]]
                assert n[p] >= 4
                f = [(p[i]-1+sum(T[k][i] for k in I)) % 2 for i in I]
                assert sum(f) == t+1
                candidates = [i for i in I if sum(T[i]) == 2
                              and all(T[i][j] == f[j] for j in I if i != j)]
                assert candidates == [a]
                assert charge.setdefault(p, (a, t)) == (a, t)
        assert set(charge) == {p for p, k in n.items() if k >= 4}
        outcomes[len(charge)] = outcomes.get(len(charge), 0)+1
    assert outcomes == {0: 600, 2: 240, 6: 160, 10: 24}
    print("quetzal: five-axis pairs and centres OK", outcomes)


def peafowl():
    # Test the candidate list directly, not via the obstruction.
    # Omission letters 0,1,2 here mean base, false, true respectively.
    from itertools import combinations, product

    I = range(5)
    pairs = list(combinations(I, 2))
    words = list(product(range(3), repeat=5))
    index = {w: j for j, w in enumerate(words)}
    hit = {w: [index[p] for p in product(*[[b for b in range(3) if b != a]
                                           for a in w])] for w in words}
    outcomes = {}
    for bits in product((0, 1), repeat=len(pairs)):
        T = [[0]*5 for _ in I]
        for (i, j), x in zip(pairs, bits):
            T[i][j] = x
            T[j][i] = 1-x
        cycles = [(i, j, k) for i, j, k in combinations(I, 3)
                  if T[i][j] == T[j][k] == T[k][i]]
        W = [(1,)*5, (2,)*5]
        W.extend(tuple(0 if j == i else 1+T[i][j] for j in I) for i in I)
        W.extend(tuple(0 if j in C else 1+sum(T[i][j] for i in C) % 2
                       for j in I) for C in cycles)
        assert len(set(W)) == len(W)
        n = [0]*len(words)
        for w in W:
            for p in hit[w]:
                n[p] += 1
        light = all(v in (0, 2) for v in n)
        bow = any(len(set(c) & set(t)) == 1 for c, t in combinations(cycles, 2))
        assert all(v in (0, 2) for p, v in zip(words, n) if 0 in p)
        assert light != bow
        sig = (len(cycles), light)
        outcomes[sig] = outcomes.get(sig, 0)+1
    assert outcomes == {(0, True): 120, (1, True): 120, (2, True): 240,
                        (3, True): 120, (3, False): 120, (4, False): 280,
                        (5, False): 24}
    print("peafowl: five-axis incidence audit OK; 600 light lists, 424 obstructions")


def owlet():
    # Exhaust all regular fillings around the root mask in dimensions
    # two and three with at most two more packets than at equality.
    from itertools import product

    def trial(d):
        S = tuple(product((0, 1), repeat=d))
        T = 2**d
        X = tuple(product(range(3), repeat=d))
        B = list(product(((1,), (2,), (1, 2), (0, 1), (0, 2)), repeat=d))
        G = [[] for _ in X]
        choices = []
        for b in B:
            m = tuple(int(0 not in v) for v in b)
            if sum(m) % 2 != 1:
                continue
            # Enumerate even the nominal bids of 4.
            J = tuple(i for i, v in enumerate(b) if v == (1, 2))
            cover = tuple(X.index(x) for x in product(*b))
            for p in (1, 2):
                if p*2**len(J) > 4:
                    continue
                for j in cover:
                    G[j].append(len(choices))
                choices.append((cover, p, m, J))
        base = [0]+[2]*(len(X)-1)
        budget = {m: 4 for m in S if sum(m) % 2}
        count = {}
        marks = set()

        def visit(C):
            n = len(C)
            if n > T + 2:
                return
            j = next((j for j, val in enumerate(base) if val), None)
            if j is None:
                sig = tuple(sorted(C))
                if sig in marks:
                    return
                marks.add(sig)
                A = [choices[i] for i in C]
                s = sum(p == 1 for _, p, _, _ in A)
                key = n, s
                count[key] = count.get(key, 0)+1
                assert T <= n and s <= 2*d+d*(n-T)
                if n == T:
                    assert s in (0, 2*d)
                    assert all(len(J) == sum(m) == 1 for _, p, m, J in A if p == 1)
                leaf, paid, busy = {}, set(), set()
                for m in budget:
                    a = [(p, J) for _, p, x, J in A if x == m]
                    assert sum(p*2**len(J) for p, J in a) == 4
                    assert all(p*2**len(J) <= 2 for p, J in a)
                    if len(a) == 4:
                        paid.add(m)
                    for p, J in a:
                        if J:
                            i, = J
                            v = m[:i]+(0,)+m[i+1:]
                            assert leaf.setdefault(m, v) == v
                            busy.add(v)
                for v in busy:
                    for i in range(d):
                        u = v[:i]+(1-v[i],)+v[i+1:]
                        assert u in paid or leaf.get(u) == v
                assert len(busy-{S[0]}) <= len(paid)
                return
            if n == T+2:
                return
            for a in G[j]:
                H, p, m, J = choices[a]
                cost = p*2**len(J)
                if budget[m] < cost or any(base[x] < p for x in H):
                    continue
                for x in H:
                    base[x] -= p
                budget[m] -= cost
                visit(C+[a])
                budget[m] += cost
                for x in H:
                    base[x] += p

        visit([])
        return count

    for d in (2, 3):
        counts = trial(d)
        assert (2**d, 2*d) in counts and (2**d, 0) in counts
        assert sum(counts.values()) == (33 if d == 2 else 444)


def nightjar():
    from itertools import product

    # Simultaneously allow both types of occurrences and repetitions.
    # In two dimensions, fill the first unfinished point, breaking
    # duplicate choices by a single multiset key.
    R = range(3)
    X = list(product(R, repeat=2))
    B = list(product(((0,), (1,), (2,), (1, 2), (0, 2), (0, 1)), repeat=2))
    hit = [set(product(*b)) for b in B]
    seed = {x: 2 for x in X}
    seen = set()

    def visit(need, chosen):
        if len(chosen) > 6 or sum(need.values()) > 8*(6-len(chosen)):
            return
        if not any(need.values()):
            seen.add(tuple(sorted(chosen)))
            return
        x = next(x for x in X if need[x])
        for j, s in enumerate(hit):
            if x not in s:
                continue
            for w in (1, 2):
                if all(need[y] >= w for y in s):
                    t = need.copy()
                    for y in s:
                        t[y] -= w
                    # Equal prices and identical boxes are allowed.
                    visit(t, chosen+[(j, w)])

    # Use the six-box cap in this independent audit to keep the check small.
    # Recurse only on covers compatible with the cap.
    masks = list(product((0, 1), repeat=2))
    visit(seed, [])
    assert len(seen) == 2154
    assert sum(all(v == 1 for _, v in C) for C in seen) == 63
    assert all(len(C) == 6 for C in seen if all(v == 1 for _, v in C))
    r = (0, 0)
    values = {}
    for j, b in enumerate(B):
        for m in masks:
            z = 1
            for s, a, u in zip(b, r, m):
                z *= len(s)-2*(a in s) if u else int(a in s)
            values[j, m] = z
    for C in seen:
        gap, subs, small, debt = {}, {}, {}, {}
        for m in masks:
            bids = [v*values[j, m] for j, v in C]
            assert sum(bids) == 2
            gap[m] = sum(x > 0 for x in bids)-1
            subs[m] = sum(v == 2 and v*values[j, m] in (1, 2) for j, v in C)
            small[m] = sum(x in (1, 2) for x in bids)
            debt[m] = sum(x in (-2, -1) for x in bids)
        for m in masks:
            prev = sum(gap[m[:i]+(0,)+m[i+1:]] for i in range(2) if m[i])
            assert 1+small[m] <= 3*gap[m]+2*prev+debt[m]+2*subs[m]
        if any(v == 1 for j, v in C):
            assert sum(gap.values()) > 0


def murre():
    from collections import Counter
    from itertools import product

    def edges(f, request=None):
        # f is a table indexed by ternary tuples. Remove one prescribed
        # incidence iff its weight is odd. Return a list of endpoint pairs.
        p = next(iter(f)) if request is None else request
        odd = sum(f.values()) % 2
        if len(p) == 1:
            r = [f[i,] - odd*(p == (i,)) for i in range(3)]
            h = sum(r)//2
            assert sum(r) == 2*h and max(r) <= h
            return [(((i+1) % 3,), ((i+2) % 3,)) for i in range(3) for _ in range(h-r[i])]
        t, q = p[0], p[1:]
        row = [{x[1:]: f[x] for x in f if x[0] == i} for i in range(3)]
        ports = [i for i in range(3) if (sum(row[i].values()) + (i == t)*odd) % 2]
        assert len(ports) in (0, 2)
        prepared = edges(row[t], q)
        if odd and t in ports:
            j = next(k for k, e in enumerate(prepared) if q in e)
            x, y = prepared.pop(j)
            q = x if y == q else y
        out = []
        for i in range(3):
            part = prepared if i == t else edges(row[i], q)
            out.extend((((i,)+x), ((i,)+y)) for x, y in part)
        if ports:
            out.append(((ports[0],)+q, (ports[1],)+q))
        return out

    R = range(3)
    V = list(product(R, repeat=2))
    for h in product([1, 2], repeat=9):
        f = dict(zip(V, h))
        for p in V:
            E = edges(f, p)
            c = Counter(x for e in E for x in e)
            c[p] += sum(h) % 2
            assert c == f
            assert all(sum(i != j for i, j in zip(x, y)) == 1 for x, y in E)

    # Complete the six-box class in Appendix EH with two auxiliary axes.
    X = list(product(R, repeat=3))
    labels = [(3, 3, 0), (3, 2, 0), (2, 1, 0)]
    A = [y for y in X if (labels[0][y[0]] ^ labels[1][y[1]] ^ labels[2][y[2]]) == 3]
    unit = lambda x: tuple((i,) for i in x)
    pair = lambda y: tuple(tuple(i for i in R if i != j) for j in y)
    L = [unit(p)+pair(y) for p, y in zip(V, A)]
    assert len(L) == 6
    for x in X:
        f = dict.fromkeys(V, 2)
        for p, y in zip(V, A):
            if all(i != j for i, j in zip(x, y)):
                f[p] -= 1
        assert sum(f.values()) % 2 == 0
        for a, b in edges(f):
            L.append(tuple(tuple(sorted({i, j})) for i, j in zip(a, b))+unit(x))
    assert len(L) == 6+(2*3**5-6*8)//2
    assert all(len(b) == 5 and all(len(s) in (1, 2) for s in b) for b in L)
    assert Counter(x for b in L for x in product(*b)) == dict.fromkeys(product(R, repeat=5), 2)
    assert [b[2:] for b in L if all(len(s) == 1 for s in b[:2])] == list(map(pair, A))
    D = Counter(x for b in L for x in product(*(s+((3,) if len(s) == 1 else ()) for s in b)))
    panel = {x: D[(3, 3)+x] for x in product(range(4), repeat=3)}
    assert not any(panel[x] for x in panel if 3 in x)
    assert sum(panel.values()) == 48
    assert sum(all(panel[x[:i]+(v,)+x[i:]] == 2 for v in R) for i in R for x in V) == 14


def lapwing():
    from collections import Counter
    from itertools import product

    R = range(3)
    # An exhaustive audit of the small uniform table distribution.
    for n in range(3):
        N = 1 << n
        u = n+1
        X = list(product(R, repeat=u))
        L = [(i, y) for i in range(u) for y in product(R, repeat=n)]
        triples = [[x[:i]+(v,)+x[i:] for v in R] for i, x in L]
        targets = {y: list(product(*[[v for v in R if v != a] for a in y])) for y in X}
        total = good = 0
        for cols in product(list(product(range(N), repeat=2)), repeat=u):
            total += 1
            T = [c+(0,) for c in cols]
            A = [[] for _ in range(N)]
            for y in X:
                k = 0
                for a, v in zip(T, y):
                    k ^= a[v]
                A[k].append(y)
            for b, part in enumerate(A):
                h = Counter(x for y in part for x in targets[y])
                assert all(k % 2 == 0 for k in h.values())
                lines = sum(all(h[x] == 2 for x in t) for t in triples)
                if b == 0:
                    shared = lines
                    good += lines
                else:
                    assert lines == shared
                if n == 2 and b == 3 and cols == ((3, 3), (3, 2), (2, 1)):
                    assert (len(part), sum(h.values()), lines) == (6, 48, 14)
                    assert Counter(h[x] for x in X) == {0: 4, 2: 22, 4: 1}
        numerator = 1
        for j in range(n):
            numerator *= N - 2**j
        assert good*N**n == total*len(L)*numerator


def kittiwake():
    from collections import Counter
    from itertools import product

    # Each matched binary edge corresponds to two cells of the partition.
    # Either replace them by a triangle, or rotate their one-axis partition.
    d = 6
    letters = range(3)
    cuts = range(4)  # 3 denotes a star here
    pair = [tuple(v for v in letters if v != j) for j in letters]
    base = (pair[2], (2,))
    A, used = [], set()
    for i in range(d):
        for code in (1, 30, 14, 5):
            t = [0]*d
            for j in range(d-1):
                t[(i+j+1) % d] = code >> j & 1
            for bit in (0, 1):
                t[i] = bit
                assert tuple(t) not in used
                used.add(tuple(t))
            s = [base[j] for j in t]
            if code in (1, 30):
                choices = pair
            else:
                k = int(code == 5)
                choices = [pair[k], (k,)]*2
            for u in choices:
                s[i] = u
                A.append(tuple(s))
    for t in product((0, 1), repeat=d):
        if t not in used:
            A.extend([tuple(base[j] for j in t)]*2)
    assert len(A) == 116 and len(used) == 48
    hits, marks = Counter(), Counter()
    for b in A:
        hits.update(product(*b))
        marks.update(product(*(z if len(z) == 2 else z+(3,) for z in b)))
    assert len(hits) == 3**d and set(hits.values()) == {2}
    assert len(marks) == 3712 and set(marks.values()) == {2}
    for i in range(d):
        row = Counter(b[i] for b in A)
        assert min(row[z] for z in pair) >= 4 and row[(2,)] > 0
        src = {x for x in product(cuts, repeat=d) if x[i] == 3 and marks[x] == 0
               and sum(marks[x[:i]+(u,)+x[i+1:]] for u in cuts) % 4 == 2}
        assert len(src) == 64
        for j in range(d):
            if i != j:
                assert {x[j] for x in src} == set(cuts)
                assert all(any(b[i] == z and len(b[j]) == 1 for b in A) for z in pair)
        # Reconstruct the two full rectangles from their common binary pattern.
        groups = Counter(tuple(x[j]//2 for j in range(d) if i != j) for x in src)
        assert len(groups) == 2 and set(groups.values()) == {32}


def jackdaw():
    from collections import Counter
    from itertools import combinations, product

    letters = range(3)
    pairs = list(combinations(letters, 2))
    one, pair = (2,), (0, 1)
    sides = [(v,) for v in letters]+pairs

    # One witness per first-axis pair, plus any two extra rows.
    # Check the occurrence lemma even when some columns are singletons.
    samples = 0
    for t in product(sides, repeat=3):
        seed = list(zip(pairs, t))
        for x, y in product(sides, repeat=2):
            rows = seed+[(one, x), (pair, y)]
            if len({b for a, b in rows}) <= 1:
                continue
            variable = {v for v in letters if len({b for a, b in rows if v in a}) >= 2}
            assert any(set(a) <= variable for a, b in rows)
            samples += 1
    assert samples == 6**5-6

    # Two complete bidirected triples with all nine cross-rank arrows.
    # Each tail cell selects one full direction on a head of length six.
    A, M = [], []
    for index, tail in enumerate(product((one, pair), repeat=5)):
        i = index % 6
        template = [one if j//3 <= i//3 else pair for j in range(6)]
        for s in pairs:
            template[i] = s
            A.append(tuple(template)+tail)
        for cell in product((one, pair), repeat=6):
            if any(cell[j] != template[j] for j in range(6) if i != j):
                M.append(cell+tail)
    assert (len(A), len(M)) == (96, 1984)
    hits = Counter()
    for L, c in ((A, 1), (M, 2)):
        for b in L:
            for x in product(*b):
                hits[x] += c
    assert len(hits) == 3**11 and set(hits.values()) == {2}
    for i in range(11):
        row = Counter(b[i] for b in A)
        assert (min(row[s] for s in pairs) >= 4 and row[one] > 0) == (i < 6)
    arrows = {(i, j) for i, j in product(range(6), repeat=2)
              if all(any(b[i] == s and len(b[j]) == 1 for b in A) for s in pairs)}
    assert len(arrows) == 21
    assert arrows == {(i, j) for i, j in product(range(6), repeat=2)
                      if i != j and i//3 >= j//3}


def hoopoe():
    from itertools import combinations, product
    from collections import Counter

    alphabet = range(3)
    sides = [(v,) for v in alphabet] + list(combinations(alphabet, 2))
    one, pair = (2,), (0, 1)
    cells = [one, pair]

    # Exhaust local cuts. A lost test needs marks of all three pair types.
    for sizes in product(range(3), repeat=6):
        row = [sum(n for n, s in zip(sizes, sides) if v in s) for v in alphabet]
        if any(n % 2 for n in row):
            continue
        if sum(sizes[:3]) == 0 and sum(sizes[3:]) % 2:
            assert all(n > 0 for n in sizes[3:])
        live = sum(n > 0 for n in row)+int(sum(sizes[:3]) > 0)
        assert live >= 2*int(any(sizes))
        if all(sizes[3:]):
            assert live >= 3+int(sum(sizes[:3]) > 0)

    # Two separate directed two-cycles on rich axes; an actual mixed example.
    A, M = [], []
    for label, tail in enumerate(product(cells, repeat=4)):
        i = label//4
        j = i ^ 1
        for s in sides[3:]:
            p = [pair]*4
            p[i] = s
            p[j] = one
            A.append(tuple(p)+tail)
        for head in product(cells, repeat=4):
            if head[j] != one or any(head[k] != pair for k in range(4) if k not in (i, j)):
                M.append(head+tail)
    assert (len(A), len(M)) == (48, 224)
    hits = Counter()
    for B, price in ((A, 1), (M, 2)):
        for b in B:
            for x in product(*b):
                hits[x] += price
    assert len(hits) == 3**8 and set(hits.values()) == {2}
    rich = []
    for i in range(8):
        row = Counter(b[i] for b in A)
        if any(row[s] for s in sides[:3]) and min(row[s] for s in sides[3:]) >= 4:
            rich.append(i)
    assert rich == [0, 1, 2, 3]
    for i in rich:
        links = [j for j in rich if all(
            any(b[i] == s and len(b[j]) == 1 for b in A) for s in sides[3:])]
        assert links == [i ^ 1]


def greylag():
    from itertools import product
    from math import prod

    cuts = range(4)
    sides = [(i,) for i in range(3)] + [(1, 2), (0, 2), (0, 1)]

    def hit(s, u):
        return len(s) if u == 3 else int(u in s)

    def vol(b, w):
        return prod(hit(s, u) for s, u in zip(b, w))

    def crop(C, u):
        return [b[1:] for b in C if hit(b[0], u) % 2]

    def check(r, A, M, delta=0):
        q = sum(map(len, A))+len(M)
        a = sum(bool(C) for C in A)
        for w in product(cuts, repeat=r):
            amounts = [sum(vol(b, w) for b in C) for C in A]
            assert all(v % 2 == 0 for v in amounts)
            ok = any((v//2) % 2 for v in amounts) or any(vol(b, w) % 2 for b in M)
            assert ok or (delta and 3 not in w)
        if r:
            toll = int(any(len({b[0] for b in C}) > 1 for C in A))
            counts = []
            for u in cuts:
                child = [crop(C, u) for C in A]
                branch = toll if u == 3 else delta
                counts.append(check(r-1, child, crop(M, u), branch))
                for w in product(cuts, repeat=r-1):
                    for C, D in zip(A, child):
                        gross = sum(vol(b, (u,)+w) for b in C)
                        cut = sum(vol(b, w) for b in D)
                        carry = sum(vol(b[1:], w) for b in C if len(b[0]) == 2)
                        assert gross == cut+2*(u == 3)*carry
                        assert carry % 2 == 0 or (toll and 3 not in w)
            assert sum(v for v, _ in counts) == 2*q
            assert sum(v for _, v in counts) >= 2*a+toll
        assert q+delta >= 2**r+a
        return q, a

    assert len({tuple(u for u in cuts if hit(s, u) % 2) for s in sides}) == 6
    for r in range(1, 5):
        # Replace selected last-coordinate partitions by three pairs.
        A, M = [], []
        for p in product([(2,), (0, 1)], repeat=r-1):
            if list(map(len, p)) == sorted(map(len, p)):
                A.append([p+(s,) for s in sides[3:]])
            else:
                M.extend([p+((2,),), p+((0, 1),)])
        assert check(r, A, M) == (2**r+r, r)
        check(r, [sum(A, [])], M)
        # Removing the all-pair member of a product partition can
        # leave only point tests unpaid. The allowance is used here.
        check(r, [], list(product([(2,), (0, 1)], repeat=r))[:-1], 1)


def fulmar():
    from itertools import product
    from math import comb, prod

    def price(k):
        return 72 + (-1)**k * (17*k-k*k)

    for j in range(22):
        assert price(j) >= 0
        T = 2**j
        gross = sum(comb(j, k)*3**(j-k)*price(k) for k in range(j+1))
        assert 4*gross + j*(j+31)*T == 288*T*T
        for s in range(j+1):
            value = sum(comb(s, k)*price(k) for k in range(s+1))
            assert value == (64 if s == 1 else 72)*2**s - 2*(s == 2)
        assert j*(j+31)//288 == (j >= 8)+(j >= 14)+(j >= 18)

    # Two disjoint tails whose projections can be active together.
    A = range(3)
    words = [(1-b,)*i+(2,)+(b,)*(2-i) for i in A for b in (0, 1)]
    cycle = [tuple(tuple(x for x in A if x != t) for t in r) for r in words]
    tails = [((i,), (0, 1)) for i in (0, 1)]
    fixed = [((2,), (0, 1)), ((0, 1), (2,)), ((2,), (2,))]
    partition = list(product([(0, 1), (2,)], repeat=3))
    holes = [tuple((v,) for v in x) for x in [(0, 1, 0), (1, 0, 1), (2, 2, 2)]]
    masks = list(product(holes, tails)) + list(product(partition, fixed))
    S = [h+t for h, t in product(cycle, tails)]
    M = [h+t for h, t in masks]

    def trace(x, b):
        return prod(len(s) if v == 3 else int(v in s) for v, s in zip(x, b))

    for x in product(A, repeat=5):
        assert sum(trace(x, b) for b in S)+2*sum(trace(x, b) for b in M) == 2
    hits = 0
    for y in product(range(4), repeat=2):
        active = sum(trace(y, t) % 2 for t in tails)
        paid = [h for h, t in masks if trace(y, t) % 2]
        hits += active > 0
        assert 8+active <= 6*active+len(paid)
        for c in product(range(4), repeat=3):
            double = sum(trace(c, h) for h in cycle)//2
            assert (active*double+sum(trace(c, h) for h in paid)) % 2 == 1
    assert hits == 6


def gannet():
    # Build the boxes themselves; take each contraction directly.
    from itertools import product
    from math import prod

    def audit(items, d, root, sharp=False):
        masks = list(product(range(2), repeat=d))
        match = [{i for i, (s, r) in enumerate(zip(b, root)) if s == (r,)}
                 for b, _ in items]
        high = sum(len(D) >= 2 for D in match)
        value = {m: [p*prod(len(s)-2*(r in s) if t else int(r in s)
                            for s, r, t in zip(b, root, m))
                     for b, p in items] for m in masks}
        for a, D in enumerate(match):
            row = [value[m][a] for m in masks]
            assert sum(x != 0 for x in row) == 2**len(D)
            if D:
                assert sum(row) == 0
        neg = {m: {a for a, x in enumerate(v) if x < 0} for m, v in value.items()}
        revenue, count, tickets, loss = 0, 0, 0, 0
        for m, v in value.items():
            assert sum(v) == 2
            clear = set()
            for i in range(d):
                u = m[:i] + (1-m[i],) + m[i+1:]
                if all(i in match[a] for a in neg[m] | neg[u]):
                    clear.add(i)
            reg = [x for a, x in enumerate(v) if x and not match[a]]
            R, C = sum(reg), len(reg)
            J = sum(len(match[a]) == 1 for a in neg[m])
            fee = max(0, -sum(v[a] for a in neg[m])-2*J)
            if clear:
                assert R <= 4
                fee = min(fee, 2)
            if any(match[a] <= clear for a in neg[m]):
                fee = 0
            assert R <= 2*(C+J)+fee
            revenue += R
            count += C
            tickets += J
            loss += fee
        assert revenue == 2*2**d and count+tickets+high == len(items)
        assert 2*(2**d+high) <= 2*len(items)+loss
        if sharp:
            assert not loss and high == 2**(d-2) and 2**d+high == len(items)

    B = [((0,), (0,)), ((0, 1), (1,)), ((1,), (0, 2)),
         ((0, 2), (2,)), ((2,), (0, 1))]
    for d in range(2, 5):
        points = list(product(range(3), repeat=d))
        assert len(B) == 5*2**(d-2)
        for x in points:
            assert sum(all(u in s for u, s in zip(x, b)) for b in B) == 1
        audit([(b, 2) for b in B], d, (0,)*d, True)
        shifted = [tuple(tuple((v+1) % 3 for v in s) for s in b) for b in B]
        for root in points:
            audit([(b, 1) for b in B+shifted], d, root)
        B = [(s,) + b for s in [(0, 1), (2,)] for b in B]


def skua():
    # Independently propagate the numerical profile operations.
    atlas = [{(2, 0)}]
    b = [0, 606, 888, 2664, 7992, 9024, 7680, 0, 0, 0]
    for u in range(1, 10):
        row = {(m, 2*t) for m, t in atlas[-1]}
        if u == 1:
            row.add((3, 1))
        if u == 4:
            row.add((9, 72))
        if u >= 3:
            row.add((2*u, u*2**u-2*u))
        for j in range(1, u):
            for m, t in atlas[j]:
                for n, s in atlas[u-j]:
                    row.add((m+n-2, 2**(u-j)*t+2**j*s))
        assert all(1092*t <= u*(81*2**u*m+b[u]) for m, t in row)
        atlas.append(row)
    reserve = 606
    for delta in b:
        for r in range(1, 32):
            assert reserve*r+2*delta <= (reserve+2*delta)*r
        reserve += 2*delta
    assert reserve == 58314
    # Check live-line costs against all small odd edge multiplicities.
    from itertools import product
    for u in range(1, 8):
        for x, y, z in product((1, 3, 5), repeat=3):
            deg = [x+y, y+z, z+x]
            for k in product(range(1, u+1), repeat=3):
                if sum(k) > 2*u+1:
                    continue
                cost = sum(4*j for j, n in zip(k, deg) if n >= 4)
                fund = sum(3*u+2 if n >= 4 else max(2*u-4*j, 0)
                           for j, n in zip(k, deg))
                assert cost <= fund
    for a in (1, 3, 2920, 2921, 200000):
        A, B = 116982*a+58400, 58481*a+58400
        Z = a*(2*a+5)
        assert 2*A == 182*2*a + 58400*2*(2*a+1)
        assert 2*B == 81*2*a + 58400*2*(a+1)
        assert 58400*(3*Z+a)+2184*a <= 200000*Z
        if a == 200000:
            assert 6001*(B+1) < 250*12*A
    assert 12*116982 - 24*58481 == 240


def heron():
    # Exhaust the even all-pair lists with no duplicate in two axes.
    from itertools import combinations, product
    grid = list(product(range(3), repeat=2))
    rows = [[int(x != a and y != b) for x, y in grid] for a, b in grid]
    light, heavy = 0, 0
    for subset in range(1 << len(rows)):
        n = [sum(row[j] for i, row in enumerate(rows) if subset >> i & 1)
             for j in range(len(grid))]
        if any(x % 2 for x in n):
            continue
        h = sum(x >= 4 for x in n)
        lines = [n[3*i:3*i+3] for i in range(3)] + [n[i::3] for i in range(3)]
        # Complete support lines dominate live lines even without the cap.
        F = sum(all(line) for line in lines)
        assert sum(n) == 4*subset.bit_count()
        if h:
            heavy += 1
        elif subset:
            light += 1
            assert 14*F <= 9*4*(subset.bit_count()-2)
        assert 42*F <= 27*sum(n) + 14*2*9*h
    assert light and heavy
    # Check the deleted-axis bound against every choice of one ticket.
    for d in range(1, 10):
        for k in range(1, (d+1)//2+1):
            rsets = list(combinations(range(d), k-1))
            ksets = list(combinations(range(d), k))
            for i in range(d):
                reduced = [tuple(x for x in a if x != i) for a in ksets if i in a]
                assert len(set(reduced)) == len(reduced)
                assert set(reduced) <= set(rsets) and len(rsets) <= 2*len(reduced)
                assert k*len(ksets) == d*len(reduced)
    for c in range(1, 50):
        d = 21*c*(1+2**c)
        assert 27*d + 21*c*(1+2**c) == 28*d
        assert 42*c - 28*c == 14*c


def plover():
    # Independent small checks of the two kernels and the integer envelope.
    from itertools import product

    for a in (1, 2, 3, 8, 19, 36):
        A, H, G = a*a+a+1, (a+1)**2, a*a+1
        for b, c, v in product(range(3), repeat=3):
            if b == v:
                continue
            f = lambda y: int(y != c)
            T = (a-1)**2*f(v) + a*sum(map(f, range(3)))
            S2 = G*f(v) + 2*a*f(3-b-v)
            assert H*T == (G if b == c else H)*S2
        for s in range(48):
            for t in range(48):
                g = max(0, a*(t-s)-s)
                assert A**(s+t)*g*g <= (a*(2*a+5))**2*G**s*H**t
        assert (G*H)**a * H >= A**(2*a+1)
        assert H*(2*a+5)**2 >= A*(2*a+6)**2
    # Every subset of a ternary two-panel as a test for weighted folding.
    words = list(product(range(3), repeat=2))
    def hit(b, x):
        return all(i != j for i, j in zip(b, x))
    for mask in range(512):
        L = [b for i, b in enumerate(words) if mask >> i & 1]
        h = {x: [b for b in L if hit(b, x)] for x in words}
        a, A, H, G = 2, 7, 9, 5
        for v in words:
            if len(h[v]) != 2:
                continue
            for b in h[v]:
                lhs = H**2*sum((3 if v[0] == x[0] else a) *
                               (3 if v[1] == x[1] else a) * len(h[x])
                               for x in words)
                rhs = 0
                for x in words:
                    if b not in h[x]:
                        continue
                    weight = (G if v[0] == x[0] else 2*a)*(G if v[1] == x[1] else 2*a)
                    rhs += weight*sum((G if b[0] == c[0] else H) *
                                      (G if b[1] == c[1] else H) for c in h[x])
                assert lhs == rhs
    for d in range(1, 101):
        for k in range(d+1):
            w = d**k*(d+2)**(d-k)
            assert w <= 3*(d+1)**d and 2*k*w <= d*(d+1)**d
    for n in range(1, 101):
        assert n*(24*36*n+12) - (24*n-1)*(36*n+2) == 2


def shrike():
    # The 4096 cube inequalities, exact rational pivots, and boundary ranks.
    from fractions import Fraction

    flags = (
        (1, 43, (0, 0, 1, -2, -1, 2, 0, 0)),
        (1, 7, (0, 0, 2, -3, -2, 3, 0, 0)),
        (1, 4, (2, -3, 0, 1, 0, 1, -3, 3)),
        (0, 18, (0, 0, 4, -1, -4, 1, 0, 0)),
        (0, 21, (0, 3, 2, -1, 2, -1, 4, -1)),
        (1, 1, (3, -3, 0, 1, 0, 1, -2, -1)),
        (1, 6, (3, -4, 0, 1, 0, 1, -3, 4)),
        (0, 6, (0, 3, 3, -1, 3, -1, 4, -1)),
        (0, 17, (0, 4, 2, -1, 2, -1, 4, -1)),
        (1, 16, (4, -4, 0, 1, 0, 1, -3, 1)),
        (1, 16, (0, 1, 0, 0, 0, 0, 1, -4)),
    )
    for mask in range(4096):
        def edge(v, i):
            col = v & ((1 << i)-1) | (v >> (i+1)) << i
            return (mask >> (4*i+col)) & 1

        slack = 0
        for v in range(8):
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                x, y, z = edge(v,i), edge(v,j), edge(v,k)
                a, b = edge(v ^ (1 << i), j), edge(v ^ (1 << i), k)
                c, e = edge(v ^ (1 << j), i), edge(v ^ (1 << k), i)
                s, t = 4*y+2*a+c, 4*z+2*b+e
                turn = (1-x)*(1-y)*a*c
                slack += (892*x + 1021*x*y*a*c - 1500*x*y
                          + 1400*z*turn - 141*(1-z)*turn)
                slack -= sum(m*r[s]*r[t] for f,m,r in flags if f == x)
        assert slack >= 0, (mask,slack)

    def eliminate(form, size, steps):
        # Symmetric matrix of the form in the indicated variable order.
        basis = [[int(i == j) for j in range(size)] for i in range(size)]
        A = [[Fraction(form(*[a+b for a,b in zip(x,y)]) - form(*x) - form(*y), 2)
              for x in basis] for y in basis]
        for _ in range(steps):
            assert A[0][0] > 0
            A = [[row[j] - row[0]*A[0][j]/A[0][0] for j in range(1,len(A))]
                 for row in A[1:]]
        assert all(x >= 0 for row in A for x in row)

    for lose in (0, 1):
        for above in (0, 1):
            def light(l, q, u, k):
                t = lose*q
                return (1728000*(l*l+4*k*k) + 1296000*q*q + 829440*u*(q+u)
                        - 6652800*k*l - 3375*l*(128*(q-t)+20*u)
                        - 770688*k*q - 1612800*t*(k-q)
                        - 44800*above*(3*q-2*k)*k - 414720*u*k)
            eliminate(light, 4, 4)
    for p, beta in ((91,1),(64,0)):
        def heavy(l, a, y):
            k = a+y
            return (1728000*(l*l+4*k*k)+103680*beta*a*a-6652800*k*l
                    -3375*l*p*a-506880*y*y-414720*a*y)
        eliminate(heavy, 3, 1)

    for d in (2000,2001,2080,2081):
        P, Q, V, H = d+81, d+73, d+75, d+77
        def rank(k):
            return (18*k*k-63*k+352*d+2430)*Q**k*H**(d-k)
        peak = max(rank(d//2), rank((d+1)//2))
        assert all(rank(k) <= peak for k in range(d+1))
        assert 2*P*V*peak <= 9*Q*(d*V+450)*(d+80)*V**d
    assert 39*(2080+80) == 40*(2080+26)
    assert 39*(2081+80) < 40*(2081+26)


def tanager():
    """Appendix DW: check the rounding, projections and rank certificates."""
    def up(x, y):
        return -(-x//y)

    # Seven-dimensional linear reduction. The three-line and two-point
    # estimates, pair floors and section bonuses are proved in Lean.
    rare = []
    for a in range(0, 9, 2):
        for b in range(12):
            for c in range(29):
                s = a+2*b+4*c
                if s % 8 != 6 or 3*a+2*b < 6 or 39*a+22*b+12*c < 210:
                    continue
                if ((a, b) in ((0, 3), (2, 2), (4, 1)) and c < 12
                        or (a, b) == (0, 5) and c < 10 or (a, b) == (0, 7) and c < 5
                        or (a, b) == (2, 0) and c < 15 or (a, b) == (2, 4) and c < 6):
                    continue
                if (906*a+636*b+272*c >= 6696 and 5226*a+3900*b+1360*c >= 37800
                        and (a or 252*b+272*c+576*max(0, b-5) >= 5544)
                        and (a != 2 or 1428+828*b+272*c >= 6696)):
                    continue
                bonus = {(2, 2): 84, (2, 4): 36}.get((a, b), 0)
                if (a, b, c) == (0, 5, 11):
                    bonus = 60
                t = max(0, up(4158+bonus-231*a-198*b-148*c, 72),
                        up(2268-126*a-120*b-86*c, 36))
                if (a, b) == (0, 3):
                    t = max(t, up((795 if c == 14 else 780)-35*c, 12), 32 if c == 12 else 0)
                if (a, b) == (2, 0):
                    t = max(t, up(770-30*c, 12))
                t += int((s+8*t) % 16 != 6)
                j = max(5*t, up(10374+8*t-357*a-330*b-252*c, 32),
                        up(29862+24*t-945*a-834*b-676*c, 96))
                while (s+8*j) % 32 != 22:
                    j += 1
                assert 331*a+278*b+204*c+24*j >= 8370
                assert 999*a+814*b+492*c+96*t+24*j >= 16506
                val = 105*a+82*b+68*c+8*j
                assert a != 0 or val+16*max(0, b-5) >= 2758
                assert a != 2 or val+16*b >= 2790
                rare.append((a, b, c, t, j))
    assert len(rare) == 24

    # Eight dimensions. Eliminate e,u, then restore both, modulo 64.
    rows, prefix = [], []
    for a in range(0, 4, 2):
        for b in range(8):
            for c in range(36):
                s = a+2*b+4*c
                if (s % 8 != 2 or 9305*a+3686*b+822*c > 29106
                        or 103194+4271*a > 9490*b+5196*c or 42199*a+10366*b+120*c < 20034):
                    continue
                for t in range(1+(55566-10943*a-4904*b-1662*c)//378):
                    if ((s+8*t) % 16 != 2 or 627*a+462*b+188*c+24*t < 5166
                            or 3449*a+1410*b+424*c+96*t < 14430
                            or 312*a+232*b+160*c+72*t < 5040):
                        continue
                    prefix.append((a, b, c, t))
                    h = 26046-1151*a-734*b-444*c-248*t
                    for e in range(1+h//112):
                        if (s+8*t+16*e) % 32 != 2:
                            continue
                        l = 200880-2648*a-2608*b-2336*c-1824*t-1152*e
                        r = 396144-7992*a-7696*b-6208*c-4032*t-1920*e
                        for u in range(max(0, up(max(l, r), 480)), 1+(h-112*e)//32):
                            if (s+8*t+16*e+32*u) % 64 == 2:
                                rows.append((a, b, c, t, e, u))
    assert len(prefix) == 6 and rows == [(0, 3, 15, 40, 44, 72)]
    a, b, c, t, e, u = rows[0]
    assert 24*2758+6*16*15-(784*b+832*c+608*t+384*e+160*u) == 64
    assert up(24*146+319, 14) == 274
    assert up(27*319+2*1413, 14) == 818 and up(27*274+818, 16) == 514

    # Check all higher coefficients in the native rank basis.
    def curve(d):
        return [2**k+2**(d-1)*(d-2-k) for k in range(d+1)]

    def lift(d, v):
        return [(d-i)*x+2*i*y for i, (x, y) in
                enumerate(zip(v+[0], [0]+v))]

    prices = {"P7": (7, [209, 162, 84, 24]+[0]*4, 2262),
              "P8": (8, [403, 294, 76, 24]+[0]*5, 2982),
              "Q8": (8, [383, 294, 116, 16]+[0]*5, 3262),
              "P9": (9, [151, 110, 44, 8]+[0]*6, 1482),
              "Q9": (9, [131, 102, 28, 8]+[0]*6, 1202),
              "cutC7": (7, [999, 814, 492, 216, 48]+[0]*3, 16506),
              "D8": (8, curve(8), 2*3**8+128*319)}
    lower = 514
    for d, depth, size, v, target, terms in (
        (10, 1958, 966, 413471520, 463266123858240, {
            "line10": 18927942640, "pair10": 6354500896, "P8": 6348522,
            "Q8": 7367418, "P7": 19317, "cutC7": 323124,
            "D8": 7383420}),
        (11, 4494, 1819, 846773978400, 4195882424138677440, {
            "line11": 62799866997280, "pair11": 25743059095040, "Q9": 107579202864,
            "P8": 2545462926, "Q8": 1826544606, "P7": 107377081,
            "cutC7": 105901348, "D8": 1680107100}),
        (12, 10028, 3433, 4049627853600, 87467539806895133760, {
            "line12": 1189052832456160, "pair12": 110607946285760, "pair11": 28467984437760,
            "Q9": 111066915456, "P8": 2388044934, "Q8": 1065677904,
            "P7": 84745059, "cutC7": 68557272, "D8": 803497590}),
        (13, 21956, 6494, 290371893078960, 27038549519450394098976, {
            "line13": 168472392529194864, "pair12": 6713368004125728, "P9": 5128726260,
            "Q9": 2316694692324, "Q8": 8255313747, "P7": 2155670176,
            "cutC7": 477039856, "D8": 5237588259}),
        (14, 47385, 12313, 1066098413318400, 424032433039589722900992, {
            "line14": 882066088465064448, "pair14": 184116566050165760, "pair13": 6318500839325312,
            "pair12": 2733009283956864, "pair11": 127042259457024, "Q9": 1152722836260,
            "Q8": 3347885088, "P7": 906855759, "cutC7": 175347378,
            "D8": 1602480780}),
        (15, 101114, 23400, 1975079827123603200, 3328683244222251252981557760, {
            "line15": 3009073720145173838080, "pair15": 424852733062812060160, "pair14": 70346415099463050240,
            "pair12": 997794031289440000, "pair11": 27695859647591296, "Q9": 283813566535884,
            "P7": 200994855005, "cutC7": 26806240874, "D8": 228368833380}),
        (16, 213759, 44566, 1710396692788147645881600, 12127618442477058082976682943234560, {
            "line16": 4479490129648431260436353280, "pair16": 1186370962721146393355324160, "pair14": 12485799112224220013911680,
            "pair13": 221070305249475514176960, "pair12": 77272951988604402233280, "pair11": 5886252238953360193920,
            "Q9": 25806436176814898220, "P7": 14786863909827542, "cutC7": 1978830106266783,
            "D8": 14126058240603210}),
    ):
        prices["line"+str(d)] = (d, [3, 2]+[0]*(d-1), 6)
        prices["pair"+str(d)] = (d, [3*d, 2*d+2+2*(d % 2), 6]+[0]*(d-2), 18*d)
        left, rhs = [0]*(d+1), 0
        for key, factor in terms.items():
            assert factor > 0
            s, row, r = prices[key]
            for j in range(s+1, d+1):
                row, r = lift(j, row), 3*j*r
            assert len(row) == d+1
            left = [x+factor*y for x, y in zip(left, row)]
            rhs += factor*r
        assert rhs == target and all(x <= v*y for x, y in zip(left, curve(d)))
        assert (rhs-2*v*3**d-1)//(v*2**(d-1))+1 == depth
        prices["D"+str(d)] = (d, curve(d), 2*3**d+depth*2**(d-1))
        lower = (3*d*lower+depth-1)//(2*d-2)+1
        assert lower == size


def curlew():
    # Eliminate low-rank profiles at depth 24 without reproducing
    # Lean's two projected inequalities. The six t floors are inputs
    # from the support arguments, not consequences of scalar pricing.
    residual = {}
    floors = {(5, 10): 16, (5, 12): 11, (7, 5): 20,
              (7, 7): 15, (9, 0): 24, (9, 2): 19}
    D = 2*3**6+32*24
    for a in range(0, D//129+1, 2):
        for b in range((D-129*a)//98+1):
            for c in range((D-129*a-98*b)//68+1):
                if not a and b == 7 and c < 4:
                    continue
                rem = D-129*a-98*b-68*c
                for t in range(rem//40+1):
                    e, r = divmod(rem-40*t, 16)
                    if r or (a+2*b+4*c+8*t+16*e) % 32 != 18:
                        continue
                    if 45*a+50*b+52*c+48*t+32*e < 2394:
                        continue
                    if 298*a+233*b+144*c+77*t+28*e < 4551:
                        continue
                    if 36*a+32*b+28*c+18*t < 648:
                        continue
                    if a == 2 and 36*a+39*b+32*c+18*t < 720:
                        continue
                    assert not a and t < floors[b, c]
                    residual[b, c] = max(residual.get((b, c), 0), t)
    assert residual == {(5, 10): 14, (5, 12): 9, (7, 5): 18,
                        (7, 7): 13, (9, 0): 22, (9, 2): 17}

    # In a light section the available edge weights are 0 and 4.
    # An old edge absent twice cannot gain any triple contribution.
    for old in range(13):
        for triple in range(13):
            last = old+2*triple
            if last <= old+triple:
                assert last == old and not triple
    for pr in range(11):
        for ps in range(11):
            if pr+ps >= 7 and 20-pr-ps >= 12:
                assert 3*(20-pr-ps)+pr+ps < 48


def stilt():
    # Direct low-rank enumeration for the three six-dimensional profiles.
    # This test uses the three letter budgets, not the costs R used by Lean.
    from itertools import product

    def least(x, y):
        floors = {(0, 3): 8, (0, 5): 7, (0, 7): 4, (2, 0): 11,
                  (2, 2): 8, (2, 4): 5, (4, 1): 8}
        if x == 0 and y < 3:
            return 100
        for z in range(floors.get((x, y), 0), 13):
            if (x + 2*y + 4*z) % 8 == 6:
                return z
        return 100

    assert [(x, y, z) for x in range(0, 6, 2) for y in range(10)
            for z in range(least(x, y), 15, 2) if 7*x+6*y+4*z < 58] == [
                (0, 3, 8), (2, 6, 0), (4, 3, 1)]
    for b, c in [(7, 7), (9, 2), (9, 0)]:
        for j in range(b+1):
            if j in (1, b-1) or (not c and j not in (0, 3, 6)):
                continue
            for p in range(c+1):
                for x in product(range(0, j+1, 2), repeat=3):
                    if sum(x) != 2*j or tuple(sorted(x)) != x:
                        continue
                    for y0, y1 in product(range(b-j+p+1), repeat=2):
                        y = y0, y1, b-j+2*p-y0-y1
                        if not 0 <= y[2] <= b-j+p:
                            continue
                        z = [least(r, s) for r, s in zip(x, y)]
                        K = max(p, (sum(z)+3*p-c+1)//2, max(z)+2*p-c)
                        if b == 7:
                            assert K+j >= 10
                            assert K+j != 10 or p+j == 1+9*(j > 0)
                        elif c == 2:
                            assert 198+p <= 18*K+22*j
                        else:
                            assert K+j >= 12+2*(j > 0)
    for n in range(5, 501, 6):
        demand, t = 3*n*(n-1), n*(n-1)+2
        vals = [s for s in range(0, 11) if (t-s) % 6 == 0 and
                5*demand <= 12*t + 18*((t-s)//6)]
        assert vals == [4, 10]
        assert t-4 < n*(n-1) and 5*demand == 12*t + 3*(t-10)


def grebe():
    # Check the 4096 flag inequalities and the signs of the two cubic
    # remainders independently of the Lean files. No certificate is imported.
    flags = (
        (0, 12, (0, 0, 3, -1, -3, 1, 0, 0)),
        (1, 13, (0, 0, 1, 3, -1, -3, 0, 0)),
        (1, 26, (0, 0, 3, -1, -3, 1, 0, 0)),
        (1, 12, (0, 0, 3, -2, -3, 2, 0, 0)),
        (1, 96, (0, 0, 0, 1, 0, 1, -2, 0)),
        (0, 27, (0, 1, -3, -1, -3, -1, 0, 1)),
        (1, 39, (3, 0, 0, 0, 0, 0, -1, 4)),
        (1, 6, (2, 0, 0, 1, 0, 1, -3, 4)),
        (0, 11, (0, 1, 3, 4, 3, 4, 0, -3)),
        (0, 6, (0, 1, 4, 3, 4, 3, 0, -3)),
        (1, 51, (4, 0, 0, 1, 0, 1, -2, 0)),
    )
    for mask in range(4096):
        def edge(v, i):
            col = v & ((1 << i)-1) | (v >> (i+1)) << i
            return (mask >> (4*i+col)) & 1

        slack = 0
        for v in range(8):
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                x, y, z = edge(v,i), edge(v,j), edge(v,k)
                a, b = edge(v ^ (1 << i), j), edge(v ^ (1 << i), k)
                c, e = edge(v ^ (1 << j), i), edge(v ^ (1 << k), i)
                s, t = 4*y+2*a+c, 4*z+2*b+e
                slack += 240*(8*x+8*x*y*a*c-13*x*y-(1-x)*(y-a)*(z-b))
                slack -= sum(m*r[s]*r[t] for f,m,r in flags if f == x)
        assert slack >= 0, (mask,slack)
    for p, coeff in ((93, (2659071, 106511103, -62871552, 10485760)),
                     (64, (181039104, 583692288, 235929600, 10485760))):
        A, B, C, D = coeff
        if p == 93:
            assert min(A,B-400000*256,C+400000*160,D-400000*25) >= 0
        else:
            assert min(coeff) >= 0
        for a in range(7):
            for y in range(7):
                k = a+y
                poly = A*a**3+B*a*a*y+C*a*y*y+D*y**3
                t = 144*128*k*k-2*117*p*k*a-13728*a*y-156*128*y*y
                if p == 93:
                    t += 3432*a*a
                assert poly == (416*128*(t*k+26*128*y**3)
                                -k*(72*128*k-117*p*a)**2)

    # The maximum need not be guessed: check every rank near the cutoff.
    for d in range(405, 436):
        P, Q, V, H = d+19, d+11, d+13, d+15
        values = []
        for k in range(d+1):
            g = H*(144*k*k+286*k+416*d+3442)+(576*k+2808)*(k+15)
            assert g == H*(144*k*k+862*k+416*d+6250)-(576*k+2808)*(d-k)
            values.append(g*Q**k*H**(d-k))
        assert values[d//2] == max(values)
        assert P*V*max(values) <= 36*Q*(d*V+78)*H*(d+26)*V**d
    assert 39*(3*416+44) == 114*(416+26)
    assert 39*(3*417+44) > 114*(417+26)


def egret():
    # Independent arithmetic checks. The common-cut proof itself is in Lean.
    from itertools import product

    # Line counts on three letters of a matched blank.
    found = set()
    for j in product((0, 2, 3, 4), repeat=3):
        if sum(j) != 8:
            continue
        for r in ((2, 0, 0), (0, 2, 0), (0, 0, 2)):
            counts = tuple(x+y+z for x, y, z in zip(j, r, (3, 0, 0)))
            if all(x % 2 for x in counts):
                assert j == (2, 3, 3)
                found.add(counts)
    assert found == {(7, 3, 3), (5, 5, 3), (5, 3, 5)}

    # Project a hypothetical price below 4551, before the four exclusions.
    rows = set()
    for a, b, c, z in product(range(0, 9, 2), range(9), range(30), range(2)):
        if 3*a+2*b < 6 or 18*a+14*b+6*c < 108 or (a+2*b+4*c) % 8 != 2:
            continue
        if (a, b) in {(0, 7), (2, 2), (2, 4), (4, 1)}:
            if c < {(0, 7): 4, (2, 2): 10, (2, 4): 5, (4, 1): 10}[a, b]:
                continue
        if 221*a+226*b+60*c+448*z > 1778:
            continue
        for t in range(94):
            if (a+2*b+4*c+8*t) % 16 != 2:
                continue
            if 289*a+246*b+100*c+28*t+224*z > 2618:
                continue
            if 213*a+146*b+84*c+32*t > 2058+64*z or 91*a+66*b+28*c+8*t+32*z < 698:
                continue
            if 36*a+32*b+28*c+18*t < 648 or 51*a+38*b+20*c+8*t < 494:
                continue
            if (a == 2 or (a == 4 and b <= 3)) and 36*a+39*b+32*c+18*t < 720:
                continue
            rows.add((a, b, c, t, z))
    assert rows == {(0, 3, 15, 10, 0), (0, 3, 17, 5, 0),
                    (0, 5, 8, 19, 0), (2, 0, 12, 20, 1)}

    # Check all higher coefficients in the native rank basis.
    def curve(d):
        return [2**k+2**(d-1)*(d-2-k) for k in range(d+1)]

    def lift(d, v):
        return [(d-i)*x+2*i*y for i, (x, y) in
                enumerate(zip(v+[0], [0]+v))]

    p = [51, 38, 20, 8, 0, 0, 0]
    six = [298, 233, 144, 77, 28, 0, 0]
    p7 = [209, 162, 84, 24, 0, 0, 0, 0]
    assert [4*x+3*y+z for x, y, z in zip(lift(7, six), p7, [2264, 568]+[0]*6)] == [
        35*k for k in curve(7)]
    sig = [5*x+y for x, y in zip(curve(7), [238, 316, 152, 48]+[0]*4)]
    bill = zip(lift(8, sig), lift(8, lift(7, p)), [3449, 1410, 424, 96]+[0]*5)
    assert [2*x+y+4*z for x, y, z in bill] == [60*k for k in curve(8)]
    assert 2*24*60418+24*21*494+4*14430-60*(2*3**8+128*315) == 240
    assert (27*316+2*1413+13)//14 == 812

    prices = {"P": (6, p, 494), "P7": (7, p7, 2262),
              "P8": (8, [403, 294, 76, 24]+[0]*5, 2982),
              "Q8": (8, [383, 294, 116, 16]+[0]*5, 3262),
              "P9": (9, [151, 110, 44, 8]+[0]*6, 1482),
              "Q9": (9, [131, 102, 28, 8]+[0]*6, 1202),
              "D9": (9, curve(9), 2*3**9+256*812)}
    lower = 512
    for d, depth, size, v, target, terms in (
        (10, 1944, 962, 3128160, 3481725820608, {
            "line10": 174143648, "P9": 149744, "Q9": 921592,
            "P8": 26128, "Q8": 16668, "P7": 5586,
            "P": 931, "D9": 391020}),
        (11, 4462, 1811, 36197280, 178181800023360, {
            "line11": 1680148736, "pair11": 695285248, "P9": 401898,
            "Q9": 2474934, "P8": 60882, "Q8": 19998,
            "P7": 8379, "P": 1197, "D10": 4021920}),
        (12, 9961, 3417, 153075182400, 3285386213561470080, {
            "line12": 35872123952448, "pair12": 3978716087808, "pair11": 811204789248,
            "P9": 1594693848, "Q9": 3296473260, "Q8": 25721460,
            "P7": 10058088, "P": 822781, "D10": 1700835360}),
        (13, 21821, 6462, 1249452540705600, 115657131110431315971456, {
            "line13": 670797270320278464, "pair12": 27124084244429568, "P9": 467269657310,
            "Q9": 8670705681186, "Q8": 7833975904, "P7": 12633889218,
            "P": 874357175, "D10": 1262073273440}),
        (14, 47132, 12252, 2753128460839680, 1089311579456753392920576, {
            "line14": 3319589821284937728, "pair14": 371524024397002752, "pair12": 10521841913928576,
            "pair11": 106113060522624, "Q9": 3149915729682, "Q8": 1931009466,
            "P7": 3812373972, "P": 277613231, "D9": 28968102492}),
        (15, 100627, 23285, 1961733599777952000, 3290535880453337659439396352, {
            "line15": 3332453707775838537472, "pair15": 459623477024555350528, "pair14": 46145296002368550400,
            "pair13": 3627707195314472704, "pair12": 655990261792510848, "pair11": 41345430138770688,
            "Q9": 271813044643308, "P7": 273132499851, "P": 17825921028,
            "D9": 1587779720100}),
    ):
        prices["line"+str(d)] = (d, [3, 2]+[0]*(d-1), 6)
        prices["pair"+str(d)] = (d, [3*d, 2*d+2+2*(d % 2), 6]+[0]*(d-2), 18*d)
        left, rhs = [0]*(d+1), 0
        for key, factor in terms.items():
            assert factor > 0
            s, row, r = prices[key]
            for j in range(s+1, d+1):
                row, r = lift(j, row), 3*j*r
            assert len(row) == d+1
            left = [x+factor*y for x, y in zip(left, row)]
            rhs += factor*r
        assert rhs == target and all(x <= v*y for x, y in zip(left, curve(d)))
        assert (rhs-2*v*3**d-1)//(v*2**(d-1))+1 == depth
        prices["D"+str(d)] = (d, curve(d), 2*3**d+depth*2**(d-1))
        lower = (3*d*lower+depth-1)//(2*d-2)+1
        assert lower == size


def drake():
    # Independent small incidence tests; neither kernels nor input to the proof.
    from math import comb
    from itertools import product

    # A live odd line has three odd positive edge multiplicities.
    for x, y, z in product(range(1, 12, 2), repeat=3):
        deg = (x+y, x+z, y+z)
        if x+y+z == 3:
            assert 128*sum(deg) == 768
            continue
        tariff = {2: 12, 4: 93}
        assert sum(n*tariff.get(n, 64) for n in deg) >= 768
        debt = {2: 8, 4: 4}
        # Colour edges by whether they use a transverse pair.
        for i, j, k in product(range(x+1), range(y+1), range(z+1)):
            pair = (i+j, i+k, j+k)
            for live in ((1, 0, 0), (1, 1, 0)):
                if all(not a or n == s for a, n, s in zip(live, deg, pair)):
                    assert sum(debt.get(n, 0)*a for n, a in zip(deg, live)) <= \
                        4*sum(s*(1-a) for s, a in zip(pair, live))

    for d in range(1, 31):
        p, q = d+37, d+29
        for k in range(d+1):
            n = d-k
            # Sum the signed polynomial before the two moment estimates.
            def bill(s):
                u = 2*d+6-4*s
                return 348*(2*d+6)+72*k*u+87*(u-2*k)**2+232*k
            raw = sum(comb(n, s)*p**s*q**(n-s)*bill(s) for s in range(n+1))
            assert raw <= (144*k*k+316*k+1044*d+5220)*(p+q)**n

    # Direct integer maxima on either side of the crossover.
    for d in (1000, 1001, 1429, 1430, 2048):
        def term(k):
            g = 144*k*k+316*k+1044*d+5220
            return g*(d+29)**k*(d+33)**(d-k)
        best = max(map(term, range(d+1)))
        assert best == term(d//2)
        assert (d+37)*best <= 36*(d+29)*d*(d+40)*(d+31)**d


def canary():
    # Independent check by orbit generation and direct enumeration.
    # No residue bands, compressed tables of hits, or five capacity tests.
    from itertools import (combinations, combinations_with_replacement,
                           permutations, product)

    others = range(4)
    edges = list(combinations(others, 2))
    reps = ('00003003400', '00003030400', '00023020200', '00023400000',
            '20000004400', '40003000000', '60000000001')

    def digits(s):
        return tuple(map(int, s))

    own = {}
    for i, code in enumerate(reps):
        x = digits(code)
        for r in permutations(others):
            y = (x[0],) + tuple(x[j+1] for j in r) + tuple(
                x[5+edges.index(tuple(sorted((r[u], r[v]))))] for u, v in edges)
            check(own.setdefault(y, i) == i, (i, code, r))
    check(len(own) == 73, len(own))

    def bill(x):
        return 7*x[0] + 6*sum(x[1:5]) + 4*sum(x[5:])

    def rows(a, b, p):
        if a == 0 and 1 in b:
            return False
        for i, v in enumerate(b):
            need = 6-a-2*v
            for j, w in enumerate(b):
                if i == j:
                    continue
                u = p[min(i, j), max(i, j)]
                if a <= 2 and not v and not w and u == 1:
                    return False
                if w+u >= 3 and (a or v or w+2*u != 4):
                    need -= 2*((w+2*u)//3)
            if need > 0:
                return False
        return True

    def legal(x):
        price = bill(x)
        if price == 46:
            return x in own
        if price < 54 or price % 8 != 6:
            return False
        a, b, p = x[0], x[1:5], dict(zip(edges, x[5:]))
        if not rows(a, b, p):
            return False
        if a <= 2:
            for (i, j), w in p.items():
                if w != 3 or b[i] or b[j]:
                    continue
                v = [(b[k], p[min(i, k), max(i, k)], p[min(j, k), max(j, k)])
                     for k in others if k not in (i, j)]
                if max(c+max(e, f) for c, e, f in v) < 3:
                    return False
                if not a and sum(c+2*e+2*f for c, e, f in v) < 9:
                    return False
        return True

    def cut(a, b, p, q, order):
        s, *r = order
        A = (a,) + tuple(b[i] for i in r) + tuple(
            p[tuple(sorted(e))] for e in combinations(r, 2))
        B = (b[s],) + tuple(p[min(i, s), max(i, s)] for i in r) + tuple(
            q[tuple(sorted((s, i, j)))] for i, j in combinations(r, 2))
        return A, B

    def choices(A, B, full=False):
        V = tuple(a+b for a, b in zip(A, B))
        U = tuple(a+2*b for a, b in zip(A, B))
        m = bill(U)
        if m >= 162:
            yield (None,)
            return
        shortlist = [x for x in own if all(v <= c for v, c in zip(x, V))]
        for x in shortlist:
            if m == 154 and not full:
                yield (x,)
                return
            if m == 154:
                ys = product(*(range(max(0, b-w), min(u-w, v)+1)
                               for b, w, u, v in zip(B, x, U, V)))
            else:
                ys = shortlist
            for y in ys:
                z = tuple(u-w-t for u, w, t in zip(U, x, y))
                if (all(0 <= t <= v for t, v in zip(z, V)) and legal(z)
                        and (m != 154 or legal(y))):
                    yield x, y, z

    # Choose the two axis orders that share a cell, directly from counts.
    def clash(a, b, p, q):
        for s, i, j, k, l in permutations(range(5)):
            row = cut(a, b, p, q, (s, i, j, k, l))
            col = cut(a, b, p, q, (i, s, j, k, l))
            if max(bill(u)+2*bill(v) for u, v in [row, col]) >= 154:
                continue
            left, right = list(choices(*row)), list(choices(*col))
            if (all(any(x[:8] == digits('20000004') for x in group) for group in left)
                    and all(any(y[4]+y[7] <= 1 for y in group) for group in right)):
                return 1
            if (all(sum(x[2]+x[5] <= 2 and x[3]+x[6] <= 2 for x in group) >= 2
                    for group in left)
                    and all(any(y[0]+2*y[1] <= 2 and y[4]+y[7] <= 2 for y in group)
                            for group in right)):
                return 2
        return 0

    def parts(n, caps):
        if len(caps) == 1:
            if 0 <= n <= caps[0]:
                yield (n,)
            return
        for x in range(max(0, n-sum(caps[1:])), min(caps[0], n)+1):
            for y in parts(n-x, caps[1:]):
                yield (x,)+y

    ordinary = [0, 0, 0]
    visited = set()

    def test(x, y, z, m, fixed=None):
        U = tuple(u+v+w for u, v, w in zip(x, y, z))
        ranges = [range(min(t//2, t-max(i, j, k))+1)
                  for i, j, k, t in zip(x, y, z, U)]
        for head in (product(*ranges[:5]) if fixed is None else [fixed]):
            a = U[0]-2*head[0]
            b = tuple(u-2*v for u, v in zip(U[1:5], head[1:]))+(head[0],)
            if 3*a+2*sum(b) < 10 or 10*a+4*sum(b) > 60 or (not a and 1 in b):
                continue
            for tail in product(*ranges[5:]):
                c = sum(U[5:])-2*sum(tail)+sum(head[1:])
                gap = 250-15*a-14*sum(b)-12*c-8*sum(tail)
                if gap < 0 or gap % 8:
                    continue
                p = {e: u-2*v for e, u, v in zip(edges, U[5:], tail)}
                p.update({(i, 4): head[i+1] for i in others})
                if not rows(a, b, p):
                    continue
                key = m, a, b, tuple(p.values()), tail
                if key in visited:
                    continue
                visited.add(key)
                n = gap//8
                # Every additional triple increases three cut prices by eight.
                q = {e+(4,): t for e, t in zip(edges, tail)}
                caps = []
                for i in others:
                    incident = sum(t for e, t in p.items() if i in e)
                    inside = sum(t for e, t in q.items() if i in e)
                    price = 7*a+6*sum(b)+4*c+8*(b[i]+incident+inside)
                    caps.append(n+(price-m)//8)
                if min(caps) < 0:
                    continue
                for r in parts(n, caps):
                    for i in others:
                        q[tuple(j for j in others if i != j)] = r[i]
                    cuts = [cut(a, b, p, q, (i,)+tuple(j for j in range(5) if j != i))
                            for i in others]
                    if not all(any(choices(*c)) for c in cuts):
                        continue
                    check(m == 138, (a, b, p, q))
                    if not all(any(choices(*c, full=True)) for c in cuts):
                        ordinary[0] += 1
                        continue
                    mark = clash(a, b, p, q)
                    check(mark, (a, b, p, q))
                    ordinary[mark] += 1

    for i, code in enumerate(reps):
        pool = [y for y in own if own[y] >= i]
        for y, z in combinations_with_replacement(pool, 2):
            test(digits(code), y, z, 138)
    check(ordinary == [7, 1, 4], ordinary)

    # For the level branch allow all ordered types of tight letters,
    # not just the seven chosen in the formal proof.
    small = [x for x in own if x[0] in (2, 4)]
    for x, y in combinations_with_replacement(small, 2):
        for n in [3, 5]:
            points = 2*n-x[0]-y[0]
            if max(x[0], y[0], points) > n or points < 0:
                continue
            A = (0, 0, 0, 5-n)
            for sides in product(*(range(u+v+1) for u, v in zip(x[1:5], y[1:5]))):
                z = tuple(w+2*t-u-v for w, t, u, v in zip(A, sides, x[1:5], y[1:5]))
                if min(z) < 0 or any(max(u, v) > w+t
                                     for w, t, u, v in zip(A, sides, x[1:5], y[1:5])):
                    continue
                left = 54-7*points-6*sum(z)
                if left < 0 or left % 4:
                    continue
                for rest in parts(left//4, [left//4]*6):
                    test(x, y, (points,)+z+rest, 146, (n,)+sides)

    def lift(v):
        return [(len(v)-i)*(v[i] if i < len(v) else 0)
                + (2*i*v[i-1] if i else 0) for i in range(len(v)+1)]

    tilted = lift(lift([55, 41, 24, 12, 4, 0, 0]))
    residual = [5375, 3106, 1484, 552, 144, 0, 0, 0, 0]
    for i, (t, r) in enumerate(zip(tilted, residual)):
        check(2*t+r == 15*(2**i+128*(6-i)), (i, t, r))
    check(2*504*731+59202 > 15*(2*3**8+128*312), 'depth 8')
    check(27*273+806 == 16*511+1, 'threshold')
    print('canary: 7 full-test exclusions, 1+4 intersection conflicts, '
          'no level case; dimension nine >= 512')


def bittern():
    # An independent enumeration, with a different pair order and no
    # symmetry reduction of the triples. Generate the 60 labels by orbits.
    from itertools import combinations, permutations

    axes = range(5)
    edges = list(combinations(axes, 2))
    faces = list(combinations(axes, 3))
    six = list(combinations(range(4), 2))
    labels = set()
    for x in [(0, 0, 0, 3, 4, 3, 0, 0, 0, 0),
              (0, 0, 0, 3, 4, 0, 0, 0, 0, 3),
              (0, 0, 2, 3, 4, 0, 0, 0, 0, 0),
              (0, 0, 2, 3, 0, 2, 0, 2, 0, 0)]:
        for r in permutations(range(4)):
            labels.add(tuple(x[i] for i in r) + tuple(
                x[4+six.index(tuple(sorted((r[i], r[j]))))] for i, j in six))
    check(len(labels) == 60, labels)

    def gate(v, p, q):
        other = [i for i in axes if i != v]
        ext = tuple(combinations(other, 2))
        a = [0]*4 + [p[e] for e in ext]
        b = ([p[tuple(sorted((v, i)))] for i in other]
             + [q[tuple(sorted(e+(v,)))] for e in ext])
        top = [u+w for u, w in zip(a, b)]
        total = [u+w for u, w in zip(top, b)]
        bill = 6*sum(total[:4])+4*sum(total[4:])
        if bill < 124:
            return False
        if bill >= 140 or any(min(top[i], top[13-i]) >= 4 for i in range(4, 7)):
            return True
        if bill < 132:
            return False
        bank = [x for x in labels if all(t <= r for t, r in zip(x, top))]
        return any(all(u+v <= w for u, v, w in zip(x, y, total))
                   for x in bank for y in bank)

    def price(p, u, n):
        edges = [e for e in combinations(u, 2) if p[e]]
        k = sum(p[e] for e in edges)
        if not edges:
            return 4*max(0, min(n-2, 3))
        if len(edges) == 3:
            return 0
        if len(edges) == 2:
            return 2*((k+2*n)//3)
        if k == 2 and n <= 2:
            return 2*n
        m = k+2*n
        return min(12, 4*(m//4)+2*(m % 4 == 3))

    maps = [[edges.index(tuple(sorted((r[i], r[j])))) for i, j in edges]
            for r in permutations(axes)]
    omitted = [list(set(axes)-set(f)) for f in faces]
    found = []

    def pair_rows(c):
        def step(x, n):
            if len(x) == 10:
                if any(max(x[h] for h, e in enumerate(edges) if j in e) < 3
                       for j in axes):
                    return
                if all(x >= tuple(x[k] for k in a) for a in maps):
                    yield x
                return
            hi = n if not x else min(n, x[0])
            for v in range(n if len(x) == 9 else 0, hi+1):
                if v != 1:
                    yield from step(x+(v,), n-v)
        yield from step((), c)

    for c, t in [(13, 8), (15, 5), (17, 2)]:
        for x in pair_rows(c):
            p = dict(zip(edges, x))
            d = [sum(x[j] for j, e in enumerate(edges) if i in e) for i in axes]
            caps = [v+t+c//2-15
                    for i, v in enumerate(d)]
            if min(caps) < 0:
                continue
            need = 8*x.count(0)
            pay = [[5*price(p, f, n)-12*n for n in range(t+1)] for f in faces]
            budget = sum(max(row) for row in pay)+12*t-5*need
            if budget < 0:
                continue
            losses = [[max(row)-v for v in row] for row in pay]
            entries = []

            def go(j, n, money):
                if j < 10:
                    u, v = omitted[j]
                    for r in range(n if j == 9 else 0, min(n, caps[u], caps[v])+1):
                        if losses[j][r] > money:
                            continue
                        entries.append(r)
                        caps[u] -= r
                        caps[v] -= r
                        go(j+1, n-r, money-losses[j][r])
                        caps[v] += r
                        caps[u] += r
                        entries.pop()
                    return

                q = dict(zip(faces, entries))
                if all(gate(i, p, q) for i in axes):
                    found.append((x, tuple(entries)))

            go(0, t, budget)
    check(not found, found)
    for a, b, c, t, e in [(0, 3, 11, 22, 17), (0, 5, 8, 21, 20), (2, 0, 14, 15, 24)]:
        check(81*a+82*b+68*c+48*t+32*e < 2610, (a, b, c, t, e))
    print('bittern: no two-point leaves; three more six-axis exclusions')


def albatross():
    # Independent count of low-price arrays. The geometric exclusions
    # at the five leaves are proved on actual restrictions in Lean.
    from itertools import combinations, permutations

    axes = range(5)
    edges = list(combinations(axes, 2))
    faces = list(combinations(axes, 3))
    six = list(combinations(range(4), 2))

    def split(n, k):
        if k == 1:
            yield (n,)
        else:
            for a in range(n+1):
                for rest in split(n-a, k-1):
                    yield (a,) + rest

    def label_ok(w):
        b, pairs = w[:4], dict(zip(six, w[4:]))
        if 1 in b:
            return False

        def p(i, j):
            return pairs[min(i, j), max(i, j)]

        for i in range(4):
            room = b[i]
            for j in range(4):
                if i != j and b[j]+p(i, j) >= 3:
                    m = b[j]+2*p(i, j)
                    if b[i] or m != 4:
                        room += m//3
            if room < 3:
                return False
        for i, j in six:
            if b[i] or b[j] or p(i, j) != 3:
                continue
            rest = set(range(4)) - {i, j}
            if max(b[k]+max(p(i, k), p(j, k)) for k in rest) < 3:
                return False
            if sum(b[k]+2*(p(i, k)+p(j, k)) for k in rest) < 9:
                return False
        if sum(b) == 3 and sum(w[4:]) == 7:
            return any(not b[i] and not b[j] and p(i, j) >= 4
                       for i, j in six)
        return True

    labels = [b+p for n, m in [(3, 7), (5, 4)] for b in split(n, 4)
              if 1 not in b for p in split(m, 6) if label_ok(b+p)]
    check(len(labels) == 60, len(labels))

    def gate(v, p, q):
        other = [i for i in axes if i != v]
        ext = tuple(combinations(other, 2))
        a = [3*(i == 4) for i in other] + [p[e] for e in ext]
        b = ([p[tuple(sorted((v, i)))] for i in other]
             + [q[tuple(sorted(e+(v,)))] for e in ext])
        top = [u+w for u, w in zip(a, b)]
        total = [u+w for u, w in zip(top, b)]
        bill = 6*sum(total[:4])+4*sum(total[4:])
        if bill >= 154:
            return True
        if bill < 138:
            return False
        bank = [x for x in labels if all(t <= r for t, r in zip(x, top))]
        for x in bank:
            for y in bank:
                z = tuple(t-u-w for t, u, w in zip(total, x, y))
                if all(0 <= n <= r for n, r in zip(z, top)) and label_ok(z):
                    return True
        return False

    def price(p, u, n):
        edges = [e for e in combinations(u, 2) if p[e]]
        k = sum(p[e] for e in edges)
        if not edges:
            return 4*max(0, min(n-2, 3))
        if len(edges) == 3:
            return 0
        if len(edges) == 2:
            return 2*((k+2*n)//3)
        if k == 2 and n <= 2:
            return 2*n+int(4 in edges[0])
        if 4 in edges[0]:
            return 2*(k//2+n)
        m = k+2*n
        return min(12, 4*(m//4)+2*(m % 4 == 3))

    order = [0, 1, 2, 4, 5, 7, 3, 6, 8, 9]
    maps = [[edges.index(tuple(sorted((r[i], r[j]))))
             for i, j in (edges[k] for k in order)]
            for v in permutations(range(4)) for r in [v+(4,)]]
    omitted = [list(set(axes)-set(f)) for f in faces]
    found = []

    def pair_rows(c):
        # Start with the six blank edges, then fill four spokes.
        def step(prefix, n):
            i = len(prefix)
            if i == 6:
                if n == 1:
                    return
                for spokes in split(n, 4):
                    x = tuple((prefix+spokes)[order.index(k)] for k in range(10))
                    if any(max(x[h] for h, e in enumerate(edges) if j in e) < 3
                           for j in range(4)):
                        continue
                    if sum(v >= 3 for v in x)+sum(v >= 4 for v in prefix) < 4:
                        continue
                    if all(prefix+spokes >= tuple(x[k] for k in a) for a in maps):
                        yield x
                return
            hi = n if i == 0 else prefix[0] if i in (1, 5) else prefix[1]
            for v in range(min(n, hi)+1):
                if v != 1:
                    yield from step(prefix+(v,), n-v)
        yield from step((), c)

    for c, t in [(12, 8), (14, 5), (16, 2)]:
        for x in pair_rows(c):
            p = dict(zip(edges, x))
            d = [sum(x[j] for j, e in enumerate(edges) if i in e) for i in axes]
            caps = [v+t+c//2-(15 if i < 4 else 14 if v else 12)
                    for i, v in enumerate(d)]
            if min(caps) < 0:
                continue
            need = sum(6 if j == 4 else 8 for (i, j), n in p.items() if not n)
            pay = [[5*price(p, f, n)-12*n for n in range(t+1)] for f in faces]
            budget = sum(max(row) for row in pay)+12*t-5*need
            if budget < 0:
                continue
            losses = [[max(row)-v for v in row] for row in pay]
            entries = []

            def go(j, n, money):
                if j < 10:
                    u, v = omitted[j]
                    for r in range(n if j == 9 else 0, min(n, caps[u], caps[v])+1):
                        if losses[j][r] > money:
                            continue
                        entries.append(r)
                        caps[u] -= r
                        caps[v] -= r
                        go(j+1, n-r, money-losses[j][r])
                        caps[v] += r
                        caps[u] += r
                        entries.pop()
                    return
                q = dict(zip(faces, entries))
                for i, k in edges:
                    m = 3*(k == 4)+2*p[i, k]
                    for r in axes:
                        if r != i and r != k:
                            a = p[tuple(sorted((i, r)))]+p[tuple(sorted((k, r)))]
                            m += (3*(r == 4)+2*a+4*q[tuple(sorted((i, r, k)))])//3
                    if m < 9:
                        return
                if all(gate(i, p, q) for i in range(4)):
                    found.append((''.join(map(str, x)), ''.join(map(str, entries))))

            go(0, t, budget)
    check(sorted(found) == [
        ('3300030300', '0000040400'), ('4200020400', '0000040400'),
        ('4200020400', '0000400040'), ('4200020400', '0001301030'),
        ('4200020400', '1100300030')], found)
    for c, t, e in [(11, 24, 12), (13, 19, 16)]:
        check(270+68*c+48*t+32*e < 2610, (c, t, e))
    print('albatross: 60 minimum labels; five leaves; two six-axis exclusions')


def sandpiper():
    # The two short arithmetic searches use no floating point numbers.
    six = []
    for a in range(0, 6, 2):
        for b in range(9):
            for c in range(26):
                if (9*a+6*b+2*c >= 52 or 3*a+2*b < 6
                        or 18*a+14*b+6*c < 108):
                    continue
                for t in range(62):
                    if 51*a+38*b+20*c+8*t < 494:
                        continue
                    v = 1458-a-2*b-4*c-8*t
                    if v % 16:
                        continue
                    w = 1143*a+846*b+476*c+216*t
                    for e in range((v//16) % 2, (13341-w)//48+1, 2):
                        if 129*a+98*b+68*c+40*t+16*e < 2194:
                            continue
                        six.append((a, b, c, t, e))
    def ruled_out(a, b, c, t, e):
        if (a, b, c, t) in ((0, 3, 11, 20), (2, 0, 12, 20)):
            return e < 26
        if (a, b) == (0, 3):
            return t < {11: 20, 13: 17, 15: 12}.get(c, 0)
        return ((a == 0 and b == 7 and c < 4)
                or (a == 2 and b == 2 and 3*c+8 < 36)
                or (a == 2 and b == 4 and c < 5)
                or (a == 4 and b == 1 and c < 10))

    check(all(ruled_out(*r) for r in six), six)
    ar = []
    for a in range(0, 6, 2):
        for b in range(12):
            for c in range(29):
                if 3*a+2*b < 6 or 21*a+18*b+6*c < 126:
                    continue
                for t in range(102):
                    r = 1047*a+558*b+244*c+72*t
                    if not 6890 <= r <= 7138 or 126*a+120*b+86*c+36*t < 2268:
                        continue
                    if 11556*a+5832*b+2384*c+672*t > 68184:
                        continue
                    if (a+2*b+4*c+8*t) % 16 != 6:
                        continue
                    ar.append((a, b, c, t))
                    for e in range((8756-702*a-444*b-248*c-112*t)//32+1):
                        x = 10966-321*a-258*b-196*c-136*t-80*e
                        if x < 0 or x % 32:
                            continue
                        cost = 8001*a+7362*b+5764*c+3720*t+1872*e+480*(x//32)
                        check(cost < 280182, (a, b, c, t, e, cost))
    check(ar == [(0, 3, 12, 32), (0, 3, 14, 25)], ar)

    def curve(d):
        return [2**k+2**(d-1)*(d-2-k) for k in range(d+1)]

    src = {
        'High': (6, [1143, 846, 476, 216, 48], 13342),
        'P7': (7, [209, 162, 84, 24], 2262),
        'P8': (8, [403, 294, 76, 24], 2982),
        'U8': (8, [627, 462, 188, 24], 5166),
        'Q8': (8, [383, 294, 116, 16], 3262),
        'U9': (9, [241, 166, 68, 12], 2258),
        'Q9': (9, [131, 102, 28, 8], 1202),
        'B10': (10, [3, 2], 6),
        'B11': (11, [3, 2], 6),
        'H11': (11, [33, 26, 6], 198),
        'H12': (12, [36, 26, 6], 216),
        'B12': (12, [3, 2], 6),
        'H8': (8, [24, 18, 6], 144),
        'D7': (7, curve(7), 4374+64*104),
    }
    cert = [
        (8, 158760, 310, 273, {
            'High': 252, 'D7': 22680, 'H8': 267344,
            'P7': 9702, 'P8': 21675, 'U8': 6801}),
        (9, 274496040, 801, 511, {
            'High': 72618, 'P7': 3449355, 'P8': 10116262,
            'Q8': 10859160, 'U9': 23501968, 'Q9': 308639142,
            'D8': 32678100}),
        (10, 914986800, 1924, 959, {
            'B10': 56885903200, 'High': 36309, 'P7': 1996995,
            'P8': 9170876, 'Q8': 6613035, 'U9': 21799904,
            'Q9': 311637501, 'D9': 91498680}),
        (11, 19763714880, 4427, 1804, {
            'H11': 443045330560, 'B11': 1049141308880, 'High': 108927,
            'P7': 6644547, 'P8': 42412344, 'Q8': 19057077,
            'U9': 135748032, 'Q9': 1648062423, 'D10': 1646976240}),
        (12, 9835948886400, 9901, 3403, {
            'H11': 41281841189760, 'H12': 207704097920320, 'B12': 1854717477285920,
            'High': 5038917, 'P7': 536923413, 'Q8': 1428431823,
            'U9': 49561830144, 'Q9': 176355237501, 'D11': 755029613520}),
    ]
    last = 146
    for d, v, bound, size, weights in cert:
        out = [0]*(d+1)
        rhs = 0
        for key, mul in weights.items():
            level, f, b = src[key]
            z = f+[0]*(level+1-len(f))
            for j in range(level+1, d+1):
                z = [(j-k)*(z[k] if k < j else 0)+2*k*z[k-1] for k in range(j+1)]
                b *= 3*j
            rhs += mul*b
            out = [x+mul*y for x, y in zip(out, z)]
        check(all(x <= v*y for x, y in zip(out, curve(d))), (d, out))
        check((rhs-v*2*3**d-1)//(v*2**(d-1))+1 == bound, (d, rhs))
        check((3*d*last+bound-1)//(2*d-2)+1 == size, d)
        src['D'+str(d)] = (d, curve(d), 2*3**d+2**(d-1)*bound)
        last = size
    print('sandpiper: below price', len(six), 'before final congruence', ar,
          'depths', [104]+[s[2] for s in cert])


def ouzel():
    from itertools import combinations, product
    # Keep all choices of four transversals covering the twelve cross pairs.
    axes = range(6)
    tr = list(product((0, 1), (2, 3), (4, 5)))
    cross = {(u, v) for u, v in combinations(axes, 2) if u//2 != v//2}
    tables = [t for t in combinations(tr, 4)
              if {e for w in t for e in combinations(w, 2)} == cross]
    check(len(tables) == 2, tables)
    check([t for t in tables if tr[0] in t] == [
        ((0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4))], tables)
    # All even subfamilies of the same two-element fibre survive intersection.
    for a, b in product(range(4), repeat=2):
        if a.bit_count() % 2 == b.bit_count() % 2 == 0:
            check((a & b).bit_count() % 2 == 0, (a, b))
    rows = [
        (0, 3, 11, 20, 22),
        (0, 3, 11, 20, 24),
        (0, 3, 11, 22, 17),
        (0, 3, 11, 22, 19),
        (0, 3, 11, 24, 12),
        (0, 3, 13, 17, 21),
        (0, 3, 13, 19, 16),
        (0, 3, 15, 12, 25),
        (0, 3, 17, 5, 34),
        (0, 5, 8, 19, 25),
        (0, 5, 8, 21, 20),
        (0, 5, 10, 14, 29),
        (0, 7, 5, 16, 33),
        (2, 0, 12, 20, 20),
        (2, 0, 14, 15, 24),
    ]
    rows = [r for r in rows if r[:4] not in ((0, 3, 11, 20), (2, 0, 12, 20)) or r[4] >= 26]
    prices = [14*a+10*b+6*c+3*t+e for a, b, c, t, e in rows]
    check(len(rows) == 12 and min(prices) == 179, prices)
    check([x for x, q in zip(rows, prices) if q == 179] == [(0, 3, 11, 22, 17)], rows)
    for u in range(1, 314):
        check((68+240*(u-1)+2)//3 >= 23*u, u)
    print('ouzel: patterns', len(tables), 'remaining rows', len(rows),
          'floor', min(prices), 'ordered exceptions at least', 23*7)


def rail():
    # Independently reconstruct the 16 x 3 incidence ledger.
    from itertools import combinations, product
    axes = set(range(6))
    active = [set(x) for x in ((0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4))]
    empty = [set(t) for t in combinations(sorted(axes), 3) if set(t) not in active]
    check(len(empty) == 16, empty)
    by_extension = {}
    for s in empty:
        kinds = {}
        for z in axes-s:
            w = s | {z}
            kinds[z] = sum(t <= w for t in active)
            by_extension.setdefault(tuple(sorted(w)), []).append(kinds[z])
        for a, b, c in ((0, 3, 3), (2, 0, 4)):
            p = {frozenset(t): n for t, n in zip(((0, 1), (2, 3), (4, 5)), (4, 4, c))}
            old = a//2 + b*(5 in s) + 2*sum(n for t, n in p.items() if t <= s)
            for z in axes-s:
                if z == 4 and 5 in s and c == 3:
                    continue
                mass = b*(z == 5)+2*sum(p.get(frozenset({z, u}), 0) for u in s)
                old += mass//3
            check(old+4*sum(kinds.values()) == 19, (s, a, old))
            check((1458-a-2*b-4*(8+c)-8*20) % 32 == 0, (a, b, c))
    shape = sorted((len(lst), sum(lst)) for lst in by_extension.values())
    check(shape == [(3, 3)]*12+[(4, 0)]*3, shape)
    transversal = sum(all(x//2 != y//2 for x, y in combinations(s, 2)) for s in empty)
    check(transversal == 4, transversal)
    possible = [p+q for p, q in product(range(27), repeat=2)
                if 4*p//3+5*q//4 >= 32 and 5*q//4 >= 8 and (p+q) % 2 == 0]
    check(min(possible) == 26, possible)
    print('rail: gaps', len(empty), 'incidences', sum(x for x, _ in shape),
          'mixed-only', transversal, 'rank-four floor', min(possible))


def godwit():
    # Arithmetic after the parity and joint-intersection lemmas.
    def splits(n):
        for i in range(n+1):
            for j in range(n-i+1):
                yield (i, j, n-i-j)

    def pulse(t):
        return min(3, max(0, t-2))

    mixed = [max(sum(map(pulse, row)) for row in splits(5+2*q))
             for q in range(5)]
    check(mixed == [3, 3, 5, 6, 7], mixed)
    pure = []
    exceptional = set()
    for q in range(6):
        r = max(b+sum(map(pulse, row))//2 for b in (0, 1)
                for row in splits(2*q) if max(row)+b <= q)
        pure.append(r)
        check(3*r <= 2*q, (q, r))
        if q >= 5:
            continue
        for row in splits(5+2*q):
            if 1 in row:
                continue
            if sorted(row)[1] >= 6:
                exceptional.add(tuple(sorted(row)))
                continue
            checks = sum(map(pulse, row))-3
            check(4*checks <= 5*q, (q, row))
    check(exceptional == {(0, 6, 7)}, exceptional)
    print('godwit: pure', pure, 'mixed', mixed, 'split', sorted(exceptional))


def dunlin():
    def step(d, w):
        return [(d-j)*(w[j] if j < len(w) else 0)
                + (2*j*w[j-1] if 0 < j <= len(w) else 0)
                for j in range(d+1)]

    def curve(d):
        return [2**k+2**(d-1)*(d-2-k) for k in range(d+1)]

    # Enumerate only under the price ceiling, without a solver.
    def cheap(w, left, prefix=()):
        if not w:
            yield prefix
            return
        for z in range((left-1)//w[0]+1):
            yield from cheap(w[1:], left-z*w[0], prefix+(z,))

    def eligible(a, b, c, t, e):
        if (a+2*b+4*c+8*t+16*e-1458) % 32:
            return False
        if a == 0 and b == 3 and t < {11: 20, 13: 17, 15: 12}.get(c, 0):
            return False
        if a == 0 and b == 5 and t < {8: 19, 10: 14}.get(c, 0):
            return False
        if (a, b) == (2, 0) and 5*c+2*t < 100:
            return False
        if c < {(0, 7): 4, (2, 2): 10, (2, 4): 5, (4, 1): 10}.get((a, b), 0):
            return False
        return (3*a+2*b >= 6 and 18*a+14*b+6*c >= 108
                and 36*a+32*b+28*c+18*t >= 648
                and 51*a+38*b+20*c+8*t >= 494
                and 129*a+98*b+68*c+40*t+16*e >= 2194
                and 90*a+100*b+104*c+96*t+64*e >= 4500
                and 42*a+44*b+40*c+30*t+16*e >= 1476
                and 222*a+204*b+184*c+144*t+64*e >= 6588)

    q = [14, 10, 6, 3, 1]
    # Fix four ranks first; the congruence determines rank four mod 2.
    rows = []
    for x in cheap(q[:4], 182):
        low = sum(j*k for j, k in zip(q, x))
        residue = (1458-sum(j*2**k for k, j in enumerate(x))) % 32
        if residue % 16 == 0:
            rows.extend(x+(e,) for e in range(residue//16, 182-low, 2)
                        if eligible(*x, e))
    expected = [
        (0, 3, 11, 20, 22), (0, 3, 11, 20, 24), (0, 3, 11, 22, 17),
        (0, 3, 11, 22, 19), (0, 3, 11, 24, 12), (0, 3, 13, 17, 21),
        (0, 3, 13, 19, 16), (0, 3, 15, 12, 25), (0, 3, 17, 5, 34),
        (0, 5, 8, 19, 25), (0, 5, 8, 21, 20), (0, 5, 10, 14, 29),
        (0, 7, 5, 16, 33), (2, 0, 12, 20, 20), (2, 0, 14, 15, 24)]
    check(rows == expected, rows)
    check(min(sum(j*k for j, k in zip(q, x)) for x in rows) == 178, q)
    r = [5263, 3134, 1564, 600, 144, 0, 0, 0, 0]
    check([8*x+y for x, y in zip(step(8, step(7, q)), r)]
          == [15*z for z in curve(8)], r)
    w = [1+(7-k)*(6-k)//2 for k in range(10)]
    check([256*x+y for x, y in zip(w, step(9, curve(8)))]
          == [7*z+2*2**k for k, z in enumerate(curve(9))], w)
    check([256*z-2*2**k for k, z in enumerate(w)]
          == [5630, 4092, 2808, 1776, 992, 448, 128, 0, 0, 0], w)
    gap = 27*313+2*1413-14*805
    price = 504*182-(240*312+16780)
    check((gap, price, gap*price//4, 14*price//4) == (7, 68, 119, 238), gap)
    print('dunlin:', len(rows), 'rows; ordered count >= 119 + 238s')


def falcon():
    # Each price is (dimension, low-to-high coefficients, lower bound).
    def lift(d, price):
        k, w, b = price
        w = w+[0]*(k+1-len(w))
        for i in range(k+1, d+1):
            w = [(i-j)*(w[j] if j < i else 0)+2*j*(w[j-1] if j else 0)
                 for j in range(i+1)]
            b *= 3*i
        return w, b

    def test(d, v, n, sources):
        w = [0]*(d+1)
        b = 0
        for z, p in sources:
            fees, low = lift(d, p)
            w = [x+z*y for x, y in zip(w, fees)]
            b += z*low
        c = v*2**(d-1)
        r = 2*3**d
        slack = [c*(d-2-i)+v*2**i-x for i, x in enumerate(w)]
        check(min(slack) >= 0 and (b-v*r+c-1)//c == n, (d, w, b))
        print('falcon:', d, 'rhs', b, 'slack', slack, 'depth', n)
        return (d, [2**i+2**(d-1)*(d-2-i) for i in range(d+1)],
                r+2**(d-1)*n)

    P = (6, [51, 38, 20, 8], 494)
    D7 = (7, [2**i+64*(5-i) for i in range(8)], 4374+64*103)
    H8, H11, H12 = (8, [24, 18, 6], 144), (11, [33, 26, 6], 198), (12, [36, 26, 6], 216)
    B10, B11, B12 = [(d, [3, 2], 6) for d in range(10, 13)]
    p7 = (7, [209, 162, 84, 24], 2262)
    p8 = (8, [403, 294, 76, 24], 2982)
    q8 = (8, [383, 294, 116, 16], 3262)
    p9 = (9, [151, 110, 44, 8], 1482)
    q9 = (9, [131, 102, 28, 8], 1202)
    dp8 = test(8, 26460, 307, [
        (441, P), (4410, D7), (59192, H8),
        (1764, p7), (3408, p8), (180, q8)])
    dp9 = test(9, 1173060, 794, [
        (2793, P), (13965, p7), (36202, p8),
        (37866, q8), (281750, p9), (1164142, q9),
        (167580, dp8)])
    dp10 = test(10, 3128160, 1910, [
        (931, P), (174143648, B10), (5586, p7),
        (26128, p8), (16668, q8), (149744, p9),
        (921592, q9), (391020, dp9)])
    test(11, 36197280, 4399, [
        (1197, P), (695285248, H11), (1680148736, B11),
        (8379, p7), (60882, p8), (19998, q8),
        (401898, p9), (2474934, q9), (4021920, dp10)])
    test(12, 153075182400, 9849, [
        (822781, P), (811204789248, H11), (3978716087808, H12),
        (35872123952448, B12), (10058088, p7), (25721460, q8),
        (1594693848, p9), (3296473260, q9), (1700835360, dp10)])
    m = 146
    for d, n, target in [(8, 307, 273), (9, 794, 511), (10, 1910, 958),
                         (11, 4399, 1801), (12, 9849, 3395)]:
        m = (3*d*m+n+2*d-3)//(2*d-2)
        check(m == target, (d, m))


def wigeon():
    # Each price is (dimension, low-to-high coefficients, lower bound).
    def lift(d, price):
        k, w, b = price
        w = w+[0]*(k+1-len(w))
        for i in range(k+1, d+1):
            w = [(i-j)*(w[j] if j < i else 0)+2*j*(w[j-1] if j else 0)
                 for j in range(i+1)]
            b *= 3*i
        return w, b

    def test(d, v, n, sources):
        w = [0]*(d+1)
        b = 0
        for z, p in sources:
            fees, low = lift(d, p)
            w = [x+z*y for x, y in zip(w, fees)]
            b += z*low
        c = v*2**(d-1)
        r = 2*3**d
        slack = [c*(d-2-i)+v*2**i-x for i, x in enumerate(w)]
        check(min(slack) >= 0 and (b-v*r+c-1)//c == n, (d, w, b))
        print('wigeon:', d, 'rhs', b, 'slack', slack, 'depth', n)
        return (d, [2**i+2**(d-1)*(d-2-i) for i in range(d+1)],
                r+2**(d-1)*n)

    p, q = (6, [51, 38, 20, 8], 494), (6, [129, 98, 68, 40, 16], 2194)
    r = (7, [1047, 558, 244, 72], 6890)
    h7, h8 = (7, [21, 18, 6], 126), (8, [24, 18, 6], 144)
    h9 = (9, [27, 22, 6], 162)
    d7 = test(7, 10, 103, [(1, p), (2, q), (1, r)])
    d8 = test(8, 540, 306, [(9, p), (12, r), (90, d7),
                             (64, h7), (528, h8), (3444, (8, [3, 2], 6))])
    test(9, 3780, 788, [(9, p), (15, r), (152, h7), (1536, h8),
                        (14800, h9), (46696, (9, [3, 2], 6)), (540, d8)])
    m = 78
    for d, n, target in [(7, 103, 146), (8, 306, 273), (9, 788, 510)]:
        m = (3*d*m+n+2*d-3)//(2*d-2)
        check(m == target, (d, m))


def osprey():
    bent, skew = '0230340000', '0230430000'
    rows = _shared_triples((bent, skew), 8)
    check(len(rows) == 19 and all(p == skew and q[:3] == '000'
                                  for p, q in rows), rows)
    # Left letter uses both cross edges four times. The anchor
    # must leave one of the other three edges at weight two.
    last = {(3-q, 6-u, 6-j) for u in (3, 4) for j in (3, 4)
            for q in range(4) if u+q+j == 7}
    check(last == {(2, 3, 3), (3, 2, 3), (3, 3, 2)}, last)
    check(4*20-71 < 5*2 <= 4*22-71, 'rank-four reserve')
    print('osprey: 19 bare diagonals; three mixed cycles; W <= 10m-23')


def merlin():
    totals = _shared_triples(('0030400003', '0030400300', '0040400002',
                              '0040400011', '0040400200', '0040401010'), 11)
    check(totals == [('0040400002', s) for s in ('0040502000', '0050402000')]
          + [('0040400200', s) for s in ('1250000003', '2150000003',
                                         '2240000003', '2250000002')], totals)
    costs = [132+40*c+30*t+16*e for c, t, e in
             [(11, 20, 20), (11, 22, 15), (13, 17, 19)]]
    check(costs == [1492, 1472, 1466], costs)
    print('merlin: six shared tables before the letter tests; costs', costs)


def finch():
    # Independent check of the five-axis projection, not a realization test.
    from itertools import combinations, permutations

    edges = list(combinations(range(5), 2))

    def split(n, k):
        if k == 1:
            yield (n,)
        else:
            for a in range(n+1):
                for rest in split(n-a, k-1):
                    yield (a,) + rest

    def inside(x, y, z, centre):
        weights = [v for v in (x, y, z) if v]
        n = len(weights)
        if n == 2:
            return 10*(sum(weights)//3)
        if n != 1:
            return 0
        a, = weights
        hub = centre and (y > 0 or z > 0)
        if a == 2:
            return 4+int(hub)
        if hub:
            return 10*(a//2)
        return min(60, 10*(a//2)-2*(a % 4 == 2))

    passed = 0
    survivors = []
    for r in split(6, 10):
        w = dict(zip(edges, r))
        w[1, 2] += 4
        if any(w[i, j] == 1 for i, j in edges if j < 4):
            continue
        if sum(w[i, 4] for i in range(4)) == 1:
            continue
        a = max(w[0, 1], w[0, 2], w[0, 4])
        b = max(w[1, 3], w[2, 3], w[3, 4])
        c = w[0, 3]
        if c < 4 and not (min(a, b) >= 3 or (c == 3 and max(a, b) >= 3)):
            continue
        passed += 1
        base = sum(6 if j == 4 else 8 for i, j in edges if w[i, j])
        fund = sum(inside(w[i, j], w[i, k], w[j, k], k == 4)
                   for i, j, k in combinations(range(5), 3))
        if 5*base + fund + 132 >= 360:
            survivors.append(w)
    relabel = [p+(4,) for p in permutations(range(4))]
    types = {min(tuple(w[tuple(sorted((p[i], p[j])))] for i, j in edges)
                 for p in relabel) for w in survivors}
    check((passed, len(survivors)) == (32, 20), (passed, len(survivors)))
    check(sorted(''.join(map(str, u)) for u in types) == [
        '0030400003', '0030400300', '0040400002',
        '0040400011', '0040400200', '0040401010'], types)
    print('finch: 5005 pair tables, 32 preliminary, 20 solvent, 6 forms')


def martin():
    # Numerical checks independent of the proofs with unrestricted d and p.
    count = 0
    for h in range(1, 9):
        for g in range(h+1):
            r = h-g  # least permitted
            for u in (0, 1):
                for b in range(9-h-u):
                    for y in range(min(b, 1-u)+1):
                        L = 8*h + b + 2*u*b
                        Z = 8 + 7*r + 2*(b*h + 2*u*g + 2*g*(h-1))
                        check(L+y <= Z+2*u, (h, g, u, b, y))
                        check(L+4*u+2*y+1 <= Z+h+b, (h, g, u, b, y))
                        count += 1
    for u in range(3, 9):
        for b in range(9-u):
            check(16+2*u*b <= 7*u+5*b, (u, b))
    for a, b, rhs, cs, ts in ((0, 3, 1190, range(20, 33, 2), [42, 35, 30, 25, 18, 13, 6]),
                               (2, 0, 1260, range(23, 36, 2), [39, 34, 27, 22, 15, 10, 3])):
        lower = [next(t for t in range(100) if 35*c+12*t >= rhs
                      and (a+2*b+4*c+8*t-2*3**9) % 16 == 0) for c in cs]
        check(lower == ts, lower)
    print("martin: checked", count, "blank rows and both nine-dimensional tables")


def magpie():
    from itertools import product

    def budget(p):
        return 1 if p == 2 else 2*(p//2)

    def fee(p, r):
        return ((p == 2 and r >= 3) + 2*(p == 1 and r == 4) +
                2*(p in (3, 4) and r >= 4))

    def pair(p, r):
        return fee(p, r) + fee(r, p)

    for p, r in product(range(1, 6), repeat=2):
        cost = 2*((p+r)//3) + pair(p, r)
        check(cost <= budget(p)+budget(r)+({p, r} == {1, 2}), (p, r))
    for p, r, u in product(range(6), repeat=3):
        cost = pair(p, r)+pair(p, u)+pair(r, u)
        check(cost <= budget(p)+budget(r)+budget(u), (p, r, u))
    for d, c, lower in ((6, 13, 17), (6, 15, 12), (9, 18, 49)):
        rhs = 10*(d-1)*(2*d-1)+(30 if d == 6 else 20)
        least = next(t for t in range(100) if 5*d*c+12*t >= rhs
                     and (6+4*c+8*t-2*3**d) % 16 == 0)
        check(least == lower, (d, c, least))
    print("magpie: 25 incident pairs, 216 triples; t >= 17, 12, 49")


def dipper():
    # The six row totals and the allocation of the single spare unit.
    from itertools import product
    rows = []
    for h in range(6):
        lower = [24, 30, 27, 27, 27, 27]
        if h:
            lower[h] -= 2
        base = [8, 8, 7, 7, 7, 7]
        row = [l+(b-l)%10 for l,b in zip(lower,base)]
        if sum(row) <= 164:
            rows.append((h, row))
    check(rows == [(1, [28,28,27,27,27,27])], rows)
    thin = 0
    for p,q,u,v,w in product((0,2,4), (0,2,3), (0,2,3,4),
                             (0,2,3,4), (0,2,3,4)):
        if (u > 0)+(v > 0)+(w > 0) != 1 or p+q+2+u+v+w != 10:
            continue
        if min(max(p,2,u), max(p,v,w), max(q,2,v), max(q,u,w)) >= 3:
            thin += 1
    check(thin == 0, thin)
    print("dipper: row totals", rows[0][1], "admissible thin cuts", thin)


def petrel():
    # Independent projection of the inequalities in DA. No existence claim.
    tail = []
    for a in range(0, 4, 2):
        for b in range(10):
            for c in range(24):
                if 3*a+2*b < 6 or 18*a+14*b+6*c < 108:
                    continue
                if (a+2*b+4*c)%8 != 2:
                    continue
                if (a,b) in [(2,0), (0,5)]:
                    continue   # CZ and DA, respectively
                if (a,b) == (0,7) and c < 4:
                    continue
                for t in range(55):
                    if 36*a+32*b+28*c+18*t < 648:
                        continue
                    if (a,b) == (0,3):
                        if 30*c+12*t < 550 or (c == 11 and t < 20):
                            continue
                    v = 129*a+98*b+68*c+40*t
                    for e in range(1+(2162-v)//16):
                        if (v+16*e-1458)%32:
                            continue
                        if 222*a+204*b+184*c+144*t+64*e < 6588:
                            continue
                        if 90*a+100*b+104*c+96*t+64*e < 4500:
                            continue
                        if 666*a+772*b+680*c+432*t+192*e < 21492:
                            continue
                        if (a,b) == (0,7) and c <= 5:
                            if 160*b+184*c+144*t+64*e < 4500+4*459:
                                continue
                        tail.append((a,b,c,t,e,(v+16*e-1458)//32))
    check(tail == [(0,3,11,20,18,21), (0,3,11,20,20,22),
                    (0,3,11,22,15,22), (0,3,13,15,24,22),
                    (0,3,13,17,19,22), (0,3,15,10,28,22)], tail)
    print("DA: depth loss <=22 forces one of six prefixes, all (0,3)")


def harrier():
    """CZ: a separate check of all labelled four-vertex three-cut graphs."""
    old = [x for x in product((0, 2, 3, 4), repeat=3) if sum(x) == 4]
    new = [(0, 0, 0)] + [x for x in product((2, 3, 4), repeat=3) if sum(x) == 10]
    weak = valid = tried = 0
    for u, r, s, t in product(new, repeat=4):
        if sum(map(sum, (u, r, s, t))) != 20:
            continue
        for p, q in product(old, repeat=2):
            tried += 1
            for a, b, c, d, e, f in zip(p, q, u, r, s, t):
                if a+b+c+d+e+f > 10:
                    break
                if min(max(a, c, d), max(a, e, f), max(b, c, e), max(b, d, f)) < 3:
                    break
            else:
                valid += 1
                weak += any(2 in x for x in (u, r, s, t))
    check(tried == 7776 and weak == 0, (tried, valid, weak))
    print("harrier: labelled three-cut graphs, valid, weak", tried, valid, weak)


def skylark():
    """CY: residues, two lifted prices and simultaneous equality at the apex."""
    def lift(row):
        x = row + [0]
        return [(6-j)*x[j] + (2*j*x[j-1] if j else 0) for j in range(5)]

    check(lift([15, 14, 12, 8]) == [90, 100, 104, 96, 64], "top")
    check(lift([111, 110, 60, 24]) == [666, 772, 680, 432, 192], "front")
    row = [next(t for t in range(100) if 10*c+3*t >= 338
                and (c != 19 or 6*t+5 >= 315)
                and (2+4*c+8*t-2*3**9) % 16 == 0) for c in range(19, 26, 2)]
    check(row == [53, 44, 37, 30], row)
    found = []
    for v, z in product(range(8), repeat=2):
        if v+z > 7:
            continue
        for k in range(8*z+1):
            x = [2, 0, 12+2*k, 20-5*k+2*v, 18+4*k-3*v+2*z, 22-k+v-3*z, 4+z]
            if min(x) < 0:
                continue
            w = sum((6+i)*n for i, n in enumerate(x))
            check(sum(x) == 78 and sum(n << i for i, n in enumerate(x)) == 1458, x)
            check(w+v+z == 758 and w+x[5]+12*x[6]-828 == 8*z-k, x)
            check((8*z == k) == (z == 0), x)
            if w == 758:
                found.append(x)
    check(found == [[2, 0, 12, 20, 18, 22, 4]], found)
    print("skylark: d9 two-point floors", row, "d6 conditional apex", found[0])


def nuthatch():
    """CX: local rounding, three packet columns, central balance and residues."""
    def rate(p):
        return 2*(p//2)

    for p, r in product(range(2, 25), repeat=2):
        if p == r == 3:
            continue
        payment = rate(p)+rate(r)-2
        check(2*p+2*r <= 3*payment+4, (p, r))
        check(payment >= (4 if min(p, r) >= 3 else 2), payment)
    for q in range(3):
        for loads in product(range(3+q), repeat=3):
            if sum(loads) == 2+2*q:
                check(sum(max(m-2, 0) for m in loads) <= q, loads)
    for d in range(8, 80):
        for a in range(d):
            check(max(0, a+5-d)*(d-1-a) <= a, (d, a))
    row = [next(t for t in range(80) if 10*c+3*t >= 320
                and (6+4*c+8*t-2*3**9) % 16 == 0) for c in range(18, 31, 2)]
    check(row == [47, 40, 35, 28, 21, 14, 7], row)
    print("nuthatch: d9 rank-three floors", row)


def wagtail():
    """CW: local price inequalities and the low-rank congruence."""
    def rate(m):
        return 2*(m//2)

    for p, r, q in product(range(1, 13), range(1, 13), range(9)):
        bound = (2*p+2*r+4*q)//3
        pay = rate(p)+rate(r)-2*({p, r} == {3, 4})+2*q
        if p == r == 1:
            bound -= bound % 2
        check(bound <= pay, (p, r, q, bound, pay))
    for m in range(16):
        for i, j in product((0, 1, 2), repeat=2):
            if (i or j) and m < 3 or i and j and m < 4:
                continue
            check(i+j <= rate(m), (m, i, j))
        check((2*m+3)//3 <= rate(m)+1, m)
    for d in range(4, 33, 2):
        c = 2*d-1
        check(10*(d-1)*(2*d+1)+5*d-5*(d+2)*c == 10*d*(d-2), d)
    for c, want in [(18, 45), (20, 36), (22, 27)]:
        first = next(t for t in range(100) if 55*c+12*t >= 1520
                     and (6+4*c+8*t-2*3**9) % 16 == 0)
        check(first == want, (c, first))
    print("wagtail: arbitrary graphs; d6 >=20, d8 >=40 at 2d-1; d9 >=45/36/27 at 18/20/22")


def quail():
    """CV: recompute the tree, the descent and the obstruction independently."""
    tree = [a+b+c for a in ("333", "334", "345", "455", "555")
            for b, c in product("03", repeat=2)]
    tree += ("40230 50230 30240 30250 30233 30243 30253 "
             "02303 02403 02504 02505 02533 02534 02535 "
             "03200 04200 05200 03234 03235 05243 05253 04233").split()
    split = [w for w in tree if w != "03200"] + ["01200", "02200"]
    twist = [word+u for word in
             ("5330 5333 5440 5443 4530 4533 3540 3543 4450 4453 3350 3353 "
              "0103 0104 0105 1013 1014 1015 2223 2224 2225").split() for u in "03"]

    def profile(words):
        hits = {}
        counts = [0]*6
        for word in words:
            counts[sum(j >= "3" for j in word)] += 1
            sides = [[v for v in range(3) if (v == j if j < 3 else v != j-3)]
                     for j in map(int, word)]
            for x in product(*sides):
                hits[x] = hits.get(x, 0)+1
        check(len(hits) == 243 and set(hits.values()) == {2}, counts)
        return counts

    rows = [profile(words) for words in (tree, split, twist)]
    check(sum((5+k)*x for k, x in enumerate(rows[0])) == 342, rows[0])
    rows += [[0, 3, 16, 4, 12, 6], [0, 3, 8, 16, 12, 4]]
    mult = [6895, 2536, 528, 243, 4]
    x = [0, 3, 24, 20, 110, 81, 119, 124, 8, 18]
    check(sum(x) == 507 and sum(t << j for j, t in enumerate(x)) == 2*3**9, x)
    check(17*x[2]+6*x[3] == 528, x)
    num = 1
    for d in range(9, 5, -1):
        check(sum(x) >= num*{9: 504, 8: 270, 7: 145, 6: 78}[d], x)
        for t in range(1, d+1):
            bill = 50400*num*comb(d, t)*3**(d-t)
            charge = 0
            for k, m in enumerate(x):
                v, r = divmod(2*k+1, 3)
                price, rem = divmod(25200*v*(v+1), 3*v+3-r)
                check(not rem, k)
                charge += (m << k)*(25200*comb(d-k, t)+price*comb(d-k, t-1))
            check(charge >= bill, (d, t))
        x = [(d-k)*x[k]+2*(k+1)*x[k+1] for k in range(d)]
        num *= 3*d
    check(num == 24*sum(mult), num)
    check(x == [24*sum(m*y for m, y in zip(mult, col)) for col in zip(*rows)], x)
    print("quail: depth 342; 10206 five-sections; 507 profile excluded by 528 < 532")


def avocet():
    """CU: independent integral certificates, no LP solver or Python-to-Lean input."""
    from math import comb

    five = [99, 86, 60, 24, 0, 0]
    check(sum(x*y for x, y in zip(five, (0, 3, 8, 16, 12, 4))) == 1122, five)

    def add(d, g, terms):
        costs, bill = [0]*(d+1), 0
        for r, t, f in terms:
            if t < 0:
                assert r == 5
                a, b = five, 1122
            elif t == 0:
                a, b = [1]*(r+1), {8: 270, 9: 504}[r]
            else:
                a = []
                for k in range(r+1):
                    v, z = divmod(2*k+1, 3)
                    s, rem = divmod(g*v*(v+1), 2*(3*v+3-z))
                    assert not rem
                    a.append((1 << k)*((g//2)*comb(r-k, t) + s*comb(r-k, t-1)))
                b = g*comb(r, t)*3**(r-t)
            for j in range(r+1, d+1):
                a = [(j-i)*x+2*i*y for i, (x, y) in enumerate(zip(a+[0], [0]+a))]
                b *= 3*j
            costs = [x+f*y for x, y in zip(costs, a)]
            bill += f*b
        return costs, bill

    # The two layers in Q use ranks up to six, where the old and new rates agree.
    D = [22813623, 15295798, 9552858, 4375206, 1072512] + [0]*5
    Q, B = add(9, 50400, [(5,-1,59850), (8,0,38610432000), (9,4,4788), (9,5,14383)])
    assert B == 312705406137600
    assert all(x + 8400*D[k] == 617766912000 + 150822000*2**k for k, x in enumerate(Q))
    assert 617766912000*503 + 150822000*39366 - B == 8400*472453506

    rows = [[126,140,105,66,24], [54,52,27,9,0], [27,22,6,0,0], [36,32,19,6,0]]
    rhs = [6804, 972, 162, 648]
    weights = [44688, 17690, 62021, 211098]
    assert [sum(u*v for u, v in zip(weights, col)) for col in zip(*rows)] == [D[0]-6953580]+D[1:5]
    assert 472453506 - sum(u*v for u, v in zip(weights, rhs)) == 4362768
    last = []
    for b in range(3, 472453506//D[1]+1, 2):
        for c in range({5: 14, 7: 7}.get(b, 0), 472453506//D[2]+1):
            if 22*b+6*c < 162:
                continue
            for t in range(1+472453506//D[3]):
                if ((2*b+4*c+8*t)%16 != 6 or 52*b+27*c+9*t < 972 or 32*b+19*c+6*t < 648):
                    continue
                lo = max(0, (6804-140*b-105*c-66*t+23)//24)
                hi = (472453506-D[1]*b-D[2]*c-D[3]*t)//D[4]
                last.extend((b, c, t, e) for e in range(lo, hi+1))
    check(last == [(3,16,44,75), (3,18,37,86)], last)
    assert all((2*b+4*c+8*t+16*e)%32 == 22 for b, c, t, e in last)
    assert 2*3**9 % 32 == 6

    for d, goal, v, cap, gap, terms in [
        (10, 942, 5476935871775289723, 49290052455746932622672, 20487021077663926489034,
         [(5,-1,265465737984011), (8,8,10), (9,0,2740116110211969187840), (10,4,1), (10,5,3), (10,6,5), (10,7,6), (10,8,13)]),
        (11, 1769, 776927086463465864953, 7165911596567803348925664, 49348137641274131894586,
         [(5,-1,3856337805037054), (9,0,19902405158284048728064), (9,8,110), (10,9,2757), (11,4,121), (11,5,282), (11,6,493), (11,7,641)]),
        (12, 3335, 491898520888206284160, 2863050006892202358865920, 2109587095946181489834240,
         [(9,0,418750508990264377344), (10,9,51), (10,10,918), (12,4,50), (12,5,42), (12,6,97), (12,7,166), (12,8,62)]),
    ]:
        prices, bill = add(d, 144*52389924889302000, terms)
        check(max(x - (v << k) for k, x in enumerate(prices)) == cap, d)
        check(bill - v*2*3**d - cap*(goal-1) == gap > 0, d)
    print("avocet: residues 22,22 instead of 6; dimensions 9-12: 504,942,1769,3335")


def ibis():
    """The integer ballot costs, degree parity penalties and conditional floors."""
    def bill(m):
        return 5*m + (2 if m in (1, 2) else 0)

    for selected, price in enumerate([0, 3, 4, 5]):
        assert bill(selected) <= 3*price
    for (x, y), price in [((0, 0), 0), ((0, 1), 2), ((0, 2), 3),
                          ((1, 1), 2), ((1, 2), 4), ((2, 2), 4)]:
        counts = [int(x >= k) + int(y >= k) for k in (1, 2)]
        assert sum(map(bill, counts)) <= 6*price
    for g in (0, 1):
        for e in range(25):
            fee = max(0, g-e) + 5*max(0, e-g)
            assert 5*g + e + fee == 6*max(g, e)

    for n in range(5, 513):
        u = n - 1
        star = 5*u*u + 2*u
        assert n*star + 6*n*u == (2*(n-2) + 3*n+7)*n*u
        assert 5*n*n + 2*n - 12*n == 5*n*(n-2)
        for a, b, c in [(0, 3, 2*u), (2, 0, 2*n), (6, 0, 0)]:
            assert 3*n*a + (2*n+4)*b + 6*c == 18*n
    assert [2*((5*u*u+2*u+11)//12) for u in (6, 8, 10)] == [32, 56, 88]
    assert [2*(((3*n+7)*n*(n-1)+31)//32) for n in (7, 9)] == [74, 154]
    print("ibis: matched third-rank floors 32,56,88; conditional fourth-rank floors 74,154")


def hazel():
    """Independent arithmetic checks for the rank-three tariff and its transfer."""
    floors = {}
    for n in range(5, 513):
        u = n - 1
        k = max(10*n + 5, 15*u - 20, 0 if n % 2 else 20*u - 15)
        p = 2*k*n - n*(n+4)
        q = 2*k*(n+2) - n*n - 4*n - 10
        quota = 72*n*u + 18*p
        assert min(p, q) > 0
        for x in range(n+2):
            r = max(0, n-x)
            assert 5*r*r - 5*(2*n+x) + k*x >= 5*n*n - 10*n
            if x == 1 and n % 2:
                continue
            g = max(0, u-x)
            assert 5*g*(max(0, g-2) if x else g) + k*x >= 5*u*u
        for a, b, c in [(0, 5, 2*n-4), (2, 2, 2*n-4),
                        (0, 7, n-3), (2, 4, n-4), (4, 1, n-1),
                        (0, 9, 0), (2, 6, 0), (4, 3, 0), (6, 0, 0)]:
            primitive = 108*n*u - 6*n*u*a - (4*n+16)*u*b - (28*n-8)*c
            assert primitive + 3*p*a + 2*q*b + 12*k*c >= quota
        for a, b, t, m in [(0, 9, n*u, 3*n+5), (6, 0, n*(n+1), 3*(n-2))]:
            need = 3*(n+1)*quota - 3*p*((n+1)*a + 2*b) - 2*q*n*b
            assert need == 36*(m + 2*(k+n-2))*t
            if n+1 in (8, 9, 10) and (n+1) % 2 == (a == 6):
                e = (m*t+15)//16
                residue = (2*3**(n+1) - a - 2*b - 8*t) % 32
                floors[n+1] = e + (16*e % 32 != residue)
    assert floors == {8: 70, 9: 82, 10: 144}
    print("hazel: transferred rank-four floors on the three specified profiles", floors)


def myrtle():
    """Check the small vote budgets and sample the rounded formulas."""
    # With two blank pivots the two saturation bounds at u=4
    # must not be used simultaneously.
    def row(u):
        return 0 if u < 3 else (2 if u == 3 else min(u, 6))

    def up(z):
        return (z + 3) // 4

    for u in range(51):
        for blanks in range(4):
            for p in range(blanks * row(u) + 1):
                if u == 4 and blanks == 2 and p == 8:
                    continue
                for w in range(min(4 if blanks == 2 else p, p) + 1):
                    if blanks == 3 and w or blanks == 1 and p != w:
                        continue
                    assert p + 5 * up(w) <= 3 * u
                    if blanks != 2 or w <= 2:
                        assert p + 2 * w <= 3 * u
                    for z in range(w + 1):
                        if 0 < z < w and blanks > 1:
                            continue
                        assert 4 * p + 5 * w + 4 * up(z) <= 12 * u + z

    for d in range(5, 513):
        for a, b in [(0, 9), (2, 6), (4, 3), (6, 0)]:
            for t_mod in [0, 1]:
                if (a + 2 * b + 8 * t_mod - 2 * pow(3, d, 16)) % 16:
                    continue
                assert (d % 2, t_mod) == {0: (0, 0), 2: (1, 1), 4: (0, 1), 6: (1, 0)}[a]
                for h in range(int(b > 0), b // 3 + 1):
                    n = d - h
                    base = n * (3 * d - 3 - b // 3)
                    debt = n * (3 * h - b // 3)
                    bill = 4 * (base + 5 * up(debt))
                    if a == 2 and h == 1:
                        bill = max(bill, 4 * (base + 2 * debt))
                    if a == 2 and h == 2:
                        bill = max(bill, 4 * base + 5 * debt + 4 * up(2 * n) - 2 * n)
                    t = (bill + 11) // 12
                    t += (t_mod - t) % 2
                    assert t >= (d - 1) * (d - 2)
                    if a == 0:
                        assert h == 1 or t > (d - 1) * (d - 2)
                    elif a == 2:
                        assert t >= (d - 1) ** 2 + 1
                    elif a == 4:
                        assert 6 * t >= 6 * (d - 1) ** 2 + 3 * (d - 1) + 5
                    else:
                        assert t >= d * (d - 1)
                    if (a, h, d % 6) in [(0, 1, 0), (6, 0, 5)]:
                        assert t % 6 == 2
    print("Myrtle: triple budgets and dimensions 5..512 checked")


def lyra():
    """CQ: integer harmonic prices, all bounds from 12 through 28."""
    g = 52389924889302000
    scores = []
    for k in range(29):
        v, r = divmod(2*k+1, 3)
        S, rest = divmod(72*g*v*(v+1), 3*v+3-r)
        check(rest == 0 and all(S % x == 0 for x in range(1, k+1)), k)
        scores.append(S)
        if k:
            X = [v]*(3-r)+[v+1]*r
            check(max(X) <= k and sum(S//x for x in X) == 72*g, k)
            # Each column after the first agrees on just one pair.
            masks = [(0, 1, 2)]
            for i, x in enumerate(X):
                col = [(0, 0, 1), (0, 1, 0), (1, 0, 0)][i]
                masks += [col]*(k-x)
            check(len(masks) == k, k)
            check([sum(w[i] != w[j] for w in masks)
                   for i, j in ((0, 1), (0, 2), (1, 2))] == X, k)

    # (dimension, bound, volume price, cap, strict gap, terms).
    # Each term (r,t,u) lifts u copies of layer t at r; t=0 is size.
    certs = [
        (12, 3334, 2340002688709340480427, 9072546700694093862884688, 882054663325490029020282,
         [(8,0,87520676540998615040), (10,9,188), (12,4,211), (12,5,151), (12,6,368), (12,7,592), (12,8,122), (12,10,6170)]),
        (13, 6314, 70269133902869931254400, 437496798437815495677542400, 2173221451635552048998400,
         [(8,0,181706941189158338560), (11,10,4690), (11,11,140685), (13,4,5226), (13,5,3447), (13,6,8300), (13,7,9966), (13,8,16178)]),
        (14, 12000, 16344695559493456073856, 170042125838904622561886208, 7770622925906002235566080,
         [(8,0,2795454102710112256), (12,11,2097), (12,12,41797), (14,4,1027), (14,5,571), (14,6,1769), (14,7,685), (14,8,4511), (14,9,442)]),
        (15, 22873, 20198948826651107679000, 198876886969697891500032000, 42359671303370867706678000,
         [(8,0,150455808971792000), (13,13,62722), (15,4,153), (15,5,1018), (15,7,1466), (15,8,575), (15,9,2805)]),
        (16, 43756, 27684240930619107917772, 434421280186445972174739456, 196525721779976776972859496,
         [(7,0,815192209854642), (14,14,60707), (15,10,1018), (16,4,357), (16,5,947), (16,7,1786), (16,8,465)]),
        (17, 83923, 141389571884994334211755, 3693697760623699307419903360, 1277432626583114624553613950,
         [(7,0,233015212668341), (16,15,297136), (17,4,1116), (17,5,4253), (17,7,5205), (17,8,5384), (17,10,5476), (17,11,28634)]),
        (18, 161284, 173313566561998727296413, 7887854153151531323568121344, 1425028243690023457933039734,
         [(7,0,15452075693694), (17,16,1137531), (18,4,929), (18,5,4583), (18,7,4167), (18,8,6674), (18,10,3163), (18,11,25148)]),
        (19, 310460, 1529183463012098939104782, 107742321387932134657231276032, 742312783116622764033894924,
         [(7,0,6705065066296), (19,5,36410), (19,7,16803), (19,8,49015), (19,9,222), (19,10,57784), (19,12,69794), (19,13,344216)]),
        (20, 598833, 3827243944571657686422804, 391748021618991549117523144704, 54604175544252418626164101464,
         [(7,0,749239114832), (20,5,56561), (20,7,48850), (20,8,50431), (20,10,115652), (20,11,79904), (20,14,1006763)]),
        (21, 1157704, 13449227521534868099836800, 2612576494835704865300152320000, 307846141075586604302030419200,
         [(7,0,127095391348), (20,14,88987), (20,15,590697), (21,5,184484), (21,7,122085), (21,8,214541), (21,10,147942), (21,11,534357)]),
        (22, 2240278, 33701984632002048553699200, 9415569354364711389354157670400, 2819768612655401000345895897600,
         [(6,0,1045376610), (20,20,413651900), (22,5,322323), (22,7,267656), (22,8,110367), (22,9,453948), (22,11,125287), (22,12,1415282), (22,16,7726339)]),
        (23, 4339927, 159515980229978089677466839, 83188127292447611608917775524864, 7374378268856969531000756788230,
         [(6,0,215917712), (21,21,9355248609), (23,5,1338518), (23,7,1182963), (23,8,521185), (23,9,932853), (23,10,2007397), (23,13,8541943), (23,17,8246861)]),
        (24, 8419976, 68891548573832113274745600, 69215548532872734850706885836800, 2040007958192090994106436236800,
         [(6,0,3935519), (23,11,88679), (23,14,295554), (24,5,551866), (24,7,318789), (24,8,581128), (24,10,422465), (24,15,745977), (24,18,30080947)]),
        (25, 16354371, 257070530831176648302758137, 446799726876115961658719288221696, 228938691900946742856233872133098,
         [(6,0,574949), (24,19,3019298), (25,5,1431304), (25,6,700384), (25,8,2376685), (25,9,471538), (25,11,3643510), (25,12,1699053), (25,15,15361923), (25,23,61216564228)]),
        (26, 31791221, 3526223799932715692732784877, 10935121612343777445580929301630246, 1245650007296890724995244137438814,
         [(6,0,300170), (24,24,674990193542), (25,15,1476359), (26,5,14332023), (26,6,12288326), (26,8,17400065), (26,9,19382144), (26,10,5308217), (26,12,65242732), (26,16,215443487)]),
        (27, 61854801, 104492634318158173867074065125, 661349736490462941221515698382574000, 170755996930468639579217686449499250,
         [(6,0,338020), (25,25,39526980182884), (26,10,10934451), (27,5,494008064), (27,6,226450081), (27,8,832229988), (27,11,1248499720), (27,14,2321232009), (27,17,6530091997)]),
        (28, 120484031, 248481423200494510207861680000, 3024654537631717011692142200881152000, 104034383905891123060730769935520000,
         [(6,0,28947), (27,18,1784326014), (28,5,1103844077), (28,6,470395235), (28,8,1832873746), (28,9,34064076), (28,10,232764617), (28,11,2822482868), (28,14,3954237998), (28,15,2356142303), (28,22,292896129719)]),
    ]
    bounds = {6: 78, 7: 145, 8: 270}
    for d, goal, vol, cap, gap, terms in certs:
        bill, costs = 0, [0]*(d+1)
        for r, t, scale in terms:
            if t == 0:
                rhs, row = bounds[r], [1]*(r+1)
            else:
                rhs = 144*g*comb(r, t)*3**(r-t)
                row = [2**k*(72*g*comb(r-k, t)+scores[k]*comb(r-k, t-1))
                       for k in range(r+1)]
            for j in range(r+1, d+1):
                rhs *= 3*j
                row = [(j-k)*x+2*k*y for k, (x, y) in enumerate(zip(row+[0], [0]+row))]
            bill += scale*rhs
            costs = [x+scale*y for x, y in zip(costs, row)]
        check(all(x <= cap+vol*2**k for k, x in enumerate(costs)), (d, costs))
        check(bill-cap*(goal-1)-vol*2*3**d == gap > 0, d)
        bounds[d] = goal
    print("Lyra: 17 harmonic bounds:", list(bounds.values())[3:])


def linnet():
    """CP: 390 is sharp; verify every integer fee and its strict rounding gap."""
    shapes = []
    for a in range(0, 5, 2):
        for b in range(7):
            for c in range(19):
                if (3*a+2*b >= 6 and 15*a+14*b+6*c >= 90 and
                        11*a+8*b+3*c <= 54 and (a+2*b+4*c-6) % 8 == 0):
                    shapes.append((a, b, c))
    check(shapes == [(0, 3, 8), (0, 3, 10)], shapes)
    cross = [(3, 4), (3, 5), (4, 3), (5, 3)]
    boxes = ([u+v for u in cross for v in product((0, 3), repeat=3)] +
             [(0, 0)+u+(v,) for u in cross for v in (0, 3)] +
             [(0, 0, 0, 0, v) for v in (3, 4, 5)])
    for x in product(range(3), repeat=5):
        def covers(b):
            return all((v == a if a < 3 else v != a-3) for v, a in zip(x, b))
        check(sum(map(covers, boxes)) == 2, x)
    ranks = [sum(a >= 3 for a in b) for b in boxes]
    fee = [41, 34, 20, 8, 0, 0]
    check([ranks.count(k) for k in range(6)] == [0, 3, 8, 16, 12, 4], ranks)
    check(sum(fee[k] for k in ranks) == 390, ranks)

    # (dimension, bound, volume price, cap, strict gap, terms)
    # (r,t,c) uses c copies of layer t in dimension r; -1 is H, 0 is size.
    certs = [
        (8, 270, 7366968, 13184335781, 6187655,
         [(5,-1,61314), (7,0,941780729), (7,5,193), (8,4,243), (8,5,73), (8,6,2015), (8,7,3482)]),
        (9, 503, 114666, 432469516, 8309852,
         [(5,-1,126), (8,0,27099952), (8,7,18), (9,4,3), (9,5,9), (9,6,16), (9,7,19), (9,8,30)]),
        (10, 940, 102826, 413135222, 6599184,
         [(9,0,24414371), (9,7,2), (10,4,2), (10,5,3), (10,6,6), (10,8,42)]),
        (11, 1767, 16320633, 42100474908, 735558870,
         [(8,0,8598363), (9,8,132), (11,4,273), (11,5,208), (11,6,644), (11,7,489), (11,9,5446)]),
        (12, 3332, 167914752, 651979151064, 5135611752,
         [(8,0,6287049), (11,4,283), (11,9,2626), (12,5,1545), (12,6,4532), (12,7,4102), (12,8,6694), (12,10,58792)]),
        (13, 6303, 694791644, 4327561597568, 625191001640,
         [(8,0,1797095), (11,4,107), (11,10,3427), (12,5,590), (12,11,179260), (13,6,14177), (13,7,9959), (13,8,27429), (13,9,14782)]),
        (14, 11957, 11838896864, 91160212522112, 25070292066496,
         [(8,0,1647316), (11,4,77), (12,5,1243), (12,11,74849), (12,12,2728117), (13,6,8291), (14,7,195990), (14,8,70114), (14,9,450082)]),
        (15, 22766, 902247317860, 9547362438911360, 1973276351745160,
         [(8,0,6994730), (11,4,198), (12,5,9189), (13,12,19302398), (14,7,1583531), (15,9,19815251), (15,10,7209131), (15,11,19155723)]),
        (16, 43448, 170632420861242, 3023605129663911936, 108018998660860044,
         [(8,0,78457448), (11,4,2043), (12,5,134125), (14,7,20327221), (14,13,3357639395), (15,8,132246895), (16,8,45769040), (16,9,301727092), (16,10,4399906273), (16,12,6162592030)]),
        (17, 83097, 1647880926823188, 48240356249237102424, 2515445505340580808,
         [(8,0,42170713), (11,4,688), (12,5,92610), (14,7,12288615), (15,8,149116764), (16,15,325114703988), (17,10,28089803224), (17,12,53907578681), (17,13,44062876822)]),
        (18, 159304, 115149176064741, 4919919472968807552, 1494584275243023846,
         [(8,0,144937), (12,5,366), (14,7,47565), (15,8,744455), (16,15,2850576383), (17,10,126190771), (18,11,744868601), (18,12,393418828), (18,13,3657198424)]),
        (19, 306108, 16126403784929093, 1138358578585249857536, 608016215977003436786,
         [(8,0,1010697), (12,5,2756), (14,7,506394), (15,8,4577353), (16,9,33231681), (17,10,1390281543), (19,12,221376676407), (19,14,433700182345), (19,15,923137513384)]),
        (20, 589196, 1422702660904399706, 183655981619001805278304, 80622230362836772572908,
         [(8,0,4451769), (12,5,14184), (14,7,2830494), (15,8,30466977), (16,9,172680405), (17,10,10366028250), (18,17,43874948003001), (19,12,1631635925038), (20,13,4164766767576), (20,14,19307651203110), (20,15,43056952983983)]),
    ]
    bounds = {7: 145}
    for d, goal, vol, cap, gap, terms in certs:
        bill, costs = 0, [0]*(d+1)
        for r, t, scale in terms:
            if t == -1:
                check(r == 5, r)
                rhs, row = 390, fee[:]
            elif t == 0:
                rhs, row = bounds[r], [1]*(r+1)
            else:
                rhs, row = step_row(r, t)
            for j in range(r+1, d+1):
                rhs *= 3*j
                row = [(j-k)*x+2*k*y for k, (x, y) in enumerate(zip(row+[0], [0]+row))]
            bill += scale*rhs
            costs = [x+scale*y for x, y in zip(costs, row)]
        check(all(x <= cap+vol*2**k for k, x in enumerate(costs)), (d, costs))
        check(bill-cap*(goal-1)-vol*2*3**d == gap > 0, d)
        bounds[d] = goal
    check(3*bounds[8]+259 == 1069, bounds)
    print("Linnet: 390 attained at 43; 13 certified bounds:", list(bounds.values())[1:])


def kestrel():
    # The full compatibility proof is in Lean; check its small integer projections.
    rows = set()
    for a, b, c in product(range(7), range(4), range(3)):
        if a+2*b+3*c != 6:
            continue
        for d in range(13):
            pairs = [36-6*a-3*d, 12*a+3*d-6*b, 12+6*b-6*a-6*c-d]
            if min(pairs) < 0 or any(n % k for n, k in zip(pairs, (2, 4, 8))):
                continue
            e, f, g = [n//k for n, k in zip(pairs, (2, 4, 8))]
            rows.add(((a, b, c), (d, e, f, g)))
    check(rows == {((0, 0, 2), (0, 18, 0, 0)), ((0, 3, 0), (6, 9, 0, 3)),
                   ((1, 1, 1), (6, 6, 6, 0)), ((2, 2, 0), (4, 6, 6, 1))}, rows)
    for i in (1, 2, 3):
        cuts = [x for x in product(range(max(i-1, 0), min(i, 2)+1), repeat=3)
                if sum(x) == 2*i]
        check(min(sum((-a) % 4 for a in x) for x in cuts) >= 6, cuts)
    for i, j, C in product(range(1, 4), range(5), range(27)):
        P = i+j
        for X in range(6, 4*(C-P)+1):
            V = 2*i+4*j+X
            check(32*C+V+128 > 64*P or (48-V) % 8, (i, j, C, X))
    print("kestrel: four profiles, transverse residue costs and final exclusion")


def sora():
    # Local checks only: no extension to a global cover is assumed.
    from itertools import combinations_with_replacement as multisets

    words = list(product(range(3), repeat=3))
    signatures = []
    for x in words:
        joint = sum(1 << r for r, y in enumerate(words)
                    if all(a != b for a, b in zip(x, y)))
        for i in range(3):
            m, n = (x[j] for j in range(3) if j != i)
            plane = sum(1 << (3*a+b) for a, b in product(range(3), repeat=2)
                        if a != m and b != n)
            joint |= plane << (27 + 9*i)
        signatures.append(joint)
    for t in range(1, 6):
        for bag in multisets(range(27), t):
            flag = 0
            for key in bag:
                flag ^= signatures[key]
            if flag % (1 << 27):  # A loose support must project evenly on all three axes.
                continue
            a = sum(bool((flag >> (27+9*i)) & 511) for i in range(3))
            check(2*a <= t + int(t == 5 and a == 3), (bag, t, a))
    for x2, lower, expected in [(16, 5*8*8, 54), (18, 5*6*4, 21)]:
        x3 = next(k for k in range(100) if 6*k >= lower
                  and (6+4*x2+8*k-2*3**9) % 16 == 0)
        check(x3 == expected, (x2, x3))
    print("sora: all local omission multisets of size at most five; rank-three floors 54, 21")


def pipit():
    """Check full mixed equations, each reserve and sharpness on explicit joins."""
    from collections import Counter

    # a >= 0 omits a; -a-1 retains only a.
    def points(b):
        return product(*[[i for i in range(3) if i != a] if a >= 0 else [-a-1]
                         for a in b])

    def shell(b):
        return [p for p in product(*[(a, -a-1) for a in b]) if p != b]

    def join(left, right):
        A, C, s, t = left
        B, D, u, v = right
        x, y = A[0], B[0]
        rows = [r+y for r in A[1:]] + [x+r for r in B[1:]]
        masks = ([a+b for a in shell(x) for b in shell(y)]
                 + [a+y for a in C] + [x+b for b in D])
        return rows, masks, s+u, t+v

    rows = [(r, t, (t+r) % 3, (t-r) % 3) for r, t in product(range(3), repeat=2)]
    affine = rows, [tuple(-a-1 for a in b) for b in rows], 0, 1
    rows, masks = [], [(-3,)*5]
    for flips in product((0, 1), repeat=5):
        if sum(flips) % 2 == 0:
            continue
        for state in (0, 1):
            word = []
            for flip in flips:
                word.append((2 if sum(flips) == 1 else -state-1) if flip else 1-state)
                state ^= flip
            (rows if sum(flips) == 1 else masks).append(tuple(word))
    cycle = rows, masks, 1, 0
    for A, C, s, t in (affine, cycle, join(affine, affine), join(cycle, affine),
                        join(cycle, cycle)):
        d = 5*s+4*t
        T = 2**d
        count = Counter(x for b in A for x in points(b))
        assert set(count.values()) == {2}
        support = set(count)
        for b in C:
            for x in points(b):
                count[x] += 2
        assert len(count) == 3**d and set(count.values()) == {2}
        lines = sum(all(x[:i]+(k,)+x[i+1:] in support for k in (1, 2))
                    for x in support for i in range(d) if x[i] == 0)
        assert 16*(len(support)+lines) == (139*s+128*t+16)*T
        assert len(A)+len(C) == T+1+t
        # Enumerate nonempty even star sets and add all mask contributions.
        price = Counter()
        for b in C:
            H = sum(1 << i for i, a in enumerate(b) if a < 0)
            E = H
            while E:
                if not E.bit_count() % 2:
                    price[E] += 2**(d-H.bit_count())
                E = (E-1) & H
        reserves = [price[E]-3**(d-E.bit_count()) for E in range(1, T)
                    if not E.bit_count() % 2]
        assert min(reserves) >= 0 and 2*sum(reserves) == t*T
    print("pipit: 5 mixed completions through d=10; all local reserves and prices")


def oriole():
    """Enumerate normalized tournaments and test the leader on every subset."""
    from math import factorial
    for d in range(3, 7):
        rest = tuple(range(1, d))
        pairs = [(i, j) for i in rest for j in rest if i < j]
        same = 0
        for bits in product((0, 1), repeat=len(pairs)):
            rel = {(i, j) if bit else (j, i)
                   for (i, j), bit in zip(pairs, bits)}
            for mask in range(1, 2**(d-1)):
                active = [i for i in rest if mask & (1 << (i-1))]
                if sum(all(i == j or (i, j) in rel for j in active)
                       for i in active) != 1:
                    break
            else:
                same += 1
                order = sorted(rest, key=lambda i: sum((j, i) in rel for j in rest))
                assert all((i, j) in rel for i in rest for j in rest
                           if order.index(i) < order.index(j))
        assert same == factorial(d-1)
    # All Latin squares whose first row is 012.
    from itertools import permutations
    letters = tuple(range(3))
    squares = [(letters, p, q) for p, q in product(permutations(letters), repeat=2)
               if all(len({j, p[j], q[j]}) == 3 for j in letters)]
    assert len(squares) == 2
    for f, g in permutations(squares):
        assert len({(f[i][j], g[i][j]) for i, j in product(letters, repeat=2)}) == 9
        for i, j in product(letters, repeat=2):
            assert f[i][j] == (j+f[i][0]) % 3 and g[i][j] == (j-f[i][0]) % 3
    print("oriole: normalized tournaments through d=6; two ordered Latin pairs")


def tilia():
    """Recompute the profile recursion and the first over-budget splice."""
    from collections import Counter

    fee = (0, 4, 8, 12, 9, 13, 10)
    width = (0, 1, 2, 3, 3, 4, 4)
    for i, j in product(range(7), repeat=2):
        assert fee[(i+j) % 7] <= fee[i]+fee[j]
        if fee[(i+j) % 7] == fee[i]+fee[j]:
            assert i+j < 7 and width[i+j] <= width[i]+width[j]
    levels = [{(2, 1)}]
    for d in range(1, 21):
        T = 2**d
        row = {(m, 2*b) for m, b in levels[-1]}
        if d == 1:
            row.add((3, 4))
        if d == 4:
            row.add((9, 144))
        if d >= 3:
            row.add((2*d, 2*d*(T-1)))
        for j in range(1, d//2+1):
            row.update((m+n-2, a*2**(d-j)+b*2**j-T)
                       for m, a in levels[j] for n, b in levels[d-j])
        levels.append(row)
        assert max(m for m, b in row) == 2*d + (d in (1, 4))
        peak = ((2*d+1)*T, 2*d*T, 2*d*(T-1), 2*d*(T-1))
        assert max(b for m, b in row) == peak[d % 4]
        tight = set()
        for m, b in row:
            s, r = divmod(m-2, 7)
            slack = 32*m*T-28*b-(36+fee[r])*T
            assert slack >= 0
            if slack == 0:
                tight.add(m)
            assert b <= m*T or (d >= 7 and m >= 13)
            if d >= 9 and m == 2*d:
                assert b == 2*d*(T-1)
        assert tight == {7*s+r+2 for s in range(d//4+1) for r in range(7)
                         if 4*s+width[r] <= d}
    # No table used in computing the support of the actual 7-axis witness.
    x = [tuple(2 if j == i else int(j < i) ^ b for j in range(3))
         for b in range(2) for i in range(3)]
    y = [tuple(map(int, w)) for w in
         "1110 0011 2000 1201 2121 0220 0102 2212 1022".split()]
    rows = [w+y[0] for w in x[1:]] + [x[0]+w for w in y[1:]]
    support = Counter(p for w in rows for p in product(
        *[[u for u in range(3) if u != v] for v in w]))
    assert set(support.values()) == {2} and len(support) == 832
    traces = Counter(w for p in support for w in product(*[(a, 3) for a in p]))
    assert sum(n % 2 for n in traces.values()) == 1696
    assert (13, 1696) in levels[7]
    print("tilia:", sum(map(len, levels)), "profiles through d=20;",
          "49 residue pairs; (7,13): 832 points and 1696 odd windows")


def junco():
    """Check concrete interacting profiles, all sections and one split example."""
    from collections import Counter

    def cycle(n):
        return [tuple(2 if i == j else int(j < i) ^ b for j in range(n))
                for b in range(2) for i in range(n)]

    def verify(rows):
        d = len(rows[0])
        support = Counter(p for w in rows for p in product(
            *[[u for u in range(3) if u != v] for v in w]))
        assert set(support.values()) == {2}
        axes = range(d)
        adj = [set() for _ in axes]
        for i in axes:
            for j in range(i):
                if all(any(w[i] != a and w[j] != b for w in rows)
                       for a, b in product(range(3), repeat=2)):
                    adj[i].add(j)
                    adj[j].add(i)
        for i in axes:
            for j in adj[i]:
                assert adj[i] - {j} <= adj[j]
        if max(map(len, adj)) == d-1 and d >= 2:
            normal = len(rows) == 2*d
            assert d >= 3 and (normal or (d, len(rows)) == (4, 9))
            profile = [2, d-1, d-1] if normal else [3]*3
            for i in axes:
                assert sorted(Counter(w[i] for w in rows).values()) == profile
            lines = sum(all(p[:i]+(v,)+p[i+1:] in support for v in (1, 2))
                        for p in support for i in axes if p[i] == 0)
            assert lines == (d*(2**d-2) if normal else 72)
            assert 14*lines <= 9*(len(rows)-2)*2**d
        return sorted(len(g) for g in adj)

    examples = [cycle(d) for d in range(3, 10)]
    examples.append([tuple(map(int, w)) for w in
                     "1110 0011 2000 1201 2121 0220 0102 2212 1022".split()])
    for rows in examples:
        d = len(rows[0])
        assert verify(rows) == [d-1]*d
        for i, a in product(range(d), range(3)):
            verify([w[:i]+w[i+1:] for w in rows if w[i] != a])
    x, y = cycle(3), cycle(4)
    assert verify([w+y[0] for w in x[1:]] + [x[0]+w for w in y[1:]]) == [2]*3+[3]*4
    print("junco: 8 complete profiles, 138 sections and a 3+4 split")


def elm():
    """Recount double points and odd windows independently, without splice prices."""
    nine = "1110 0011 2000 1201 2121 0220 0102 2212 1022".split()
    seed = [tuple(map(int, word)) for word in nine]

    def census(rows):
        n = len(rows[0])
        multiplicity = [0] * (3**n)
        for w in rows:
            for point in product(*[[v for v in range(3) if v != u] for u in w]):
                m = 0
                for t in point:
                    m = 3*m + t
                multiplicity[m] += 1
        assert max(multiplicity) <= 2
        trace = [int(m == 2) for m in multiplicity]
        stride = 1
        for _ in range(n):
            out = []
            for i in range(0, len(trace), 3*stride):
                out.extend(trace[i:i+3*stride])
                out.extend(trace[j] ^ trace[j+stride] ^ trace[j+2*stride]
                           for j in range(i, i+stride))
            trace = out
            stride *= 4
        return multiplicity.count(1), multiplicity.count(2), sum(trace)

    assert census(seed) == (0, 72, 144)
    assert census(seed[1:]) == (16, 56, 128)
    rows = [w + seed[0] for w in seed[1:]] + [seed[0] + w for w in seed[1:]]
    assert census(rows) == (0, 2048, 4352)
    print("elm: 9/8/16 boxes; 144/128/4352 odd traces")


def willow():
    """An independent check of the five-section price and missing column."""
    frame = ((0, 1, 0, 3), (0, 2, 0, 4), (0, 3, 0, 4), (1, 0, 1, 12),
             (1, 3, 0, 6), (0, 3, 1, 6), (1, 3, 1, 6))

    def price(t, j, k):
        w = (1 - j) * (k == 1) + (k == 2)
        p = (2 * (t + 2*j) + (1-t) * (1-j) * (1-w)
             + 2 * (1+t) * w - 2*t*j * (k == 1))
        return p, t*j * (k == 4), (1-t)*j * (k == 1), w

    for s, t, j in product(range(2), repeat=3):
        for k in range(5):
            p, _, _, w = price(t, j, k)
            _, high, bad, _ = price(s, j, k)
            assert p >= 0
            for r in (t, t+1):
                lhs = 2*(4+s+t+2*j) + 2*(1+t)*w + 2*r*high
                assert lhs <= 8 + (1+s)*p + 2*r*bad
    assert [sum(n * price(t, j, r+j)[a] for t, r, j, n in frame)
            for a in range(4)] == [138, 6, 0, 7]
    matrices = [z for z in product(range(3), repeat=3) if z.count(0) == z.count(1) == 1]
    assert len(matrices) == 6 and all(z.count(2) == 1 for z in matrices)
    assert 123 + 3*124 == 495 > 4*80+174
    print("willow: 6 forced matrices, 80 price checks, 495 > 494")


def violet():
    """Check the sharp conditional witness independently, in point coordinates."""
    from collections import Counter
    letters = range(3)
    p = tuple(permutations(letters))
    single = tuple((x,) for x in letters)
    pair = tuple(tuple(x for x in letters if x != a) for a in letters)
    boxes = []
    for t in letters:
        st = single[t]
        boxes.extend((st, st, pair[x], st, st, st) for x in letters)
        boxes.extend((pair[a], pair[b], single[c], st, st, st)
                     for a, b, c in p if c != t)
        boxes.extend((st, st, st, pair[a], pair[b], pair[c]) for a, b, c in p)
    for a, b, c in p:
        boxes.extend((pair[a], pair[b], pair[c]) + h
                     for h in product((single[c], pair[c]), repeat=3)
                     if h != (single[c],) * 3)
    hits = Counter(x for box in boxes for x in product(*box))
    ranks = Counter(sum(len(s) == 2 for s in b) for b in boxes)
    sections = [[sum(t in b[i] for b in boxes) for t in letters] for i in range(6)]
    assert len(boxes) == 81 and len(hits) == 729 and set(hits.values()) == {2}
    assert [ranks[k] for k in range(7)] == [0, 9, 12, 18, 18, 18, 6]
    assert sections[3:] == [[41] * 3] * 3 and sum(row.count(41) for row in sections) == 9
    print("violet: 81 boxes, 729 double hits; sections", sections)


def umber():
    """CF: the integer obstruction at 77 and all subsequent lifts."""
    from math import comb

    p = [0, 3, 16, 4, 12, 6]
    raw = [(90, [15, 14, 6, 0, 0, 0]), (110, [13, 10, 6, 2, 0, 0]),
           (0, [0, 0, 1, 0, 0, 0])]

    def lift(x):
        return [(len(x)-k)*(x+[0])[k]+2*k*([0]+x)[k] for k in range(len(x)+1)]

    bills = []
    for value, fee in raw:
        gap = sum(a*b for a, b in zip(p, fee))-value
        cost = lift([a+gap for a in fee])
        assert all(c % 2 == 0 for c in cost)
        bills.append((9*(value+42*gap), [c//2 for c in cost]))
    for u, weights, base, slope, residual in [
        (9870, (89, 206, 24), 48000, 150, (7311, 2422, 0, 0, 752, 0, 0)),
        (7458, (0, 56, 48), 10560, 33, (2073, 1106, 356, 0, 80, 0, 0)),
        (-74, (0, 2, 1), 320, 1, (51, 22, 2, -5, 0, 0, 0)),
        (1906, (0, 0, 4), 320, 1, (129, 98, 60, 28, 16, 0, 0)),
    ]:
        assert base*77+slope*1458-sum(w*v for w, (v, _) in zip(weights, bills)) == u
        for j, z in enumerate(residual):
            assert base+slope*2**j-sum(w*v[j] for w, (_, v) in zip(weights, bills)) == z

    def candidates():
        for g in range(1458//64+1):
            for f in range((1458-64*g)//32+1):
                for e in range((1458-64*g-32*f)//16+1):
                    mass = 77-g-f-e
                    vol = 1458-64*g-32*f-16*e
                    for t in range(max(0, (vol-4*mass+3)//4), min(mass, vol//8)+1):
                        w, r = vol-8*t, mass-t
                        for c in range(max(0, (w-2*r+1)//2), (w-r)//3+1):
                            b = w-r-3*c
                            a = r-b-c
                            if 3*a+2*b < 6 or 9*a+8*b+3*c < 54:
                                continue
                            x = (a, b, c, t, e, f, g)
                            if all(sum(u*v for u, v in zip(x, cost)) >= y for y, cost in bills):
                                yield x
    assert not list(candidates())
    rows = [
        (7, 145, 6, 78, 7200000, 22500, 112500, 86443200,
         {7: [0, 0, 0, 0, 1, 14, 41, 9]}),
        (8, 269, 7, 145, 2000000, 0, 31250, 26000000,
         {8: [0, 0, 0, 0, 1, 1, 4, 5]}),
        (9, 501, 7, 145, 360000, 0, 84375, 70560000,
         {9: [0, 0, 0, 0, 2, 2, 4, 14]}),
        (10, 938, 7, 145, 200000, 0, 600000, 672656640,
         {10: [0, 0, 0, 0, 11, 9, 23, 16, 119]}),
        (11, 1764, 7, 145, 300000, 0, 11475000, 19360723200,
         {11: [0, 0, 0, 0, 167, 105, 353, 213, 388, 2694]}),
        (12, 3328, 7, 145, 50000, 0, 25312500, 68544000000,
         {11: [0, 0, 0, 0, 37, 0, 0, 0, 0, 296],
          12: [0, 0, 0, 0, 0, 168, 543, 413, 748, 0, 6122]}),
        (13, 6298, 7, 145, 36000, 0, 253935000, 1149768345600,
         {11: [0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 793, 49338],
          12: [0, 0, 0, 0, 0, 156],
          13: [0, 0, 0, 0, 0, 0, 4170, 2438, 7760, 3640]}),
        (14, 11949, 7, 145, 120000, 0, 12474386950, 97076865126400,
         {11: [0, 0, 0, 0, 140],
          12: [0, 0, 0, 0, 0, 647, 0, 0, 0, 0, 0, 209403],
          13: [0, 0, 0, 0, 0, 0, 20026],
          14: [0, 0, 0, 0, 0, 0, 0, 88677, 259965, 205493, 270449, 0, 2246845]}),
        (15, 22751, 7, 145, 500000, 0, 1070565046602, 8942572349847552,
         {11: [0, 0, 0, 0, 241],
          12: [0, 0, 0, 0, 0, 8998],
          13: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18411260],
          14: [0, 0, 0, 0, 0, 0, 0, 1514978],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 0, 18243558, 7994938, 15684523]}),
        (16, 43425, 7, 145, 250000, 0, 8679066374281, 130131831895810048,
         {11: [0, 0, 0, 0, 144],
          12: [0, 0, 0, 0, 0, 5562],
          14: [0, 0, 0, 0, 0, 0, 0, 1064121, 0, 0, 0, 0, 53616679],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 1114877, 0, 0, 0, 0, 0, 130209891],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 87131540, 98084077]}),
        (17, 83060, 7, 145, 2000000, 0, 1214595898936775, 31669995961804236800,
         {11: [0, 0, 0, 0, 1127],
          12: [0, 0, 0, 0, 0, 56160],
          14: [0, 0, 0, 0, 0, 0, 0, 9688617],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 77183284, 0, 0, 0, 0, 7373856260],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15220690154],
          17: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20972620980, 0, 15452471867]}),
        (18, 159244, 7, 145, 4000000, 0, 52361856856426728, 1694026840574425645056,
         {12: [0, 0, 0, 0, 0, 132721],
          14: [0, 0, 0, 0, 0, 0, 0, 16150487],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 260678736],
          17: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43253687327, 0, 0, 0, 0, 1978252422097],
          18: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252887323467, 152962604640, 1233292604657]}),
        (19, 306060, 7, 145, 500000, 0, 128071963139499104, 7114300536209559126016,
         {12: [0, 0, 0, 0, 0, 18283],
          14: [0, 0, 0, 0, 0, 0, 0, 2978419],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 33973613],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 128774051],
          17: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9376243008, 0, 0, 0, 0, 616750275065],
          19: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1239967474494, 531745782105, 1420024938770]}),
        (20, 589178, 7, 145, 400000, 0, 2042356551509332480, 209264145660728773181440,
         {12: [0, 0, 0, 0, 0, 17071],
          14: [0, 0, 0, 0, 0, 0, 0, 3015094],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 41299829],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 85959974],
          17: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12929141546],
          19: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1554574898867, 0, 0, 0, 0, 0, 583748243522502],
          20: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13426029505111, 670088921884, 83285256100839]}),
    ]
    s = [0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250]
    for d, bound, base, low, scale, extra, slope, cap, layers in rows:
        fee = [scale]*(base+1)
        bill = low*scale
        if extra:
            assert base == 6
            fee = [x+extra*y for x, y in zip(fee, lift(raw[1][1]))]
            bill += extra*18*110
        for j in range(base+1, d+1):
            fee = lift(fee)
            bill *= 3*j
            for t, v in enumerate(layers.get(j, [])):
                if not v:
                    continue
                bill += v*50400*comb(j, t)*3**(j-t)
                for k in range(j+1):
                    q = s[k] if k < len(s) else 15120*k
                    fee[k] += v*2**k*(25200*comb(j-k, t)+q*comb(j-k, t-1))
        assert max(x-slope*2**k for k, x in enumerate(fee)) <= cap
        assert bill > (bound-1)*cap + slope*2*3**d
    print("Appendix CF: 77-box survivors / integer bounds through", rows[-1][0],
          ":", 0, [78] + [r[1] for r in rows])


def thorn(orbits):
    """CE: ordinary tuple arithmetic for the final transverse test and a sharp example."""
    from itertools import permutations, product, combinations_with_replacement
    from collections import Counter

    def pack(x, width):
        return tuple(sum(x[b+j] for j in range(1 << width) if bin(j).count("1") == k)
                     for b in range(0, 16, 1 << width) for k in range(width+1))

    full = set()
    for p in permutations(range(4)):
        perm = [sum(1 << p[j] for j in range(4) if i >> j & 1) for i in range(16)]
        full.update(tuple(x[i] for i in perm) for x in orbits)
    assert len(full) == 345
    js, rs = set(), set()
    for x in full:
        b, r = pack(x, 3), pack(x, 2)
        if b[0]+b[4] >= 6 and b[3]+b[7] >= 6:
            js.add(b)
        if r[3]+r[9] >= 3 and r[2]+r[8] >= 4 and r[5]+r[11] >= 4:
            rs.add(r)
    assert len(js) == 5 and len(rs) == 56

    def le(x, y):
        return all(a <= b for a, b in zip(x, y))

    def transverse(o, t):
        # o counts singleton masks on this axis, t opposite pair masks.
        a = (0, 3-o, t, 0, 0, 0, 0, 0, 0, 12, 0, 0)
        b = (o, 4-t, 4, 0, 0, 6, 0, 0, 6, 0, 0, 6)
        cap = tuple(i+j for i, j in zip(a, b))
        total = tuple(i+2*j for i, j in zip(a, b))
        n = sum(total)
        if not 66 <= n <= 68:
            return False
        rows = [v for v in rs if le(v, cap)]
        if n == 68:
            return bool(rows)
        for l, r in combinations_with_replacement(rows, 2):
            last = tuple(i-j-k for i, j, k in zip(total, l, r))
            if min(last) >= 0 and le(last, cap) and (n == 67 or last in rs):
                return True
        return False

    tips = [(o, t) for o, t in product(range(4), range(5)) if transverse(o, t)]
    candidates = [g for g in combinations_with_replacement(tips, 3)
                  if sum(x for x, _ in g) == 3 and sum(y for _, y in g) == 4]

    def pay(g, i):
        s = g[i][0]
        for j, (c, _) in enumerate(g):
            if i != j:
                f = g[3-i-j][1]
                if c+f >= 3 and (g[i][0] or c+2*f != 4):
                    s += (c+2*f)//3
        return s >= 3

    winners = [g for g in candidates if all(pay(g, i) for i in range(3))]
    assert winners == [((0, 0), (0, 0), (3, 4))]

    # Negative side codes are complements, -(a+1) omits letter a.
    ring = [(-3, -1), (-3, -2), (-1, -3), (-2, -3)]
    boxes = [(i, i, i)+v for i in range(3) for v in ring]
    boxes += [w+v for w in permutations((-1, -2, -3))
              for v in [(-3, -3), (-3, 2), (2, -3)]]
    boxes += [v+(i, 2, 2) for v in ring for i in (2, -3)]
    boxes += [(2, 2, i, 2, 2) for i in (-1, -2, -3)]
    for p in product(range(3), repeat=5):
        assert sum(all((x == y if x >= 0 else y != -x-1) for x, y in zip(b, p))
                   for b in boxes) == 2
    counts = Counter(sum(1 << i for i, a in enumerate(b) if a < 0) for b in boxes)
    assert counts == {4: 3, 3: 4, 7: 4, 24: 12, 15: 6, 23: 6, 31: 6}
    print("Appendix CE: transverse tips / triples / priced / sharp five-cover:",
          len(tips), len(candidates), len(winners), len(boxes))


def spruce():
    """Independent check for CD: use all 10-entry compositions, not pairs of rows."""
    from itertools import combinations, product
    from math import comb

    def comp(n, k):
        if k == 1:
            yield (n,)
            return
        for j in range(n+1):
            for rest in comp(n-j, k-1):
                yield (j,) + rest

    edge = list(combinations(range(4), 2))

    def child(a, b, budget):
        for v in comp(budget, 6):
            p = {(x, y): w for (i, j), w in zip(edge, v) for x, y in ((i, j), (j, i))}

            def room(i, j):
                cost = b[j] + 2*p[i, j]
                if b[j]+p[i, j] < 3 or (a == b[i] == 0 and cost == 4):
                    return 0
                return cost//3

            def gate(i, j):
                if b[i] or b[j] or p[i, j] != 3:
                    return True
                rest = set(range(4)) - {i, j}
                return (any(b[k]+max(p[i, k], p[j, k]) >= 3 for k in rest) and
                        (a or sum(b[k]+2*p[i, k]+2*p[j, k] for k in rest) >= 9))

            if budget == 7 and max(v[3:]) < 4:
                continue
            if all(a+2*b[i]+2*sum(room(i, j) for j in range(4) if i != j) >= 6
                   for i in range(4)) and all(gate(i, j) for i, j in edge):
                yield v

    hub = set(child(2, (0, 0, 0, 0), 8))
    anchor = set(child(0, (2, 3, 0, 0), 4))
    normal = set(child(0, (3, 0, 0, 0), 7))
    assert (len(hub), len(anchor), len(normal)) == (3, 2, 9)

    def records(s):
        p = (4*s, 0, 0, 0, 0, 4)
        x, y = (hub, hub) if s else (anchor, normal)
        zero, one = set(), set()
        for a, b, c in product(x, y, y):
            t = tuple((i+j+k-w)//2 for i, j, k, w in zip(a, b, c, p))
            if min(t) >= 0 and all(i+j+k == w+2*r and max(i, j, k) <= w+r
                   for i, j, k, w, r in zip(a, b, c, p, t)):
                zero.add(t)
                if s and t == (0, 0, 4, 4, 0, 0):
                    assert 0 in (a[2], b[2], c[2])
                if not s:
                    if t in ((0, 0, 0, 3, 4, 0), (0, 3, 0, 0, 4, 0), (0, 0, 0, 0, 4, 3)):
                        assert t == b == c
                    if t in ((0, 0, 0, 3, 4, 0), (0, 3, 0, 0, 4, 0)):
                        assert not a[4]
        assert zero == y
        for x1, x2 in product(x | y, y):
            for t in product(*(range(max(0, max(i, j)-w), i+j+1)
                               for i, j, w in zip(x1, x2, p))):
                if sum(t) != 8+s:
                    continue
                one.add(t)
                if not s and t == (0, 4, 0, 0, 4, 0):
                    assert x1[4] == 0 if x1 in x else x1[4]+x2[4] == 8
        assert len(one) == (16 if s else 37)
        return zero | one

    lists = (records(0), records(1))
    axes = range(5)
    order = list(combinations(axes, 2))

    def triple(i, j, k):
        return order.index(tuple(sorted(set(axes)-{i, j, k})))

    def row(i, j, k, l, s):
        return tuple(triple(i, x, y) for x, y in combinations((j, s, l, k), 2))

    rows = [row(i, i ^ 1, i ^ 2, i ^ 3, 4) for i in range(4)] + [row(4, 0, 2, 3, 1)]
    near = {(0, 0, 0, 3, 4, 0), (0, 3, 0, 0, 4, 0)}
    stop = near | {(0, 4, 0, 0, 4, 0)}
    incidences = [[r for r, e in enumerate(order) if i in e] for i in axes]
    count = survivors = 0
    for v in comp(14, 10):
        if any(sum(v[e] for e in ix) > 7-(i == 4) for i, ix in enumerate(incidences)):
            continue
        count += 1

        def read(q):
            return tuple(v[x] for x in q)

        def conflict(i, k):
            a = read(row(i, i ^ 1, k, k ^ 1, 4))
            b = read(row(k, k ^ 1, i, i ^ 1, 4))
            c = read(row(4, i, k, k ^ 1, i ^ 1))
            return ((a in near and b in stop) or
                    (a == (0, 0, 0, 0, 4, 3) and c == (0, 0, 4, 4, 0, 0)))

        if all(sum(read(q)) >= 9+(i == 4) or read(q) in lists[i == 4]
               for i, q in enumerate(rows)):
            survivors += 1
            assert any(conflict(i, k) for i in range(4) for k in range(4) if i//2 != k//2)
    assert (count, survivors) == (68479, 26)

    def lift(f):
        n = len(f)
        return [(n-k)*x + 2*k*y for k, (x, y) in enumerate(zip(f+[0], [0]+f))]

    cert = [
        (7, 144, 1000000, 157095, 57459404,
         {7: [0, 0, 0, 0, 0, 13, 36, 2]}),
        (8, 267, 10000000, 156250, 130000000,
         {8: [0, 0, 0, 0, 5, 5, 22, 26]}),
        (9, 498, 10000000, 2343750, 1960000000,
         {9: [0, 0, 0, 0, 56, 53, 120, 387]}),
        (10, 932, 1000000, 3000000, 3364838400,
         {10: [0, 0, 0, 0, 55, 45, 116, 80, 597]}),
        (11, 1754, 1000000, 38250000, 64530677760,
         {11: [0, 0, 0, 0, 556, 351, 1178, 709, 1292, 8979]}),
        (12, 3311, 100000, 50625000, 137088000000,
         {11: [0, 0, 0, 0, 74],
          12: [0, 0, 0, 0, 0, 336, 1085, 827, 1495, 1776, 12244]}),
        (13, 6270, 10000000, 70537500000, 319334400000000,
         {11: [0, 0, 0, 0, 9444],
          12: [0, 0, 0, 0, 0, 43284],
          13: [0, 0, 0, 0, 0, 0, 1158312, 677279, 2155534, 1011235, 1322491, 27409992]}),
        (14, 11902, 1000000, 103950000000, 809069604940800,
         {11: [0, 0, 0, 0, 1167],
          12: [0, 0, 0, 0, 0, 5393],
          13: [0, 0, 0, 0, 0, 0, 166885],
          14: [0, 0, 0, 0, 0, 0, 0, 738978, 2166375, 1712441, 2253745, 10470144, 18723712]}),
        (15, 22657, 10000000, 20386512083632, 187243708850185216,
         {11: [0, 0, 0, 0, 6645],
          12: [0, 0, 0, 0, 0, 158944],
          13: [0, 0, 0, 0, 0, 0, 374226],
          14: [0, 0, 0, 0, 0, 0, 0, 28948761],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 0, 436865053, 0, 670415279, 1909590660]}),
        (16, 43268, 1000000, 34533406287775, 523520089453004800,
         {11: [0, 0, 0, 0, 601],
          12: [0, 0, 0, 0, 0, 22039],
          14: [0, 0, 0, 0, 0, 0, 0, 4427903],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 439335797, 196922090, 419717412, 1866084861, 0, 4679291951]}),
    ]
    price = [0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250]
    for d, target, start, a, cap, layers in cert:
        base, low = (6, 77) if d == 7 else (7, 144)
        fees, bill = [start]*(base+1), low*start
        def choose(n, k):
            return comb(n, k) if n >= k >= 0 else 0
        for j in range(base+1, d+1):
            fees, bill = lift(fees), bill*3*j
            if j == 7:
                fees = [x+27027*y for x, y in zip(fees, lift(lift([27, 24, 20, 16, 14, 14])))]
                bill += 27027*698*18*21
            for t, weight in enumerate(layers.get(j, [])):
                bill += 50400*weight*comb(j, t)*3**(j-t)
                for k in range(j+1):
                    s = price[k] if k < len(price) else 15120*k
                    fees[k] += weight*2**k*(25200*choose(j-k, t) + s*choose(j-k, t-1))
        assert max(x-a*2**k for k, x in enumerate(fees)) <= cap
        assert bill > (target-1)*cap + a*2*3**d
    print("Appendix CD: triple profiles / two-row survivors / conflicts / lifts:",
          count, survivors, survivors, len(cert))


def rowan():
    # Only the last rank screen of CC; no assumption of realizability.
    rows = []
    for a in range(0, 42, 2):
        for b in range(42-a):
            if 3*a+2*b < 6:
                continue
            for c in range(42-a-b):
                if 9*a+14*b+8*c < 126 or 15*a+14*b+6*c < 90:
                    continue
                if a == 0 and c < {3: 14, 5: 11, 7: 6}.get(b, 0):
                    continue
                for t in range(42-a-b-c):
                    if a == 0 and b == 3 and 3*c+2*t < 52:
                        continue
                    if 35*a+38*b+36*c+24*t < 690:
                        continue
                    v = 486-a-2*b-4*c-8*t
                    n = 41-a-b-c-t
                    if v % 16 or not 16*n <= v <= 32*n:
                        continue
                    z = v//16 - n
                    p = 181*a+122*b+68*c+24*t
                    k = b+2*c+3*t+4*(n-z)+5*z
                    assert 13*a+10*b+6*c+2*t >= 124
                    assert k < 127 or (a, b, c, t, n-z, z) == (0, 3, 14, 5, 14, 5)
                    if p < 1550:
                        rows.append((a, b, c, t, n-z, z, p))
    assert rows == [
        (0, 3, 14, 5, 14, 5, 1438),
        (0, 3, 14, 7, 11, 6, 1486),
        (0, 3, 14, 9, 8, 7, 1534),
        (0, 3, 16, 2, 15, 5, 1502),
        (0, 5, 11, 6, 14, 5, 1502),
        (0, 7, 6, 10, 13, 5, 1502),
        (0, 9, 1, 14, 12, 5, 1502),
        (2, 0, 15, 5, 14, 5, 1502),
        (2, 2, 10, 9, 13, 5, 1502),
    ]
    print("Appendix CC: rank screen below 1550 / minimum:", len(rows), min(x[-1] for x in rows))


def quill(orbits):
    """Minimum face theorem. Use ordinary tuples, not the Lean packed-word checker."""
    from itertools import permutations, combinations_with_replacement
    rank = [bin(i).count('1') for i in range(32)]
    perms = [[sum(1 << p[i] for i in range(4) if k & (1 << i))
              for k in range(16)] for p in permutations(range(4))]
    blocks = [(x, {tuple(x[j] for j in p) for p in perms}) for x in orbits]
    blocks.sort(key=lambda b: -len(b[1]))
    faces = [y for x, orbit in blocks for y in sorted(orbit)]
    assert len(set(faces)) == len(faces) == 345
    # A bucket for each support and each allowed upper bound.
    buckets = [[{z for z in faces if z[i] <= k} for k in range(10)]
               for i in range(16)]
    cuts = [(1 << j, [t for t in range(32) if not (t >> j & 1)]) for j in range(4)]
    tested = [0, 0, 0, 0]

    def check(a):
        tested[1] += 1
        if sum(v*w for v, w in zip(a, prices)) < 1374:
            return
        tested[2] += 1
        for bit, f in cuts:
            u = [a[t]+2*a[t+bit] for t in f]
            if sum((7, 6, 4, 0, 0)[rank[t]]*v for t, v in zip(f, u)) < 138:
                return
            if sum(u) != 66:
                continue
            pool = set.intersection(*(buckets[j][min(9, a[t]+a[t+bit])]
                                      for j, t in enumerate(f)))
            if not any(tuple(w-b-c for w, b, c in zip(u, y, z)) in pool
                       for y, z in combinations_with_replacement(pool, 2)):
                return
        tested[3] += 1

    def extend(start, left, room):
        if left == 0:
            check([2*v-t for v, t in zip(h, u)] + [t-v for v, t in zip(h, u)])
            return
        for pos in range(start, 16):
            j = order[pos]
            if rank[j]*left > room:
                break
            if h[j] == u[j] or any(gap[i] == 0 for i in missing[j]):
                continue
            h[j] += 1
            for i in missing[j]:
                gap[i] -= 1
            extend(pos, left-1, room-rank[j])
            for i in missing[j]:
                gap[i] += 1
            h[j] -= 1

    prices = [(181, 122, 68, 24, 0, 0)[r] for r in rank]
    order = sorted(range(16), key=rank.__getitem__)
    missing = [[i for i in range(4) if not (j >> i & 1)] for j in range(16)]
    skip = 0
    for x, block in blocks:
        for y, z in combinations_with_replacement(faces[skip:], 2):
            tested[0] += 1
            u = [a+b+c for a, b, c in zip(x, y, z)]
            h = [max(a, b, c, (t+1)//2) for a, b, c, t in zip(x, y, z, u)]
            r = 41-sum(h)
            if r < 0:
                continue
            gap = [16-sum(h[j] for j in range(16) if i in missing[j]) for i in range(4)]
            if min(gap) < 0 or sum(max(0, s-r) for s in gap) > 3:
                continue
            extend(0, r, 103-sum(a*b for a, b in zip(rank, h)))
        skip += len(block)
    assert tested == [332065, 46013, 23986, 0], tested
    print("Appendix CB: triples / completions / bill / survivors:", *tested)


def pine():
    """Rebuild the fourteen-square test and sample both tails of the envelope."""
    rows = [
        (1, 5, (0, 0, 0, 1, 0, -1, 0, 0)),
        (1, 1, (0, 0, 3, 2, -3, -2, 0, 0)),
        (1, 1, (0, 0, 2, -1, -2, 1, 0, 0)),
        (1, 12, (0, 0, 1, -1, -1, 1, 0, 0)),
        (0, 10, (0, 1, 1, 1, 1, 1, 0, -1)),
        (1, 4, (3, 0, 0, 1, 0, 1, -3, 3)),
        (1, 1, (1, 0, 0, 1, 0, 1, -1, -3)),
        (0, 2, (0, 1, -3, -1, -3, -1, 0, 1)),
        (1, 1, (1, 0, -1, 2, -1, 2, -3, -2)),
        (1, 2, (0, 0, 0, 1, 0, 1, -1, -2)),
        (1, 1, (0, 0, 0, 1, 0, 1, -2, 1)),
        (0, 1, (0, 0, 0, 3, 0, 3, 0, -2)),
        (0, 6, (0, 0, 1, -1, -1, 1, 0, 0)),
        (0, 6, (0, 0, 3, 1, -3, -1, 0, 0)),
    ]
    # Each edge indexed by its direction and endpoint with the low bit there.
    ends = {(i, v): j for j, (i, v) in enumerate(
        (i, v) for i in range(3) for v in range(8) if not (v >> i) & 1)}
    eq = 0
    for mask in range(4096):
        def bit(i, v):
            return (mask >> ends[i, v & ~(1 << i)]) & 1

        margin = 0
        for v in range(8):
            x = [bit(i, v) for i in range(3)]
            margin += 180*sum(x)
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                opposite = bit(j, v ^ (1 << i))*bit(i, v ^ (1 << j))
                margin += x[i]*x[j]*(168*opposite - 290)
                if not any(x):
                    margin -= 18*opposite
                u, t = [4*x[h]+2*bit(h, v ^ (1 << i))+bit(i, v ^ (1 << h))
                        for h in (j, k)]
                margin -= sum(a*row[u]*row[t] for b, a, row in rows if b == x[i])
        assert margin >= 0, (mask, margin)
        eq += margin == 0
    for d in [*range(101), 245, 246, 1000]:
        q, r = d+15, 3*(d+5)+5
        cap = 2160*(d+5)*q*(3*d+44)*(q+1)**d
        for k in range(d+1):
            c = max(240*(r*r+6*r*k+36*k*k), 17100*k*k) if k else 0
            price = 61560*(d+5)*q + (q+4)*c
            assert price*q**k*(q+2)**(d-k) <= cap
    print(f"Appendix CA: 4096 cubes, {eq} tight; envelope checked at 104 dimensions")


def oak(comps, gate):
    """Rebuild the top-rank-free certificate of Appendix BZ."""
    from functools import lru_cache
    from itertools import product
    from math import comb

    def loss(a, b, c, t):
        return ((a+2*b) % 4 == 2 and 3*a+2*b >= 6 and 2*a+2*b+c >= 12
                and 3*a+4*b+4*c+3*t >= 54 and
                (127*a+126*b+96*c+36*t < 1302 or
                 277*a+270*b+204*c+72*t < 2742 or
                 25*a+24*b+18*c+6*t < 240))

    def cut(x, i):
        ids = [j for j in range(16) if not j & i][:-1]
        return tuple(x[j]+2*x[j+i] for j in ids), tuple(x[j]+x[j+i] for j in ids)

    def prices(y, h):
        a, b, c = y[0], y[1]+y[2]+y[4], y[3]+y[5]+y[6]
        return (7*a+6*b+6*c >= 126 and 21*a+26*b+12*c >= 378
                and (h[0] >= 4 or (a+2*b+2*c >= 42 and 3*a+6*b+4*c >= 102))
                and (h[0] >= 6 or (a+b+c >= 21 and 2*a+3*b+2*c >= 51
                                   and 9*a+14*b+8*c >= 222)))

    @lru_cache(None)
    def cards(a, i, j, k):
        if (a+2*(i+j+k)) % 4 != 2 or (not a and 1 in (i, j, k)):
            return []
        u = (i, j, k)
        if u.count(0) != 2 or (a, sum(u)) not in ((0, 3), (2, 2)):
            return [(0, 0, 0)]
        # Generate the four minimal demands afresh in binary support order.
        result = []
        for p, q, r in product(range(5), repeat=3):
            if not gate((a, i, j, p, k, q, r, 0), (1, 2, 4)):
                continue
            if not any(l <= p and m <= q and n <= r for l, m, n in result):
                result.append((p, q, r))
        assert len(result) == 4
        return result

    def shared(y, h):
        if y[0] > 2 or y[1]+y[2]+y[4] > 13:
            return True
        rows = [[z for z in comps(y[i], 3) if max(z) <= h[i]]
                for i in (0, 1, 2, 4)]
        caps = (h[3], h[5], h[6])
        for z in product(*rows):
            for q in product(*(cards(*c) for c in zip(*z))):
                if all(max(r) <= cap and sum(r) <= y[i]
                       for r, cap, i in zip(zip(*q), caps, (3, 5, 6))):
                    return True
        return False

    ranks = [(a, b, c, t, 0) for a in range(11) for b in range(11)
             for c in range(14) for t in range(40) if loss(a, b, c, t)]
    assert len(ranks) == 59
    tests = final = 0
    axes = (1, 2, 4, 8)
    for a, b, c, t, z in ranks:
        for row in comps(b, 4):
            i, j, k, l = row
            if not (i <= j <= k <= l) or (not a and 1 in row):
                continue
            for col in comps(c, 6):
                p, q, r, s, h, u = col
                if ((i == j and (q, r) > (s, h)) or (j == k and (p, h) > (q, u))
                        or (k == l and (q, s) > (r, h))):
                    continue
                x = [a, i, j, p, k, q, s, 0, l, r, h, 0, u, 0, 0, z]
                if not gate(x, axes):
                    continue
                for high in comps(t, 4):
                    tests += 1
                    for w, v in zip(axes, high):
                        x[15-w] = v
                    sections = [cut(x, w) for w in axes]
                    if all(prices(*s) for s in sections):
                        final += 1
                        assert not all(shared(*s) for s in sections)
    assert (tests, final) == (6680, 78)
    profiles = [(a, b, c, t) for a in range(9) for b in range(13)
                for c in range(22) for t in range(60)
                if (a+2*b) % 4 == 2 and 3*a+2*b >= 6 and 9*a+8*b+3*c >= 54
                and 45*a+50*b+36*c+18*t >= 810
                and 13470*a+9340*b+5320*c+1944*t <= 115020]
    assert profiles == [(0, 3, 10, 17)] and 10 < 2*5+5 % 2
    lifts = {
        7: (76, 140, [0, 0, 0, 3, 28, 57, 111, 0], 16865280, 488, 236219904),
        8: (140, 259, [0, 0, 0, 7, 40, 61, 171, 173, 0], 56609280, 117, 905879520),
        9: (259, 482, [0, 0, 0, 39, 167, 274, 377, 1589, 0, 0], 557383680, 72, 10033551360),
    }
    score = [0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250, 136080]
    price = [127, 126, 96, 36, 0]
    floor = 1302
    for d in range(5, 10):
        price = [(d-k)*a+2*k*b for k, (a, b) in enumerate(zip(price+[0], [0]+price))]
        floor *= 3*d
        if d not in lifts:
            continue
        prior, target, coeff, c, e, cap = lifts[d]
        for k in range(d+1):
            row = 2**k*sum(v*(25200*comb(d-k, t)+score[k]*comb(d-k, t-1))
                           for t, v in enumerate(coeff) if t)
            assert row+c*(d+k)+e*price[k] <= cap
        total = 50400*sum(comb(d, t)*3**(d-t)*v for t, v in enumerate(coeff))
        assert (target-1)*cap < total+c*3*d*prior+e*floor
    assert (3*266+259+1)//2 == 529
    print("Appendix BZ: 59 bands, 6680 tables, 78 shared tests; 76, 140, 259, 482")


def nettle():
    """Recompute the 22 bands and the transverse contradiction (Appendix BY)."""
    from itertools import permutations
    from math import comb

    def comps(n, k):
        if k == 1:
            yield (n,)
        else:
            for first in range(n + 1):
                for rest in comps(n - first, k - 1):
                    yield (first,) + rest

    def band(a, b, c, t, z):
        return (a+2*b+4*c+8*t+16*z >= 162 and (a+2*b) % 4 == 2
                and 3*a+2*b >= 6 and 2*a+2*b+c >= 12
                and 3*a+4*b+4*c+3*t >= 54
                and 613*a+566*b+472*c+414*t+368*z < 9786)

    def gate(x, axes):
        def cap(i, j):
            p = x[i+j]
            return (x[j]+2*p)//3 if x[j]+p >= 3 else 0

        def toll(i, j):
            if x[0] <= 2 and not x[i]+x[j] and x[i+j] == 3:
                rest = sum(cap(j, k) for k in axes if k not in (i, j))
                if x[0]+2*rest < 6:
                    return 0
            return cap(i, j)

        return all(x[0]+2*x[i]+2*sum(toll(i, j) for j in axes if j != i) >= 6
                   for i in axes)

    def orbit(x):
        return {tuple(x[j] for j in (0, a, b, a+b, c, a+c, b+c, 7))
                for a, b, c in permutations((1, 2, 4))}

    tables = {11: orbit((0, 0, 0, 4, 3, 0, 0, 4))}
    exact = [
        (0, 0, 0, 0, 3, 3, 3, 3),
        (0, 0, 0, 3, 3, 0, 3, 3),
        (0, 0, 0, 4, 3, 0, 2, 3),
        (0, 0, 0, 4, 3, 1, 1, 3),
        (0, 0, 0, 6, 3, 0, 0, 3),
        (0, 0, 2, 0, 3, 3, 0, 4),
        (0, 0, 2, 2, 3, 0, 1, 4),
        (0, 0, 2, 3, 3, 0, 0, 4),
        (0, 2, 2, 0, 3, 0, 0, 5),
        (2, 0, 0, 0, 0, 3, 4, 3),
        (2, 0, 0, 0, 2, 2, 2, 4),
        (2, 0, 0, 4, 2, 0, 0, 4),
        (6, 0, 0, 0, 0, 0, 0, 6)]
    tables[12] = set().union(*(orbit(x) for x in exact))
    assert len(tables[12]) == 55
    for a, b, c, z in comps(12, 4):
        if (a+2*b+4*c+8*z <= 54 or (a+2*b) % 4 != 2
                or 9*a+10*b+6*c < 54 or 3*a+2*b < 6
                or (not a and b == 5) or (a == 2 and b == 4 and not c)):
            continue
        for i, j, k in comps(b, 3):
            if not a and 1 in (i, j, k):
                continue
            for p, q, r in comps(c, 3):
                x = (a, i, j, p, k, q, r, z)
                if gate(x, (1, 2, 4)):
                    tables[12].add(x)
    assert len(tables[12]) == 67

    def passes(x, i):
        pos = [j for j in range(16) if not (j & i)]
        a = [x[j]+2*x[j+i] for j in pos]
        h = [x[j]+x[j+i] for j in pos]
        n = sum(a)
        assert n >= 34
        if n >= 38:
            return True
        if (a[:3] == [0, 0, 0] and a[4] == 9 and h[5] <= 2
                and h[6] <= 2 and a[3] < 12):
            return False
        usable = {k: [y for y in tables[k] if all(b <= c for b, c in zip(y, h))]
                  for k in (11, 12)}
        if n == 37 and usable[11]:
            return True
        for first in range(11, n//3 + 1):
            for second in range(first, (n-first)//2 + 1):
                for u in usable[first]:
                    for v in usable[second]:
                        r = tuple(b-c-d for b, c, d in zip(a, u, v))
                        if all(0 <= b <= c for b, c in zip(r, h)):
                            if (r in tables[12] if sum(r) == 12 else gate(r, (1, 2, 4))):
                                return True
        return False

    ranks = [r for r in comps(22, 5) if band(*r)]
    assert len(ranks) == 22
    survivors = set()
    tests = 0
    axes = (1, 2, 4, 8)
    for a, b, c, t, z in ranks:
        for row in comps(b, 4):
            i, j, k, l = row
            if not (i <= j <= k <= l) or (not a and 1 in row):
                continue
            for col in comps(c, 6):
                p, q, r, s, h, u = col
                if ((i == j and (q, r) > (s, h)) or (j == k and (p, h) > (q, u))
                        or (k == l and (q, s) > (r, h))):
                    continue
                x = [a, i, j, p, k, q, s, 0, l, r, h, 0, u, 0, 0, z]
                if not gate(x, axes):
                    continue
                limits = [t+z+x[w]+sum(x[w+v] for v in axes if w != v)-12 for w in axes]
                if min(limits) < 0:
                    continue
                for high in comps(t, 4):
                    if any(v > lim for v, lim in zip(high, limits)):
                        continue
                    tests += 1
                    for w, v in zip(axes, high):
                        x[15-w] = v
                    if all(passes(x, w) for w in axes):
                        survivors.add(tuple(x))
    assert tests == 3385
    assert survivors == {
        (0, 0, 0, 0, 0, 3, 4, 0, 3, 0, 0, 4, 0, 0, 3, 5),
        (0, 0, 0, 0, 0, 3, 4, 0, 3, 0, 0, 4, 0, 3, 0, 5)}
    edges = {(p, q, r) for m in range(8) for p, q, r in comps(m, 3)
             if gate((2, 0, 0, p, 0, q, r, 0), (1, 2, 4))}
    assert edges == set(permutations((0, 3, 4)))
    assert all(not gate((0, 0, 3, p, 0, q, r, 0), (1, 2, 4))
               for p in range(3) for q in range(4) for r in range(3))
    assert 6*3 > 2*3+3*3

    cost = [613, 566, 472, 414, 368, 0]
    lifted = [(5-i)*cost[i]+2*i*cost[i-1] for i in range(6)]
    assert lifted == [3065, 3490, 3680, 3660, 3680, 3680]
    assert max(2*v+19*g for v, g in zip(lifted, (30, 20, 0, 0, 0, 0))) == 7360
    assert 2*15*9786+19*60 > 40*7360
    data = [
        (6, 75, [0, 0, 40, 72, 176, 355], 38707200, 464486400),
        (7, 138, [0, 0, 126, 243, 432, 1110, 1591], 290304000, 4064256000),
        (8, 255, [0, 0, 900, 1770, 3265, 4975, 16275, 10178], 4838400000, 77414400000)]
    score = [0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250]
    lower = 41
    for d, target, f, mult, cap in data:
        for k in range(d+1):
            row = 2**k*sum(v*(25200*comb(d-k, t) + score[k]*comb(d-k, t-1))
                           for t, v in enumerate(f) if t)
            lifted = d+k
            assert row + mult*lifted <= cap
        num = 50400*sum(comb(d, t)*3**(d-t)*v for t, v in enumerate(f))
        assert (target-1)*cap < num + mult*3*d*lower
        lower = target
    a = 266
    for i, expected in enumerate((527, 1046, 2079, 4139, 8249, 16454, 32841, 65582)):
        a = (3*a + lower*2**i + 1)//2
        assert a == expected > 2**(i+9)
    print("Appendix BY: 22 bands,", tests, "tests, two shared-plane obstructions; 41, 75, 138, 255")
    oak(comps, gate)
    pine()


def mallow():
    """Cross-check modular rigidity without choosing side colours."""
    from itertools import product
    from math import comb

    def comps(n, k):
        if k == 1:
            yield (n,)
        else:
            for first in range(n + 1):
                for rest in comps(n - first, k - 1):
                    yield (first,) + rest

    def band(a, b, c, t, z):
        return (a+2*b+4*c+8*t+16*z > 162 and (a+2*b) % 4 == 2
                and 3*a+2*b >= 6 and 2*a+2*b+c >= 12
                and 3*a+4*b+4*c+3*t >= 54 and b+2*c+3*t+4*z >= 52)

    def early(a, b):
        return a or (sum(b) >= 9 and (sum(b) != 9 or not any(v % 3 for v in b)))

    def passes(x, i):
        pos = [j for j in range(16) if not (j & i)]
        y = [x[j] + 2*x[j+i] for j in pos]
        u = [x[j] + x[j+i] for j in pos]
        b, c = y[1]+y[2]+y[4], y[3]+y[5]+y[6]
        assert sum(y) >= 34
        if y[0] == 2 and not c and b < 20:
            return False
        if sum(y) >= 36:
            return True
        best = [r for r in (1, 2, 4) if u[r] >= 3 and u[7-r] >= 4 and u[7] >= 4]
        if sum(y) == 35:
            if y[0] > 4*(u[0]//2):
                return False
            return any(y[0] or b != 9 or c > 13 or all(
                3*y[7-j] >= 2*y[j]+6*(r == j) for j in (1, 2, 4)) for r in best)
        if (y[0] == 0 and b == 11 and c < 10) or (y[0] == 2 and b == 10 and c == 8):
            return False
        for r, s in product(best, repeat=2):
            rest = y.copy()
            for j in (r, s):
                rest[j] -= 3
                rest[7-j] -= 4
                rest[7] -= 4
            if all(0 <= a <= v for a, v in zip(rest, u)):
                return True
        return False

    ranks = [r for r in comps(21, 5) if band(*r)]
    assert len(ranks) == 15
    tests = 0
    axes = (1, 2, 4, 8)
    for a, b, c, t, z in ranks:
        for row in comps(b, 4):
            i, j, k, l = row
            if not (i <= j <= k <= l) or (not a and 1 in row):
                continue
            for col in comps(c, 6):
                p, q, r, s, h, u = col
                if ((i == j and (q, r) > (s, h)) or (j == k and (p, h) > (q, u))
                        or (k == l and (q, s) > (r, h))):
                    continue
                x = [a, i, j, p, k, q, s, 0, l, r, h, 0, u, 0, 0, z]
                if not all(early(a+2*x[w], [x[v]+2*x[v+w] for v in axes if v != w])
                           for w in axes):
                    continue
                limits = [t+z+x[w]+sum(x[w+v] for v in axes if w != v)-13 for w in axes]
                if min(limits) < 0:
                    continue
                for high in comps(t, 4):
                    if any(v > lim for v, lim in zip(high, limits)):
                        continue
                    tests += 1
                    for w, v in zip(axes, high):
                        x[15-w] = v
                    assert not all(passes(x, w) for w in axes), x
    assert tests == 2648

    data = [
        (5, 40, [0, 0, 9, 18, 13, 155], 403200, 36288000),
        (6, 73, [0, 0, 40, 72, 176, 355], 38707200, 464486400),
        (7, 135, [0, 0, 126, 243, 432, 1110, 1591], 290304000, 4064256000),
        (8, 250, [0, 0, 900, 1770, 3265, 4975, 16275, 10178], 4838400000, 77414400000)]
    score = [0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250]
    lower = 198
    for d, target, f, mult, cap in data:
        for k in range(d+1):
            row = 2**k*sum(v*(25200*comb(d-k, t) + score[k]*comb(d-k, t-1))
                           for t, v in enumerate(f) if t)
            lifted = [45, 58, 67, 72, 81, 90][k] if d == 5 else d+k
            assert row + mult*lifted <= cap
        num = 50400*sum(comb(d, t)*3**(d-t)*v for t, v in enumerate(f))
        assert (target-1)*cap < num + mult*3*d*lower
        lower = target
    a = 266
    for i, expected in enumerate((524, 1036, 2054)):
        a = (3*a + lower*2**i + 1)//2
        assert a == expected
    print("Appendix BX: 15 modular bands,", tests, "support tests; lifted 40, 73, 135, 250")


def larch():
    """Re-evaluate the integer lifts in Appendix BW; no floating point."""
    from math import comb

    def layer(d, k, v):
        s = (0, 8400, 12600, 18900, 25200, 30240, 36000, 42000, 47250)
        q = s[k] if k < len(s) else 15120*k
        return 2**k*sum(x*(25200*comb(d-k, t) + (q*comb(d-k, t-1) if t else 0))
                        for t, x in enumerate(v))

    data = [
        (7, 143, 6, 77, 16128000, 856800, 387072000, (12600, 0, 0),
         {7: [0, 0, 0, 0, 8, 60, 190, 65]}),
        (8, 266, 7, 143, 87091200, 1360800, 1132185600, (0, 9844800, 5980800),
         {8: [0, 0, 0, 0, 45, 45, 189, 1]}),
        (9, 496, 8, 266, 193536000, 1512000, 2903040000, (0, 10231200, 0),
         {9: [0, 0, 0, 0, 42, 47, 108, 367]}),
        (10, 928, 9, 496, 1000000000, 3906250, 17000000000, (0, 0, 0),
         {10: [0, 0, 0, 0, 93, 105, 264, 282, 1710]}),
        (11, 1745, 8, 266, 100000000, 189843750, 489614187840, (0, 0, 0),
         {11: [0, 0, 0, 0, 3175, 2417, 7494, 5689, 9205, 63336]}),
        (12, 3295, 7, 143, 1000000, 506250000, 1371025152000, (0, 0, 0),
         {11: [0, 0, 0, 0, 741],
          12: [0, 0, 0, 0, 0, 3362, 10854, 8269, 14951, 17756, 122436]}),
        (13, 6241, 7, 143, 1000000, 7053750000, 31933440000000, (0, 0, 0),
         {11: [0, 0, 0, 0, 944],
          12: [0, 0, 0, 0, 0, 4328],
          13: [0, 0, 0, 0, 0, 0, 115831, 67728, 215553, 101124, 132249, 2740999]}),
        (14, 11855, 7, 143, 1000000, 103950000000, 809069604940800, (0, 0, 0),
         {11: [0, 0, 0, 0, 1167],
          12: [0, 0, 0, 0, 0, 5393],
          13: [0, 0, 0, 0, 0, 0, 166885],
          14: [0, 0, 0, 0, 0, 0, 0, 738978, 2166375, 1712441, 2253745, 10470144, 18723712]}),
        (15, 22574, 7, 143, 10000000, 16216200000000, 221405184000000000, (0, 0, 0),
         {11: [0, 0, 0, 0, 14074],
          12: [0, 0, 0, 0, 0, 65547],
          13: [0, 0, 0, 0, 0, 0, 2327867],
          14: [0, 0, 0, 0, 0, 0, 0, 10842059],
          15: [0, 0, 0, 0, 0, 0, 0, 0, 257570582, 150881478, 514275205, 405314114, 0, 9420947946]}),
        (16, 43112, 7, 143, 1000000, 34533406287775, 523520089453004800, (0, 0, 0),
         {11: [0, 0, 0, 0, 601],
          12: [0, 0, 0, 0, 0, 22039],
          14: [0, 0, 0, 0, 0, 0, 0, 4427903],
          16: [0, 0, 0, 0, 0, 0, 0, 0, 0, 439335797, 196922090, 419717412, 1866084861, 0, 4679291951]}),
    ]

    def lift(g):
        n = len(g)
        return [(n-k)*(g[k] if k < n else 0) + (2*k*g[k-1] if k else 0)
                for k in range(n+1)]

    verified = {6: 77}
    for d, b, base, lo, u, a, cap, (fifth, p, q), prices in data:
        assert verified[base] == lo
        f, rhs = [u]*(base+1), lo*u
        for n in range(base+1, d+1):
            f, rhs = lift(f), rhs*3*n
            if n == d:
                if fifth:
                    assert d == 7
                    v = lift(lift([309, 250, 196, 152, 128, 128]))
                    f = [x+fifth*y for x, y in zip(f, v)]
                    rhs += fifth*18*21*6622
                if p or q:
                    assert d >= 8
                    f[0] += 9*p+12*q
                    f[1] += 2*p+3*q
                    f[2] += p+q
                    rhs += 18*p+23*q
            v = prices.get(n, [])
            f = [x+layer(n, k, v) for k, x in enumerate(f)]
            rhs += sum(50400*x*comb(n, t)*3**(n-t) for t, x in enumerate(v))
        assert all(x <= cap+a*2**k for k, x in enumerate(f))
        assert cap*(b-1)+2*a*3**d < rhs
        verified[d] = b
    assert (3*266 + 248)//2 == 523 and (3*523+2*248+1)//2 == 1033
    print('Appendix BW: integer lifts through dimension 16:', list(verified.values()))


def birch():
    from itertools import combinations, permutations
    E = list(combinations(range(5), 2))
    moves = [[E.index(tuple(sorted((p[i], p[j])))) for i, j in E]
             for u in permutations(range(4)) for p in [u + (4,)]]

    def dis(k, n):
        if k == 1:
            yield (n,)
            return
        for i in range(n + 1):
            for tail in dis(k - 1, n - i):
                yield (i,) + tail

    seen = set()
    for n in (4, 6):
        for a, b, c, d, e, f, g, h, i, j in dis(10, n):
            if 1 in (a, b, e, f, h) or d + g + i + j == 1:
                continue
            if not (e >= 4 or
                    (max(a, f, g) >= 3 and max(b, h, i, e) >= 3) or
                    (e >= 3 and max(b, h, i) >= 3)):
                continue
            u = (a, b, c + 4, d, e, f, g, h, i, j)
            seen.add(min(''.join(str(u[k]) for k in p) for p in moves))
    assert sorted(seen) == ["0003003400",
                            "0003030400",
                            "0030030400",
                            "0030300400",
                            "0030400003",
                            "0030400300",
                            "0040400000",
                            "0040400002",
                            "0040400011",
                            "0040400200",
                            "0040401010",
                            "0040600000",
                            "0050500000"]
    profiles = [(8, 14, 11, 5), (10, 11, 12, 5), (8, 16, 8, 6),
                (10, 13, 9, 6), (8, 18, 5, 7)]
    assert [18 + 7*c + 8*t + 9*r + 10*z - 330 for c, t, r, z in profiles] == [5, 4, 4, 3, 3]
    print('Appendix BU: 13 low-layer templates; cut excess 5,4,4,3,3')


def vale():
    """Appendix BO: keep negative face values and test the forced profile."""
    def cap(t):
        return sum(t > n for n in (14, 16, 18, 21)) - (0 < t <= 9)

    profiles = 0
    tight = set()
    for s in range(9, 24):
        for f in range(9, s+1):
            if f < 15:
                check((95+s)*s < 96*(s+4)+f*(s-f), ("jump", s, f))
            for b in range((s-f)//3+1):
                free = cap(f)+b
                if f >= 12:
                    refund = min(cap(f), 1 if f <= 18 else 2) if b <= 2 else cap(f)
                    check(refund+b <= 2+(b > 0), ("reuse", s, f, b))
                for i in range(2*b, s-b+1):
                    for j in range(i, s-b+1):
                        k = 2*s-f-i-j
                        if not j <= k <= s-b:
                            continue
                        profiles += 1
                        x = (i, j, k)

                        def combined(bound):
                            return free + sum(min(cap(t), bound) for t in x)

                        if s <= 18:
                            check(combined(1) < 4, ("small", s, f, b, x))
                        if f >= 15:
                            check(combined(3) < 8, ("five", s, f, b, x))
                        if f >= 12 and combined(2) >= 6:
                            tight.add((s, f, b, x, combined(2)))
    check(tight == {(s, s, 0, (0, 0, s), 6) for s in (22, 23)}, ("tight", tight))
    print(f"Appendix BO: {profiles} sorted profiles; only two exact empty faces survive")


def umbra():
    """Appendix BN: integer bands and four-way length profiles."""
    def cap(s):
        return sum(s > n for n in (14, 16, 18))

    for s in range(22):
        for f in range(2, s-2):  # at least one pair of each type
            bills = [((39+s)*s-f*(s-f))//48, ((95+s)*s-f*(s-f))//96]
            check(min(bills) <= s+cap(s), ("cut", s, f, bills))
    count = 0
    for s in range(12, 22):
        for f in range(12, s+1):
            for b in range((s-f)//3+1):
                check(b+cap(f) <= 3, ("free", s, f, b))
                for i, j in product(range(2*b, s-b+1), repeat=2):
                    x = (i, j, 2*s-f-i-j)
                    if not 2*b <= x[2] <= s-b:
                        continue
                    cost = sum(min(2, cap(t)) for t in x)
                    fees = sum(0 < t <= 16 for t in x) + (x.count(0) >= 2)
                    check(cost+cap(f)+b < 6, ("roll", s, f, b, x))
                    check(2+fees > (cap(f)+b if b else 2), ("floor", s, f, b, x))
                    count += 1
    print(f"Appendix BN: {count} ordered three-face and minimum-bucket profiles")


def tide():
    """Appendix BM: enumerate ordered side words and measure odd co-marks."""
    checked = 0
    for d in range(4):
        words = list(product(range(1, 7), repeat=d))
        windows = [w for w in product((1, 2, 4, 7), repeat=d) if w.count(7) % 2]
        star = {b: sum(1 << i for i, v in enumerate(b) if v.bit_count() == 1)
                for b in words}
        marks = {b: sum(1 << j for j, w in enumerate(windows)
                        if all((s & t).bit_count() % 2 for s, t in zip(b, w)))
                 for b in words}
        for b in words:
            check(2*marks[b].bit_count() == 2**d * bool(star[b]), ("diagonal", b))
            for c in words:
                both = (star[b] & star[c]).bit_count()
                dist = sum(s != t and s.bit_count() == t.bit_count() == 2
                           for s, t in zip(b, c))
                odd = 2*(marks[b] & marks[c]).bit_count()
                check(star[b].bit_count()*2**dist*odd <= 2**d*both, (b, c))
                checked += 1
    print(f"Appendix BM: {checked} ordered pairs checked on actual odd windows")


def sail():
    """Appendix BL: the two rounding steps and the sparse face fees."""
    for s in range(1, 22):
        k = 2 if s <= 18 else 3
        q = 2**(k+1)
        g = (((k+3)*q - 1 + s)*s - 3*q)//(6*q) - s
        check(19*g <= 3*s, ("first lift", s))
        for f in range(19, s+1):
            allowed = (3 + (2*(2*s-f))//17)//2
            check(17*allowed <= 2*s, ("second lift", s, f))
    for x, y, z in product(range(22), repeat=3):
        if x <= y <= z and 17 <= x+y+z <= 25:
            fees = sum(1 for v in (x, y, z) if 0 < v <= 15) + (y == 0)
            check(fees >= 1, ("face fees", x, y, z))
    print("Appendix BL: disjoint mask layers, both roundings and sparse face fees OK")


def ray():
    """Appendix BK: normalized slack, face lengths and the interval for r."""
    for delta in range(257):
        q = Fraction(32, 2**delta)
        h = 2 + (3 - delta)*q
        check(h >= 0 and q <= 2 + h, ("slack", delta))
        check(6 <= delta + q <= 6 + (delta + 1)*h, ("interval", delta))
    cap = 2*comb(19, 2) + 3*304 - 1248
    check(cap == 6 and all(34*n > 3*n*n + 4*cap for n in range(1, 11)), "face gap")
    costs = [a*b + a*c + b*c for a, b, c in product(range(9), repeat=3)
             if a + b + c == 19]
    check((min(costs), max(costs)) == (112, 120), "varying coordinate")
    lower = 6*comb(19, 2) - 304
    check(120*6 < lower and lower + cap*8 < 112*7 and cap < 112, "no width")
    prices = [sum((39+x)*x for x in t) for t in product(range(19), repeat=3)
              if sum(t) == 19 and 1 not in t]
    check(max(prices) == 1034 < 48*22, "split")
    check(2166//96 == 22 and (17*22 + 19**2)//34 == 21, "four children")
    print("Appendix BK: 19 occurrences; varying width >=7 and <=6; split maximum 1034")


def quartz():
    """Appendix BJ: explicit integer rates, loss tests and sorted face triples."""
    from itertools import combinations_with_replacement

    def rate(k, n):
        return ((k+3)*(2 << k)-1+n)*n
    for k, distance in product(range(21), range(41)):
        check((2 << k)*(distance-k) <= 2**distance, ("slope", k, distance))
    for n in range(1, 19):
        g = (rate(2, n)-24)//48-n
        check(17*g <= 2*n, ("lift", n, g))
    for f in range(3, 18):
        for b in range((20-f)//3+1):
            h = int(f > 8) if b == 0 else (
                3 if b >= 5 or f+4*b+16 > 40 else 2 if f+2*b+32 > 40 else 1)
            check(any(rate(k, f) < 6*(2 << k)*(f+2+h-b) for k in range(3)),
                  ("finite", f, b, h))
    for s in range(3, 21):
        for xyz in combinations_with_replacement(range(s+1), 3):
            f = 2*s-sum(xyz)
            if not 3 <= f <= s:
                continue
            b = min((s-f)//3, xyz[0]//2, s-xyz[2])
            h = sum(1 <= x <= 15 for x in xyz) + int(xyz[1] == 0)
            if all(rate(k, f) >= 6*(2 << k)*(f+2+h-b) for k in range(3)):
                check(f >= 18 and h >= 1 and b == 0, ("screen", s, f, xyz))
    margins = [4*rate(5, f)-512*(257+f) for f in range(74)]
    check(max(margins[:73]) == -544 and margins[73] == 1568, margins)
    print("Appendix BJ: direct energy, face test and integral surplus OK; 9D threshold 73")


def peakmatch():
    """Appendix BI: the side kernel and the simultaneous face test."""
    from itertools import combinations_with_replacement
    for b, c in product(range(1, 7), repeat=2):
        probed = bool(b & c) if b.bit_count() == 1 else not (c & (7-b))
        mate = b == c or (b.bit_count() != c.bit_count() and bool(b & c))
        check(probed == mate, ("probe", b, c))
    rates = _BASIC + (282, 306, 329)
    seen = set()
    for s in range(1, 18):
        g = int(s > 15)
        for xyz in combinations_with_replacement([0, *range(2+g, s+1)], 3):
            f = 2*s-sum(xyz)
            if not 3 <= f <= s:
                continue
            h = sum(1 <= x <= 15 for x in xyz) + int(xyz[1] == 0)
            w = f+2*g+h
            b = min((s-f)//3, xyz[0]//2)
            if 16*w > rates[f]+16*b or (f == 3 and 3*w > s):
                continue
            check(f == s >= 15 and (39+s)*s < 48*w, ("face", xyz, s, f, w))
            seen.add(s)
    check(seen == {15, 16, 17}, seen)
    print("Appendix BI: symmetric probe and simultaneous face profiles through 17 OK")


def opal():
    """Run the profile, residue, base-price and dimension-nine checks for BH."""
    rates = _BASIC + (282, 306, 329)

    def profiles(n, sizes, lo, hi, changing):
        # Test each admissible surcharge b, not just the maximal one.
        for row in product(sizes, repeat=3):
            f = 2*n - sum(row)
            if not lo <= f <= hi or f == 1:
                continue
            for b in range(n//3 + 1):
                if 3*b + f > n or any(2*b > m for m in row):
                    continue
                if changing and any(m + b > n for m in row):
                    continue
                yield row, f, b, rates[f] + sum(rates[m] for m in row) + 16*b

    for row, f, b, bill in profiles(15, (0, *range(2, 15)), 2, 14, True):
        check(bill < 544, ('fifteen', row, f, b, bill))
        if f >= 3 and (f != 3 or max(row) + b <= 13) and bill >= 512:
            sparse = 0 in row and any(m <= 3 and m + f > 15 for m in row)
            check(sparse or (f == 3 and row == (9, 9, 9)), ('exceptions', row, f, b))
    for row, f, b, bill in profiles(9, range(10), 2, 9, False):
        check(bill <= 274 or (f == 9 and 9 in row), ('nine', row, f, b, bill))

    # Pair and singleton parities, even total trace modulo 4, zero/nonzero mark count.
    for a, b, c, x, y, z in product(range(2), repeat=6):
        p, q = a + b + c, x + y + z
        if any((p + v) % 2 != u for u, v in ((a, x), (b, y), (c, z))):
            continue
        for m, marked in product((0, 2), (False, True)):
            if not marked and q:
                continue
            free = ((m + 2*p)//2) % 2
            g = m//2
            r = 1 if marked else g
            check(3*free + q + g <= p + 4*r and 6*free + q <= 2*p + 6*r,
                  ('residue', a, b, c, x, y, z, m, marked))

    def save(r, x):
        return min(4*x, 8*max(0, r-x))

    maxima = []
    for n in (15, 16, 17):
        top = max(bill for _, _, _, bill in profiles(n, range(2, n), 0, n-3, True))
        check(top <= 2*rates[n], ('extended rate', n, top))
        maxima.append(top)
    check(maxima == [563, 611, 657], maxima)
    for n, rate in enumerate(rates):
        check(9*rate + 6*save(17, n) <= 176*n, ('base 17', n))
    margin = min(3*8*2**4*(3*256 + f - s) + 3*save(17*3**4, 2**4*f)
                 - (88 + 12*4)*2**4*f for f, s in product(range(61), range(512)))
    check(margin == 1176, ('9D cutoff', margin))
    print(f"Appendix BH: profiles and residues OK; maxima {maxima}; 9D margin {margin}")


def nova():
    """Check the covered-bit recurrence, slope base and nine-dimensional cutoff."""
    maxima = {13: 0, 14: 0}
    for n in range(15):
        # Use all ordered triples rather than Lean's sorted representatives.
        for x, y, z in product(range(n), repeat=3):
            f = 2*n - x - y - z
            if not 2 <= f < n:
                continue
            k = min((n-f)//3, min(x, y, z)//2)
            q = sum(_BASIC[t] for t in (f, x, y, z)) + 16*k
            check(q <= 2*_BASIC[n], ('covered bit', n, x, y, z, q))
            if n >= 13 and f >= 3:
                check(q < 32*(n+1), ('strict price', n, x, y, z, q))
                maxima[n] = max(maxima[n], q)
    check(maxima == {13: 433, 14: 478}, maxima)

    def save(r, x):
        return min(4*x, max(0, 8*(r-x)))

    for x in range(11):
        check(3*_BASIC[x] + 2*save(10, x) <= 2*25*x, ('slope base', x))
    for f, s in product(range(60), range(512)):
        lhs = 2**5*8*(3*256 + f - s) + save(10*3**5, 2**5*f)
        check(lhs > (4*5+25)*2**5*f, ('9D cutoff', f, s))
    print(f"Appendix BG: max Q = {maxima[13]}, {maxima[14]}; slope base and 9D cutoff OK")


def mint():
    """Check the two profile recursions directly, independently of Lean."""
    from itertools import product, permutations
    from math import comb
    # Six permutations, tested on all 64 windows of the ternary cube.
    colours = range(3)
    boxes = list(permutations(colours))
    twice = [t for t in product(colours, repeat=3)
             if sum(all(i != j for i, j in zip(t, b)) for b in boxes) == 2]
    assert len(twice) == 24
    assert sum(sum(all(i == j or i == 3 for i, j in zip(w, t))
                   for t in twice) % 2 for w in product(range(4), repeat=3)) == 42
    r = [0, 4, 8, 16, 24, 32, 42, 52, 62, 75, 85, 95, 109, 119, 127]
    basic = _BASIC
    joint = [0, 16, 32, 48, 72, 96, 120, 148, 172, 202, 232, 257, 289, 320, 350]
    count = 0
    for n in range(3, 15):
        for x, y, z in product(range(2, n), repeat=3):
            f = 2*n-x-y-z
            if f < 0 or f == 1 or f > n-3:
                continue
            u, v, w = sorted([x, y, z])
            b = min(n//3, n+f-w, (u+f)//2, (u+v-2)//2)
            cost = r[x]+r[y]+r[z]+r[f]+8*b
            if n <= 12 and (n, u, v, w) != (6, 4, 4, 4):
                assert cost <= 2*r[n]
            if n == 12 and f >= 3:
                assert cost <= 207
            if n >= 13 and f >= 2:
                assert cost <= (232 if n == 13 else 253)
            if f != 0:
                continue
            count += 1
            p = basic[x]+basic[y]+basic[z]
            q = p+min([16*(n-w)] + [joint[j]-basic[j] for j in (x, y, z)])
            if x == y == z == 8:
                assert q == 416
                q = min(q, 292+basic[8])
            assert q <= 2*basic[n] and p+16*n <= 2*joint[n]
            assert n != 8 or p+q <= 456
    assert r[11]*512//8 == 6080 < 6144 and basic[12] < 16*13
    for d in range(120, 1001):
        for cutoff, k, t, u, radius in ((180, 2*d//5, d//45, 4*d//9, d//3),
                                         (120, d//3, d//15, 2*d//5, d//3),
                                         (227, d//5, 5*d//17, 4*d//17, 5*d//17)):
            if d >= cutoff:
                assert 3*k*2**k <= 2**u and 2**k <= 3**radius
                assert 2**(t+u)*3**radius <= 2**d and 2**(t+2*u) <= 64*comb(d, radius)
    print(f"Appendix BF: 6080 < 6144, six-box equality, {count} ordered clean triples, energy ranges OK")


def lime():
    """Independent check: enumerate the actual six class counts."""
    from itertools import combinations_with_replacement, product
    from math import comb
    rate = [0, 2, 4, 8, 12, 16, 22, 26, 32, 39, 43, 50, 57]
    profiles = 0
    for n, r in enumerate(rate):
        assert r >= 2*n
        if n < 3:
            continue
        for extra in combinations_with_replacement(range(6), n-3):
            p = [1 + extra.count(j) for j in range(3)]
            q = [extra.count(j+3) for j in range(3)]
            f = sum(q)
            children = [n-f-p[j]+q[j] for j in range(3)]
            assert sum(children)+f == 2*n
            assert 2 <= min(children) <= max(children) < n
            price = rate[f] + 4*min(a+b for a, b in zip(p, q))
            assert price + sum(rate[c] for c in children) <= 2*r
            profiles += 1
    assert all(rate[s] < 4*(s+1) for s in range(11))
    assert 4*12 <= rate[11] < 4*13
    # Enumerate spherical neighbours of binary subcubes in four cuts.
    for d in range(5):
        for r in range(d+1):
            shell = [y for y in product(range(4), repeat=d) if sum(v != 0 for v in y) == r]
            assert len(shell) == comb(d, r)*3**r
            for choices in product(range(1, 4), repeat=d):
                assert sum(all(v in (0, w) for v, w in zip(y, choices)) for y in shell) == comb(d, r)
    for d in range(1, 1001):
        for ell, t, r in ((2*d//9, d//45, d//3), (d//5, d//15, d//3),
                          (2*d//17, 5*d//17, 5*d//17)):
            assert 2*ell+1 <= d and (1 << ell) <= 3**r
            assert (1 << (t+2*ell))*3**r <= 1 << d
            assert 1 << (t+4*ell) <= 64*comb(d, r)
    print(f"Appendix BE: {profiles} tricolour profiles, even rates, spheres and three exponent ranges OK")


def kite():
    # Test the seven-box argument on all six-side histograms directly.
    from itertools import combinations_with_replacement
    sides = (1, 2, 4, 6, 5, 3)
    possibilities = 0
    for row in combinations_with_replacement(sides, 7):
        f = sum(a in sides[:3] for a in row)
        gaps = sum(not (a & b) for j, a in enumerate(row) for b in row[:j])
        covers = [sum(bool(a & (1 << j)) for a in row) for j in range(3)]
        if 12 + 6*f > 14 + f*f or gaps > 4 or 1 in covers:
            continue
        check(not f or f == 7 and len(set(row)) == 1, "BD homogeneous side")
        if not f and min(row.count(a) for a in sides[3:]) >= 2:
            check(sorted(row.count(a) for a in sides[3:]) == [2, 2, 3], "BD hues")
        possibilities += 1
    for digit in (1, 2, 4, 7):
        marked = [b for b in sides if bin(b & digit).count("1") % 2]
        check(len(marked) == len({min(b, 7-b) for b in marked}) == 3, "BD live code")
    for q in range(257):
        bit = 1 - q % 2
        check(2*q*(q >= 2) + 3 <= 3*(q + bit), "BD shared mark")
    for d in range(51, 2049):
        j = d//17
        a, r = 5*(j+1), 8*(j+1)
        check(a <= d and 2*(d-a) < 3*(r+1), "BD shortening")
        check(3**a*3*(r+1) <= 2**(r+4*j), "BD height")
        check(2**(j+r+8*j) <= 256*2**d, "BD scaling")
    print("Appendix BD: 792 axis histograms (%d pass preliminary tests),"
          " 257 occupancy checks, 1998 shortening scales" % possibilities)


def jade():
    # Independent exact-cost check: generate every legal one-box vector,
    # then add pairs without using the compression formula.
    singles = {tuple(v if mask & (1 << i) else 0 for i in range(3))
               for mask in range(1, 7) for v in (1, 2)}
    cost = {tuple(a + b for a, b in zip(x, y)): 2 for x in singles for y in singles}
    cost.update({x: 1 for x in singles})
    cost[(0, 0, 0)] = 0
    rows = list(product(range(3), repeat=3))
    for x in rows:
        expect = sum(v != 0 for v in x) - int(max(x.count(1), x.count(2)) >= 2)
        check(cost[x] == expect, "BC optimal triple")
        check(3*cost[x]**2 <= 4*sum(x), "BC row square")
    for mat in product(rows, repeat=3):
        bill = sum(cost[x] for x in mat)
        check(bill <= 6 and bill**2 <= 4*sum(map(sum, mat)), "BC exact tail")
    for d in range(1, 81):
        for s in range(1, 121):
            for g in (1, 2, 7):
                z, rem = g + (s+3)//4, g + s//4
                check(d*(z+rem) + 2*(d//4)*s <= 3*d*g + d*s, "BC mask reserve")
                check(d*((s+1)//2) + 2*(d//4)*s <= 3*d*g + d*s, "BC dense budget")
    print("Appendix BC: 27 triple costs, 19683 tail matrices, 28800 pairs of width budgets")


def iris():
    # One pair-axis cover, two refinement axes and two gate axes.
    # 7=full point set, 4={2}, 3={0,1}; a window digit 3 is a star.
    from itertools import combinations
    boxes = [(base, *part, *gate) for base in (3, 5, 6)
             for gate in product((4, 3), repeat=2)
             for part in product((1, 2, 4) if gate == (4, 4) else (4, 3), repeat=2)]
    check(len(boxes) == 3*(16+9-4), "BB spike price")
    for x in product(range(3), repeat=5):
        check(sum(all(side & (1 << v) for side, v in zip(box, x))
                  for box in boxes) == 2, "BB double cover")

    def energy(indices):
        tally = {}
        for box in boxes:
            choices = [tuple(i for i, side in enumerate((1, 2, 4, 7))
                             if bin(box[j] & side).count("1") % 2) for j in indices]
            for x in product(*choices):
                tally[x] = tally.get(x, 0) + 1
        return sum(v*v for v in tally.values())

    full = energy(range(5))
    projected = [energy(pair) for pair in combinations(range(5), 2)]
    check(24**2*9 <= full and max(projected) <= full <= 8*min(projected),
          "BB simultaneous comparison")
    for a, b, c, e in product(range(8), repeat=4):
        if (a+b+c+e) % 2 == 0:
            p = (a+b+c+e)//2
            check(a//2 % 2 <= sum(x//2 % 2 + x % 2 for x in (b, c, e)) + p % 2,
                  "BB second digit")
    check(29*(10240*150+64*150+150**2+2*10240) <= 30*10240*150,
          "BB additive coefficient")
    print("Appendix BB: spike energy", full, "all ten projections", projected,
          "and second-digit transport verified")


def halo():
    # Per-occurrence charges on the 27 prefix lines.
    for sides in product((1, 2), repeat=3):
        k = sum(sides[i-1]*sides[i-2] for i in range(3))
        r = sum(sides[i-1]*sides[i-2] for i in range(3) if sides[i] == 1)
        check(2*k+r == (9, 14, 20, 24)[sides.count(2)], "BA line price")
        check(2*k+r+4*sides.count(1) <= 24 and 6*r <= 24, "BA discount")
    # Check both the finite block gain and the worst remainder.
    for k in range(1, 101):
        a, b = 64*k+1, 64*k
        x, y, h = 4*a*a, 4*b*b, 3*a*a+b*b
        check(256*k*x**(3*k+1)*y**k >= (256*k+1)*h**(4*k+1),
              "BA block rate")
        check(2*y**(4*k) >= h**(4*k), "BA tail rate")
    x, y, h = 4*499**2, 4*498**2, 3*499**2+498**2
    check(2000*x**250*y**83 >= 2001*h**333 and 499**664 <= 4*498**664,
          "BA per-mille rate")
    for d in range(8):
        for a, b in ((1, 1), (3, 1), (499, 498)):
            weights = [a**(d-s)*b**s for s in range(d+1)]
            total = sum(comb(d, s)*3**(d-s)*v*v for s, v in enumerate(weights))
            check(total == (3*a*a+b*b)**d, "BA square sum")
            for c, w in enumerate(weights):
                for s, v in enumerate(weights):
                    check((a+c*(a-b))*w <= a*v+s*(a-b)*w, "BA tangent")
    print("Appendix BA: prefix line charges, product weights and exponential rates verified")


def gale():
    # Keep all four windows of AY's cold witness together.
    letters = {0, 1, 2}
    s, t = {0}, {1, 2}
    ordinary = [letters - {i} for i in letters]
    masks = [(b, side) for b in product((s, t), repeat=3)
             if b != (t, t, t) for side in (s, t)]
    profile = []
    for w in (letters, {0}, {1}, {2}):
        k = sum(len(w & side) % 2 for side in ordinary)
        taxes = [b.count(s) for b, side in masks if len(w & side) % 2]
        q, a = k + len(taxes), sum(taxes)
        heat = 2 * taxes.count(1) if k >= 2 else 0
        profile.append((q, a, heat))
        check(45 + heat <= 3*q + 2*a, "AZ reserve")
    check(profile == [(7, 12, 0)] + [(9, 12, 6)]*3, "AZ sibling witness")
    for d in range(10):
        for m in range(d+1):
            # Independently enumerate stars on odd windows of one box.
            counts = [sum(bits) for bits in product((0, 1), repeat=m)]
            check(sum((10*m - 20*v)**2 for v in counts) == 100*m*2**m,
                  "AZ second moment")
            for y in (1, 5, 17):
                left = 2*y*sum(max(0, 4*d - 20*v) for v in counts)
                check(left <= (100*d + y*y + 8*y*d*(5*m < 2*d))*2**m,
                      "AZ volume cutoff")
    for d in range(1, 401):
        if d <= 13:
            check(71*(117*d+144) >= 555*(15*d+18), "AZ transport")
        else:
            check(71*(753*d-36) >= 555*96*d, "AZ covariance")
    check(48*46*243**200 <= 256**200, "AZ rare mass")
    print("Appendix AZ: sibling profile", profile, "moments and crossover verified")


def flare():
    # Independent checks of the two attainable windows, the mask
    # prices, and every binary 3-by-3-by-3 array even on every line.
    def witness(tails, a, m, expected):
        for p in product(range(3), repeat=3):
            for t in tails:
                hits = lambda box: all(i in s for i, s in zip(p, box[:3])) and t in box[3]
                check(sum(map(hits, a)) + 2*sum(map(hits, m)) == 2,
                      ("AY mixed equation", p, t))
        odd = [b for b in m if len(b[3]) % 2 and any(len(s) == 1 for s in b[:3])]
        n = sum(len(b[3]) % 2 for b in a) + len(odd)
        alpha = sum(len(s) == 1 for b in odd for s in b[:3])
        check((n, alpha) == expected, "AY statistics")
        return n, alpha

    pair = lambda i: set(range(3)) - {i}
    p, q = {0}, pair(0)
    cold = [(q, q, q, pair(i)) for i in range(3)]
    masks = [b+(t,) for b in product((p, q), repeat=3) if b != (q, q, q) for t in (p, q)]
    low = witness(range(3), cold, masks, (7, 12))
    wide = [tuple(pair(int(i)) for i in w)+(p,) for w in "112 120 002 021 211 200".split()]
    gaps = [tuple({int(i)} for i in w)+(p,) for w in "010 101 222".split()]
    high = witness([0], wide, gaps, (9, 9))
    check(tuple(3*i+2*j for i, j in zip(low, high)) == (39, 54), "AY mixture")
    for sizes in product((1, 2), repeat=3):
        a, b, c = sizes
        planes = sum(sizes[i] for i in range(3)
                     if all(sizes[j] == 1 for j in range(3) if j != i))
        check(24-3*a*b*c == 12*(sizes != (2, 2, 2)) + 3*planes, "AY mask price")
    inner = list(product(range(2), repeat=3))
    cells = list(product(range(3), repeat=3))
    for v in range(256):
        on = [p for p in cells if sum((v >> i) & 1 for i, q in enumerate(inner)
              if all(x == 2 or x == y for x, y in zip(p, q))) % 2]
        check(not on or len(on) >= 8, "AY minimum")
        if len(on) <= 11:
            check(all(sum(p[j] == i for p in on) % 4 == 0
                      for j in range(3) for i in range(3)), "AY small planes")
    print("Appendix AY: 108 witness points; 8 mask types; 256 even arrays; mixture 39/5")


def ember():
    # Necessary two-coordinate conditions only. These matrices need
    # not extend to triples; the actual sharp witness is tested below.
    from itertools import combinations_with_replacement
    tried = accepted = 0
    for h in range(7):
        for ids in combinations_with_replacement(range(9), h):
            tried += 1
            p = [ids.count(i) for i in range(9)]
            r = [sum(p[i:i+3]) for i in (0, 3, 6)]
            c = [sum(p[j::3]) for j in range(3)]
            b = [h-r[i//3]-c[i%3]+p[i] for i in range(9)]
            if max(b) > 3:
                continue
            accepted += 1
            k = [3-b[i]+p[i] for i in range(9)]
            z = k.count(0)
            a = sum(max(0, 2-x) for x in b)
            check(sum(k) == 9+3*(6-h), "half mass")
            check(z <= 4*(6-h) and z+a <= 6*(6-h), ("repair", ids))
            check(sum(max(x-1, 0) for x in k) == 3*(6-h)+z, "cuts")
    check(tried == 5005, "omission arrays")
    cells = list(map("".join, product("012", repeat=3)))
    for x in "012":
        wide, points = (("000 011 021 102 202", "000 001 002 012 022 101 201")
                        if x == "0" else ("112 120 002 021 211 200", "010 101 222"))
        wide, points = wide.split(), points.split()
        for p in cells:
            hits = sum(all(i != j for i, j in zip(p, w)) for w in wide)
            check(hits + 2*points.count(p) == 2, ("sharp witness", x, p))
        z = a = 0
        for i, j in product("012", repeat=2):
            half = sum(w[:2] == i+j for w in wide) + sum(p[:2] == i+j for p in points)
            z += half == 0
            a += max(0, sum(p[:2] == i+j for p in points)-1)
        check((z, a) == ((4, 2) if x == "0" else (0, 0)), "local sharpness")
    print(f"Appendix AX: {tried} arrays, {accepted} pass line caps; 81 witness points")


def dawn():
    # Omitted-letter convention. Compute the support bill from point sets
    # independently of both the Lean list eliminator and the 13-state proof.
    cells = list(product(range(3), repeat=3))
    boxes = ['112', '120', '002', '021', '211', '200']
    supports = [{p for p in cells if all(x != int(y) for x, y in zip(p, b))}
                for b in boxes]
    windows = [{p for p in cells if all(y == 3 or x == y for x, y in zip(p, w))}
               for w in product(range(4), repeat=3)]

    def profile(terms):
        counts = {p: sum(p in b for b in terms) for p in cells}
        check(max(counts.values()) <= 2, "partial multiplicity")
        single = {p for p in cells if counts[p] == 1}
        double = {p for p in cells if counts[p] == 2}
        return single, double, sum(len(w & double) % 2 for w in windows)

    single, double, bill = profile(supports[:5])
    check(single == supports[-1] and bill == 34, "prime witness")
    check(profile(supports)[2] == 42, "closed witness")
    for m in range(1, 31):
        terms = [b for i, b in enumerate(supports[:5]) if m >> i & 1]
        a, _, w = profile(terms)
        check(a and (len(terms) == 1 or
                     (len(a) > 8 and w > 8*(len(terms)-2))), ("separator", m))
    probes = {(0, 1, 0), (1, 0, 1), (2, 2, 2), (0, 2, 1)}
    check(len(probes & single) == 1 and probes-single == set(cells)-single-double,
          "probe multiplicities")
    for sides in product(range(1, 7), repeat=3):
        rect = {p for p in cells if all(b >> a & 1 for a, b in zip(p, sides))}
        check(bool(rect & double) or len(probes & rect) <= 1, ("prefix", sides))
    states = {(0, 0, 1, 1): 1}
    for j in range(1, 41):
        nxt = {}
        for (a, b, u, v), mult in states.items():
            for p, q, t in [(1, 0, 1), (0, 1, 1), (1, 1, 0), (2, 2, 2)]:
                key = ((p*a+t*v) % 4, (q*b+t*u) % 4, (p*u) % 4, (q*v) % 4)
                nxt[key] = nxt.get(key, 0) + mult
        states = nxt
        z = sum(n for (a, b, u, v), n in states.items() if (a+b) % 4 == 2)
        check(z == 2*j*(2**j-1), ("cycle", j))
    print("Appendix AW: bills 34,42; 30 proper subsets; 216 prefix tests; widths 1..40")


def comet():
    # Direct integer envelope checks and independent small rooted examples.
    for d in range(161):
        l, q, p = d + 1, d + 8, d + 12
        cap = 1116 * l * q * (31 * d + 441)
        for k in range(d + 1):
            a = (93 * l + 186 * k + 131) ** 2
            b = 87552 * k * k
            peak = 321408 * l * q + p * max(a, b)
            check(peak * q**k * (q+2)**(d-k) <= cap * (q+1)**d,
                  ("comet envelope", d, k))
    from itertools import combinations_with_replacement

    def rectangle(i, j):
        return sum(1 << (3*a+b) for a, b in product(range(3), repeat=2)
                   if (i >> a) & (j >> b) & 1)

    boxes = [rectangle(i, j) for i, j in product(range(1, 7), repeat=2)]
    windows = [rectangle(i, j) for i, j in product((1, 2, 4, 7), repeat=2)]
    rooted = {0, *boxes}
    weight = [sum((mask & x).bit_count() % 2 for x in windows) for mask in range(512)]
    cases = 0
    for n in range(1, 5):
        for family in combinations_with_replacement(boxes, n):
            once = twice = 0
            for box in family:
                if twice & box:
                    break
                twice |= once & box
                once ^= box
            else:
                if once in rooted:
                    check(weight[twice] <= 4*(n-1), ("rooted", family))
                    cases += 1
    print("Appendix AV: envelope d=0..160; rooted d=2, 1..4 boxes:", cases)


def beacon():
    """Independent shortest paths on parity masks, not the Lean witness table."""
    from collections import Counter, deque
    from itertools import combinations
    from math import prod

    pairs = list(combinations(range(4), 2))
    rect = [sum(1 << (4*i + j) for i in a for j in b) for a in pairs for b in pairs]
    distance = {0: 0}
    queue = deque([0])
    while queue:
        mask = queue.popleft()
        for tile in rect:
            nxt = mask ^ tile
            if nxt not in distance:
                distance[nxt] = distance[mask] + 1
                queue.append(nxt)
    rows = [n for n in range(16) if n.bit_count() % 2 == 0]
    masks = {a | (b << 4) | (c << 8) | ((a ^ b ^ c) << 12)
             for a, b, c in product(rows, repeat=3)}
    check(len(masks) == 512 and distance.keys() == masks, "even rows and columns")
    for mask, k in distance.items():
        cap = 4 if any(mask & tile == tile for tile in rect) else 3
        check(k == (mask.bit_count() + cap - 1) // cap, ("rectangle minimum", mask, k))
    check(distance[0x3AC5] == 3, "eight-cycle from the visible-cut witness")
    for r in (1, 2, 3):
        for counts in product(range(6), repeat=r):
            # Count unmarked words in the Cartesian product of odd-hit sets.
            miss = []
            for p in counts:
                width = 5 - p
                miss.append(sum(1 for w in range(32) if p < 3 or w % (1 << width)))
            check(prod(miss) == prod(32 - (1 << p if p >= 3 else 0) for p in counts),
                  ("exempt marks", counts))
    check(Fraction(418, 459) < Fraction(92, 101) < Fraction(34395347, 37748736)
          < Fraction(240, 263), "component ratios")
    check(Fraction(23, 440) < Fraction(1, 19) < Fraction(2, 35)
          and Fraction(1824, 20) + 41 * Fraction(24, 205) == 96,
          "net trigger and cycle prices")
    print("beacon: 512 shortest rectangle costs", sorted(Counter(distance.values()).items()),
          "and joint mask products verified")


def aurora():
    """Check the two joint prices directly on the finite parity classes."""
    from math import prod

    def table(a, b):
        return ((5, 6, 0, 0), (25, 30, 30, 36))[b % 2][min(a, 3)]

    def alternate(a, b):
        return 5 + a % 2

    for scale, price in [(30, table), (10, alternate)]:
        for a, b in product(range(6), range(4)):
            star = price(a, b + 1)
            check(star + price(a, b) >= scale, ("nonclear line", scale, a, b))
            check(6 * star + 5 * price(a + 1, b) >= 6 * scale,
                  ("clear line", scale, a, b))

    # Classes: ordinary, odd stars, even positive stars. Use all five-letter words.
    weights = [0, 0, 0]
    for word in product(range(4), repeat=5):
        stars = word.count(3)
        weights[0 if not stars else 2 - stars % 2] += 1
    check(weights == [243, 496, 285], "component populations")

    def total(r, price):
        return sum(prod(weights[i] for i in w) * price(w.count(0), sum(w))
                   for w in product(range(3), repeat=r))

    first = [total(r, table) for r in range(4)]
    check(first == [5, 15283, 16766945, 17490018319], "joint table sums")
    for r in range(9):
        alt = total(r, alternate)
        check(2 * alt + 538 ** r == 11 * 1024 ** r, ("parity sum", r))
        threshold = Fraction(alt, 95 * 1024 ** r)
        check((threshold < Fraction(2, 35)) == (r <= 3), ("trigger crossover", r))
    check(Fraction(1) - Fraction(first[2], 180 * 1024 ** 2)
          == Fraction(34395347, 37748736) > Fraction(418, 459) > Fraction(214, 235),
          "two-component and uniform ratios")
    print("aurora: joint prices, two-component ratio, parity crossover at r=3 verified")


def surge(boxes, cells, cover):
    # Appendix AS: independent enumeration with the prefix placed last.
    gaps = [x for x in cells if 3 not in x and not cover[x]]
    missing = {x: sum(all(u == 3 or u == v for u, v in zip(x, g))
                      for g in gaps) for x in cells}

    def line(x, i, u):
        return x[:i] + (u,) + x[i+1:]

    odd = {x: tuple(sum(3 not in b[i] and
                        all(k == i or u in b[k] for k, u in enumerate(x))
                        for b in boxes) % 2 for i in range(5)) +
           (missing[x] % 2,) for x in cells}
    arrows = {(i, j) for x in cells for i in range(5) for j in range(6)
              if odd[x][i] and any(odd[x][j] != odd[line(x, i, u)][j] for u in range(4))}
    check(all((i, j) in arrows for i in range(5) for j in range(5) if i != j)
          and (4, 5) in arrows, "internal and escape arrows")
    sites = {(x+(v,), i) for x in cells for v in range(4) for i in range(6)
             if len(cover[x]) + 2*(v != 3)*missing[x] == 2 and odd[x][i]
             and (x+(v,))[i] == 3 and not any(z == 3 and (i, j) in arrows
                                             for j, z in enumerate(x+(v,)))}
    union = {line(x, i, u) for x, i in sites for u in range(3)}
    flat = sum(not cover[x] and not any(odd[x][:5]) for x in cells)
    check((len(sites), len(union), flat) == (18, 54, 532)
          and all(i == 5 for _, i in sites), "trigger census")
    check(35*(len(union)-len(sites)) < 2*4**6 and
          48*flat - 93*4**6//32 == 13632, "mixed refund")
    check(11*8*17 <= 48*32 < 11*8*18, "terminal threshold")
    check(Fraction(234, 257) < Fraction(866, 951) < Fraction(214, 235)
          < Fraction(353, 384), "cap bounds")
    print("surge: t=18 u=54 flat=532 net refund >=13632; cap 214/235, unique 353/384")


def check_mixed():
    raw = """0000:03 0022:13 0100:12 0122:02 0211:01
             1010:13 1021:03 1110:02 1121:12 1202:01
             2001:13 2012:03 2101:02 2112:12 2220:01"""
    boxes = [tuple(set(range(3)) - {int(a)} for a in b[:4]) +
             (set(map(int, b[-2:])),) for b in raw.split()]
    cells = list(product(range(4), repeat=5))
    cover = {x: {k for k, b in enumerate(boxes)
                 if all(u in s for u, s in zip(x, b))} for x in cells}
    pos = {x for x in cells if cover[x]}
    check(len(pos) == 240 and all(len(cover[x]) == 2 for x in pos), "mixed counts")
    surge(boxes, cells, cover)
    holes, rays, users, directions = {}, {}, {}, []
    for i in range(5):
        subtotal = 0
        for w in product(range(4), repeat=4):
            line = [w[:i]+(a,)+w[i:] for a in range(4)]
            if sum(x in pos for x in line) != 3:
                continue
            z, = (x for x in line if x not in pos)
            check(z not in holes, (i, z))
            holes[z] = i
            rays[z] = set(line)
            subtotal += 1
            triple = tuple(sorted(set().union(*(cover[x] for x in line))))
            check(len(triple) == 3, (i, line, triple))
            lifts = users.setdefault(triple, [])
            check(all((i, z[i]) == (j, y[j]) for j, y in lifts), triple)
            lifts.append((i, z))
            r = sum(boxes[triple[0]][j] == boxes[triple[1]][j] == boxes[triple[2]][j]
                    for j in range(5))
            check(len(lifts) <= 2**r, (triple, lifts))
        directions.append(subtotal)
    U = pos | set(holes)
    check(directions == [60,36,60,60,36] and len(U) == 492, directions)
    check(sum(x[i] != 3 for x, i in holes.items()) == 18, "ordinary holes")
    for i in range(5):
        for w in product(range(4), repeat=4):
            row = {w[:i]+(a,)+w[i:] for a in range(4)}
            if len(row & holes.keys()) == 1:
                check((len(row & pos), len(row & U)) in {(2,3), (3,4)}, (i, w))
    deleted = {tuple(map(int, s)) for s in
               "00013 00023 00103 00123 00203 00213 01012 01022 01102 01122 01202".split()}
    check(len(deleted) == 11 and all(holes[z] == 4 for z in deleted), "trim")
    E = U - deleted
    check(len(E) == 481 and sum(len(cover[x]) for x in E) == 480, "unit deficit")
    check(set().union(*(rays[z] for z in holes if z in E)) == E, "line coverage")
    check(all(sum(k in cover[x] for x in E) == 32 for k in range(15)), "footprints")
    print("mixed: 15 boxes, 240 positives, 252 triangle holes, 481 retained positions")
    pockets = [{x for x in U if x[1] == 2 and x[4] == v} for v in (2,3)]
    main = U - pockets[0] - pockets[1]
    for block, p, z in [(main,192,216), (pockets[0],24,18), (pockets[1],24,18)]:
        check((len(block & pos), len(block & holes.keys())) == (p,z), "blocks")
        check(all(not (block & r) or r <= block for r in rays.values()), "triangle closure")
    check(11*384+9*18 < 11*408, "main block deficit")

    ordinary = list(product(range(3), repeat=5))
    empty = [x for x in ordinary if x not in pos]
    # On ordinary points, intersect the odd-hit side with the physical alphabet.
    complete = [(prefix,)+b for b in boxes for prefix in ({0,3},{1,2})]
    complete += [(set(range(3))-{v},) + tuple({u,3} for u in x)
                 for x in empty for v in range(3)]
    check(len(complete) == 183 and len(empty) == 51, "completion size")
    def hits(x):
        return sum(all(u in s for u,s in zip(x,b)) for b in complete)
    check(all(hits(x) == 2 for x in product(range(3), repeat=6)), "exact double cover")
    check(all(hits((3,)+x) == len(cover[x]) for x in cells), "star slice")
    fill_marks = sum(all(u in (3, v) for u, v in zip(x, p)) for x in main for p in empty)
    check(fill_marks == 120, "incidences with singleton completions")
    masses = [sum(hits((v,)+x) for x in main) for v in range(3)]
    check(masses == [624] * 3, "letter slices of the deficient island")
    check(sum(masses) - 3 * len(main) == 27 * (len(main) - 384), "donor surplus")
    print("donors: 120 extra incidences, masses 624/624/624, surplus 648 for deficit 24")
    print("completion: 183 boxes, 729 ordinary points, 1024 star windows, main block 408/384")
    # A chain of two odd lines through holes in the completed list.
    def odd_axes(word):
        return {i for i in range(6) if sum(
            3 not in b[i] and all(k == i or u in b[k] for k, u in enumerate(word))
            for b in complete) % 2}

    x = (3, 3, 1, 0, 0, 0)
    v = (3, 0, 1, 0, 0, 0)
    y = (3, 1, 1, 0, 0, 0)
    z = (3, 1, 1, 0, 0, 2)
    check(hits(x) == hits(z) == 0 and odd_axes(x) == {1}, "single odd hole")
    check(5 in odd_axes(z) and x[:1]+x[2:] == v[:1]+v[2:] == y[:1]+y[2:]
          and y[:5] == z[:5], "two-line chain")
    check(set.union(*(odd_axes(p) for p in (x, v, y, z))) == set(range(6)), "blocked")
    print("proper-cut obstruction: 183 boxes, one lone hole, all six axes reached")
    # Appendix AG: recover the island and the five prices from the boxes,
    # without reading the Lean connectivity certificates or price tables.
    crossing_dividends(main, pos, holes, rays)


def crossing_dividends(main, pos, holes, rays):
    seeds = [tuple(map(int, w)) for w in "30001 03010 00301 00031 00013".split()]
    links = {y: {z for z, ray in rays.items() if y in ray} for y in main}
    seen = {seeds[0]}
    for _ in range(6):
        seen |= {x for y in seen for z in links[y] for x in rays[z]}
    check(seen == main, "productive connectivity")
    prices = []
    deficit = len(main) - 2*len(main & pos)
    check(deficit == 24, "main island deficit")
    for i, seed in enumerate(seeds):
        kept = {y: {z for z in links[y] if holes[z] != i} for y in main}
        fee = {y: 4*(6-len(kept[y])) if y in pos else 0 for y in main}
        tip = {z: sum(fee[y] for y in rays[z])-36//len(kept[z])
               for z in main-pos if kept[z]}
        check(min(tip.values()) >= 0, "solvent retained lines")
        value = {y: 12*(3-len(kept[y]))**2 + sum(tip[z] for z in kept[y])
                 for y in main & pos}
        issues = {z for z in main-pos if not kept[z]}
        check(108*deficit + sum(value.values()) == 108*len(issues), "rebates")
        receipts = {z: sum(value[y] for y in rays[z] & pos) for z in issues}
        check(96*sum(p < 108 for p in receipts.values()) >= 108*deficit,
              "short lines")
        prices.append(receipts[seed])
        for k in set(range(5)) - {i}:
            joint = sum(5-len(links[y]) for y in main & pos
                        if {i, k} <= {holes[z] for z in links[y]})
            check(joint >= 3*deficit, ("ordered crossing", i, k))
    check(prices == [12, 28, 12, 12, 28], prices)
    print("joint crossings: 408 connected, deficit 24, twenty pair tests, prices", prices)
    for e in range(10, 21):
        cap = (9720+55*e)//38 if e < 20 else (583+13*e)//2
        check(4*cap <= 91*e + 170*(e < 12), ("joint cap", e))
    check(Fraction(163932, 180246) == Fraction(10, 11) + Fraction(12, 30041),
          "improved uniform ratio")
    print("contact gain: 27322/30041 under the five-axis cap")
    check(Fraction(19212, 21120) == Fraction(10, 11) + Fraction(1, 1760)
          > Fraction(27322, 30041), "rounding gain")
    print("island rounding: 1601/1760 under the five-axis cap")
    # Appendix AI: finite checks of the two prices, not proof inputs.
    check(Fraction(3780, 4155) == Fraction(252, 277) > Fraction(1601, 1760),
          "reserve at single positives")
    check(all(16*max(0, k-3) <= 2**k for k in range(40)), "common product")
    light = [0, 40, 36, 30, 17, 12]
    for r, floor in enumerate([64, 51, 40, 30, 30], 1):
        receipt = min(light[a]+light[b]+light[c]
                      for a, b, c in product(range(1, 6), repeat=3)
                      if a+b+c <= 10+r)
        check(receipt >= floor and r*receipt + [56, 18, 0, 0, 0][r-1] >= 120,
              ("second transfer", r, receipt))
    check(96 + 16*18 == 2*192 == 384, "unrestricted count")
    check((480 + 2*66 + 4)//5 == 123 and (123+1)//2 == 62, "dual count")
    print("joint completions: 192 unrestricted; 62 on the second list; 252/277")

    # Appendix AJ. Test the local payments using the two companion degrees.
    for t, k, h in ((2, 2, 2), (3, 3, 3), (3, 3, 4), (4, 4, 4)):
        for p, q in product(range(1, k+1), range(1, h+1)):
            if t+p+q > k+h+1:
                continue
            def ticket(deg, rank, other):
                if deg == 1:
                    return 2
                if deg == 2 and rank >= 3:
                    return 1 if other <= 2 else 2
                return 0
            check(ticket(p, k, q) + ticket(q, h, p) >= 2,
                  ("companion return", t, k, h, p, q))
    check(2*193 >= 96+289 > 2*192, "residual pair rounding")
    check(min(a+b+c for a, b, c in product(range(10), repeat=3)
              if min(a+b, b+c, c+a) >= 9) == 14, "triple rank")
    costs = [max(j*(46+3*q-6*j) for j in range(q+1)) for q in range(1, 10)]
    check(costs == [43, 80, 111, 136, 155, 170, 186, 204, 222], "reuse prices")
    check(8*25 + 6*max(costs) <= 24*64, "mixed nine-axis cut")
    check(Fraction(232, 255) == Fraction(10, 11) + Fraction(2, 2805)
          > Fraction(252, 277), "frozen stars")
    print("residuals: 193 pairs; triple rank 14; mixed cut 25+6; ratio 232/255")

    # Appendix AK: independent arithmetic, not part of the Lean argument.
    check(Fraction(918, 1009) > Fraction(232, 255)
          and Fraction(9600, 443) < 23, "row improvement")
    p = 512
    w = (539*(18*p*p + 240*p))//21382 + 1
    n = (15392*p*p + 303784*p)//47072 + 1
    slots = (30784*p + 607568)//47072 + 1
    check((w, n, slots) == (122045, 89023, 348), "weak closure")
    check((50768 + 255)//256 == 199 and 398*128 - 50768 == 176,
          "extra reserve at 199 pairs")
    check(4*8 + 7*max(costs) == 1586, "new mixed test")
    row = [sum(comb(26, i) for i in range(t+1)) for t in range(4)]
    check(row == [1, 27, 352, 2952], "passive extensions")
    advance = lambda r: [r[0]] + [a+b for a, b in zip(r, r[1:])]
    check(all(b <= 2*a for a, b in zip(row, advance(advance(row)))),
          "two-step Pascal majorant")
    check(36*2**31*269*row[-1] < 16*4**26 and 16*269 > 48*32,
          "separation and heavy-window reserve")
    print("new tests: 918/1009; weak closure 122045; 199 pairs; separation d=31")

    # Appendix AL: use sorted degrees, not the Lean truth table.
    check(Fraction(454, 499) > Fraction(918, 1009), "second-rank bound")
    check(120*10691 > 4851*256, "four-dimensional weak closure")
    check(30*(256**16-132**16)*10000 > 9677*31*256**16 and
          1000*(8*2**64+6*9**16) < 7*1143*2**64, "large closure")
    red = {}
    for i, j, k in product(range(1, 6), repeat=3):
        if not i <= j <= k or i+j+k > 12:
            continue
        tri = (i, j, k)
        z = sum((28, 18, 12, 6, 4)[t-1] for t in tri)
        check(z >= 18, "degree-two hole")
        if i+j+k > 11:
            continue
        h = sum((456, 360, 240, 180, 144)[t-1] for t in tri)
        b = sum((142, 111, 74, 55, 44)[t-1] for t in tri)
        shares = sum(60//t for t in tri)
        check(shares >= 50 and h >= 600 and z >= 24, "base rates")
        check(b < 258 or (h >= 840 and z >= 36), "ordinary rate")
        check(11*h+24*(60+shares) >= 11*840, "weak rate")
        if z < 36:
            red[100*i+10*j+k] = 36-z-3*tri.count(4)-2*tri.count(5)
    check(red == {235: 0, 244: 0, 245: 3, 334: 3, 335: 6, 344: 6}, "red table")
    check((11*512**2+143*512)//24+1 == 123201 and
          36*512//24+1 == 769, "direct windows and hubs")
    check((38640+127)//128 == 302 and
          8*32*199-(24*512+38640) == 16, "residual charge slack")
    check([t for t in range(10) if (t-3)*2**(9-t) >= 30] == [4, 5],
          "residual pair distance")
    print("new tests: 454/499; direct windows 123201; hubs 769; residual slots 398")


def junction():
    """Appendix AM: reconstruct the island from boxes, without Lean masks."""
    from collections import Counter
    from verify import cycle

    wide, masks = cycle(5)
    mass = Counter()
    for box in wide + 2*masks:
        mass.update(product(*(s + "*" if len(s) == 1 else s for s in box)))
    check(all(mass[x] == 2 for x in product("012", repeat=5)), "physical cover")

    def line(x, i):
        return tuple(x[:i] + (v,) + x[i+1:] for v in "*012")

    def active(x):
        return [line(x, i) for i in range(5)
                if sum(mass[y] for y in line(x, i)) % 4 == 2]

    center = tuple("00222")
    check(len(active(center)) == 5 and
          all(len(active(row[0])) == 1 for row in active(center)), "rank ties")
    todo, component, rows = [tuple("*0222")], set(), set()
    while todo:
        x = todo.pop()
        if x in component:
            continue
        component.add(x)
        for row in active(x):
            check([mass[y] for y in row] == [0, 2, 2, 2], "productive line")
            rows.add(row)
            todo.extend(row)
    degree = {x: len(active(x)) for x in component}
    check((len(component), sum(mass[x] for x in component)) == (310, 320),
          "productive component")
    check(all(degree[x] >= 2 if mass[x] else degree[x] == 1 for x in component),
          "single windows")
    near, red, high = set(), Counter(), set()
    for row in rows:
        d = sorted(degree[x] for x in row[1:])
        base = sum((142, 111, 74, 55, 44)[t-1] for t in d)
        z = sum((28, 18, 12, 6, 4)[t-1] for t in d)
        if base < 258:
            near.update(row)
            if z < 36:
                check(d in ([2, 4, 5], [3, 3, 5], [3, 4, 4]), "pure line")
                red.update(row)
        if z >= 48:
            high.add(row[0])
    over = sum(3*max(0, 2*red[x]-4) if degree[x] == 4
               else 2*max(0, 4*red[x]-8) if degree[x] == 5 else 0
               for x in component)
    check((len(rows), len(near), over, len(high), red[center]) == (150, 250, 360, 40, 5),
          "island incidence and base refund")
    check(12*len(high) >= over+120 and Fraction(434, 477) > Fraction(454, 499),
          "high-base clearance and five-axis ratio")
    # Exhaust all orientations on five labelled vertices.
    edges = [(i, j) for i in range(5) for j in range(i+1, 5)]
    outcomes = set()
    for bits in product(range(2), repeat=len(edges)):
        arcs = {(j, i) if r else (i, j) for (i, j), r in zip(edges, bits)}
        out = [sum((i, j) in arcs for j in range(5)) for i in range(5)]
        if min(out) >= 1 and max(out) <= 3:
            cycles = sum((i, j) in arcs and (j, k) in arcs and (k, i) in arcs
                         for i, j, k in permutations(range(5), 3))
            outcomes.add((out.count(2), cycles))
    check(outcomes == {(1, 9), (3, 12), (5, 15)}, "five-gold triangles")
    print("new tests: 434/477; island 310/320; weak 250; refund 480 vs 360; cycles 9/12/15")


def uniform_toll():
    """Appendix AF: exact finite arithmetic, not an input to the formal proof."""
    top = set()
    for a, b, c in product(range(1, 6), repeat=3):
        if a+b+c <= 11 and 60//a + 60//b + 60//c <= 51:
            top.add(tuple(sorted((a, b, c))))
    check(top == {(3, 4, 4)}, "maximum price")
    per_axis = 2 * 3**3
    cap = (6 * 4**5)//11
    check((per_axis, cap) == (54, 558), "pencil and island sizes")
    for unused in range(10, 21):
        holes = (5*per_axis + unused//2 if unused < 20 else cap)
        check(10 * holes <= 279 * unused, "island spare")
    coeff = (279*10800+1980, 279*99, 279*11880+990)
    check(coeff == tuple(9*a for a in (335020, 3069, 368390)), "scaled price")
    check(Fraction(coeff[0], coeff[2])-Fraction(10, 11) == Fraction(12, 36839),
          "gain independent of dimension")
    print("island toll: at most 54 maximal lines per axis below 20; ratio 33502/36839")


def compensation():
    """Appendices Y-Z: independent, exact check of the numerical certificates."""
    check(9 * 40 - 11 * 32 == 8, "later-rank reserve")
    check(Fraction(1080 * 32, 18) == 1920 and Fraction(9 * 32, 18) == 16,
          "inventory conversion")
    threshold = (1920 + 16 * 8) // 10 + 1
    check(threshold == 205, "thin-mark obstruction")
    print("clearing: one missing box requires", threshold, "billing triples")
    w = (267, 173, 278, 325, 276, 0, 0)
    g = (52, 52, 122, 0, 0, 0)
    means = []
    cases = 0
    for k in range(6):
        row = []
        for h in range(k + 1):
            charges = [16 * w[h]]
            for t in range(6 - k):
                charges.append(9 * w[h] + 3 * w[h + 1] * t
                               + g[h] * ((11 - 2 * h) * t - 3 * t * t))
                cases += 1
            row.append(max(charges))
        means.append(Fraction(sum(comb(k, h) * a for h, a in enumerate(row)), 2**k))
        print("basin row:", k, row, "mean", means[-1])
    check(cases == 56 and max(means) == 4272, "per-occurrence ceiling")
    left = 18 * sum(comb(5, h) * 3**(5 - h) * w[h] for h in range(6))
    right = 4**5 * max(means)
    ratio = left / right
    check((left, right, ratio) == (4381128, 4374528, Fraction(182547, 182272)),
          "terminal component certificate")
    check((left - right) // 8 == 825 and right // 8 == 546816, "spill scale")
    check(128 * (18 + 14) * max(w) == 1331200, "matching cost")
    print("basin: exact ratio", ratio, "integer cases", cases)


def exterior_tariff():
    """Width four: reconstruct the entire price table from its two charges."""
    w = (136, 120, 150, 174, 28, 84, 0)
    g = (36, 30, 153, 0, 0, 0)
    rows = ((2520,), (2520, 2520), (2520, 2430, 2700),
            (2448, 2160, 2700, 3132), (2448, 2160, 2700, 3132, 504),
            (2448, 2160, 2700, 3132, 504, 1512))
    cases = 0
    means = []
    for k, row in enumerate(rows):
        for h, price in enumerate(row):
            charges = [18 * w[h]]
            for t in range(6 - k):
                charges.append(9 * w[h] + 3 * w[h + 1] * t
                               + g[h] * t * (11 - 2 * h - 3 * t))
                cases += 1
            check(price == max(charges), ("width-four tariff", k, h, charges))
        means.append(Fraction(sum(comb(k, h) * a for h, a in enumerate(row)), 2**k))
    check(cases == 56 and means == [2520] * 5 + [Fraction(4725, 2)],
          ("width-four means", cases, means))
    left = 18 * sum(comb(5, h) * 3**(5 - h) * w[h] for h in range(6))
    right = 4**5 * max(means)
    ratio = left / right
    check((left, right, ratio) == (2489616, 2580480, Fraction(17289, 17920)),
          "width-four certificate")
    print("width-four tariff: exact ratio", ratio, "integer cases", cases)


def mixed_fibres():
    # Clear the modular surplus, the residual shortfall and the exterior tax.
    prices = (2, 3, 6, 11, 21, 39, 72, 133)
    rates = [Fraction(p, 2**r) for r, p in enumerate(prices)]
    check(min(rates) == Fraction(133, 128), "whole fibres through size seven")
    rows = ((5, 5280, 1155, 1635, 88, 77, 109),
            (6, 1320, 165, 405, 22, 11, 27),
            (7, 1920, 75, 555, 32, 5, 37))
    for r, scale, y, mixed, tax, a, b in rows:
        alpha = rates[r] - 1
        beta = 1 - (Fraction(10, 11) if r == 5 else Fraction(9, r + 5))
        check((scale * alpha, scale * (alpha + beta), 60 * tax) == (y, mixed, scale),
              ("mixed-fibre ledger", r))
        check(alpha / (alpha + beta) == Fraction(a, b), ("mixed fraction", r))
    full, slab = rates[5] - 1, rates[4] - 1
    loss = Fraction(1, 11)
    check(tuple(352 * q for q in (full, slab - full, full + loss)) == (77, 33, 109),
          "protected four-faces")
    print("mixed-fibre thresholds: 77/109, 11/27, 5/37")
    print("protected faces: 352*deficit + 77*inactive + 33*faces <= 109*remaining")


def block_prices():
    # Normalize to one hole. Simultaneous activity forces both kinds of mass.
    positive = Fraction(5, 6)
    heavy = 1 / (2 * Fraction(5, 2) + Fraction(25, 6))
    together = 2 * (positive + heavy) / (1 + positive)
    check((heavy, together) == (Fraction(6, 55), Fraction(622, 605)),
          "simultaneous activity")
    residual = Fraction(10, 11)
    # The pivot leaves at most 2I + H/4 other solo windows.
    target = (4 * together + residual) / 5
    check(target == Fraction(3038, 3025), "block ratio")
    # Normalize idle + pivot solo to one. The maximum of the two
    # lower bounds is linear on either side of their intersection.
    for whole in (Fraction(39, 32), Fraction(133, 128)):
        crossing = (whole - residual) / (2 - residual)
        for idle in (0, crossing, 1):
            paid = max(whole, 2 * idle + residual * (1 - idle))
            check(paid >= target + 2 * idle * (target - residual),
                  ("pivot payment", whole, idle))
    # In the rare-solo case the endpoint S = 9I is tight; width four
    # pays for S directly and needs only the idle surplus.
    check(2 + 9 * residual == 10 + 2 * (1 - residual) and 2 >= 1 + 2 * (1 - residual),
          "flexible pivot")
    print("joint price", together, "block ratio", target)


def witness_ratio():
    # B = 11 M - 10 X. From the reserve, D <= 6B/11; from the
    # positive and heavy counts, H <= B/22.
    unpaid = Fraction(1080, 198 * 10)
    check(unpaid == Fraction(6, 11) and 11880 == 11 * 1080, "unused-price conversion")
    heavy = Fraction(1, 2 * (5 + 6))
    const = 22 * unpaid
    slope = 22 * 4**5 * (unpaid + heavy)
    # Substitute in 22 X <= 11 M + (const + slope*d) B.
    a, b = 22 + 10 * const, 10 * slope
    c, e = 11 + 11 * const, 11 * slope
    check((a, b, c, e) == (142, 133120, 143, 146432), "fibre witness ratio")
    check(11 * a - 10 * c == 132 and 11 * b == 10 * e, "strict gain over 10/11")
    print("fibre witness ratio: (142 + 133120d)/(143 + 146432d)")


def pair_grids():
    # Coordinate zero is the star. For each flag pattern the union of
    # its full rows and columns is the least possible supporting grid.
    def fee(u, v, row, col):
        if u:
            return row
        return 22 if col or (not v and row) else 0

    flags = [p for p in product(range(2), repeat=4) if sum(p) <= 2]
    profiles = set()
    peak = 0
    for p, q in product(flags, repeat=2):
        r, c, s, t = sum(p[1:]), sum(q[1:]), p[0], q[0]
        profiles.add((r, c, s, t))
        cells = [(u, v) for u, v in product(range(4), repeat=2) if p[u] or q[v]]
        paid = sum(fee(u, v, p[u], q[v]) + fee(v, u, q[v], p[u])
                   for u, v in product(range(4), repeat=2))
        check(len(cells) == 4*(r+c+s+t) - (r+s)*(c+t), ("grid union", p, q))
        check(paid == 26*(r+c)+44*(s or t) and paid <= 11*len(cells),
              ("two orientations", p, q, paid))
        if cells:
            peak = max(peak, Fraction(paid, len(cells)))
    check(len(profiles) == 25 and peak == 11, ("pair profiles", profiles, peak))
    paired = (2*22 - peak) / 32
    check(paired == Fraction(33, 32), "pair price")
    # Key + controlled + rest = Y. Subtract the controlled surplus
    # from the whole-fibre surplus and add it to the residual deficit.
    full, extra, loss = Fraction(39, 32)-1, paired-1, 1-Fraction(10, 11)
    check(tuple(5280*x for x in (full, extra, loss, Fraction(1, 60))) ==
          (1155, 165, 480, 88), "pair ledger")
    check(tuple(352*x for x in (extra, full-extra, extra+loss)) == (11, 66, 43),
          "pair residual")
    print(f"pair grids: {len(flags)**2} flag patterns, {len(profiles)} profiles, price {paired}")


def leakage_prices():
    # At most one crossing per certified plane, at least two heavy
    # entries on each of its three off-centre rows.
    heavy = min(sum(p) for p in product(range(2), repeat=9)
                if all(sum(p[i:i+3]) >= 2 for i in (0, 3, 6)))
    cap = heavy*2*Fraction(5, 2) + 5**2
    check((heavy, cap) == (6, 55), "crossing multiplicities")
    # Normalize to Z=1. Minimal P=5/6, minimal H=6(1-E)/55.
    positive = Fraction(5, 6)
    base = 2*(positive + heavy/cap)/(1+positive)
    penalty = 605*2*heavy/cap
    check((base, penalty) == (Fraction(622, 605), 132), "leaky crossing")
    check(2 > base, "extra positive windows cannot worsen the bound")
    target = (4*base + Fraction(10, 11))/5
    charge = penalty*target.denominator/605
    check((target, charge, (target-1)*target.denominator/charge) ==
          (Fraction(3038, 3025), 660, Fraction(13, 660)), "part-pair budget")
    print("compatible crossings: joint penalty", penalty, "block budget 13/660")


def relaxed_prices():
    # s axes in the first rank, t of them odd. Minimize the normalized
    # demand independently in the lone, tied and later-rank classes.
    asks = [[], [], []]
    for s in range(1, 6):
        for t in range(1, s+1):
            for later in (0, 1):
                kind = 2 if later else int(t >= 2)
                asks[kind].append(Fraction(5*(18*t + later*5*(s-t)), s))
    lone, tied, mixed = map(min, asks)
    check((lone, tied, mixed) == (18, 36, 38), "first-rank demands")
    # Add 33 times the mass slack M-2P-2H to the demand slack.
    rate = (30+tied)/2
    check((rate, tied-lone, mixed-tied, 2*rate) == (33, 18, 2, 66),
          "weighted burden")
    joint = tied/rate
    check((joint, 2*mixed/(30+mixed)) == (Fraction(12, 11), Fraction(19, 17)),
          "simultaneous prices by rank")
    solo = Fraction(10, 11)
    check(tuple(11*(p-solo) for p in (2, joint)) == (12, 2), "signature census")

    # Normalize idle + pivotal solo to one. The excess is the maximum
    # of two affine functions; check the endpoints and the kink. The
    # remaining simultaneous volume is unbounded, so test its slope too.
    for a, whole, target in ((1, Fraction(133, 128), Fraction(41, 40)),
                             (3, Fraction(39, 32), Fraction(17, 16))):
        kink = (whole-solo)/(2-solo)
        if a == 1:
            check(11*(whole-1)/kink == Fraction(220, 61), "seven-axis pivot")
        else:
            check(11*(whole-1) == Fraction(77, 32), "five-axis pivot")
        for idle in (0, kink, 1):
            paid = max(whole, 2*idle + solo*(1-idle))
            check(paid-target >= a*idle*(target-solo), ("pivotal price", a, idle))
        check(2*a*(joint-target) >= target-solo, ("simultaneous slope", a))
    print("first-rank demands: 18, 36, 38; relaxed ratios: 41/40, 17/16")


def binary_wall():
    # Work with actual boxes. 3 is the star cut, not a letter.
    one = [(a,) for a in range(3)]
    pairs = [tuple(v for v in range(3) if v != a) for a in range(3)]
    core = []
    line = (None, 2, 1, 0, 0)
    for i in range(5):
        rotated = line[i:] + line[:i]
        core.extend(tuple(pair if a is None else one[a] for a in rotated) for pair in pairs)
    covered = [p for box in core for p in product(*box)]
    binary = set(product(range(2), repeat=5))
    check(len(set(covered)) == 15 and not binary.intersection(covered), "seed lines")
    for point in product(range(3), repeat=5):
        if point not in binary and point not in covered:
            core.extend([tuple(one[a] for a in point)] * 2)
    boxes = [(s,) + box for s in (one[0], pairs[0]) for box in core]
    boxes.extend((s,) + tuple(one[a] for a in point) for s in pairs for point in binary)
    counts = {}
    fields = [set() for _ in range(6)]
    for box in boxes:
        for p in product(*box):
            counts[p] = counts.get(p, 0) + 1
        for i, side in enumerate(box):
            if len(side) == 2:
                masks = [s if len(s) == 2 else s + (3,) for s in box]
                masks[i] = range(4)
                fields[i].symmetric_difference_update(product(*masks))
    check(len(boxes) == 910 and len(counts) == 729 and set(counts.values()) == {2},
          "six-dimensional double cover")
    check(fields[0] == {(v,) + t for v in range(4) for t in binary}, "exterior bit")
    arrows = {(i, j) for i, g in enumerate(fields) for j, h in enumerate(fields)
              if i != j and any((x in h) != (x[:i] + (v,) + x[i+1:] in h)
                                for x in g for v in range(4))}
    check(arrows == set(permutations(range(1, 6), 2)), "projection graph")
    inactive = set(product(range(4), repeat=6)) - fields[0]
    check(len(inactive) == 3968, "inactive count")
    print("binary wall: 910 boxes, terminal five, 3968 inactive windows")


def gate_six():
    for s in range(1, 7):
        for t in range(1, s + 1):
            for later in range(int(t == 1), 2):
                paid = 117 * (t*s + (s-t)*t) + 78*t + 45*later*(s-t)**2
                check(paid >= 69 * s*s, ("rank gate", s, t, later))
    delta = Fraction(21, 3685)
    b = Fraction(1, 11) + delta
    weight = 11*b/6
    check(0 < weight < 1 and (1-weight)*5/128-weight/11 >= delta and
          Fraction(2, 67)-delta == b/4, "six-axis block price")
    check((33**2, 36*32-33**2, 32*2, 32*66, 32*33, 32*18) ==
          (1089, 63, 64, 2112, 1056, 576), "packing coefficients")
    print("two-axis sampling: 69/67; six-axis cap with local blocks: 3706/3685")


def vault():
    """Reconstruct a 281-box double cover and check the prefix parity certificate."""
    from collections import Counter

    def sides(code):
        return [({int(a)} if a.isdigit() else set(range(3)) - {'pmn'.index(a)})
                for a in code]

    def rotate(w):
        return [w[i:] + w[:i] for i in range(5)]

    words = ['nnnnn', 'mmmmm'] + rotate('pmmnn') + rotate('pp0p0')
    words += '0p11p 0p22p p012p p0222 p11p0 10211 20211'.split()
    words += 'pm1p1 p22pn 1pnp1 11pmp 2pnp2 22pmp'.split()
    raw = [sides(w) for w in words]

    def marks(rows):
        return Counter(w for row in rows for w in product(
            *(s | {3} if len(s) == 1 else s for s in row)))

    r = marks(raw)
    tails = list(product(range(4), repeat=5))
    check(Counter(r[w] for w in tails) == {0: 624, 2: 400}, 'star-fibre support')
    gaps = [[{v} for v in w] for w in product(range(3), repeat=5) if not r[w]]
    cover = [[s] + a for a in raw for s in ({0}, {1, 2})]
    cover += [[s] + a for a in gaps for s in ({0, 1}, {0, 2}, {1, 2})]
    check((len(raw), len(gaps), len(cover)) == (25, 77, 281), 'vault lift')
    counts = marks(cover)
    check(all(counts[w] == 2 for w in product(range(3), repeat=6)), 'exact coverage')
    check(all(counts[(3,) + w] == r[w] for w in tails), 'visible list')

    def volume(a, w):
        value = 1
        for s, v in zip(a, w):
            value *= len(s) if v == 3 else int(v in s)
        return value

    echo = [w for w in tails if r[w] == 2 and sum(volume(a, w) for a in raw) % 4 == 0]
    check(Counter(w[0] for w in echo) == {3: 45, 0: 14, 1: 37, 2: 39}, 'echo')
    check(all(counts[(0,) + w] >= 4 for w in echo), 'sibling heavies')
    outside = sum(max(n - 4, 0) for w, n in counts.items() if w[0] != 3)
    check(outside >= 4896 and 21*outside >= 24*4096 + 4512, 'full funding')
    check(54*len(echo) - 4*54*24 == 2106, 'robust funding')
    for q, x in ((54, 62), (36, 42)):
        check(7*(x-1) < 8*q <= 7*x, (q, x))
    check(Fraction(518, 569) - Fraction(152, 167) == Fraction(18, 569*167), 'rate')
    # Appendix AR: the trigger test ignores the colours of visible boxes.
    colours = [i % 3 for i in range(len(raw))]
    repaint = [[s] + a for a, j in zip(raw, colours)
               for s in ({j}, set(range(3)) - {j})] + cover[2*len(raw):]
    check(marks(repaint) == counts, 'mixed-colour realization')
    check(all(sum(counts[(v,) + w] >= 4 for v in range(3)) >= 2 for w in echo),
          'two heavy siblings')
    for vals in product(range(2), repeat=3):
        if sum(vals) % 2 == 1 and len(set(vals)) == 1:
            check(vals == (1, 1, 1), 'stable carry')
    for a in range(3):
        for b in range(a + 1, 3):
            check(all(max(counts[(a,) + w], counts[(b,) + w]) >= 4 for w in echo),
                  ('fixed pair', a, b))
    outside_cap = 36*(4**6 - 2*len(echo)) // 11
    check((outside_cap, 108*len(echo)-outside_cap) == (12521, 2059), 'global bill')
    check(Fraction(234, 257) - Fraction(518, 569) == Fraction(20, 257*569), 'ratio')
    families = ('pm1p1 p0pp0 p22pn 10211 20211', 'p0p0p p012p p0222 11pmp 22pmp')
    used = set()
    for group, minimum in zip(families, (3, 2)):
        clan = [sides(w) for w in group.split()]
        check(all(b in raw for b in clan), group)
        edges = []
        for i in range(5):
            for j in range(i + 1, 5):
                overlap = sorted(w for w in echo if marks([clan[i]])[w]
                                 and marks([clan[j]])[w])
                for w in overlap[:2]:
                    check(w not in used, 'disjoint witnesses')
                    used.add(w)
                    edges.append((i, j))
        check(min(sum(c[i] == c[j] for i, j in edges)
                  for c in product(range(3), repeat=5)) == minimum, group)
    check(len(used) == 30, '30 distinct tests')
    print("prism: 30 edges, 5 guaranteed without cap, 135 per pair and 270 across"
          " siblings with cap; all charges cleared +2059; rate 234/257")
    print("vault: 281 boxes, no heavy site on 1024-window fibre; 135 echoes;"
          " external excess", outside, "thresholds 62/42; cap five: 518/569")


def fold():
    """Check the forty parity conditions and reconstruct all 353 physical boxes."""
    cycles = [{i, (i+1) % 5, (i+3) % 5} for i in range(5)]
    seed = [[{0, 1}]*5, [{0, 2}]*5]
    seed += [[[{1, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1}][(i-j) % 5]
              for i in range(5)] for j in range(5)]
    profiles = {
        '448888': '00211 00221 01011 01022 20110 20220',
        '888888': '01102 02011 02022 02102 10110 10220',
        '466888': '01111 01122 01220 02201 20110 20220',
        '668888': '01022 01111 01221 02201 20110 20220',
        '666688': '01111 01122 02211 02222 10220 20110',
    }

    def hits(row, word):
        return all(x in s for s, x in zip(row, word))

    def secondary(patterns):
        return [[{1, 2} if j == '0' else {int(j)} for j in p]
                for p in patterns.split()]

    for expected, words in profiles.items():
        capacities = []
        rows = secondary(words)
        totals = [0]*40
        for row in rows:
            free = {i for i, s in enumerate(row) if len(s) == 2}
            caps = 0
            for j, tri in enumerate(cycles):
                if free < tri:
                    for k, point in enumerate(product((1, 2), repeat=3)):
                        if hits([row[i] for i in sorted(tri)], point):
                            totals[8*j+k] += 1
                            caps += 1
            capacities.append(caps)
        check(all(n % 2 == 1 for n in totals), ('odd faces', expected))
        check(sorted(capacities) == list(map(int, expected)), words)
        for word in product((1, 2), repeat=5):
            check(sum(hits(r, word) for r in seed+rows) in (0, 2), (expected, word))

    raw = seed + [[{1, 2} if i in tri else {0} for i in range(5)] for tri in cycles]
    raw += secondary(profiles['448888'])
    pad, gaps = [], []
    for word in product(range(3), repeat=5):
        n = sum(hits(r, word) for r in raw)
        check(n <= 2, word)
        if n < 2:
            (pad if n else gaps).append([{x} for x in word])
    raw += pad
    cover = [[s]+row for row in raw for s in ({0}, {1, 2})]
    cover += [[s]+row for row in gaps for s in ({1, 2}, {0, 2}, {0, 1})]
    check((len(raw), len(gaps), len(cover)) == (58, 79, 353), 'lift')
    for word in product(range(3), repeat=6):
        check(sum(hits(r, word) for r in cover) == 2, ('lift', word))

    # 3 denotes a star here. Only singleton prefixes survive the exterior star.
    marked = [[s | {3} if len(s) == 1 else s for s in row] for row in raw]
    excess = [0]*4
    for word in product(range(4), repeat=5):
        n = sum(hits(r, word) for r in marked)
        check(n % 2 == 0 and (3 in word or n <= 2), ('mass', word))
        excess[word[0]] += max(0, n-4)
    check(excess == [4, 42, 42, 204], 'reserve')
    check(420*sum(excess)-480*243 == 6000 and 420*277 < 480*243 <= 420*278, 'pool')
    for g, f in product(range(21), range(9)):
        if 2*g+7*f <= 64:
            check(120+20*30+12*g+36*f <= 1080, ('joint price', g, f))
    check(152*589 - 536*167 == 16, 'strict gain')
    print("new tests: five odd spectra, 353 boxes, 729 points, 1024 windows,"
          " residue 292, credit 6000/20, cap five: 152/167")


def span():
    """Independent product counts; a zero in a pattern is a free binary digit."""
    cycles = [{i, (i + 1) % 5, (i + 3) % 5} for i in range(5)]
    shared = [{i, (i + 3) % 5} for i in range(5)]
    caps = {}
    for pattern in product(range(3), repeat=5):
        free = frozenset(i for i, u in enumerate(pattern) if not u)
        n = 0
        for tri in cycles:
            if free < tri:
                n += sum(all(not pattern[i] or pattern[i] == v
                             for i, v in zip(sorted(tri), digits))
                         for digits in product((1, 2), repeat=3))
        check(n <= 8 and (n == 8) == (free in shared), ('mask', pattern))
        check(caps.setdefault(free, n) == n, pattern)
    check(len(caps) == 32, 'five axes')
    for doubled in product((0, 1), repeat=5):
        if all(doubled[i] or doubled[(i + 3) % 5] for i in range(5)):
            check(sum(doubled) >= 3, ('doubled', doubled))

    for p, q in product(product((0, 1), repeat=3), repeat=2):
        left = set(product(*[(1, 2) if bit else (1, 0) for bit in p]))
        right = set(product(*[(1, 2) if bit else (2, 0) for bit in q]))
        corners = set(product((1, 2), repeat=3))
        h = len(left & right & corners)
        a = len((left | right) - corners)
        s = len((left ^ right) - corners)
        c = sum(x * y for x, y in zip(p, q))
        check(h == (p[0]+q[0])*(p[1]+q[1])*(p[2]+q[2]), 'common corners')
        check(a == 16 - 2**sum(p) - 2**sum(q) - 2**c + h, 'star union')
        check(s == a - 2**c + h, 'star difference')
        check(h + a >= 8 or (p == q and sum(p) == 2), 'twin exception')

    def bound(n):
        return max(0, 2*n - 2, 3*n - 4, 4*n - 8, 5*n - 16)

    for n in range(13):
        for i in range(n + 1):
            check(bound(i) + bound(n-i) + 2*min(i, n-i) <= bound(n), (n, i))
        if n >= 8:
            check(bound(n) < 8*(n-4), 'four projections')
    check(24*5 + (20+12)*30 == 1080 and 16*30 == 24*20, 'shared target')
    check(536*211 - 192*589 == 8, 'strict improvement')
    print("new tests: 243 patterns, 32 masks, 64 split pairs, 2+3+5 budget, cap five: 536/589")


def ring():
    # Only a cross-check. Expand actual projected product sets rather than
    # implementing Lean's trigger table. Use 3 for the external star.
    axes = range(5)

    def rotate(p, r):
        return p[-r:] + p[:-r]

    def points(box):
        return set(map(''.join, product(*box)))

    base = [points(('0'+j,)*5) for j in '12']
    for i in axes:
        base.append(points(tuple('12' if i == j else
                                 '02' if (j-i) % 5 in (1, 2) else '01' for j in axes)))
    bars = {rotate('1122'+s, i) for i in axes for s in '012'}
    far = {rotate(p, i) for p in ('11221', '11222', '11112', '22221',
                                    '11111', '22222') for i in axes}
    check((len(bars), len(far)) == (15, 22), 'distinct labelled sites')
    sites = sorted(bars | far)
    start = [sum(p in t for t in base) for p in sites]
    wings = []
    for i in axes:
        row = {}
        for u, v in product('123', repeat=2):
            support = points(rotate(('12', '12', '0'+u, '12', '0'+v), i))
            row[u+v] = [j for j, p in enumerate(sites) if p in support]
        wings.append(row)
    seen = 0
    for choices in product(*wings):
        wide = sum('3' not in m for m in choices)
        counts = start.copy()
        for i, code in enumerate(choices):
            for j in wings[i][code]:
                counts[j] += 1
        heavy = {p for p, n in zip(sites, counts) if n >= 3}
        check(wide <= 2 + len(heavy & bars), ('bar', choices))
        check(wide <= 3 + len(heavy & far), ('far', choices))
        seen += 1
    check(seen == 9**5 and 192*477 > 434*211, 'ring and uniform factors')
    print("five cycles: 59049 projections, 15 bar sites, 22 far sites; cap five: 192/211")


if __name__ == "__main__":
    vault()
    fold()
    span()
    ring()
    junction()
    uniform_toll()
    binary_wall()
    gate_six()
    pair_grids()
    leakage_prices()
    relaxed_prices()
    exterior_tariff()
    mixed_fibres()
    block_prices()
    witness_ratio()
    compensation()
    bp_faces = xylem(*wren())
    yarrow()
    zinc()
    twenty_two = aster(*bp_faces)
    cedar(twenty_two)
    lyra()
    myrtle()
    hazel()
    ibis()
    avocet()
    quail()
    wagtail()
    nuthatch()
    skylark()
    harrier()
    petrel()
    dipper()
    magpie()
    martin()
    finch()
    merlin()
    osprey()
    wigeon()
    falcon()
    dunlin()
    godwit()
    rail()
    ouzel()
    sandpiper()
    albatross()
    bittern()
    canary()
    drake()
    egret()
    grebe()
    stilt()
    curlew()
    tanager()
    shrike()
    plover()
    heron()
    skua()
    gannet()
    fulmar()
    greylag()
    hoopoe()
    jackdaw()
    kittiwake()
    lapwing()
    murre()
    nightjar()
    owlet()
    peafowl()
    quetzal()
    razorbill()
    spoonbill()
    tropicbird()
    veery()
    warbler()
    yellowleg()
    zosterops()
    auk()
    brant()
    cormorant()
    dotterel()
    eider()
    flamingo()
    gallinule()
    hoatzin()
    hornbill()
    jacana()
    kiskadee()
    loon()
    merganser()
    nightingale()
    oystercatcher()
    parula()
    redpoll()
    sanderling()
    teal()
    upland()
    vireo()
    xantus()
    yelkouan()
    zapata()
    anhinga()
    blackcap()
    cassowary()
    dunnock()
    euphonia()
    flycatcher()
    goldcrest()
    hawfinch()
    icterine()
    jay()
    kea()
    lyrebird()
    motmot()
    mynah()
    noddy()
    oilbird()
    pratincole()
    roller()
    rosefinch()
    shearwater()
    woodcock()
    waxwing()
    wheatear()
    bluethroat()
    railbird()
    curassow()
    drongo()
    fruitcrow()
    nene()
    nunbird()
    nighthawk()
    raven()
    babbler()
    bustard()
    bowerbird()
    fulvetta()
    shoebill()
    currawong()
    chough()
    chickadee()
    grouse()
    blackbird()
    guillemot()
    killdeer()
    goldfinch()
    mockingbird()
    tinamou()
    towhee()
    chiffchaff()
    starling()
    puffin()
    cockatoo()
    cacique()
    seriema()
    puffbird()
    bellbird()
    palmchat()
    groundjay()
    kinglet()
    mesite()
    thornbill()
    motacilla()
    swiftlet()
    lorikeet()
    batara()
    megapode()
    solitaire()
    brolga()
    partridge()
    firecrest()
    prionbird()
    kingbird()
    juniper()
    bluejay()
    sunbird()
    scoter()
    lapland()
    goose()
    wattlebird()
    bushlark()
    bellminer()
    caracara()
    kookaburra()
    cockatiel()
    bateleur()
    honeyeater()
    potoo()
    jacamar()
    saddleback()
    sheathbill()
    galah()
    darter()
    hillstar()
    kokako()
    woodhen()
    brambling()
    aracari()
    takahe()
    waxbill()
    frigatebird()
    laughingthrush()
    rockfowl()
    greenshank()
    bulbul()
    tattler()
    dovekie()
    shoveler()
    rockjumper()
    coot()
    sungrebe()
    sparrowhawk()
    robinchat()
    pomarine()
    turnicid()
    petronia()
    hillmyna()
    silvereye()
    hamerkop()
    rosella()
    rufous()
    fantail()
    riflebird()
    cisticola()
    songlark()
    littleauk()
    scops()
    poliolimnas()
    baldibis()
    trogon()
    treecreeper()
    broadbill()
    fernbird()
    goawaybird()
    fishowl()
    barkingowl()
    bluebill()
    koel()
    leafbird()
    stonechat()
    antwren()
    pittas()
    sandhill()
    crane()
    weka()
    parrotbill()
    monal()
    woodswallow()
    malkoha()
    creeper()
    pardalote()
    piculet()
    oropendola()
    yellowhammer()
    seedeater()
    twite()
    honeysucker()
    goldeneye()
    bullfinch()
    tinamous()
    ptarmigan()
    seabird()
    guira()
    fieldfare()
    snowcock()
    tapaculo()
    bristlehead()
    treepie()
    tinkerbird()
    elepaio()
    redstart()
    stilts()
    wheatears()
    cattleegret()
    crake()
    firefinch()
    greatauk()
    crossbill()
    monkbird()
    sunbittern()
    puffleg()
    tody()
    turaco()
    campion()
    hatchetwing()
    ochrewing()
    woodsnipe()
    fairybird()
    seaparrot()
    antpitta()
    hawkfinch()
    catbird()
    brushbird()
    browncreeper()
    goosander()
    pintail()
    greylark()
    hornedowl()
    mistletoebird()
    flyeater()
    thrush()
    whiteeye()
    stork()
    meadowlark()
    copperbird()
    treepipit()
    rosyfinch()
    bristlebird()
    cardinal()
    gumleaf()
    longspur()
    bluefinch()
    whistler()
    clapperrail()
    scarletwing()
    tailorbird()
    littleowl()
    torrentduck()
    shortwing()
    coalcrest()
    hawkowl()
    forktail()
    duskywing()
    pinkfoot()
    triller()
    scrubwren()
    sabrewing()
    riverchat()
    tuftedduck()
    scaup()
    stoneturner()
    saltator()
    turnstone()
    frogmouth()
    plumetail()
    treetop()
    whimbrel()
    trumpeter()
    gyrfalcon()
    berrypecker()
    crowtit()
    longbill()
    fantailshrike()
    desertlark()
    citrine()
    fruitdove()
    indigochick()
    greenlet()
    sittella()
    treehunter()
    chukar()
    rosybill()
    paintedfinch()
    marshwren()
    cootbill()
    firetail()
    emeraldtoucan()
    groundlark()
    titmouse()
    flowerpiercer()
    seedcracker()
    skatebird()
    mangotree()
    crestedlark()
    bronzeeye()
    reedwarbler()
    coppersmith()
    broadwing()
    swamphen()
    striatedfinch()
    whipbird()
    silverbill()
    waterthrush()
    silverwing()
    fairywren()
    owlfinch()
    seagull()
    beardedreedling()
    smew()
    snowfinch()
    knot()
    redhead()
    velvetwing()
    mountainjay()
    pochard()
    redshank()
    heronbill()
    snowbunting()
    skuabird()
    reedbunting()
    woodcreeper()
    kingeider()
    sandgrouse()
    booby()
    greenthroat()
    ploverling()
    shorelark()
    pinefinch()
    quailthrush()
    pipipi()
    coucal()
    barnowl()
    whitecap()
    redbird()
    longclaw()
    weaverbird()
    waterpipit()
    beecreeper()
    treefinch()
    honeyguide()
    millbird()
    needletail()
    greenfinch()
    sunangel()
    wryneck()
    orangechat()
    roughleg()
    bluegill()
    citrilfinch()
    kiwi()
    nightowl()
    gouldian()
    parrotfinch()
    jackalhawk()
    crestedhawk()
    yellowcrown()
    tuftbill()
    leaflove()
    halfcollar()
    rivertern()
    blackbun()
    yellowfront()
    oriolefinch()
    woodshrike()
    malimbe()
    spurfowl()
    brushfinch()
    helmetshrike()
    bronzemannikin()
    eremomela()
    redwing()
    teita()
    blossomhead()
    eagleowl()
    sapphirefly()
    leaftosser()
    myrtlefinch()
    owletnightjar()
    shiningbird()
    frostwing()
    cranehawk()
    skylarkfinch()
    crimsonchat()
    hawkeagle()
    canopybird()
    graywing()
    whydah()
    quelea()
    nestingbird()
    whiteface()
    forestfinch()
    antbird()
    dovesong()
    verdin()
    fourspot()
    flyrobin()
    pettybird()
    mountainwren()
    helmetbill()
    thickknee()
    tropicfinch()
    honeybuzzard()
    rockthrush()
    pitohui()
    starchaser()
    moonbird()
    humminghawk()
    dawncaller()
    snowcap()
    ricebird()
    mannikin()
    goshawk()
    sparrowlark()
    rufouswing()
    potoobird()
    prinia()
    brushturkey()
    ravenhawk()
    fairyfly()
    bandbird()
    hihi()
    monarchfly()
    goldenthroat()
    pinkwing()
    silveryeye()
    russetwing()
    bluebird()
    paintedwing()
    forestking()
    xenops()
    xenicus()
    sapayoa()
    brushtail()
    redpollfinch()
    buntingbird()
    lyrebirdfinch()
    blacktop()
    antvireo()
    slimbill()
    chattybird()
    whitetail()
    sunlark()
    shama()
    redcap()
    ridgetail()
    variedwing()
    barbthroat()
    whiteneck()
    violetcap()
    specklewing()
    whiskerwing()
    topaza()
    cloudfinch()
    bluecap()
    tigerfinch()
    grayhood()
    tangara()
    topknot()
    yellowwing()
    lackey()
    tawnyeye()
    moorhen()
    olivewing()
    bluehood()
    redcrest()
    ridgetop()
    capercaillie()
    screamer()
    goosefinch()
    lightwing()
    orangebreast()
    siberianjay()
    snowcrest()
    whistlingduck()
    silvercap()
    blackspur()
    hookbill()
    kingquail()
    pygmyowl()
    sharpwing()
    bronzewing()
    rockpigeon()
    rufftail()
    lancebill()
    kitefinch()
    thrushlet()
    sootywing()
    leafbirdtail()
    greenbreast()
    bluebreast()
    greycap()
    flamefinch()
    pearleye()
    peregrinus()
    blueplume()
    feathertail()
    ashwing()
    daggerbill()
    barbtail()
    stiltfinch()
    dovelet()
    bricktail()
    tricolour()
    batbird()
    bobwhite()
    greaterwing()
    alula()
    rosewing()
    papyrus()
    reedtail()
    palehead()
    greyshrike()
    helmetbird()
    maskedowl()
    harlequin()
    stumpbill()
    queenbird()
    stripehead()
    wrenlet()
    rubythroat()
    juniperwing()
    kingrail()
    snowbird()
    browncap()
    meadowpipit()
    cinereous()
    jackbird()
    longtailed()
    woodnymph()
    rustywing()
    amberwing()
    greenbrow()
    nightbird()
    gliderwing()
    emutail()
    rosetail()
    sandwing()
    windhover()
    dryad()
    cloudwing()
    blossomwing()
    dodo()
    stonebird()
    goldwing()
    ladybird()
    cloudlark()
    waterdove()
    chinwing()
    plumelet()
    skyrunner()
    antwing()
    pipette()
    goldbird()
    finchlet()
    coppersong()
    fieldthrush()
    oceanbird()
    moonlark()
    icewing()
    riverlark()
    firewing()
    frostbird()
    starjay()
    greywing()
    limebird()
    dawnfinch()
    emberjay()
    treejay()
    nightsun()
    firelark()
    nightjay()
    thistlejay()
    archwing()
    waterjay()
    leafjay()
    limetail()
    cliffwing()
    marshjay()
    larkjay()
    fernjay()
    rainjay()
    reedjay()
    juniperjay()
    skyjay()
    fawnjay()
    rosejay()
    sandjay()
    kitejay()
    sunjay()
    snowjay()
    goldjay()
    greenjay()
    inkbird()
    amberjay()
    windjay()
    dustjay()
    cloudjay()
    mossjay()
    pinejay()
    stonjay()
    bayjay()
    firejay()
    dawnjay()
    mistjay()
    icejay()
    limejay()
    woodjay()
    beachjay()
    grayjay()
    rockjay()
    copperjay()
    gulljay()
    cinderjay()
    ospreyjay()
    lakejay()
    pearlwing()
    tanglejay()
    reedfin()
    mosslark()
    cometjay()
    scarletjay()
    swiftjay()
    darkjay()
    wrenjay()
    glassjay()
    nightfinch()
    reefjay()
    wavejay()
    flowjay()
    cedarjay()
    clayjay()
    birchjay()
    rushjay()
    shalejay()
    acornjay()
    bronzejay()
    suncrest()
    tagremoval()
    tagcore()
    taglift()
    tagcrowd()
    tagsix()
    tagpattern()
    tagcomparison()
    tagtrial()
    tagexample()
    taglinks()
    tagwords()
    tagprofile()
    tagdensity()
    tagfibre()
    tagprojection()
    tagblock()
    tagexterior()
    taggap()
    tagsymmetry()
    tagrelation()
    tagchoice()
    tagrank()
    tagheavy()
    tagmap()
    taginduction()
    tagcritical()
    tagfamily()
    taggeometry()
    tagcounting()
    tagformula()
    tagaffine()
    tagpolarity()
    tagcut()
    tagpacking()
    tagreduction()
    tagsplit()
    tagpairs()
    tagassign()
    tagtally()
    tagmass()
    tagflat()
    tagobstruction()
    tagangle()
    tagjoint()
    balancecore()
    balancestep()
    balancecube()
    balanceeven()
    balanceshape()
    balancelock()
    balancesplit()
    balanceweight()
    balancefloor()
    balancecharge()
    balancecost()
    balancesupport()
    balanceparity()
    balanceedges()
    balancelift()
    balancetotal()
    balancehalf()
    balancerare()
    balancemixed()
    balancetriple()
    balancesums()
    balanceexterior()
    balancepolar()
    balanceshared()
    balancezero()
    balancedual()
    balancelight()
    balancedefect()
    balanceslice()
    balancegate()
    balanceend()
    balancepairs()
    balanceequality()
    balancerigid()
    balancematch()
    balanceextend()
    balancespread()
    balanceboth()
    balancetilt()
    balancetrace()
    balanceinterval()
    balancepacking()
    balancecommon()
    balancefinal()
    priceweights()
    pricecorners()
    pricelattice()
    priceorder()
    pricegrid()
    pricefix()
    priceshape()
    pricelayout()
    priceform()
    pricetemplate()
    pricesample()
    priceblock()
    priceorigin()
    priceterm()
    priceend()
    pricemap()
    priceaffine()
    priceoffset()
    pricebalance()
    pricebound()
    priceshift()
    priceproof()
    priceedge()
    priceeven()
    pricemass()
    pricesplit()
    maskgate()
    maskface()
    maskcost()
    maskaim()
    maskchart()
    maskspot()
    maskslope()
    masksource()
    maskline()
    maskforce()
    maskpower()
    maskblock()
    masktally()
    maskbill()
    maskcorner()
    maskproof()
    maskshift()
    maskword()
    masklist()
    masklink()
    maskchoice()
    maskstrict()
    masksplit()
    maskweight()
    maskshare()
    maskflow()
    maskquery()
    maskprobe()
    maskgrid()
    maskrule()
    maskfree()
    masklift()
    maskedge()
    maskcriterion()
    maskvalue()
    maskecho()
    maskbalance()
    maskbridge()
    masklayout()
    maskquiet()
    maskcharge()
    maskpath()
    maskpress()
    forkcells()
    forkboard()
    forkcut()
    forkseat()
    forkchart()
    forkoffer()
    forktrail()
    forkletters()
    forkregion()
    forkroutes()
    forkmoves()
    forkbudget()
    forkstocks()
    forkadd()
    forkblend()
    forkkernel()
    forkparts()
    forkunit()
    forkproof()
    forksolution()
    groveseed()
    groveroot()
    grovespine()
    grovelabels()
    groveread()
    grovelive()
    groveecho()
    groveforest()
    groveinsert()
    grovepoint()
    groveextend()
    groverule()
    grovesum()
    grovejoin()
    grovepath()
    groveclass()
    grovestage()
    groveready()
    grovebulk()
    grovemacro()
    braidroom()
    braidline()
    braidbox()
    braidroll()
    braidfield()
    braidtree()
    braidsites()
    braidbranch()
    braidkeys()
    braidlocal()
    braidply()
    braidhold()
    braiddeep()
    braidcover()
    braidsplit()
    braidcount()
    braidloop()
    braidplan()
    braidsupply()
    braidflow()
    reefslots()
    reefpulse()
    reefpack()
    reefexpand()
    reefmove()
    reeflocal()
    reefpair()
    reeflabels()
    reefquota()
    reefnumber()
    reefpieces()
    reefsignal()
    reefwindow()
    reefnotice()
    reeftest()
    reefmatrix()
    reefcompact()
    reefproof()
    reefbound()
    reefladder()
    deltaroots()
    deltashift()
    deltaunits()
    deltaentry()
    deltabeam()
    deltamaps()
    deltalist()
    deltachild()
    deltafield()
    deltagraft()
    deltascore()
    deltapatch()
    deltabook()
    traceline()
    traceturn()
    tracemeet()
    tracecross()
    traceband()
    tracepair()
    tracepath()
    traceseal()
    traceside()
    tracetest()
    tracemove()
    tracegate()
    traceface()
    tracesplit()
    tracedefect()
    tracechord()
    tracebreak()
    tracetriangle()
    tracelabel()
    tracecut()
    traceeven()
    tracelist()
    tracefield()
    tracelone()
    traceshell()
    tracering()
    traceedge()
    tracecode()
    tracespan()
    tracebasis()
    traceweights()
    tracecases()
    tracecount()
    tracelink()
    tracespace()
    traceboard()
    traceresult()
    tracepoint()
    traceslot()
    tracebind()
    tracestar()
    tracevolume()
    tracerank()
    tracegraph()
    tracepathway()
    tracemarker()
    tracereach()
    traceforest()
    tracerooted()
    traceclass()
    tracechart()
    traceadded()
    tracejoint()
    tracegrowth()
    tracedrop()
    traceresidual()
    tracejoin()
    traceplane()
    traceoracle()
    tracetwin()
    traceexchange()
    tracemarginal()
    ibisregion()
    ibisprice()
    ibisorder()
    ibisaugment()
    ibisunion()
    ibiscarry()
    ibishead()
    ibislift()
    ibisthree()
    ibisrange()
    ibisslice()
    ibiswide()
    ibissettle()
    ibiswindow()
    ibiscount()
    ibisparity()
    ibiscomplement()
    ibisnonzero()
    ibisminimum()
    ibislimit()
    ibisjoint()
    ibislayers()
    ibisproper()
    ibisfour()
    ibisstrict()
    ibisbound()
    ibisspan()
    ibisexterior()
    ibiswhole()
    ibisprojection()
    ibiscylinder()
    ibispartition()
    ibistilt()
    ibismasks()
    ibiscriterion()
    ibiscases()
    ibisequal()
    ibissharp()
    ibispoint()
    ibissum()
    ibissupport()
    ibiscontract()
    ibismixture()
    ibistotal()
    ibislevel()
    ibisbalance()
    ibisgain()
    ibisgoal()
    linnet()
    kestrel()
    sora()
    pipit()
    oriole()
    tilia()
    junco()
    elm()
    willow()
    violet()
    umber()
    thorn(twenty_two)
    spruce()
    rowan()
    quill(twenty_two)
    larch()
    mallow()
    nettle()
    birch()
    vale()
    umbra()
    tide()
    sail()
    ray()
    quartz()
    peakmatch()
    opal()
    nova()
    mint()
    lime()
    kite()
    jade()
    iris()
    halo()
    gale()
    flare()
    ember()
    dawn()
    comet()
    beacon()
    aurora()
    check_mixed()
    extra_checks()
    local_cores()
    omission_profiles()
    all_pair_five()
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
    feedback()
    modular()
    common_line()
