"""Independent finite checks for both marked-edge bounds (standard library only).

Run: python scripts/flags.py
Uses signed flag products on the cube, and checks them vertex by vertex
against the natural-number split in FlagTest.lean and GramTest.lean. No Lean inputs.
"""
from itertools import combinations, product


AXES = range(3)
PAIRS = tuple(combinations(AXES, 2))


def markings(d):
    # An edge is indexed by its direction and its lower endpoint.
    edges = [(i, v) for i in range(d) for v in range(1 << d) if not v & (1 << i)]
    for bits in product((0, 1), repeat=len(edges)):
        yield dict(zip(edges, bits))


def split_slack(x, y, z, a, b, c, d, e, f):
    """Income minus outlay, with the six translates in lexicographic order."""
    def term(x, y, z, a, b, c, d):
        return x * (4*(1-c)*(1-d) + 3*c*d) * (y*z + a*b)

    outlay = (30*(x*y + x*z + y*z) + term(x, y, z, a, b, c, e)
              + term(y, x, z, c, d, a, f) + term(z, x, y, e, f, b, d))
    income = (19*(x+y+z) + 20*(x*y*a*c + x*z*b*e + y*z*d*f)
              + term(x, y, b, a, z, c, e) + term(y, x, d, c, z, a, f)
              + term(z, x, f, e, y, b, d))
    return income - outlay


def slack(edges, directions):
    # Pull the three abstract axes back to physical directions. Repeated
    # flips cancel, but the abstract cube still has all eight vertices.
    def incident(v):
        point = 0
        for i in AXES:
            if v & (1 << i):
                point ^= 1 << directions[i]
        return tuple(edges[j, point & ~(1 << j)] for j in directions)

    marks = [incident(v) for v in range(8)]
    total = 0
    for v, x in enumerate(marks):
        y = [marks[v ^ (1 << i)] for i in AXES]
        faces = sum(x[i]*x[j]*y[i][j]*y[j][i] for i, j in PAIRS)
        s = 19*sum(x) + 20*faces - 30*sum(x[i]*x[j] for i, j in PAIRS)
        for i in AXES:
            j, k = (r for r in AXES if r != i)
            a, b = x[j]-y[i][j], x[k]-y[i][k]
            s -= x[i] * (4*a*(1-y[j][i])*b*(1-y[k][i]) + 3*a*y[j][i]*b*y[k][i])
        translates = [y[i][j] for i in AXES for j in AXES if i != j]
        if s != split_slack(*x, *translates):
            raise ArithmeticError(("flag split", directions, edges, v))
        for i, j in PAIRS:
            if directions[i] == directions[j]:
                s -= 10*x[i] - 5*x[3-i-j]
        total += s
    return total


def four_corners(edges):
    # The independent four-bit formula in Ternary/FlagDiagWalk.lean.
    def corrected(x, y, a, c):
        return split_slack(x, x, y, x, a, x, a, c, c) - 10*x + 5*y

    x, c = edges[0, 0], edges[0, 2]
    y, a = edges[1, 0], edges[1, 1]
    return (corrected(x, y, a, c) + corrected(x, a, y, c)
            + corrected(c, y, a, x) + corrected(c, a, y, x))


# (distinguished bit, weight, signed row); zero on the other bit.
ROWS = (
    (0,  4, ( 0,  0, -1,  2,  1, -2,  0,  0)),
    (1,  1, ( 0,  0, -1,  2,  1, -2,  0,  0)),
    (1,  1, ( 0,  0, -1, -1,  1,  1,  0,  0)),
    (1,  5, ( 0,  0, -2,  1,  2, -1,  0,  0)),
    (0,  2, ( 0,  2,  1, -2,  1, -2,  2,  1)),
    (0,  6, ( 0,  2,  1,  1,  1,  1,  2, -1)),
    (0,  8, ( 0,  2,  2,  1,  2,  1,  2, -1)),
    (1,  1, ( 0,  2,  0, -1,  0, -1,  2,  0)),
    (1,  1, ( 1,  2,  0, -1,  0, -1,  2,  0)),
    (1,  7, ( 1,  2,  0,  0,  0,  0, -1,  2)),
    (1, 12, ( 1,  2,  0,  1,  0,  1, -2,  0)),
)


def gram_vertex(x, y):
    """Eleven signed squares, with y[i][j] the j mark after flipping i."""
    faces = sum(x[i]*x[j]*y[i][j]*y[j][i] for i, j in PAIRS)
    s = 152*(sum(x) + faces) - 246*sum(x[i]*x[j] for i, j in PAIRS)
    for i in AXES:
        j, k = (r for r in AXES if r != i)
        left = 4*x[j] + 2*y[i][j] + y[j][i]
        right = 4*x[k] + 2*y[i][k] + y[k][i]
        s -= sum(a*u[left]*u[right] for b, a, u in ROWS if x[i] == b)
    return s


def gram_split(x, y, z, a, b, c, d, e, f):
    """Natural-number income and outlay of Ternary/GramTest.lean."""
    income = 152*(x+y+z) + 152*(x*y*a*c + x*z*b*e + y*z*d*f)
    outlay = 246*(x*y+x*z+y*z)
    for bit, weight, row in ROWS:
        for centre, left, right in ((x, (y, a, c), (z, b, e)),
                                    (y, (x, c, a), (z, d, f)),
                                    (z, (x, e, b), (y, f, d))):
            if centre == bit:
                u, v = (row[4*i + 2*j + k] for i, j, k in (left, right))
                income += weight*(max(u, 0)*max(-v, 0) + max(-u, 0)*max(v, 0))
                outlay += weight*(max(u, 0)*max(v, 0) + max(-u, 0)*max(-v, 0))
    return income - outlay


def verify_gram():
    # Cross-check both ways of evaluating each of the 512 local patterns.
    local = {}
    for x in product((0, 1), repeat=3):
        for t in product((0, 1), repeat=6):
            y = ((x[0], t[0], t[1]), (t[2], x[1], t[3]), (t[4], t[5], x[2]))
            local[x, y] = gram_vertex(x, y)
            if local[x, y] != gram_split(*x, *t):
                raise ArithmeticError(("Gram split", x, y))
    values = []
    for edges in markings(3):
        marks = [tuple(edges[i, v & ~(1 << i)] for i in AXES) for v in range(8)]
        s = sum(local[x, tuple(marks[v ^ (1 << i)] for i in AXES)]
                for v, x in enumerate(marks))
        if s < 0:
            raise ArithmeticError(("negative Gram slack", edges, s))
        values.append(s)
    if len(values) != 4096 or len(local) != 512:
        raise ArithmeticError(("Gram case counts", len(values), len(local)))
    print(f"Gram: {len(values)} markings; minimum slack {min(values)}; "
          f"equalities {values.count(0)}")


def verify_envelope():
    # Finite base of the two-branch analytic proof in GramEnvelope.lean.
    for d in range(16):
        q = d + 8
        cap = 9216*(d+1)*q*(4*d+57)
        for k in range(d+1):
            peak = max((96*(d+1)+192*k+134)**2, 90288*k**2)
            price = 342144*(d+1)*q + (d+12)*peak
            if price*q**k*(q+2)**(d-k) > cap*(q+1)**d:
                raise ArithmeticError(("Gram envelope", d, k))
    print("Gram envelope: 136 finite base cases")


def verify():
    for directions in ((0, 1, 2), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 0)):
        d = len(set(directions))
        values = []
        for edges in markings(d):
            s = slack(edges, directions)
            if s < 0:
                raise ArithmeticError(("negative slack", directions, edges, s))
            if d == 2 and s != 2*four_corners(edges):
                raise ArithmeticError(("square projection", directions, edges, s))
            if d == 1 and s != 8*(27-3*5)*edges[0, 0]:
                raise ArithmeticError(("three coincident axes", edges, s))
            values.append(s)
        if len(values) != {3: 4096, 2: 16, 1: 2}[d]:
            raise ArithmeticError(("case count", directions, len(values)))
        print(f"{directions}: {len(values)} markings; minimum slack {min(values)}; "
              f"equalities {values.count(0)}")


if __name__ == "__main__":
    verify()
    verify_gram()
    verify_envelope()
