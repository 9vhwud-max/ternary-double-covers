"""Independent finite checks for paper/flags.tex (standard library only).

Run: python scripts/flags.py
Uses signed flag products on the cube, and checks them vertex by vertex
against the natural-number split of Ternary/FlagTest.lean. No Lean inputs.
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
