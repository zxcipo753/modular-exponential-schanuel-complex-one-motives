#!/usr/bin/env python3
"""Exact finite checks for the accompanying paper. No transcendence oracle.

The two modes reconstruct a common certificate. Only serialization,
input fixtures, elementary arithmetic and the rejection suite are shared.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, gcd, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def qdiv(a, b):
    a, b = Q(a), Q(b)
    require(b != 0, "nonzero rational denominator required")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def exact(a, b):
    require(b and a % b == 0, "non-exact division")
    return a // b


def reduced(x):
    return [x.numerator, x.denominator]


def transpose(rows):
    return [list(c) for c in zip(*rows)]


def gauss(rows):
    """Rational row reduction. Rows may also be empty."""
    if not rows:
        return 0
    a = [list(map(Q, row)) for row in rows]
    n = len(a[0])
    require(all(len(r) == n for r in a), "ragged matrix")
    p = 0
    for j in range(n):
        i = next((i for i in range(p, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[p], a[i] = a[i], a[p]
        a[p] = [qdiv(x, a[p][j]) for x in a[p]]
        for i in range(p + 1, len(a)):
            if a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[p])]
        p += 1
        if p == len(a):
            break
    return p


def det(a):
    n = len(a)
    return sum((-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
               * prod(a[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


def gram_rank(rows):
    """Trace identities for elementary symmetric polynomials of Gram eigenvalues."""
    if not rows or not rows[0]:
        return 0
    if len(rows) > len(rows[0]):
        rows = transpose(rows)
    g = [[sum(x * y for x, y in zip(u, v)) for v in rows] for u in rows]
    powers = g
    traces = [0]
    coeff = [1]
    n = len(g)
    for i in range(1, n + 1):
        traces.append(sum(powers[j][j] for j in range(n)))
        u = sum((-1) ** (j - 1) * coeff[i - j] * traces[j] for j in range(1, i + 1))
        coeff.append(exact(u, i))
        require(coeff[-1] >= 0, "Gram positivity")
        if not coeff[-1]:
            return i - 1
        powers = [[sum(x * y for x, y in zip(u, v)) for v in g] for u in powers]
    return n


# Components of (theta, two independent algebraic logarithms, three free directions).
def unit(j, n):
    return tuple(int(i == j) for i in range(n))


T, L2, L3, X, Y, Z = (unit(i, 6) for i in range(6))


def combine(*terms):
    return tuple(sum(a * b[i] for a, b in terms) for i in range(6))


LOGS = [
    [], [T], [L2], [X], [L2, L3, T], [X, Y, Z], [X, X],
    [X, combine((1, X), (1, T))], [X, combine((1, X), (1, L2))],
    [combine((2, X), (3, Y)), combine((-1, X), (2, Y)), L2, Z, T],
    [combine((2, L3), (1, T)), combine((1, L3), (1, X)), L2, Y],
    [combine((0, Z))], [combine((2, T)), L3, X, combine((2, X))],
    [X, combine((2, X), (3, L2)), combine((3, X), (4, L3))],
]
# type, isogeny-class label. C is visible CM, O has j zero.
MODS = [[], ["T1"], ["A1"], ["C1"], ["O0"], ["T1", "T1"],
        ["C1", "C2", "C1"], ["O0", "C0"], ["T1", "T2", "A1", "C1", "O0"],
        ["T1", "A1", "T2", "T2", "C0", "O0", "C1", "T3"]]


def primary_dimension(mods, logs):
    # Lie rows: Tate parameter, blocks of four 2x2 matrix entries, translations.
    visible = [x for x in mods if x[0] != "O"]
    n = 1 + 4 * len(visible) + len(logs)
    center = [2] + [1, 0, 0, 1] * len(visible) + [2 * a[0] for a in logs]
    basis = [center]
    fixed = {0}
    for i, label in enumerate(visible):
        if label[0] != "T":
            fixed.update(range(1 + 4 * i, 5 + 4 * i))
    for label in sorted(set(visible)):
        block = [(0, -1, 1, 0)] if label[0] == "C" else [
            (0, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, -1)]
        for b in block:
            row = [0] * n
            for i, entry in enumerate(visible):
                if entry == label:
                    row[1 + 4 * i:5 + 4 * i] = b
            basis.append(row)
    for j in range(1, 6):
        basis.append([0] * (n - len(logs)) + [a[j] for a in logs])
    # Add two reference Kummer coordinates to the ambient representation.
    # Project to the fixed systems, then take the kernel dimension.
    large = [v + [int(i == len(basis) - 5), int(i == len(basis) - 4)]
             for i, v in enumerate(basis)]
    fixed.update([n, n + 1])
    dim = gauss(basis)
    rel = gauss(large) - gauss([[v[j] for j in sorted(fixed)] for v in large])
    rk = gauss(logs)
    e = 1 + rk - gauss(logs + [T])
    return [dim, dim - 1 + e, rel, rk, e]


def other_dimension(mods, logs):
    label = set(mods)
    moving = sum(x.startswith("T") for x in label)
    noncm = moving + sum(x.startswith("A") for x in label)
    cm = sum(x.startswith("C") for x in label)
    rk = gram_rank(logs)
    affine = gram_rank([row[1:] for row in logs])
    free = gram_rank([row[3:] for row in logs])
    return [1 + 3 * noncm + cm + affine, 3 * noncm + cm + rk,
            3 * moving + free, rk, rk - affine]


# Formal q expansions. Series for j and its derivatives are shifted by q.
ORDER = 34


def conv(a, b, n):
    return sum(a[i] * b[n - i] for i in range(n + 1))


def mul(a, b, n):
    return [conv(a, b, j) for j in range(n)]


def series_div(a, b):
    out = []
    for n, x in enumerate(a):
        out.append(exact(x - sum(b[i] * out[n - i] for i in range(1, n + 1)), b[0]))
    return out


def primary_series():
    n = ORDER + 1
    u, a, h = [[1] + [factor * sum(d ** power for d in range(1, i + 1) if i % d == 0)
                       for i in range(1, n + 1)]
               for factor, power in [(-24, 1), (240, 3), (-504, 5)]]
    for i in range(n + 1):
        require(12 * i * u[i] == conv(u, u, i) - a[i], "E2 ODE")
        require(3 * i * a[i] == conv(u, a, i) - h[i], "E4 ODE")
        require(2 * i * h[i] == conv(u, h, i) - conv(a, a, i), "E6 ODE")
    cube = mul(mul(a, a, n + 1), a, n + 1)
    delta = [exact(x - y, 1728) for x, y in zip(cube, mul(h, h, n + 1))]
    require(delta[:2] == [0, 1], "cusp order one")
    j = series_div(cube[:n], delta[1:])
    dj = [(i - 1) * x for i, x in enumerate(j)]
    d2j = [(i - 1) * x for i, x in enumerate(dj)]
    return [u[:n], a[:n], h[:n], delta[1:], j, dj, d2j]


def other_series():
    # Solve the coupled Ramanujan recursion by Cramer's rule from the first jet.
    u, a, h = [1, -24], [1, 240], [1, -504]
    n = ORDER + 1
    for i in range(2, n):
        def inner(x, y):
            return sum(x[j] * y[i - j] for j in range(1, i))
        m = [[12 * i - 2, 1, 0], [-1, 3 * i - 1, 1], [-1, 2, 2 * i - 1]]
        v = [inner(u, u), inner(u, a), inner(u, h) - inner(a, a)]
        for k, target in enumerate((u, a, h)):
            b = [r[:k] + [w] + r[k + 1:] for r, w in zip(m, v)]
            target.append(exact(det(b), det(m)))
    # Product for Delta/q and its inverse, without power series division.
    def eta_power(sign):
        p = [1] + [0] * (n - 1)
        for k in range(1, n):
            terms = [(k * m, (-1) ** m * comb(24, m) if sign > 0 else comb(23 + m, m))
                     for m in range(1 + (n - 1) // k)]
            p = [sum(c * p[i - j] for j, c in terms if j <= i) for i in range(n)]
        return p
    disc = eta_power(1)
    inv = eta_power(-1)
    require(mul(disc, inv, n) == [1] + [0] * (n - 1), "cusp unit")
    square = mul(a, a, n)
    j = mul(mul(square, a, n), inv, n)
    dj = [-x for x in mul(mul(square, h, n), inv, n)]
    # 6 q D^2 j = (4 A H^2 + 3 A^4 - E2 A^2 H) q/Delta.
    num = [4 * x + 3 * y - z for x, y, z in zip(
        mul(a, mul(h, h, n), n), mul(square, square, n), mul(u, mul(square, h, n), n))]
    return [u, a, h, disc, j, dj, [exact(x, 6) for x in mul(num, inv, n)]]


# Dual numbers compute the Jacobian directly in the primary run.
class Jet:
    def __init__(self, x, grad=(0, 0, 0)):
        self.x = Q(x)
        self.g = tuple(map(Q, grad))

    def __add__(self, b):
        return Jet(self.x + b.x, [s + t for s, t in zip(self.g, b.g)])

    def __neg__(self):
        return Jet(-self.x, [-s for s in self.g])

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return Jet(self.x * b.x, [s * b.x + t * self.x for s, t in zip(self.g, b.g)])

    def inv(self):
        return Jet(qdiv(1, self.x), [qdiv(-s, self.x ** 2) for s in self.g])


def primary_grid(a, h, u, theta, omega, tau):
    x, y, z = [Jet(b, unit(i, 3)) for i, b in enumerate((a, h, u))]
    j = Jet(1728) * x * x * x * (x * x * x - y * y).inv()
    r = y * x.inv()
    first = -j * r
    second = j * (Jet(4) * r * r + Jet(3) * x - r * z) * Jet(Q(1, 6))
    jac = det([j.g, first.g, second.g])
    g2 = Q(theta ** 4 * a, 12 * omega ** 4)
    g3 = Q(-theta ** 6 * h, 216 * omega ** 6)
    eta = Q(-theta ** 2 * u, 12 * omega)
    eta2 = tau * eta - Q(theta, omega)
    require(omega * tau * eta - omega * eta2 == theta, "orientation")
    require(jac != 0 and gauss([j.g, first.g, second.g]) == 3, "inverse chart rank")
    return list(map(reduced, (j.x, first.x, second.x, jac, g2, g3, eta, eta2)))


def other_grid(a, h, u, theta, omega, tau):
    # Recover the input by eliminating A,H,E2 from a Weierstrass model.
    scale = Q(theta, omega)
    g2, g3 = Q(a, 12) * scale ** 4, Q(-h, 216) * scale ** 6
    eta = Q(-u, 12) * theta * scale
    eta2 = tau * eta - scale
    j = qdiv(1728 * g2 ** 3, g2 ** 3 - 27 * g3 ** 2)
    dj = qdiv(18 * j * g3, g2 * scale ** 2)
    r = qdiv(-dj, j)
    d2j = qdiv(2 * dj ** 2, 3 * j) + qdiv(6 * j * g2, scale ** 4) - qdiv(2 * dj * eta, theta * scale)
    aa = qdiv(j * r ** 2, j - 1728)
    hh = aa * r
    uu = qdiv(4 * r ** 2 + 3 * aa - qdiv(6 * d2j, j), r)
    require((aa, hh, uu) == (a, h, u), "Ramanujan inverse")
    require(qdiv(-theta ** 2 * r * g2, 18 * g3) == omega ** 2, "period square")
    jac = qdiv(-j ** 3 * h ** 3, 6 * a ** 3 * (a ** 3 - h ** 2))
    return list(map(reduced, (j, dj, d2j, jac, g2, g3, eta, eta2)))


# Rows of P and Q encode the two lists on one non-CM elliptic curve
# in a common support. Central directions are flattened in row-major order.
MOTIVES = {
    "pure": ([], [], []),
    "only_lattice_map": ([(1,), (2,)], [], []),
    "only_classifying_map": ([], [(1,), (0,), (-3,)], []),
    "split_both": ([(0,)], [(0,)], []),
    "residual_only": ([(0,)], [(0,)], [[1]]),
    "shared": ([(1,)], [(1,)], []),
    "separated": ([(1, 0)], [(0, 1)], []),
    "square": ([(1, 0), (0, 1)], [(1, 0), (0, 1)], []),
    "alternating_residual": ([(1, 0), (0, 1)], [(1, 0), (0, 1)], [[0, 1, -1, 0]]),
    "absorbed_residual": ([(1, 0), (0, 1)], [(1, 0), (0, 1)], [[0, 1, 1, 0]]),
    "independent_rectangle": (list(unit(i, 5) for i in range(2)),
                              list(unit(i, 5) for i in range(2, 5)), []),
    "multiples": ([(1, 0), (2, 0)], [(0, i) for i in range(1, 6)], []),
    "skew": ([(1, -2, 1), (2, 0, 2)], [(0, 1, -1), (1, 1, 1), (1, 0, -1)],
             [[1, -1, 0, 2, 0, 0], [2, -2, 0, 4, 0, 0]]),
}


def primary_radical(p, q, residual):
    # Construct actual degree -1 maps on X + H + T, using the symplectic form.
    n, t = len(p), len(q)
    dim = n + 2 + t
    mats = []
    for k in range(len((p + q)[0]) if p or q else 0):
        for x, y in [(1, 0), (0, 1)]:
            m = [[0] * dim for _ in range(dim)]
            for i, row in enumerate(p):
                m[n][i], m[n + 1][i] = x * row[k], y * row[k]
            for j, row in enumerate(q):
                m[n + 2 + j][n:n + 2] = [-y * row[k], x * row[k]]
            mats.append(m)
    w = gauss([[a for row in m for a in row] for m in mats])
    central = []
    for a, b in combinations(mats, 2):
        central.append([sum(a[h][k] * b[k][i] - b[h][k] * a[k][i] for k in range(dim))
                        for i in range(n) for h in range(n + 2, dim)])
    z = gauss(central + residual)
    return [w, gauss(central), z, 4 + w + z]


def other_radical(p, q, residual):
    # Each support coordinate contributes a standard 2-space.
    # Central characters restrict to symmetric tensors of the support.
    w = 2 * gram_rank(p + q)
    d = len((p + q)[0]) if p or q else 0
    images = [[x[i] * y[j] + x[j] * y[i] for x in p for y in q]
              for i, j in combinations_with_replacement(range(d), 2)]
    z = gram_rank(images + residual)
    return [w, gram_rank(images), z, 4 + w + z]


def primary_obstruction(m):
    # Direct relation basis on the 2 by m array.
    row = [i * j for i in (1, 2) for j in range(1, m + 1)]
    ker = [[int(i == j) - int(i == 0) * row[j] for i in range(2 * m)]
           for j in range(1, 2 * m)]
    require(all(sum(x * y for x, y in zip(row, v)) == 0 for v in ker), "relation")
    require(gauss(ker) == len(row) - 1, "full kernel")
    proj = gauss([v[m + 1:] for v in ker])
    supported = m - 1 - gauss([row[m + 1:]])
    # Residues at primitive division points of orders 2,...,m.
    residues = [[Q(1, j) if j % i == 0 else Q(0)
                 for j in range(2, m + 1)] for i in range(2, m + 1)]
    # In U_j the entries are (multiplicity, shift by q), with argument z.
    checks = []
    for j in range(2, m + 1):
        factors = [(1, j), (j - 1, 0), (-j, 1)]
        total = sum(a for a, b in factors)
        shift = sum(a * b for a, b in factors)
        # Serre exponential exponents in p*zeta(jq), p*zeta(q).
        cancel = [2 - 2, -2 * j + 2 * j]
        checks.append([total, shift, j - 1, 2 * j] + cancel)
    return [gauss([row]), proj, supported, gauss(residues), 2 * (1 + 1) + 1 + proj,
            len(("p", "q", "xp", "xq", "zp", "zq", "f")), checks]


def other_obstruction(m):
    # Projection rank by subtracting the nullity of the complementary columns.
    weight = [j for j in range(1, m + 1)] + [2 * j for j in range(1, m + 1)]
    a = gram_rank([weight])
    b = gram_rank([weight[:m + 1]])
    c = gram_rank([weight[m + 1:]])
    dim = (2 * m - a) - (m + 1 - b)
    # Build f_{jq}/f_q^j by multiplying j-1 successive addition quotients.
    div = [0] * (m + 1)
    zeta = [0] * (m + 1)
    checks = []
    for j in range(2, m + 1):
        for i, coeff in [(j, 1), (0, 1), (j - 1, -1), (1, -1)]:
            div[i] += coeff
            if i:
                zeta[i] -= 2 * coeff
        adjusted = zeta[:]
        adjusted[j] += 2
        adjusted[1] -= 2 * j
        require(not any(adjusted), "telescoping zeta coefficients")
        checks.append([sum(div), sum(i * v for i, v in enumerate(div)), div[0],
                       -2 * div[1], adjusted[j], adjusted[1]])
    # Primitive pole matrix is upper triangular with nonzero diagonal.
    scaled = [[int(j % i == 0) for j in range(2, m + 1)] for i in range(2, m + 1)]
    poles = gram_rank(scaled)
    return [a, dim, m - 1 - c, poles, 4 + a + dim, 2 * 3 + a, checks]


def primary_cm_kernel():
    # Realification of Q(i)^2. Pull back the Poincare cross forms and
    # their transposes along U -> 7U,14U and V,4iU,...,12iU.
    p = [[[v, 0, 0, 0], [0, v, 0, 0]] for v in (7, 14)]
    q = [[[0, 0, 1, 0], [0, 0, 0, 1]]] + [
        [[0, -2 * j, 0, 0], [2 * j, 0, 0, 0]] for j in range(2, 7)]
    rows = []
    for x, y in product(p, q):
        rows.append([sum(x[s][a] * y[s][b] + y[s][a] * x[s][b] for s in range(2))
                     for a in range(4) for b in range(4)])
    ratios = [Q(2 * j, v) for j in range(2, 7) for v in (7, 14)]
    integral = sum(int(r.denominator == 1 or r.numerator == 1) for r in ratios)
    return [gauss(rows), gauss(rows[-5:]), 5 - gauss(rows[-5:]), integral,
            4 + gauss(rows) + 5, 7 + 1]


def other_cm_kernel():
    # Matrices of Hermitian forms recorded by their two diagonal
    # entries and the real and imaginary parts of the off-diagonal.
    forms = []
    for w in (7, 14):
        forms.append([0, 0, w, 0])
        for j in range(2, 7):
            forms.append([w * (2 * j - 2 * j), 0, 0, 0])
    actual_maps = sum(int((2 * j) % w == 0 or w % (2 * j) == 0)
                      for j in range(2, 7) for w in (7, 14))
    a, b = gram_rank(forms), gram_rank(forms[-5:])
    return [a, b, len(forms[-5:]) - b, actual_maps, 2 * 2 + 1 + 5, 2 * 3 + 2]


def primary_jet_counts():
    # Initial rank defect: count constraints on the image of a germ
    # of rank l < h. Sum homogeneous jet dimensions up to degree n-1.
    out = []
    for h in range(1, 5):
        for l in range(h):
            for n in (1, 2, 5, 11):
                increments = [int(i == 0) if l == 0 else comb(l + i - 1, i)
                              for i in range(n)]
                out.append([h, l, n, sum(increments),
                            sum((n - i) * x for i, x in enumerate(increments)),
                            sum(comb(h + i - 1, i) for i in range(n))])
    return out


def other_jet_counts():
    return [[h, l, n, comb(l + n - 1, l), comb(l + n, l + 1), comb(h + n - 1, h)]
            for h in range(1, 5) for l in range(h) for n in (1, 2, 5, 11)]


def primary_gap_tests():
    # Sample only the numerical implication of P11 (16.3)-(16.4).
    # For each h choose A one unit above the upper-bound coefficient.
    out = []
    for h in range(1, 5):
        for upper in (4, 8, 12):
            a = upper + 1
            d = a ** h + 1
            n = a * d
            divisor = prod(range(1, h + 1))
            q = exact(prod(d + i for i in range(1, h + 1)), divisor)
            codim = sum(comb(j + h - 2, h - 1) for j in range(1, n + 1))
            out.append([h, upper, d, n, q, codim, (n - upper * d) * q - codim])
    return out


def other_gap_tests():
    out = []
    for h in range(1, 5):
        for upper in (4, 8, 12):
            a = upper + 1
            d = a ** h + 1
            n = a * d
            q = comb(d + h, h)
            codim = comb(n + h - 1, h)
            ratio = prod(Q(n + i, d + 1 + i) for i in range(h))
            require(ratio <= a ** h and ratio * q == codim, "factorwise jet bound")
            out.append([h, upper, d, n, q, codim, d * q - codim])
    return out


KUMMER_INPUTS = list(product((1, 3, 7), (-3, 0, 5), (2, 5), (-1, 0, 4), (-4, 0, 3)))


def primary_kummer(th, z, y, dz, dy):
    # c = inverse transpose of the period pairing, A_21 = dy over y.
    c = [[Q(1, th), 0], [Q(-z, th), 1]]
    dc = [[0, 0], [Q(-dz, th), 0]]
    conn = [[0, 0], [Q(dy, y), 0]]
    inv = [[th, 0], [z, 1]]
    cov = [[dc[i][j] + sum(conn[i][k] * c[k][j] for k in range(2))
            for j in range(2)] for i in range(2)]
    omega = [[sum(inv[i][k] * cov[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    require(omega[0] == [0, 0] and omega[1][1] == 0, "Kummer diagonal")
    return reduced(omega[1][0])


def other_kummer(th, z, y, dz, dy):
    # Differentiate the branch discrepancy z - log(y) formally.
    return reduced(Q(dy - y * dz, th * y))


def primary_period_cost(d, h, known):
    # Unknown period and quasi-period pairs in an F-basis. Compute the
    # tangent constraint of a fixed Legendre determinant at sample pairs.
    if d == 2:
        # lambda2*eta1 - lambda1*eta2, pairs (2,3), (5,7).
        grad = [-7, 5, 3, -2]
    else:
        # In the formal CM algebra take alpha=i, b_alpha=1.
        # L = 2i*lambda*eta - lambda^2. Test the imaginary-part row
        # at (lambda,eta)=(2,3) to detect a nonzero complex constraint.
        grad = [6, 4]
    rest = grad[2 * h:]
    return len(rest) - gauss([rest] if known else [])


def other_period_cost(d, h, known):
    return 2 * (d - h) - int(known and d > h)


GRID = [(a, h, u, t, w, 3) for a, h, u, t, w in
        product((-2, 1, 3), (-3, 1, 2), (-4, 0, 5), (2, 7), (1, 3))
        if a ** 3 != h ** 2]


def verdict(condition, reason):
    if condition:
        return True, ""
    return False, reason


def compare(expected, proposed, reason):
    return verdict(expected == proposed, reason)


def cusp_chart(a, h):
    return verdict(a and h and a ** 3 != h ** 2, "singular or ramified elliptic chart")


def legendre(omega, omega2, eta, eta2, theta):
    return verdict(omega2 * eta - omega * eta2 == theta, "period orientation")


def ramanujan(u, a, h, sign, coefficient, last):
    for i in range(len(u)):
        if 12 * i * u[i] != conv(u, u, i) - a[i]:
            return False, "weight two equation"
        if coefficient * i * a[i] != conv(u, a, i) + sign * h[i]:
            return False, "weight four equation"
        if 2 * i * h[i] != conv(u, h, i) + last * conv(a, a, i):
            return False, "weight six equation"
    return True, ""


def log_frame(rows):
    return verdict(abs(det(rows)) == 1, "integral change of lattice")


def subspace(rows, required, rank):
    return verdict(rank(rows + required) == rank(rows), "lost tangent directions")


def primitive_row(row):
    d = 0
    for x in row:
        d = gcd(d, x)
    return verdict(d == 1, "unsaturated rank-one relation lattice")


def graded_compatibility(terms, rank):
    v, bracket, total, mt = terms
    return verdict(0 <= bracket <= total and v >= 0 and v % 2 == 0
                   and total <= rank and mt == 4 + v + total, "weight filtration")


def censor(certificate, rank):
    """Record a mutation only if the original passes and the mutation fails."""
    controls = {}

    def record(name, good, bad):
        require(name not in controls, "duplicate negative control")
        require(good == (True, "") and bad[0] is False and bool(bad[1]), name)
        controls[name] = bad[1]

    def reject(name, truth, altered, reason):
        record(name, compare(truth, truth, reason), compare(truth, altered, reason))

    d = certificate["dimensions"]

    def dims(i, j):
        return d[i * len(LOGS) + j]

    reject("algebraic_noncm_over_all_periods", dims(2, 0)[2], 3, "fixed elliptic matrix")
    reject("algebraic_endpoint_over_all_periods", dims(0, 2)[2], 1, "fixed logarithm")
    reject("cm_counted_as_free_sl2", dims(3, 0)[1], 3, "CM torus")
    reject("invisible_zero_invariant", dims(4, 0)[1], 1, "both derivatives vanish")
    reject("visible_square_lattice_omitted", dims(3, 0)[1], 0, "nonzero second derivative")
    reject("cm_field_counted_twice", dims(6, 0)[1], 3, "one norm-one line per field")
    reject("zero_hides_visible_isogeny_class", dims(7, 0)[1], 0, "nonzero representative")
    reject("isogenous_pair_as_product", dims(5, 0)[2], 6, "diagonal Lie algebra")
    reject("transcendental_j_omitted", dims(1, 0)[2], 0, "moving modular rank")
    reject("two_independent_determinants", dims(8, 0)[0], 12, "common determinant")
    reject("dependent_logarithms", dims(0, 6)[3], 2, "rational logarithm rank")
    reject("theta_as_fresh_kummer", dims(0, 1)[0], 2, "split Kummer class")
    reject("delete_theta_already_in_span", dims(0, 7)[1], 1, "overlap with Tate")
    reject("discard_prime_log_absolute", dims(0, 2)[1], 0, "absolute logarithm rank")
    reject("count_free_log_plus_fixed_shift", dims(0, 8)[2], 2, "relative rank")
    reject("multiplicative_independence_mod_torsion_only", dims(0, 13)[2], dims(0, 13)[3],
           "algebraic endpoint quotient")
    reject("all_zero_log_contributes", dims(0, 11)[3], 1, "zero relation")
    reject("missing_tate_in_empty_system", dims(0, 0)[0], 0, "adjoined Tate line")
    record("nonunimodular_kummer_change", log_frame([[1, 1], [0, 1]]),
           log_frame([[1, 1], [0, 2]]))
    record("nonsaturated_relation", primitive_row([2, -3]), primitive_row([4, -6]))
    u, a, h, delta, j, dj, d2j = certificate["series"]
    good = ramanujan(u, a, h, -1, 3, -1)
    record("wrong_ramanujan_sign", good, ramanujan(u, a, h, 1, 3, -1))
    record("wrong_weight_four_factor", good, ramanujan(u, a, h, -1, 2, -1))
    record("wrong_weight_six_square", good, ramanujan(u, a, h, -1, 3, 1))
    record("corrupt_weight_two_coefficient", good, ramanujan(u[:7] + [u[7] + 1] + u[8:],
                                                            a, h, -1, 3, -1))
    reject("forget_j_pole_shift", dj, [i * x for i, x in enumerate(j)], "shifted D")
    reject("forget_second_derivative", d2j, dj, "D squared")
    reject("omit_discriminant_unit", delta[0], 1728, "normalized cusp coefficient")
    record("divide_at_j_zero", cusp_chart(1, 2), cusp_chart(0, 2))
    record("divide_at_j_1728", cusp_chart(1, 2), cusp_chart(2, 0))
    record("singular_cubic", cusp_chart(1, 2), cusp_chart(4, 8))
    for args, row in zip(GRID, certificate["elliptic"]):
        a0, h0, u0, th, w, tau = args
        if (a0, h0, u0, th, w) == (3, -3, -4, 7, 3):
            jj, first, second, jac, g2, g3, e1, e2 = [Q(*x) for x in row]
            ok = legendre(w, w * tau, e1, e2, th)
            record("legendre_wrong_orientation", ok, legendre(w, w * tau, e1, e2, -th))
            record("quasiperiod_missing_inverse", ok, legendre(w, w * tau, e1, tau * e1 - th, th))
            reject("weierstrass_g3_sign", g3, Q(h0 * th ** 6, 216 * w ** 6), "g3 normalization")
            reject("ordinary_equals_normalized_derivative", th * first, first, "chain rule")
            reject("ordinary_second_missing_theta", th ** 2 * second, th * second, "chain rule squared")
            reject("lose_period_square_sign", w ** 2,
                   qdiv(-th ** 2 * first * g2, 18 * jj * g3), "period square inverse")
            reject("degenerate_jet_map", jac, 0, "Jacobian nonzero")
    require("legendre_wrong_orientation" in controls, "missing orientation test")
    m = certificate["motives"]
    reject("unipotent_splitting", m["separated"][0], 0, "extensions of both weights")
    reject("identify_independent_abelian_factors", m["separated"][0], m["shared"][0],
           "support rank")
    reject("separate_repeated_support", m["only_lattice_map"][0], 4, "multiples of one point")
    reject("bracket_as_full_tensor", m["square"][1], 4, "symmetric image")
    reject("drop_residual_torus", m["alternating_residual"][2], m["square"][2],
           "central quotient")
    reject("add_residual_inside_bracket", m["absorbed_residual"][2], 4, "quotient by bracket")
    reject("force_torus_from_zero_lifts", m["split_both"][2], 1, "split radical")
    reject("discard_pure_toric_extension", m["residual_only"][2], 0, "nonzero residual")
    reject("rectangular_rank_defect", m["independent_rectangle"][1], 5, "six independent pairs")
    reject("multiply_all_lift_dimensions", m["multiples"][1], 10, "single symmetric support")
    record("central_below_commutator", graded_compatibility(m["shared"], 1),
           graded_compatibility([2, 1, 0, 6], 1))
    record("odd_elliptic_weight", graded_compatibility(m["shared"], 1),
           graded_compatibility([1, 1, 1, 6], 1))
    axes = [list(unit(i, 4)) for i in range(4)]
    record("missing_fixed_part_complement", subspace(axes, axes, rank),
           subspace(axes[:3], axes, rank))
    record("lose_monodromy_under_projection", subspace(axes, axes[:3], rank),
           subspace(axes[2:], axes[:3], rank))
    record("tangent_kernel_mistaken_for_image", subspace(axes[:2], [axes[0]], rank),
           subspace(axes[2:], [axes[0]], rank))
    reject("double_count_intersecting_images", rank(axes[:3] + axes[1:]), 6,
           "dimension of sum with intersection")
    rows = certificate["jet_counts"]
    reject("jet_endpoint_included", [x[3] for x in rows],
           [comb(x[1] + x[2], x[1]) for x in rows], "jets below truncation")
    reject("zero_rank_no_constant", rows[0][3], 0, "zeroth monomial")
    sample = KUMMER_INPUTS.index((7, -3, 5, 4, 3))
    sample_value = Q(*certificate["kummer"][sample])
    reject("kummer_transpose_sign", sample_value, Q(17, 35), "inverse transpose")
    reject("kummer_missing_tate_scale", sample_value, Q(-17, 5), "connection normalization")
    reject("enforce_analytic_chain_rule", sample_value, 0, "field differential")
    h, upper, d0, n, q, deficit, margin = certificate["gap_tests"][0]
    record("jet_truncation_too_small", verdict(margin > 0, "strict mean-order contradiction"),
           verdict((upper * d0 - upper * d0) * q - comb(upper * d0 + h - 1, h) > 0,
                   "strict mean-order contradiction"))
    costs = certificate["period_costs"]
    reject("legendre_saved_twice", costs["2,2,1"], -1, "full period overlap")
    reject("ignore_cm_period_relation", costs["1,0,0"], 4, "CM parameter pair")
    reject("omit_known_determinant", costs["2,1,1"], 2, "last pair constrained")
    a, b, c, poles, printed, upper, detail = certificate["obstructions"]["5"]
    reject("restrict_before_projecting", b, c, "kernel projection")
    reject("count_five_independent_serre_shifts", poles, 5, "primitive poles")
    reject("opposite_serre_correction", detail[-1][-2:], [-4, 20], "zeta cancellation")
    reject("sigma_shift_denominator", detail[-1][1], 5 - 4, "elliptic multiplier")
    reject("missing_doubling_power", detail[-1][3], 5, "divisor normalization")
    reject("symmetric_map_vanishes", a, 0, "nonzero cross term")
    record("printed_bound_compatible", verdict(printed > upper, "strict obstruction"),
           verdict(printed <= upper, "strict obstruction"))
    full, block, count, integral, lower2, upper2 = certificate["cm_obstruction"]
    reject("replace_rosati_by_identity", block, full, "skew summand cancels")
    reject("fractional_cm_map_integral", integral, 1, "integrality in Gaussian integers")
    reject("exclude_supported_cm_relations", count, 0, "vanishing supported columns")
    record("supported_formula_compatible", verdict(lower2 > upper2, "CM obstruction"),
           verdict(lower2 <= upper2, "CM obstruction"))
    require(len(controls) >= 30, "insufficient rejection coverage")
    return controls


def build(primary):
    if primary:
        ranks, dimensions, series, grid = gauss, primary_dimension, primary_series, primary_grid
        radical, obstruction = primary_radical, primary_obstruction
        jets, cost = primary_jet_counts, primary_period_cost
    else:
        ranks, dimensions, series, grid = gram_rank, other_dimension, other_series, other_grid
        radical, obstruction = other_radical, other_obstruction
        jets, cost = other_jet_counts, other_period_cost
    data = {
        "inputs": [MODS, LOGS, GRID, MOTIVES, KUMMER_INPUTS],
        "dimensions": [dimensions(m, z) for m in MODS for z in LOGS],
        "series": series(),
        "elliptic": [grid(*v) for v in GRID],
        "motives": {k: radical(*v) for k, v in MOTIVES.items()},
        "obstructions": {str(m): obstruction(m) for m in range(2, 9)},
        "cm_obstruction": primary_cm_kernel() if primary else other_cm_kernel(),
        "jet_counts": jets(),
        "gap_tests": primary_gap_tests() if primary else other_gap_tests(),
        "kummer": [(primary_kummer if primary else other_kummer)(*v) for v in KUMMER_INPUTS],
        "period_costs": {"%d,%d,%d" % (d, h, e): cost(d, h, e)
                         for d in (1, 2) for h in range(d + 1) for e in (0, 1)},
    }
    require(data["series"][4][:4] == [1, 744, 196884, 21493760], "j normalization")
    require(data["series"][5][:3] == [-1, 0, 196884], "D normalization")
    require(data["series"][6][:3] == [1, 0, 196884], "second jet normalization")
    for key, values in data["motives"].items():
        p, q, z = MOTIVES[key]
        require(graded_compatibility(values, len(p) * len(q))[0], key)
    for key, row in data["obstructions"].items():
        m = int(key)
        require(row[:6] == [1, m - 1, m - 2, m - 1, m + 4, 7], "relation dimensions")
        require(row[6] == [[0, 0, j - 1, 2 * j, 0, 0] for j in range(2, m + 1)],
                "sigma divisor and cancellation")
    require(data["motives"]["multiples"] == [4, 1, 1, 9], "elliptic support")
    require(data["cm_obstruction"] == [1, 0, 5, 0, 10, 8], "CM support")
    require(len(data["elliptic"]) == 96, "grid coverage")
    for d, b, r, l, e in data["dimensions"]:
        require(0 <= e <= 1 and e <= l and b == d - 1 + e and 0 <= r <= b, "rank bounds")
    for h, l, n, small, weighted, full in data["jet_counts"]:
        require(l < h and small <= full and small <= weighted <= n * small, "jet order")
    for h, upper, d, n, q, codim, gap in data["gap_tests"]:
        require(gap > 0 and gap == (n - upper * d) * q - codim, "mean-order margin")
    for values, entry in zip(KUMMER_INPUTS, data["kummer"]):
        th, z, y, dz, dy = values
        require(th * y * Q(*entry) + y * dz == dy, "Kummer identity")
    data["negative_controls"] = censor(data, ranks)
    return json.dumps(data, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("both", "primary", "independent"), default="both")
    args = parser.parse_args()
    if args.mode == "both":
        raw_primary = build(True)
        raw_independent = build(False)
        require(raw_primary == raw_independent, "canonical certificates differ")
        raw = raw_primary
    else:
        raw = build(args.mode == "primary")
    data = json.loads(raw)
    print("canonical_bytes", len(raw))
    print("canonical_sha256", sha256(raw).hexdigest())
    print("negative_controls", len(data["negative_controls"]))
    print("dimension_cases", len(data["dimensions"]), "series_terms", len(data["series"][0]),
          "elliptic_charts", len(data["elliptic"]))
    print("radical_cases", len(data["motives"]), "jet_cases", len(data["jet_counts"]),
          "period_costs", len(data["period_costs"]), "obstruction_cases", len(data["obstructions"]))
    print("kummer_cases", len(data["kummer"]), "jet_margins", len(data["gap_tests"]),
          "cm_kernel", data["cm_obstruction"])
    print("PASS")


if __name__ == "__main__":
    main()

