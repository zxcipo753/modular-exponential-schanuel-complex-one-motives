#!/usr/bin/env python3
"""Exact finite checks for the accompanying paper. No transcendence oracle.

The modes share fixtures, arithmetic, validation predicates, mutation tests
and serialization. They recompute the algebraic, divisor and Laurent data
by different methods. The generator lists and residual vectors are inputs.
No analytic existence, descent or period inequality is certified here.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, gcd, prod


EXPECTED_BYTES = 38840
EXPECTED_CONTROLS = 81
EXPECTED_SHA256 = "4863e6917b03eb40385a33fb18e28cec702c14296ad3aac7c2632dcd707e19e7"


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
    d2j = (qdiv(2 * dj ** 2, 3 * j) + qdiv(6 * j * g2, scale ** 4)
           - qdiv(2 * dj * eta, theta * scale))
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


# Formal Laurent series at z=0. A pair (r, a) represents z^r sum a_i z^i,
# through six places after its leading term. The coefficients are polynomials
# over Q. Letters g,h stand for g2,g3, a,b for wp(q),wp'(q), x,y for
# wp(jq),wp'(jq), and t,u for the corresponding zeta values.
PRECISION = 7


class Poly(dict):
    """Sparse commutative polynomials, with sorted words as monomials."""

    def __add__(self, other):
        out = Poly(self)
        for word, c in polynomial(other).items():
            out[word] = out.get(word, 0) + c
            if not out[word]:
                del out[word]
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = Poly()
        for a, x in self.items():
            for b, y in polynomial(other).items():
                word = "".join(sorted(a + b))
                out[word] = out.get(word, 0) + x * y
        return Poly({k: v for k, v in out.items() if v})

    __rmul__ = __mul__


def polynomial(x):
    if isinstance(x, Poly):
        return x
    return Poly({"": Q(x)}) if x else Poly()


G2, G3, XQ, YQ, XJ, YJ, ZQ, ZJ = (Poly({s: Q(1)}) for s in "ghabxytu")


def laurent_product(left, right):
    r, a = left
    s, b = right
    return r + s, mul(a, b, PRECISION)


def laurent_ratio(top, bottom):
    r, a = top
    s, b = bottom
    require(polynomial(b[0]) == {"": 1}, "division by a monic Laurent series")
    unit_part = []
    for i, value in enumerate(a):
        unit_part.append(polynomial(value) - sum(b[j] * unit_part[i - j]
                                                 for j in range(1, i + 1)))
    return r - s, unit_part


def dilate(series, factor):
    r, a = series
    return r, [x * (Q(factor) ** (r + i)) for i, x in enumerate(a)]


def from_log_derivative(coeffs, leading=1):
    # z A'(z) = (sum coeffs[i] z^i) A(z); the constant fixes the order.
    a = [Q(leading)]
    for n in range(1, PRECISION):
        a.append(sum(coeffs[i] * a[n - i] for i in range(1, n + 1)) * Q(1, n))
    return coeffs[0], a


def shifted_sigma(x, y, t):
    # S_c = sigma(c+z)/sigma(c). Generate wp(c+z) by wp''=6 wp^2-g2/2.
    w = [x, y]
    for i in range(PRECISION - 4):
        rhs = 6 * conv(w, w, i) - (G2 * Q(1, 2) if i == 0 else 0)
        w.append(rhs * Q(1, (i + 1) * (i + 2)))
    return from_log_derivative([0, t] + [-v * Q(1, i + 1) for i, v in enumerate(w)])


def primary_laurent():
    # Start from sigma. Obtain zeta by division and V by substituting 2z.
    # Thus zeta = 1/z - g2*z^3/60 - g3*z^5/140 + O(z^7).
    sigma = (1, [1, 0, 0, 0, -G2 * Q(1, 240), 0, -G3 * Q(1, 840)])
    derivative = (0, [(i + 1) * x for i, x in enumerate(sigma[1])])
    zeta = laurent_ratio(derivative, sigma)
    sq = shifted_sigma(XQ, YQ, ZQ)
    sj = shifted_sigma(XJ, YJ, ZJ)
    exponential = from_log_derivative([0, -ZQ, 0, 0, 0, 0, 0])
    f = laurent_ratio(laurent_product(sq, exponential), sigma)
    v = laurent_ratio(dilate(f, 2), laurent_product(f, f))
    out = {"sigma": sigma, "zeta": zeta, "f": f, "V": v}
    numerator, denominator = sj, sq
    for j in range(2, 9):
        numerator = laurent_product(numerator, sigma)
        denominator = laurent_product(denominator, sq)
        out["U%d" % j] = laurent_ratio(numerator, denominator)
    return out


def other_laurent():
    # Integrate -wp at zero. At c use Taylor derivatives of wp, then
    # assemble logarithmic derivatives directly, with no sigma quotients.
    wp = [1, 0, 0, 0, G2 * Q(1, 20), 0, G3 * Q(1, 28)]
    zeta = [1, 0] + [-wp[n] * Q(1, n - 1) for n in range(2, PRECISION)]

    def regular(x, y):
        second = 6 * x * x - G2 * Q(1, 2)
        return [0, 0, -x, -y * Q(1, 2), -second * Q(1, 6),
                -x * y * Q(1, 2), -(y * y + x * second) * Q(1, 10)]

    def integrate(logarithmic, leading=1):
        # Exponentiate the integrated regular part by truncated powers.
        log_unit = [0] + [c * Q(1, i) for i, c in enumerate(logarithmic[1:], 1)]
        term = [leading] + [0] * (PRECISION - 1)
        value = term
        for i in range(1, PRECISION):
            term = [x * Q(1, i) for x in mul(term, log_unit, PRECISION)]
            value = [x + y for x, y in zip(value, term)]
        return logarithmic[0], value

    # z f_c'/f_c = z(zeta(c+z)-zeta(c)) - z zeta(z).
    a = [b - c for b, c in zip(regular(XQ, YQ), zeta)]
    b = [v - w for v, w in zip(regular(XJ, YJ), zeta)]
    doubling = [(2 ** i - 2) * c for i, c in enumerate(a)]
    out = {"sigma": integrate(zeta), "zeta": (-1, zeta),
           "f": integrate(a),
           "V": integrate(doubling, Q(2) ** a[0])}
    for j in range(2, 9):
        corrected = [s - j * t for s, t in zip(b, a)]
        corrected[1] += ZJ - j * ZQ
        out["U%d" % j] = integrate(corrected)
    return out


def pack_laurent(series):
    result = {}
    for name, (order, coefficients) in series.items():
        require(len(coefficients) == PRECISION, "Laurent precision")
        result[name] = [order, [{word: reduced(v) for word, v in polynomial(c).items()}
                                for c in coefficients]]
    return result


# Write H for a chosen half of Q. A point (a,b,c) is aH plus the
# two E[2] generators with coefficients b,c in Z/2. Q is nontorsion.
ORIGIN = (0, 0, 0)
MINUS_Q = (-2, 0, 0)


def add_point(divisor, point, multiplicity):
    divisor[point] = divisor.get(point, 0) + multiplicity
    if not divisor[point]:
        del divisor[point]


def balance(divisor):
    # Abel's criterion: degree zero and weighted sum equal to the identity.
    sums = [sum(pt[i] * v for pt, v in divisor.items()) for i in range(3)]
    return [sum(divisor.values()), sums[0], sums[1] % 2, sums[2] % 2]


def primary_divisors():
    # Pull back [-Q]-[0] by [2], then subtract twice the original divisor.
    v = {}
    for (a, b, c), multiplicity in ((MINUS_Q, 1), (ORIGIN, -1)):
        require(b == c == 0 and a % 2 == 0, "half in the chosen group")
        for u, w in product(range(2), repeat=2):
            add_point(v, (exact(a, 2), u, w), multiplicity)
        add_point(v, (a, b, c), -2 * multiplicity)
    out = {"V": v}
    for j in range(2, 9):
        out["U%d" % j] = {(-2 * j, 0, 0): 1, ORIGIN: j - 1, MINUS_Q: -j}
    return out


def other_divisors():
    # Compute the local order of f_q(2z)/f_q(z)^2 point by point.
    def order(point):
        return int(point == MINUS_Q) - int(point == ORIGIN)

    v = {}
    for pt in product(range(-2, 1), range(2), range(2)):
        doubled = (2 * pt[0], 0, 0)
        value = order(doubled) - 2 * order(pt)
        if value:
            v[pt] = value
    out = {"V": v}
    # Telescope the divisors of the successive addition quotients.
    u = {}
    for j in range(2, 9):
        for index, sign in [(j, 1), (0, 1), (j - 1, -1), (1, -1)]:
            add_point(u, (-2 * index, 0, 0), sign)
        out["U%d" % j] = u.copy()
    return out


def pack_divisors(divisors):
    return {name: {"terms": [list(p) + [v] for p, v in sorted(d.items())],
                   "balance": balance(d)} for name, d in divisors.items()}


# Inputs to the two generator counts, not tests of algebraic independence.
BASE_GENERATORS = ("p", "q", "wp(p)", "wp(q)", "zeta(p)", "zeta(q)", "f_q(p)")
CM_GENERATORS = BASE_GENERATORS + ("f_a(2p)",)
CM_WEIGHTS = (7, 14)
CM_MULTIPLES = tuple(2 * j for j in range(2, 7))


def primary_obstruction(m, residue):
    # Compute both kernel ranks from an explicit basis on the 2 by m array.
    row = [i * j for i in (1, 2) for j in range(1, m + 1)]
    ker = [[int(i == j) - int(i == 0) * row[j] for i in range(2 * m)]
           for j in range(1, 2 * m)]
    require(all(sum(x * y for x, y in zip(row, v)) == 0 for v in ker), "relation")
    require(gauss(ker) == len(row) - 1, "full kernel")
    proj = gauss([v[m + 1:] for v in ker])
    supported = m - 1 - gauss([row[m + 1:]])
    # At a primitive point of order i>1 only zeta(jq) can have a pole.
    # Its local parameter is j times the original one.
    poles = [[qdiv(residue, j) if j % i == 0 else Q(0)
              for j in range(2, m + 1)] for i in range(2, m + 1)]
    return [gauss([row]), proj, supported, gauss(poles), 4 + gauss([row]) + proj,
            len(BASE_GENERATORS), [list(map(reduced, r)) for r in poles]]


def other_obstruction(m):
    # Projection rank by subtracting the nullity of the complementary columns.
    weight = [j for j in range(1, m + 1)] + [2 * j for j in range(1, m + 1)]
    a = gram_rank([weight])
    b = gram_rank([weight[:m + 1]])
    c = gram_rank([weight[m + 1:]])
    dim = (2 * m - a) - (m + 1 - b)
    # In a cyclic group of order i advance one step at a time, counting
    # hits at zero. Dividing column j by j recovers the residue matrix.
    scaled = []
    for i in range(2, m + 1):
        position = 1
        hits = []
        for j in range(2, m + 1):
            position = (position + 1) % i
            hits.append(int(position == 0))
        scaled.append(hits)
    poles = [[reduced(Q(hit, j)) for j, hit in enumerate(r, 2)] for r in scaled]
    return [a, dim, m - 1 - c, gram_rank(scaled), 4 + a + dim,
            len(BASE_GENERATORS), poles]


def primary_corrections(laurent):
    # The linear coefficient of the unit in U_j is C_j. Read the two
    # coefficients of the shift at 2p and the powers of V(p), f_q(p).
    out = {}
    for j in range(2, 9):
        linear = laurent["U%d" % j][1][1]
        require(set(linear) == {"t", "u"}, "linear sigma term")
        power = -linear["t"]
        out[str(j)] = [reduced(2 * linear["u"]), reduced(2 * linear["t"]),
                       reduced(power), reduced(2 * power)]
    return out


def other_corrections():
    # Telescope the exponential multipliers in the addition quotients
    # f_{iq}(2p)/(f_{(i-1)q}(2p) f_q(2p)).
    zeta = [0] * 9
    out = {}
    for j in range(2, 9):
        for i, multiplicity in ((j, 1), (j - 1, -1), (1, -1)):
            zeta[i] -= 2 * multiplicity
        require(not any(zeta[2:j]), "intermediate multipliers")
        out[str(j)] = list(map(reduced, (-zeta[j], -zeta[1], j, 2 * j)))
    return out


def primary_cm_kernel():
    # Realify Q(i)^2 and pull back the cross forms and their transposes.
    p = [[[v, 0, 0, 0], [0, v, 0, 0]] for v in CM_WEIGHTS]
    q = [[[0, 0, 1, 0], [0, 0, 0, 1]]] + [
        [[0, -k, 0, 0], [k, 0, 0, 0]] for k in CM_MULTIPLES]
    rows = []
    for x, y in product(p, q):
        rows.append([sum(x[s][a] * y[s][b] + y[s][a] * x[s][b] for s in range(2))
                     for a in range(4) for b in range(4)])
    ratios = [Q(k, v) for k in CM_MULTIPLES for v in CM_WEIGHTS]
    integral = sum(int(r.denominator == 1 or r.numerator == 1) for r in ratios)
    full, block = gauss(rows), gauss(rows[-len(CM_MULTIPLES):])
    supported = len(CM_MULTIPLES) - block
    return [full, block, supported, integral, 4 + full + supported, len(CM_GENERATORS)]


def other_cm_kernel():
    # Hermitian product P^* Q + Q^* P for P=(w,0) and Q=(a+bi,c+di).
    # The diagonal is twice the real part. Keep both off-diagonal components.
    forms = []
    maps = [(0, 0, 1, 0)] + [(0, k, 0, 0) for k in CM_MULTIPLES]
    for w in CM_WEIGHTS:
        for a, b, c, d in maps:
            forms.append([2 * w * a, 0, w * c, w * d])
    actual_maps = sum(int(k % w == 0 or w % k == 0)
                      for k in CM_MULTIPLES for w in CM_WEIGHTS)
    full = gram_rank(forms)
    block = gram_rank(forms[-len(CM_MULTIPLES):])
    count = len(CM_MULTIPLES) - block
    return [full, block, count, actual_maps, 4 + full + count, len(CM_GENERATORS)]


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


# Predicates used on both computed data and deliberately altered inputs.
# None treats a certificate entry as its own expected value.
def dimension_laws(mods, logs, row):
    with_tate, absolute, relative, rank, overlap = row
    # Quotient ranks by adjoining the specified fixed basis in the source.
    classes = set(mods)
    modular = sum({"T": 3, "A": 3, "C": 1, "O": 0}[s[0]] for s in classes)
    fixed = sum({"T": 0, "A": 3, "C": 1, "O": 0}[s[0]] for s in classes)
    return (rank == gauss(logs)
            and overlap == 1 + rank - gauss([T] + logs)
            and absolute - rank == modular
            and with_tate - absolute == 1 - overlap
            and relative == modular - fixed + gauss([T, L2, L3] + logs) - 3)


def primitive_row(row):
    d = 0
    for x in row:
        d = gcd(d, x)
    return d == 1


def unimodular(rows):
    return abs(det(rows)) == 1


def ramanujan(u, a, h, sign, coefficient, last):
    for i in range(len(u)):
        if 12 * i * u[i] != conv(u, u, i) - a[i]:
            return False
        if coefficient * i * a[i] != conv(u, a, i) + sign * h[i]:
            return False
        if 2 * i * h[i] != conv(u, h, i) + last * conv(a, a, i):
            return False
    return True


def modular_jets(delta, j, dj, d2j, a):
    n = ORDER + 1
    return (delta[0] == 1 and mul(delta, j, n) == mul(a, mul(a, a, n), n)
            and all(dj[i] == (i - 1) * j[i] and d2j[i] == (i - 1) * dj[i]
                    for i in range(n)))


def ordinary_chart(a, h):
    return a != 0 and h != 0 and a ** 3 != h ** 2


def elliptic_laws(params, values):
    a, h, u, th, w, tau = params
    j, first, second, jac, g2, g3, eta, eta2 = values
    # Here first and second are ordinary derivatives. Clear denominators.
    return (ordinary_chart(a, h) and w * (tau * eta - eta2) == th
            and 12 * w * eta == -th ** 2 * u
            and 12 * w ** 4 * g2 == th ** 4 * a
            and 216 * w ** 6 * g3 == -th ** 6 * h
            and j * (a ** 3 - h ** 2) == 1728 * a ** 3
            and a * first == -th * j * h
            and 6 * a ** 2 * second == th ** 2 * j * (4 * h ** 2 + 3 * a ** 3 - u * h * a)
            and jac != 0 and 6 * jac * a ** 3 * (a ** 3 - h ** 2) == -(j * h) ** 3)


def period_square(w2, j, first, th, g2, g3):
    return 18 * j * g3 * w2 == th * first * g2


def radical_laws(inputs, row):
    # Evaluate the quadratic forms (P.v)(Q.v) on axes and their pairwise
    # sums; polarization determines all coefficients over Q.
    p, q, residual = inputs
    d = len((p + q)[0]) if p or q else 0
    vectors = [unit(i, d) for i in range(d)]
    pairs = combinations(vectors, 2)
    vectors += [tuple(x + y for x, y in zip(a, b)) for a, b in pairs]

    def evaluate(form, v):
        return sum(x * y for x, y in zip(form, v))

    values = [[evaluate(a, v) * evaluate(b, v) for a in p for b in q] for v in vectors]
    w, bracket, z, mt = row
    return (w == 2 * gauss(p + q) and bracket == gauss(values)
            and z == gauss(values + residual) and mt == 4 + w + z)


def graded_compatibility(terms, capacity):
    v, bracket, total, mt = terms
    return (0 <= bracket <= total <= capacity and v >= 0 and v % 2 == 0
            and mt == 4 + v + total)


def contains(rows, required):
    return gauss(rows + required) == gauss(rows)


def dimension_of_sum(left, right, claimed):
    return gauss(left + right) == claimed


def jet_laws(row):
    h, rank, n, small, weighted, full = row
    # Count all multi-indices in the indicated truncation, including ().
    sizes = [comb(rank + i - 1, rank) for i in range(1, n + 1)]
    return (0 <= rank < h and small == sizes[-1] and weighted == sum(sizes)
            and full == comb(h + n - 1, h) and small <= full)


def gap_laws(row):
    h, upper, d, n, q, codim, margin = row
    return (q == comb(d + h, h) and codim == comb(n + h - 1, h)
            and margin == (n - upper * d) * q - codim and margin > 0)


def kummer_law(params, entry):
    th, z, y, dz, dy = params
    return th * y * entry + y * dz == dy


def period_budget(d, h, known, cost):
    # Charge two scalars for each unfilled pair. A known determinant
    # constrains a remaining pair only when at least one is still missing.
    return 0 <= h <= d and cost >= 0 and cost + min(known, d - h) == 2 * (d - h)


def obstruction_laws(m, row):
    full, projection, supported, rank, lower, upper, entries = row
    # The initial nonzero column can absorb any prescribed projection.
    # The supported restriction has one nonzero equation.
    return (full == 1 and projection == m - 1 and supported + 1 == projection
            and rank == m - 1 and lower == 4 + full + projection
            and upper == len(BASE_GENERATORS) and len(entries) == m - 1
            and all(len(r) == m - 1 and all(j * Q(*x) == int(j % i == 0)
                    for j, x in enumerate(r, 2)) for i, r in enumerate(entries, 2)))


def strict_deficit(lower, generators):
    return lower > len(generators)


def cm_laws(weights, multiples, conjugate, row):
    full, block, supported, integral, lower, upper = row
    # Scalar test on the first factor. The Rosati involution sends i to -i.
    vanishes = all(w * k + w * conjugate * k == 0 for w in weights for k in multiples)
    cross = int(any(weights))
    maps = sum(gcd(w, k) == min(w, k) for w in weights for k in multiples)
    return (full == cross + int(not vanishes) and block == int(not vanishes)
            and supported + block == len(multiples) and maps == integral
            and lower == 4 + full + supported and upper == len(CM_GENERATORS))


def serre_identity(j, row):
    # Expand e^t f_{jq}(2p) / (U_j(2p) V(p)^v f_q(p)^r).
    # Keys (a,b) denote sigma(ap+bq)/sigma(bq) for b>0, sigma(ap) for b=0.
    cj, c1, v, r = [Q(*x) for x in row]
    factors = {}
    exponential = {j: cj, 1: c1}

    def serre(a, b, power):
        add_point(factors, (a, b), power)
        add_point(factors, (a, 0), -power)
        add_point(exponential, b, -a * power)

    serre(2, j, 1)
    for b, power in ((j, 1), (0, j - 1), (1, -j)):
        add_point(factors, (2, b), -power)
    serre(2, 1, -v)
    serre(1, 1, 2 * v)
    serre(1, 1, -r)
    return not factors and not exponential


def principal(divisor):
    return balance(divisor) == [0, 0, 0, 0]


def doubling_fibers(divisor):
    # Undo the subtraction of 2D. Each fiber of [2] must consist of
    # four distinct points, all with the same prescribed multiplicity.
    pullback = divisor.copy()
    add_point(pullback, ORIGIN, -2)
    add_point(pullback, MINUS_Q, 2)
    targets = {ORIGIN: -1, MINUS_Q: 1}
    return (len(pullback) == 8
            and all(b in (0, 1) and c in (0, 1) and targets.get((2 * a, 0, 0)) == value
                    for (a, b, c), value in pullback.items()))


def normalization(divisor, series, scale):
    order, coeffs = series
    return order == divisor.get(ORIGIN, 0) and polynomial(coeffs[0]) == {"": Q(1, scale)}


def origin_laws(sigma, zeta):
    # sigma'=zeta*sigma, with zeta'=-wp fixing the signs independently.
    s, a = sigma
    t, b = zeta
    wp = [1, 0, 0, 0, G2 * Q(1, 20), 0, G3 * Q(1, 28)]
    return (s == 1 and t == -1 and polynomial(a[0]) == polynomial(b[0]) == {"": 1} and not b[1]
            and all(polynomial((n + 1) * a[n]) == polynomial(conv(b, a, n))
                    and polynomial((1 - n) * b[n]) == polynomial(wp[n])
                    for n in range(PRECISION)))


def changed(row, index, value):
    result = list(row)
    result[index] = value
    return result


def mutation_tests(data, divisors, series):
    """Run the same mathematical predicate on two distinct sets of arguments."""
    controls = {}

    def test(name, predicate, reference, altered):
        require(name not in controls and tuple(reference) != tuple(altered),
                "bad mutation: " + name)
        require(predicate(*reference) is True, "failed reference: " + name)
        require(predicate(*altered) is False, "accepted mutation: " + name)
        controls[name] = predicate.__name__

    # Change the mathematical input while keeping the computed row, or
    # corrupt a claimed dimension and test all the rank equations afresh.
    def dimension_test(name, i, j, mods=None, logs=None, claim=None):
        row = data["dimensions"][i * len(LOGS) + j]
        ref = (MODS[i], LOGS[j], row)
        bad = (MODS[i] if mods is None else mods, LOGS[j] if logs is None else logs,
               row if claim is None else changed(row, *claim))
        test(name, dimension_laws, ref, bad)

    dimension_test("algebraic_noncm_over_all_periods", 2, 0, claim=(2, 2))
    dimension_test("algebraic_endpoint_over_all_periods", 0, 2, logs=[X])
    dimension_test("cm_counted_as_free_sl2", 3, 0, mods=["A1"])
    dimension_test("invisible_zero_invariant", 4, 0, mods=["C0"])
    dimension_test("visible_square_lattice_omitted", 3, 0, mods=[])
    dimension_test("cm_field_counted_twice", 6, 0, mods=["C1", "C2", "C3"])
    dimension_test("zero_hides_visible_isogeny_class", 7, 0, mods=["O0"])
    dimension_test("isogenous_pair_as_product", 5, 0, mods=["T1", "T2"])
    dimension_test("transcendental_j_omitted", 1, 0, mods=["A1"])
    dimension_test("two_independent_determinants", 8, 0, claim=(0, 12))
    dimension_test("dependent_logarithms", 0, 6, logs=[X, Y])
    dimension_test("theta_as_fresh_kummer", 0, 1, logs=[L2])
    dimension_test("delete_theta_already_in_span", 0, 7, claim=(1, 1))
    dimension_test("discard_prime_log_absolute", 0, 2, logs=[])
    dimension_test("count_free_log_plus_fixed_shift", 0, 8, logs=[X, combine((1, X), (1, Y))])
    dimension_test("multiplicative_independence_mod_torsion_only", 0, 13,
                   claim=(2, gauss(LOGS[13])))
    dimension_test("all_zero_log_contributes", 0, 11, logs=[Z])
    dimension_test("missing_tate_in_empty_system", 0, 0, claim=(0, 0))
    test("nonunimodular_kummer_change", unimodular, ([[1, 1], [0, 1]],), ([[1, 1], [0, 2]],))
    test("nonsaturated_relation", primitive_row, ([2, -3],), ([4, -6],))

    u, a, h, delta, j, dj, d2j = data["series"]
    ode = (u, a, h, -1, 3, -1)
    test("wrong_ramanujan_sign", ramanujan, ode, changed(ode, 3, 1))
    test("wrong_weight_four_factor", ramanujan, ode, changed(ode, 4, 2))
    test("wrong_weight_six_square", ramanujan, ode, changed(ode, 5, 1))
    test("corrupt_weight_two_coefficient", ramanujan, ode, changed(ode, 0, changed(u, 7, u[7] + 1)))
    jets = (delta, j, dj, d2j, a)
    unshifted = [i * x for i, x in enumerate(j)]
    test("forget_j_pole_shift", modular_jets, jets, changed(jets, 2, unshifted))
    test("forget_second_derivative", modular_jets, jets, changed(jets, 3, dj))
    test("omit_discriminant_unit", modular_jets, jets, changed(jets, 0, [1728 * v for v in delta]))
    test("divide_at_j_zero", ordinary_chart, (1, 2), (0, 2))
    test("divide_at_j_1728", ordinary_chart, (1, 2), (2, 0))
    test("singular_cubic", ordinary_chart, (1, 2), (4, 8))

    chart = (3, -3, -4, 7, 3, 3)
    th, w, tau = chart[3:]
    values = ordinary_values(data["elliptic"][GRID.index(chart)], th)
    jj, first, second, jac, g2, g3, e1, e2 = values
    for name, column, proposed in [
            ("legendre_wrong_orientation", 7, tau * e1 + Q(th, w)),
            ("quasiperiod_missing_inverse", 7, tau * e1 - th),
            ("weierstrass_g3_sign", 5, -g3),
            ("ordinary_equals_normalized_derivative", 1, qdiv(first, th)),
            ("ordinary_second_missing_theta", 2, qdiv(second, th)),
            ("degenerate_jet_map", 3, 0)]:
        test(name, elliptic_laws, (chart, values), (chart, changed(values, column, proposed)))
    square = (w ** 2, jj, first, th, g2, g3)
    test("lose_period_square_sign", period_square, square, changed(square, 0, -(w ** 2)))

    motives = data["motives"]
    for name, key, column, proposed in [
            ("unipotent_splitting", "separated", 0, 0),
            ("identify_independent_abelian_factors", "separated", 0, motives["shared"][0]),
            ("separate_repeated_support", "only_lattice_map", 0, 4),
            ("bracket_as_full_tensor", "square", 1, 4),
            ("drop_residual_torus", "alternating_residual", 2, motives["square"][2]),
            ("add_residual_inside_bracket", "absorbed_residual", 2, 4),
            ("force_torus_from_zero_lifts", "split_both", 2, 1),
            ("discard_pure_toric_extension", "residual_only", 2, 0),
            ("rectangular_rank_defect", "independent_rectangle", 1, 5),
            ("multiply_all_lift_dimensions", "multiples", 1, 10)]:
        ref = (MOTIVES[key], motives[key])
        test(name, radical_laws, ref, (ref[0], changed(ref[1], column, proposed)))
    test("central_below_commutator", graded_compatibility,
         (motives["shared"], 1), ([2, 1, 0, 6], 1))
    test("odd_elliptic_weight", graded_compatibility, (motives["shared"], 1), ([1, 1, 1, 6], 1))
    axes = [list(unit(i, 4)) for i in range(4)]
    test("missing_fixed_part_complement", contains, (axes, axes), (axes[:3], axes))
    test("lose_monodromy_under_projection", contains, (axes, axes[:3]), (axes[2:], axes[:3]))
    test("tangent_kernel_mistaken_for_image", contains, (axes[:2], axes[:1]), (axes[2:], axes[:1]))
    test("double_count_intersecting_images", dimension_of_sum, (axes[:3], axes[1:], 4),
         (axes[:3], axes[1:], len(axes[:3]) + len(axes[1:])))

    row = next(x for x in data["jet_counts"] if x[:3] == [4, 2, 5])
    inclusive = comb(row[1] + row[2], row[1])
    test("jet_endpoint_included", jet_laws, (row,), (changed(row, 3, inclusive),))
    zero = data["jet_counts"][0]
    test("zero_rank_no_constant", jet_laws, (zero,), (changed(zero, 3, 0),))
    params = (7, -3, 5, 4, 3)
    entry = Q(*data["kummer"][KUMMER_INPUTS.index(params)])
    test("kummer_transpose_sign", kummer_law, (params, entry), (params, -entry))
    test("kummer_missing_tate_scale", kummer_law, (params, entry), (params, params[0] * entry))
    test("enforce_analytic_chain_rule", kummer_law, (params, entry), (params, 0))
    gap = data["gap_tests"][0]
    height, upper, d, n, size, codim, margin = gap
    truncated = upper * d
    constraints = comb(truncated + height - 1, height)
    test("jet_truncation_too_small", gap_laws, (gap,),
         ([height, upper, d, truncated, size, constraints, -constraints],))
    for name, spec, wrong in [("legendre_saved_twice", (2, 2, 1), -1),
                              ("ignore_cm_period_relation", (1, 0, 0), 4),
                              ("omit_known_determinant", (2, 1, 1), 2)]:
        cost = data["period_costs"]["%d,%d,%d" % spec]
        test(name, period_budget, spec + (cost,), spec + (wrong,))

    row = data["obstructions"]["5"]
    for name, column, proposed in [("restrict_before_projecting", 1, row[2]),
                                   ("count_five_independent_serre_shifts", 3, 5),
                                   ("symmetric_map_vanishes", 0, 0)]:
        test(name, obstruction_laws, (5, row), (5, changed(row, column, proposed)))
    poles = [r[:] for r in row[6]]
    poles[0][2] = reduced(1)  # local parameter omitted at 4 times a point of order 2
    test("unscaled_primitive_residue", obstruction_laws, (5, row), (5, changed(row, 6, poles)))
    shift = data["corrections"]["5"]
    wrong_sign = [reduced(-Q(*x)) for x in shift[:2]] + shift[2:]
    test("opposite_serre_correction", serre_identity, (5, shift), (5, wrong_sign))
    test("missing_doubling_power", serre_identity, (5, shift), (5, changed(shift, 3, shift[2])))
    test("printed_bound_compatible", strict_deficit, (row[4], BASE_GENERATORS),
         (row[4], BASE_GENERATORS + ("exp(t22)", "exp(t23)")))
    cm = data["cm_obstruction"]
    spec = (CM_WEIGHTS, CM_MULTIPLES, -1, cm)
    test("replace_rosati_by_identity", cm_laws, spec, changed(spec, 2, 1))
    test("fractional_cm_map_integral", cm_laws, spec, changed(spec, 0, (6, 12)))
    test("exclude_supported_cm_relations", cm_laws, spec, changed(spec, 3, changed(cm, 2, 0)))
    test("supported_formula_compatible", strict_deficit, (cm[4], CM_GENERATORS),
         (cm[4], CM_GENERATORS + ("exp(t22)", "exp(t23)")))

    u5, v = divisors["U5"], divisors["V"]
    test("sigma_shift_denominator", principal, (u5,), ({**u5, MINUS_Q: -4, ORIGIN: 3},))
    missing = v.copy()
    del missing[(-1, 1, 1)]
    test("missing_torsion_translate", principal, (v,), (missing,))
    skew = v.copy()
    add_point(skew, (-1, 0, 0), -1)
    add_point(skew, (-1, 1, 0), 1)
    test("nonzero_torsion_sum", principal, (v,), (skew,))
    # Adding a balanced principal divisor preserves degree and Abel sum
    # but corrupts the individual orders in the pullback.
    wrong_fiber = v.copy()
    for pt in ((-1, 1, 0), (-1, 0, 1)):
        add_point(wrong_fiber, pt, -2)
    add_point(wrong_fiber, (-1, 0, 0), 4)
    require(principal(wrong_fiber), "balanced perturbation")
    test("balanced_wrong_pullback", doubling_fibers, (v,), (wrong_fiber,))
    for name, key, scale in [("missing_half_in_V", "V", 2), ("wrong_U_scalar", "U5", 1)]:
        order, coefficients = series[key]
        bad = (order, [2 * x for x in coefficients])
        test(name, normalization, (divisors[key], series[key], scale), (divisors[key], bad, scale))
    sigma, zeta = series["sigma"], series["zeta"]
    for name, target, column in [("positive_zeta_cubic", 1, 4), ("wrong_sigma_septic", 0, 6)]:
        pair = (sigma, zeta)
        order, coeffs = pair[target]
        mutant = (order, changed(coeffs, column, -coeffs[column]))
        test(name, origin_laws, pair, changed(pair, target, mutant))
    return controls


def ordinary_values(row, theta):
    values = [Q(*x) for x in row]
    values[1] *= theta
    values[2] *= theta ** 2
    return values


def check_cases(data, divisors, series):
    # Validate the mathematical identities in each mode before comparison.
    cases = list(product(MODS, LOGS))
    require(len(cases) == len(data["dimensions"]) == 140, "dimension coverage")
    for (mods, logs), row in zip(cases, data["dimensions"]):
        require(dimension_laws(mods, logs, row), "dimension laws for %r, %r" % (mods, logs))
    u, a, h, delta, j, dj, d2j = data["series"]
    require(all(len(s) == ORDER + 1 for s in data["series"]), "q precision")
    require(ramanujan(u, a, h, -1, 3, -1), "Ramanujan equations")
    require(modular_jets(delta, j, dj, d2j, a), "shifted derivatives")
    require(j[:4] == [1, 744, 196884, 21493760], "j normalization")
    require(len(data["elliptic"]) == len(GRID) == 96, "grid coverage")
    for params, row in zip(GRID, data["elliptic"]):
        th, w = params[3:5]
        ordinary = ordinary_values(row, th)
        require(elliptic_laws(params, ordinary), "elliptic chart")
        require(period_square(w ** 2, ordinary[0], ordinary[1], th, ordinary[4], ordinary[5]),
                "period square")
    for key, row in data["motives"].items():
        p, q, residual = MOTIVES[key]
        require(graded_compatibility(row, len(p) * len(q)), "graded dimensions: " + key)
        require(radical_laws(MOTIVES[key], row), "quadratic forms: " + key)
    for row in data["jet_counts"]:
        require(jet_laws(row), "jet order")
    for row in data["gap_tests"]:
        require(gap_laws(row), "mean-order margin")
    for values, entry in zip(KUMMER_INPUTS, data["kummer"]):
        require(kummer_law(values, Q(*entry)), "Kummer identity")
    for key, cost in data["period_costs"].items():
        d, overlap, known = map(int, key.split(","))
        require(period_budget(d, overlap, known, cost), "period deletion cost")
    require(origin_laws(series["sigma"], series["zeta"]), "Laurent equations at the origin")
    require(doubling_fibers(divisors["V"]), "doubling preimages")
    for name, divisor in divisors.items():
        require(principal(divisor), "degree or Abel sum: " + name)
        require(normalization(divisor, series[name], 2 if name == "V" else 1),
                "divisor order and normalization: " + name)
    for key, row in data["obstructions"].items():
        m = int(key)
        require(obstruction_laws(m, row), "kernel and pole matrix: " + key)
        require(strict_deficit(row[4], BASE_GENERATORS) == (m >= 4), "non-CM threshold")
        require(serre_identity(m, data["corrections"][key]), "Serre cancellation: " + key)
    cm = data["cm_obstruction"]
    require(cm_laws(CM_WEIGHTS, CM_MULTIPLES, -1, cm), "CM Hermitian support")
    require(strict_deficit(cm[4], CM_GENERATORS), "CM obstruction")


def build(primary):
    if primary:
        dimensions, series, grid = primary_dimension, primary_series, primary_grid
        radical, jets, cost = primary_radical, primary_jet_counts, primary_period_cost
        laurent, divisors = primary_laurent(), primary_divisors()
        residue = laurent["zeta"][1][0][""]
        obstructions = {str(m): primary_obstruction(m, residue) for m in range(2, 9)}
        corrections = primary_corrections(laurent)
    else:
        dimensions, series, grid = other_dimension, other_series, other_grid
        radical, jets, cost = other_radical, other_jet_counts, other_period_cost
        laurent, divisors = other_laurent(), other_divisors()
        obstructions = {str(m): other_obstruction(m) for m in range(2, 9)}
        corrections = other_corrections()
    data = {
        "inputs": [MODS, LOGS, GRID, MOTIVES, KUMMER_INPUTS, BASE_GENERATORS,
                   CM_GENERATORS, CM_WEIGHTS, CM_MULTIPLES],
        "dimensions": [dimensions(m, z) for m in MODS for z in LOGS],
        "series": series(),
        "elliptic": [grid(*v) for v in GRID],
        "motives": {k: radical(*v) for k, v in MOTIVES.items()},
        "obstructions": obstructions,
        "corrections": corrections,
        "divisors": pack_divisors(divisors),
        "laurent": pack_laurent(laurent),
        "cm_obstruction": primary_cm_kernel() if primary else other_cm_kernel(),
        "jet_counts": jets(),
        "gap_tests": primary_gap_tests() if primary else other_gap_tests(),
        "kummer": [(primary_kummer if primary else other_kummer)(*v) for v in KUMMER_INPUTS],
        "period_costs": {"%d,%d,%d" % (d, h, e): cost(d, h, e)
                         for d in (1, 2) for h in range(d + 1) for e in (0, 1)},
    }
    check_cases(data, divisors, laurent)
    data["negative_controls"] = mutation_tests(data, divisors, laurent)
    canonical = json.dumps(data, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    return canonical.encode("ascii")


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
    digest = sha256(raw).hexdigest()
    require(len(data["negative_controls"]) == EXPECTED_CONTROLS, "control count changed")
    require(len(raw) == EXPECTED_BYTES, "canonical length changed")
    require(digest == EXPECTED_SHA256, "canonical SHA-256 mismatch")
    print("canonical_bytes", len(raw))
    print("canonical_sha256", digest)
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

