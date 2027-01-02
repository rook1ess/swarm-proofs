#!/usr/bin/env python3
"""Certificate for Lemma 12.5: g(x) = x - X(x + x^2/2) > 0 for 0 < x <= 1.

Three communities, relations of arity three.  Standard library only, integer
arithmetic with outward rounding.  Run:  python3 -B three_communities.py
See Appendix D of the paper for the estimates that are used.
"""
from fractions import Fraction as Fr
from math import comb, isqrt
from itertools import product

# ---------------------------------------------------------------- generator
def simplex_indices(n):
    return [(i, j, n - i - j) for i in range(n + 1) for j in range(n + 1 - i)]

def multinomial(al):
    n = sum(al)
    return comb(n, al[0]) * comb(n - al[0], al[1])

def generator(h, n):
    """L applied to a homogeneous polynomial {alpha: coeff} of degree n.

    On p_1+p_2+p_3 = 1 the monomial p^alpha is mapped to (3/2) p^alpha times
    sum a_i(a_i-1) - 2(n-1) sum a_i p_i + n(n-1) sum p_i^2,
    which is written as a homogeneous polynomial of degree n+2."""
    out = {}
    for al, c in h.items():
        s0 = sum(a * (a - 1) for a in al)
        quad = {}
        for i in range(3):
            for j in range(3):
                e = [0, 0, 0]; e[i] += 1; e[j] += 1
                v = Fr(s0) - 2 * (n - 1) * Fr(al[i])      # s0*(sum p)^2 - 2(n-1) (sum a_i p_i)(sum p_j)
                if i == j:
                    v += n * (n - 1)
                quad[tuple(e)] = quad.get(tuple(e), Fr(0)) + v
        for e, v in quad.items():
            be = tuple(a + b for a, b in zip(al, e))
            out[be] = out.get(be, Fr(0)) + Fr(3, 2) * c * v
    return out, n + 2

def derivative_table():
    # f = (3 sum p_i^2 - 1)/2 = sum p_i^2 - sum_{i<j} p_i p_j   on the simplex
    h = {(2, 0, 0): Fr(1), (0, 2, 0): Fr(1), (0, 0, 2): Fr(1),
         (1, 1, 0): Fr(-1), (1, 0, 1): Fr(-1), (0, 1, 1): Fr(-1)}
    n, rows = 2, []
    for _ in range(4):
        h, n = generator(h, n)
        at_o = sum(h.values()) / Fr(3) ** n
        # Bernstein coefficients bound the polynomial on the simplex
        sup = max(abs(h.get(al, Fr(0)) / multinomial(al)) for al in simplex_indices(n))
        rows.append((at_o, sup))
    return rows

# ------------------------------------------------------- interval arithmetic
BITS = 144
Q = 1 << BITS

def up(a, b):                       # ceil(a/b), b > 0
    return -((-a) // b)

def iv(fr):                         # rational -> interval
    return (fr.numerator * Q // fr.denominator, up(fr.numerator * Q, fr.denominator))

def mul(a, b):                      # non-negative intervals
    return (a[0] * b[0] >> BITS, up(a[1] * b[1], Q))

def add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def inv(a):
    return (Q * Q // a[1], up(Q * Q, a[0]))

def sqrt_iv(fr):
    n = fr.numerator * Q * Q
    lo = isqrt(n // fr.denominator)
    hi = isqrt(up(n, fr.denominator)) + 1
    return (lo, hi)

def exp_pos(a):                     # exp of an interval in [0, 64]
    def one(v, upper):
        # v/64 in [0,1], 42 Taylor terms; the remainder is < 3/43! < 1/Q
        num, den = v, 64 * Q
        s = Q
        for k in range(42, 0, -1):
            s = Q + (up(s * num, den * k) if upper else s * num // (den * k))
        if upper:
            s += 1
        for _ in range(6):
            s = up(s * s, Q) if upper else s * s >> BITS
        return s
    return (one(a[0], False), one(a[1], True))

def powers(a, n):                   # a^0 .. a^n
    out = [(Q, Q)]
    for _ in range(n):
        out.append(mul(out[-1], a))
    return out

def arctan_inv(m):                  # arctan(1/m), alternating series
    lo = hi = 0
    k, sign = 0, 1
    while True:
        d = (2 * k + 1) * m ** (2 * k + 1)
        if sign > 0:
            lo += Q // d; hi += up(Q, d)
        else:
            lo -= up(Q, d); hi -= Q // d
        if d > Q * 4:
            return (lo - 1, hi + 1)
        k += 1; sign = -sign

def pi_iv():
    a, b = arctan_inv(5), arctan_inv(239)
    return (16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0])

# ------------------------------------------------ the double sum for X(rho)
HZ, HW, NZ, NW = Fr(1, 11), Fr(1, 7), 110, 70      # steps and cut-off at 10

def setup():
    two_pi = tuple(2 * v for v in pi_iv())
    unit_z = inv(exp_pos(iv(HZ * HZ / 2)))         # exp(-h^2/2)
    unit_w = inv(exp_pos(iv(HW * HW / 2)))
    def gauss(unit, n):
        out, cur, step = [(Q, Q)], (Q, Q), unit    # exp(-i^2 h^2/2) recursively
        sq = mul(unit, unit)
        for _ in range(n):
            cur = mul(cur, step); out.append(cur); step = mul(step, sq)
        return out
    gz, gw = gauss(unit_z, NZ), gauss(unit_w, NW)
    norm = mul(iv(HZ * HW), inv(two_pi))
    return gz, gw, norm

QUAD_ERR = up(Q, 10 ** 15)

def X_interval(rho, tables):
    gz, gw, norm = tables
    e0 = inv(exp_pos(iv(3 * rho)))                                # exp(-3 rho)
    sz = sqrt_iv(Fr(9, 2) * rho * HZ * HZ)
    sw = sqrt_iv(Fr(3, 2) * rho * HW * HW)
    ez, ew = powers(exp_pos(sz), NZ), powers(exp_pos(sw), NW)
    fac = [mul(e0, ez[i]) for i in range(NZ + 1)] \
        + [mul(e0, inv(ez[i])) for i in range(1, NZ + 1)]
    wz = gz + gz[1:]
    cosh = [add(ew[j], inv(ew[j])) for j in range(NW + 1)]
    lo = hi = 0
    for j in range(NW + 1):
        c, m = cosh[j], (1 if j == 0 else 2)
        slo = shi = 0
        for f, g in zip(fac, wz):
            dlo = Q + (f[0] * c[0] >> BITS)
            dhi = Q + up(f[1] * c[1], Q)
            slo += g[0] * Q // dhi
            shi += up(g[1] * Q, dlo)
        lo += m * (slo * gw[j][0] >> BITS)
        hi += m * up(shi * gw[j][1], Q)
    P = (lo * norm[0] >> BITS, up(hi * norm[1], Q))
    P = (P[0] - QUAD_ERR, P[1] + QUAD_ERR)
    return ((3 * P[0] - Q) // 2, up(3 * P[1] - Q, 2))             # X = (3P-1)/2

# --------------------------------------------------------------- certificate
ROWS = ((6, 0, 0, 0), (-5, 18, -9, 2), (2, -9, 18, -5), (0, 0, 0, 6))

def certify(verbose=True):
    table = derivative_table()
    assert [r[0] for r in table] == [1, -1, -3, 111]
    bounds = [3, 22, 445, 18021]
    assert all(r[1] <= b for r, b in zip(table, bounds))
    assert bounds[3] * 2 ** 4 + 6 * bounds[2] * 2 ** 2 + 3 * bounds[1] <= 300000
    e = 1 + Fr(1, 4096)
    assert bounds[3] * e ** 4 + 6 * bounds[2] * e ** 2 + 3 * bounds[1] <= 21000
    if verbose:
        for j, r in enumerate(table, 1):
            print(f"L^{j} f(o) = {r[0]},  sup |L^{j} f| <= {float(r[1]):.3f}")
    tabs, cache, worst, count = setup(), {}, None, 0

    def g(x):
        if x not in cache:
            X = X_interval(x + x * x / 2, tabs)
            xi = iv(x)
            cache[x] = (xi[0] - X[1], xi[1] - X[0])
        return cache[x]

    for k in range(1, 13):
        L = Fr(1, 2 ** k) / 8
        for s in range(8):
            a = Fr(1, 2 ** k) + s * L
            vals = [g(a + i * L / 3) for i in range(4)]
            err = Fr(300000, 24) * (L / 3) ** 4
            need = iv(err)[1]
            for row in ROWS:
                low = sum(c * (v[0] if c > 0 else v[1]) for c, v in zip(row, vals))
                margin = Fr(low // 6 - need, Q) / a ** 3
                assert margin > Fr(1, 32), (k, s, float(margin))
                if worst is None or margin < worst[0]:
                    worst = (margin, float(a))
            count += 1
    if verbose:
        print(f"{count} segments, {len(cache)} nodes certified")
        print(f"smallest (Bernstein coefficient - error)/a^3 = {float(worst[0]):.4f} at a = {worst[1]:.6f}")
    return worst

if __name__ == "__main__":
    certify()
