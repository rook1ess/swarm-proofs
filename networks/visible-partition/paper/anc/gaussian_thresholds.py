#!/usr/bin/env python3
"""Floating-point evaluation of the constants tau_{q,r} of Theorem 12.1.

Not rigorous; the numbers are used for tables and figures only.
Run:  python3 gaussian_thresholds.py        (needs numpy >= 2.0 and scipy)

psi_G(rho) = E Lambda(mean of exp(g_a - (q-1) rho/2)) is computed from
E log S = int ( e^{-e^u} - E exp(-e^u S) ) du, where the expectation is a product
because the Gaussian variables may be taken independent (the common coordinate
adds rho/2).  For fixed x the expression in (12.2) vanishes at a unique tau(x),
and tau_{q,r} is the minimum of tau(x) over 0 < x <= 1.
"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

XI = np.linspace(-10, 10, 321)
WT = np.exp(-XI**2 / 2); WT /= WT.sum()

def psi(q, rho):
    """psi_G(rho) for q labels."""
    if rho < 1e-9:
        return (q - 1) * rho**2 / 4
    v = q * rho; s = np.sqrt(v)
    lo, hi = -45 - v, 12 * s + v + 8
    u = np.linspace(lo, hi, 2401)
    def phi(shift):
        e = np.exp(np.clip(u[:, None] + shift + s * XI[None, :], -700, 50))
        return np.exp(-e) @ WT
    f = np.exp(-np.exp(np.clip(u, -700, 50))) - phi(v / 2) * phi(-v / 2) ** (q - 1)
    return -np.log(q) + np.trapezoid(f, u) - rho / 2

def small(q, rho):                       # expansion near 0
    return (q - 1) * rho**2 / 4 + (q - 1) * (q - 4) * rho**3 / 12

class Scalar:
    """psi_G(rho)/rho as an increasing function of log(rho)."""
    def __init__(self, q):
        from scipy.interpolate import CubicSpline
        self.q = q
        t = np.linspace(np.log(2e-3), np.log(60.0), 200)
        r = np.exp(t)
        y = np.array([psi(q, x) / x for x in r])
        self.t, self.s = t, CubicSpline(t, y)
    def ratio(self, rho):
        q = self.q
        if rho < 4e-3: return small(q, rho) / rho
        if rho > 55: return (q - 1) / 2 - np.log(q) / rho
        return float(self.s(np.log(rho)))
    def solve(self, m):                  # rho with psi/rho = m
        return np.exp(brentq(lambda t: self.ratio(np.exp(t)) - m, -14, 60, xtol=1e-13))

def threshold(S, r):
    q = S.q
    P = lambda x: ((1 + (q - 1) * x)**r + (q - 1) * (1 - x)**r) / q - 1
    dP = lambda x: r * (q - 1) * ((1 + (q - 1) * x)**(r - 1) - (1 - x)**(r - 1)) / q
    def tau(x):
        kappa = dP(x) / (r * (q - 1)); eta = (x * dP(x) - P(x)) / (2 * r)
        return S.solve(eta / kappa) / kappa
    xs = np.linspace(0.02, 1, 50)
    ts = [tau(x) for x in xs]
    i = int(np.argmin(ts))
    a, b = xs[max(i - 1, 0)], xs[min(i + 1, len(xs) - 1)]
    res = minimize_scalar(tau, bounds=(a, b), method="bounded", options={"xatol": 1e-9})
    best = min((res.fun, res.x), (ts[i], xs[i]))
    if (r - 1) * best[0] > 1 - 1e-5:
        return 1 / (r - 1), 0.0
    return best

RS = [2, 3, 4, 5, 6, 7, 8]
QS = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 30, 50, 100]

def line(q):
    S = Scalar(q)
    return f"{q:4d} " + "".join("  %.5f [%.2f]" % ((r - 1) * t, x)
                                for r, (t, x) in ((r, threshold(S, r)) for r in RS))

if __name__ == "__main__":
    from multiprocessing import Pool
    print("(r-1) tau_{q,r}  [signal x at the transition]")
    print("  q  " + "".join(f"      r={r:<9d}" for r in RS))
    with Pool(4) as pool:
        for text in pool.imap(line, QS):
            print(text, flush=True)
