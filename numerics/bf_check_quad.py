#!/usr/bin/env python3
"""Independent spot check of bf.py with adaptive scipy.quad (QUADPACK) at every level:
inner BF cdf by quad with breakpoints at the window edge, quantile by brentq, outer integral
over u by quad. Shares no quadrature code with bf.py.  Two-sided."""
import sys, math
import numpy as np
from scipy import integrate, optimize, special
from scipy.stats import t as tdist

def Gbf(t, s, c, nu1, nu2):
    if s < c:
        s, c, nu1, nu2 = c, s, nu2, nu1
    f = lambda y: tdist.pdf(y, nu2) * (tdist.cdf((t - c * y) / s, nu1) - tdist.cdf((-t - c * y) / s, nu1))
    e = t / c
    pts = sorted({0.0, min(e / 2, 1e6), min(e, 1e6)})
    tot = sum(integrate.quad(f, a, b, epsabs=1e-14, epsrel=1e-13, limit=400)[0] for a, b in zip(pts[:-1], pts[1:]))
    tot += integrate.quad(f, pts[-1], np.inf, epsabs=1e-14, epsrel=1e-13, limit=400)[0]
    return 2 * tot

def q(u, nu1, nu2, eps):
    s = math.sqrt(1 / (1 + math.exp(-2 * u))); c = math.sqrt(1 / (1 + math.exp(2 * u)))
    hi = 2.0
    while Gbf(hi, s, c, nu1, nu2) < 1 - eps:
        hi *= 2
    return optimize.brentq(lambda t: Gbf(t, s, c, nu1, nu2) - (1 - eps), 0, hi, xtol=1e-14, rtol=1e-14), s, c

def cov(nu1, nu2, rho, eps):
    al1, al2 = nu1 / 2, nu2 / 2; al = al1 + al2
    b1, b2 = 2 * rho / nu1, 2 * (1 - rho) / nu2
    def g(u):
        qq, s, c = q(u, nu1, nu2, eps)
        lam = s * s / b1 + c * c / b2
        lp = (math.log(2) + special.gammaln(al) - special.gammaln(al1) - special.gammaln(al2)
              - al1 * math.log(b1) - al2 * math.log(b2) + 2 * al1 * math.log(s) + 2 * al2 * math.log(c) - al * math.log(lam))
        C = qq * qq / (2 * lam)
        return math.exp(lp) * special.betainc(0.5, al, C / (1 + C))
    u0 = 0.5 * math.log(rho / (1 - rho))
    return sum(integrate.quad(g, a, b, epsabs=1e-12, epsrel=1e-11, limit=200)[0]
               for a, b in [(-45, u0 - 3), (u0 - 3, u0 + 3), (u0 + 3, 45)])

if __name__ == "__main__":
    n1, n2, rho, eps = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    print(n1, n2, rho, eps, f"{cov(n1 - 1, n2 - 1, rho, eps):.12f}", flush=True)
