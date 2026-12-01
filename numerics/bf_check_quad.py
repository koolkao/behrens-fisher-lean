#!/usr/bin/env python3
"""Independent spot check of bf.py with adaptive QUADPACK (scipy.integrate.quad) for both integrals (the inner
Behrens-Fisher cdf and the outer integral over u) and Brent's method for the quantile.
Shares no quadrature code with bf.py (same coverage formula and SciPy special functions). k = 2, two-sided.

usage: python3 bf_check_quad.py n1 n2 rho eps        (about 5-15 s per point)
results for three points: bf_check_quad.out

This replaces the script released in v1.0.0-v1.1.0, which never finished at these three points. For large |u| its
inner panels were so wide that QUADPACK missed the peak of the t density and returned about 0. The loop that brackets
the quantile (it doubled hi while the cdf at hi was below 1 - eps) had no limit and never ended. Changes:
 - inner breakpoints at powers of 10 up to 1e16 (no infinite panel) and around the transition y = t/c (width s/c);
 - the bracket loop is bounded and raises an error;
 - the inner weight and the outer density are integrated; the script stops with an error unless they equal 1
   within 1e-11 (inner) and 1e-12 (outer); the outer deviation is also printed;
 - nearly equal breakpoints are merged, and any QUADPACK IntegrationWarning stops the run;
 - the t cdf is special.stdtr and the pdf is explicit (the same functions as scipy.stats.t, with less overhead);
 - tolerances are looser than in the old script: inner epsrel 1e-12 (was 1e-13), Brent xtol and rtol 1e-12 (was
   1e-14), outer epsrel 1e-10 (was 1e-11); inner limit 200 (was 400), outer limit 60 (was 200);
 - the outer integral has more panels (sorted, inside [-45, 45], split at u = 0), and the summed QUADPACK error
   estimate is printed. That estimate covers the outer integral only."""
import math
import sys
import warnings

from scipy import integrate, optimize, special

warnings.simplefilter("error", integrate.IntegrationWarning)    # any QUADPACK warning stops the run

YMAX = 1e16      # P(|T| > L) = (2/pi) arctan(1/L) ~ 2/(pi L) for the Cauchy law (nu = 1, the heaviest tail here), so
                 # truncating at YMAX loses < 1e-16. A panel [1e6, inf) is not reliable for that density: QUADPACK
                 # returned about 0 there, so the doubled integral missed about 2/(pi 1e6) = 6.4e-7 (caught by
                 # check_weight).


def panels(f, pts, **kw):
    v = e = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        r = integrate.quad(f, a, b, **kw)
        v += r[0]
        e += r[1]
    return v, e


def inner_points(e, w):
    P = {0.0} | {10.0 ** k for k in range(17)}
    P |= {x for x in (e / 2, e - 10 * w, e - w, e, e + w, e + 10 * w) if 0 < x < YMAX}
    pts = []
    for x in sorted(P):            # merge nearly equal points: their tiny panels only cause roundoff warnings
        if not pts or x - pts[-1] > 1e-12 * x:
            pts.append(x)
    pts[-1] = YMAX
    return pts


def Gbf(t, s, c, nu1, nu2):
    if s < c:
        s, c, nu1, nu2 = c, s, nu2, nu1
    # now s >= c: integrate over the component with the SMALL coefficient c; the cdf factor is smooth
    k = special.gammaln((nu2 + 1) / 2) - special.gammaln(nu2 / 2) - 0.5 * math.log(nu2 * math.pi)
    pdf = lambda y: math.exp(k - (nu2 + 1) / 2 * math.log1p(y * y / nu2))
    f = lambda y: pdf(y) * (special.stdtr(nu1, (t - c * y) / s) - special.stdtr(nu1, (-t - c * y) / s))
    return 2 * panels(f, inner_points(t / c, s / c), epsabs=1e-14, epsrel=1e-12, limit=200)[0]


def check_weight(nu):
    k = special.gammaln((nu + 1) / 2) - special.gammaln(nu / 2) - 0.5 * math.log(nu * math.pi)
    m = 2 * panels(lambda y: math.exp(k - (nu + 1) / 2 * math.log1p(y * y / nu)), inner_points(5.0, 1.0),
                   epsabs=1e-14, epsrel=1e-12, limit=200)[0]
    if abs(m - 1) > 1e-11:
        raise RuntimeError(f"inner weight integrates to {m}, not 1")


def q(u, nu1, nu2, eps):
    s = math.sqrt(1 / (1 + math.exp(-2 * u)))
    c = math.sqrt(1 / (1 + math.exp(2 * u)))
    hi = 2.0
    for _ in range(40):
        if Gbf(hi, s, c, nu1, nu2) >= 1 - eps:
            break
        hi *= 2
    else:
        raise RuntimeError(f"no bracket for the quantile at u={u}")
    return optimize.brentq(lambda t: Gbf(t, s, c, nu1, nu2) - (1 - eps), 0, hi, xtol=1e-12, rtol=1e-12)


def cov(nu1, nu2, rho, eps):
    check_weight(nu1)
    check_weight(nu2)
    al1, al2 = nu1 / 2, nu2 / 2
    al = al1 + al2
    b1, b2 = 2 * rho / nu1, 2 * (1 - rho) / nu2

    def dens(u):
        s2, c2 = 1 / (1 + math.exp(-2 * u)), 1 / (1 + math.exp(2 * u))
        lam = s2 / b1 + c2 / b2
        lp = (math.log(2) + special.gammaln(al) - special.gammaln(al1) - special.gammaln(al2) - al1 * math.log(b1)
              - al2 * math.log(b2) + al1 * math.log(s2) + al2 * math.log(c2) - al * math.log(lam))
        return math.exp(lp), lam

    def g(u):
        d, lam = dens(u)
        C = q(u, nu1, nu2, eps) ** 2 / (2 * lam)
        return d * special.betainc(0.5, al, C / (1 + C))

    u0 = 0.5 * math.log(rho / (1 - rho))
    P = {-45.0, 0.0, 45.0} | {u0 + x for x in (-20, -10, -6, -3, 0, 3, 6, 10, 20) if -45 < u0 + x < 45}
    pts = sorted(P)
    mass = panels(lambda u: dens(u)[0], pts, epsabs=1e-14, epsrel=1e-12, limit=200)[0]
    if not abs(mass - 1) < 1e-12:
        raise RuntimeError(f"outer density integrates to {mass}, not 1 (limits too narrow for this rho?)")
    v, e = panels(g, pts, epsabs=1e-12, epsrel=1e-10, limit=60)
    return v, e, mass


if __name__ == "__main__":
    n1, n2, rho, eps = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    v, e, m = cov(n1 - 1, n2 - 1, rho, eps)
    print(n1, n2, rho, eps, f"{v:.12f} (QUADPACK outer error estimate {e:.1e}; "
          f"outer density mass - 1 = {m - 1:.1e})", flush=True)
