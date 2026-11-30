#!/usr/bin/env python3
"""Exact (quadrature) coverage of the Behrens-Fisher fiducial interval, k = 2.

Model: X_i = xbar_i - mu_i ~ N(0, a_i), a_i = sigma_i^2/n_i, with a1 + a2 = 1 (scale
invariance), a1 = rho.  S_i^2 = a_i W_i / nu_i, W_i ~ chi^2_{nu_i}, nu_i = n_i - 1.
Write S1 = r sin(th), S2 = r cos(th), u = log(S1/S2) = log tan th.
Fiducial half-width: d(S) = r q(th), q(th) = (1-eps) quantile of |sin th T1 + cos th T2|,
T_i ~ t_{nu_i} independent (two-sided), or of (sin th T1 + cos th T2) (one-sided).

Given th, r^2 ~ Gamma(alpha1 + alpha2, rate lam(th)), lam = s^2/beta1 + c^2/beta2,
alpha_i = nu_i/2, beta_i = 2 a_i/nu_i, so
  P(|Z| <= r q | th) = I_x(1/2, alpha),  x = C/(1+C), C = q^2/(2 lam)   (exact).
Coverage = int p(u) I_x(1/2, alpha) du, a 1-D integral; p(u) is in closed form.
Also computes the intermediate bound (8) of Taraldsen: P(|Z| <= S~ delta*),
S~ = S1^{w1} S2^{w2}, w = (rho, 1-rho), delta* = inf_u q(th)/(s^{w1} c^{w2}).
"""
import sys, math
import numpy as np
from scipy.special import stdtr, stdtrit, betainc, gammaln, ndtr

# ---------- inner quadrature: tanh-sinh nodes on u in (1/2, 1) for y = F^{-1}(u) >= 0
def ts_nodes(h=1/32., K=4.5):
    k = np.arange(-int(K / h), int(K / h) + 1) * h
    x = np.tanh(0.5 * np.pi * np.sinh(k))           # in (-1,1)
    wt = 0.5 * np.pi * np.cosh(k) / np.cosh(0.5 * np.pi * np.sinh(k)) ** 2 * h
    keep = (1 - np.abs(x)) > 1e-300
    return x[keep], wt[keep]

_X, _W = ts_nodes()
def G(t, s, c, nu1, nu2, two_sided):
    """P(|s T1 + c T2| <= t) (two-sided) or P(s T1 + c T2 <= t); arrays t,s,c same shape.
    Integrate over the T with the smaller coefficient B (y >= 0, by symmetry), in the
    probability variable u = F_B(y) in (1/2, 1), split at the window edge y_e = t/B where the
    integrand changes fastest; tanh-sinh on each piece (robust to heavy tails, nu = 1)."""
    big1 = s >= c
    out = np.empty_like(t)
    for flag in (True, False):
        m = big1 == flag
        if not m.any():
            continue
        if flag:
            A, B, nuA, nuB = s[m], c[m], nu1, nu2
        else:
            A, B, nuA, nuB = c[m], s[m], nu2, nu1
        tt = t[m][:, None]; AA = A[:, None]; BB = B[:, None]
        ome = stdtr(nuB, -(tt / BB))              # 1 - u_e, accurate
        X = _X[None, :]; W = _W[None, :]
        tot = 0.0
        # piece 1: u in [1/2, u_e]: 1-u = ome + (1/2-ome)(1-x)/2, du = (1/2-ome)/2 dx
        # piece 2: u in [u_e, 1]:   1-u = ome (1-x)/2,             du = ome/2 dx
        for omu, jac in (((ome + (0.5 - ome) * (1 - X) / 2), (0.5 - ome) / 2),
                         ((ome * (1 - X) / 2), ome / 2)):
            omu = np.maximum(omu, 1e-300)
            y = -stdtrit(nuB, omu)
            By = BB * y
            if two_sided:
                g = (stdtr(nuA, (tt - By) / AA) - stdtr(nuA, (-tt - By) / AA)) \
                  + (stdtr(nuA, (tt + By) / AA) - stdtr(nuA, (-tt + By) / AA))
            else:
                g = stdtr(nuA, (tt - By) / AA) + stdtr(nuA, (tt + By) / AA)
            g = np.where(np.isfinite(g), g, 0.0)
            tot = tot + (g * W).sum(1) * jac[:, 0]
        out[m] = tot
    return out

def qgrid(u, nu1, nu2, eps, two_sided, iters=52):
    ls2 = 2 * u - np.logaddexp(0, 2 * u); lc2 = -np.logaddexp(0, 2 * u)
    s = np.exp(0.5 * ls2); c = np.exp(0.5 * lc2)
    num = min(nu1, nu2)
    lev = 1 - eps / 4 if two_sided else 1 - eps / 2
    hi = (s + c) * stdtrit(num, lev) * np.ones_like(u)
    lo = np.zeros_like(u)
    assert np.all(G(hi, s, c, nu1, nu2, two_sided) >= 1 - eps), "bracket"
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        ge = G(mid, s, c, nu1, nu2, two_sided) >= 1 - eps
        hi = np.where(ge, mid, hi); lo = np.where(ge, lo, mid)
    return hi, ls2, lc2

def dstar_refined(u, q, ls2, lc2, nu1, nu2, eps, two_sided, rhos, zooms=3, m=21):
    """For each rho: log delta* = min_u [log q(u) - (w1 log s + w2 log c)], w = (rho, 1-rho),
    refined by zooms around the grid argmin (a grid minimum alone overestimates delta*, which
    would make the check of (8) anti-conservative).  Vectorized over rho."""
    rhos = np.asarray(rhos)[:, None]
    f = np.log(q)[None, :] - 0.5 * (rhos * ls2[None, :] + (1 - rhos) * lc2[None, :])
    i = np.argmin(f, 1); best = f[np.arange(len(i)), i]
    lo = u[np.maximum(i - 1, 0)]; hi = u[np.minimum(i + 1, len(u) - 1)]
    for _ in range(zooms):
        uu = lo[:, None] + (hi - lo)[:, None] * np.linspace(0, 1, m)[None, :]
        qq, a, b = qgrid(uu.ravel(), nu1, nu2, eps, two_sided)
        ff = np.log(qq).reshape(uu.shape) - 0.5 * (rhos * a.reshape(uu.shape) + (1 - rhos) * b.reshape(uu.shape))
        j = np.argmin(ff, 1); best = np.minimum(best, ff[np.arange(len(j)), j])
        lo = uu[np.arange(len(j)), np.maximum(j - 1, 0)]; hi = uu[np.arange(len(j)), np.minimum(j + 1, m - 1)]
    return best

def coverage(u, wq, q, ls2, lc2, nu1, nu2, rho, two_sided, w8=False, ldstar=None):
    a1, a2 = rho, 1 - rho
    al1, al2 = nu1 / 2, nu2 / 2; al = al1 + al2
    lb1, lb2 = math.log(2 * a1 / nu1), math.log(2 * a2 / nu2)
    llam = np.logaddexp(ls2 - lb1, lc2 - lb2)
    lp = (math.log(2) + gammaln(al) - gammaln(al1) - gammaln(al2) - al1 * lb1 - al2 * lb2
          + al1 * ls2 + al2 * lc2 - al * llam)
    p = np.exp(lp)
    if w8:  # replace q by delta* s^{w1} c^{w2}
        lgm = 0.5 * (rho * ls2 + (1 - rho) * lc2)
        lq = ldstar + lgm
    else:
        lq = np.log(q)
    lC = 2 * lq - math.log(2) - llam
    x = np.exp(lC - np.logaddexp(0, lC))
    P = betainc(0.5, al, x)
    if not two_sided:
        P = 0.5 + 0.5 * P
    return float(np.sum(wq * p * P)), float(np.sum(wq * p))

def ugrid(U=45.0, width=0.4, m=16):
    g, gw = np.polynomial.legendre.leggauss(m)
    edges = np.arange(-U, U + 1e-12, width)
    a, b = edges[:-1], edges[1:]
    u = (0.5 * (b - a)[:, None] * g[None, :] + 0.5 * (a + b)[:, None]).ravel()
    w = (0.5 * (b - a)[:, None] * gw[None, :]).ravel()
    return u, w

if __name__ == "__main__":
    import itertools, time
    ns = [2, 3, 4, 5, 7, 10, 20, 50]
    part, nparts = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 1)
    epss = [0.20, 0.10, 0.05, 0.01]
    rhos = [1e-6, 1e-4, 1e-3, 1e-2, 0.03, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.97,
            0.99, 0.999, 1 - 1e-4, 1 - 1e-6]
    u, wq = ugrid()
    print("n1 n2 side eps rho coverage margin bound8 margin8 mass")
    for idx, (n1, n2) in enumerate(itertools.combinations_with_replacement(ns, 2)):
        if idx % nparts != part:
            continue
        for two in (True, False):
            for eps in epss:
                q, ls2, lc2 = qgrid(u, n1 - 1, n2 - 1, eps, two)
                lds = dstar_refined(u, q, ls2, lc2, n1 - 1, n2 - 1, eps, two, rhos)
                for rho, ld in zip(rhos, lds):
                    cv, mass = coverage(u, wq, q, ls2, lc2, n1 - 1, n2 - 1, rho, two)
                    b8, _ = coverage(u, wq, q, ls2, lc2, n1 - 1, n2 - 1, rho, two, w8=True, ldstar=ld)
                    print(f"{n1} {n2} {'2s' if two else '1s'} {eps} {rho:.6g} {cv:.12f} "
                          f"{cv-(1-eps):+.3e} {b8:.12f} {b8-(1-eps):+.3e} {mass-1:+.1e}", flush=True)
