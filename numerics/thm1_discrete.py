#!/usr/bin/env python3
"""Stress test of Taraldsen's Theorem 1 in its full generality: X_i ~ N(0, a_i) independent,
S = (S_1..S_k) ANY positive random vector independent of X (here: finitely many atoms, random,
possibly dependent coordinates). d*(s) = (1-eps)-quantile of |sum s_i X_i/S_i| (a finite normal
mixture, so exact up to root-finding). Coverage = E_S[P(|sum X_i| <= d*(S))], exact finite sum.
Theorem 1 predicts coverage >= 1 - eps always; we search for the minimum margin.
Also: one-sided version (|x| replaced by max(x,0)), and a control with NON-normal X
(Rademacher-type X_i = a_i^{1/2} * sign) where the concentration condition fails, to see that
the hypothesis is not vacuous."""
import sys
import numpy as np
from scipy.special import ndtr
from scipy.optimize import brentq

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)

def run(k, m, eps, two, dist="normal"):
    a = np.exp(rng.normal(0, 2, k))                     # variances of X_i
    atoms = np.exp(rng.normal(0, 1.5, (m, k)))          # m joint atoms of S (dependent coords)
    p = rng.dirichlet(np.ones(m) * 0.5)
    tau = np.sqrt(a.sum())
    if dist == "normal":
        def cdf_sum(coef, t):  # P(|sum coef_i X_i| <= t) or P(sum <= t), coef: (m,k)
            sd = np.sqrt((coef ** 2 * a).sum(1))
            return (2 * ndtr(t / sd) - 1) if two else ndtr(t / sd)
    else:  # X_i = sqrt(a_i) * Rademacher: exact enumeration over 2^k signs
        signs = np.array(np.meshgrid(*[[-1, 1]] * k)).reshape(k, -1).T
        def cdf_sum(coef, t):
            vals = (coef[:, None, :] * signs[None] * np.sqrt(a)).sum(-1)   # (m, 2^k)
            ok = (np.abs(vals) <= t + 1e-12) if two else (vals <= t + 1e-12)
            return ok.mean(1)
    def dstar(s):
        coef = s[None, :] / atoms                       # coef_i = s_i/u_i over S atoms
        F = lambda t: float(p @ cdf_sum(coef, t)) - (1 - eps)
        if dist != "normal":  # step function: smallest atom t with F >= 0
            cand = np.unique(np.abs((coef[:, None, :] * np.array(np.meshgrid(*[[-1, 1]] * k)).reshape(k, -1).T[None] * np.sqrt(a)).sum(-1)).ravel()) if two else None
            if cand is None:
                cand = np.unique(((coef[:, None, :] * np.array(np.meshgrid(*[[-1, 1]] * k)).reshape(k, -1).T[None] * np.sqrt(a)).sum(-1)).ravel())
                cand = cand[cand >= 0]
                cand = np.concatenate([[0.0], cand])
            for t in np.sort(cand):
                if F(t) >= -1e-12:
                    return t
        if F(0.0) >= 0:
            return 0.0
        hi = 1.0
        while F(hi) < 0:
            hi *= 2
        return brentq(F, 0, hi, xtol=1e-15, rtol=1e-15)
    one = np.ones((1, k))
    cov = sum(p[j] * cdf_sum(one, dstar(atoms[j]))[0] for j in range(m))
    return cov - (1 - eps)

worst = {}
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
    k = int(rng.integers(2, 4)); m = int(rng.integers(2, 6))
    eps = float(rng.choice([0.5, 0.3, 0.2, 0.1, 0.05, 0.01]))
    for two in (True, False):
        for dist in ("normal", "rademacher"):
            if dist == "rademacher" and trial % 10:
                continue
            mg = run(k, m, eps, two, dist)
            key = (dist, two)
            if key not in worst or mg < worst[key][0]:
                worst[key] = (mg, k, m, eps)
for key, v in sorted(worst.items()):
    print(f"X={key[0]:10s} {'two' if key[1] else 'one'}-sided  min margin {v[0]:+.3e}  (k={v[1]}, atoms={v[2]}, eps={v[3]})")
