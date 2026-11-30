#!/usr/bin/env python3
"""Summarize grid_p*.txt (output of bf.py)."""
import glob
rows = []
for f in sorted(glob.glob("grid.txt")):
    for l in open(f):
        p = l.split()
        if not p or p[0] == "n1":
            continue
        rows.append(dict(n1=int(p[0]), n2=int(p[1]), side=p[2], eps=float(p[3]), rho=float(p[4]),
                         cov=float(p[5]), m=float(p[6]), b8=float(p[7]), m8=float(p[8]), mass=float(p[9])))
print(f"points: {len(rows)}; max |mass-1| = {max(abs(r['mass']) for r in rows):.1e}")
print(f"coverage - nominal: min {min(r['m'] for r in rows):+.3e}; points below nominal: {sum(r['m'] < 0 for r in rows)}")
print(f"bound (8) - nominal: min {min(r['m8'] for r in rows):+.3e}; below: {sum(r['m8'] < 0 for r in rows)}")
print(f"coverage >= bound(8) everywhere: {all(r['cov'] >= r['b8'] - 1e-12 for r in rows)}")
print("\nMinimum margin by (side, eps), all rho / interior rho in [0.01, 0.99] (with the argmin):")
for side in ("2s", "1s"):
    for eps in (0.2, 0.1, 0.05, 0.01):
        sub = [r for r in rows if r["side"] == side and r["eps"] == eps]
        a = min(sub, key=lambda r: r["m"])
        inner = [r for r in sub if 0.01 <= r["rho"] <= 0.99]
        b = min(inner, key=lambda r: r["m"])
        print(f"  {side} eps={eps}: all {a['m']:+.2e} (n={a['n1']},{a['n2']}, rho={a['rho']:g}); "
              f"interior {b['m']:+.2e} (n={b['n1']},{b['n2']}, rho={b['rho']:g})")
print("\nTwo-sided eps=0.05, max coverage over rho, by (n1,n2):")
pairs = sorted({(r["n1"], r["n2"]) for r in rows})
for n1, n2 in pairs:
    sub = [r for r in rows if (r["n1"], r["n2"]) == (n1, n2) and r["side"] == "2s" and r["eps"] == 0.05]
    mx = max(sub, key=lambda r: r["cov"])
    print(f"  ({n1},{n2}): max {mx['cov']:.5f} at rho={mx['rho']:g}; at rho=0.5 "
          f"{[r['cov'] for r in sub if r['rho'] == 0.5][0]:.5f}")
