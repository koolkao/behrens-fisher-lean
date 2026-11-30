# Behrens–Fisher fiducial intervals are conservative: a Lean 4 formalization of Taraldsen's proof

**The theorem and its proof are due to Gunnar Taraldsen**: G. Taraldsen, *Validity of the Behrens–Fisher
solution*, arXiv:[2611.06987](https://arxiv.org/abs/2611.06987) v2 (November 2026). This repository does not
contain a new proof. It contains a machine-checked Lean 4 / Mathlib formalization of Taraldsen's argument, plus
independent numerical checks.

Zenodo: concept DOI [10.5281/zenodo.24681562](https://doi.org/10.5281/zenodo.24681562) (all versions).

## 1. The result

Take k independent normal samples, group i of size n_i ≥ 2 from N(μ_i, σ_i²), with sample mean x̄_i and sample
standard deviation s_i (divisor n_i − 1). For coefficients a_i, the Behrens–Fisher fiducial interval
(Fisher 1935; for general linear combinations, James 1959) for θ = ∑ a_i μ_i is

  ∑ a_i x̄_i ± d\*(S),  S_i = |a_i| s_i / √n_i,

where d\*(s) is the (1 − ε)-quantile of |∑ s_i T_i| for independent T_i ~ t_{n_i − 1}.

Robinson (1976) reported numerically that the coverage of this interval is always above the nominal level.
Lehmann and Romano (*Testing Statistical Hypotheses*, 3rd ed. 2005, §10.6; 4th ed. 2022, §10.6, p. 517) call this
a conjecture, "supported by substantial numerical evidence in Robinson (1976) but so far unproved".
Taraldsen (2026) proves it: the coverage is at least 1 − ε for every k, every n_i ≥ 2, all variances, all
coefficients and every level. (For exactly what the Lean version proves, see the caveats in §4.) His Theorem 1 is a general "plug-in inequality" for a location error X independent
of a positive scale vector S, under a concentration (peakedness) condition on X. His Proposition 1 shows that
independent centred normals satisfy that condition.

## 2. What this repository adds

1. **A Lean 4 formalization** (about 1,670 lines; Lean v4.36.0, Mathlib `fc4f59e`) of Taraldsen's Theorem 1,
   Proposition 1, Lemma 1 and the Behrens–Fisher corollary. The main theorem is stated from the **raw normal
   samples**, for **any coefficients** (zero allowed) and **any finite number of groups**, two-sided and
   one-sided.
2. **A self-contained Student's theorem module** (`BehrensFisher/Student.lean`, about 470 lines, imports only
   Mathlib). For an i.i.d. N(μ, v) sample with n ≥ 2 and v ≠ 0, x̄ and s² are independent, x̄ ~ N(μ, v/n) and
   (n − 1)s²/v ~ χ²_{n−1}. The proof uses a Helmert-type orthonormal basis.
3. **Independent numerical confirmation** for k = 2 (`numerics/`, see §5).

## 3. How to check

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.36.0) and Mathlib (commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) are pinned by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```
lake exe cache get   # downloads the compiled Mathlib (several GB)
lake build           # builds BehrensFisher and Check.lean
```

`Check.lean` prints `#print axioms` for every main theorem. Each reports only
`[propext, Classical.choice, Quot.sound]`; `BUILD-LOG.txt` records a clean build. The sources contain no `sorry`,
`admit`, `axiom` or `native_decide`.

## 4. The Lean statements

Statements are in `BehrensFisher/Main.lean`; definitions are in `BehrensFisher/Defs.lean`.

### Main theorem (`BehrensFisher.behrensFisher_conservative_samples`)

```lean
theorem behrensFisher_conservative_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))}
```

- `ι` is any finite type (the groups); `P` is a probability measure on `Ω`.
- `Y i : Ω → Fin (n i) → ℝ` is the sample of group i. `hY` makes its coordinates i.i.d. N(μ_i, σ_i²); `hindep`
  makes the k samples mutually independent; `σ i : ℝ≥0` with `σ i ≠ 0`.
- `sampleMean x = (∑ x_j)/n` and `sampleVariance x = ∑ (x_j − x̄)²/(n − 1)`.
- `fiducialHalfWidth ν ε s = sInf {t ≥ 0 | 1 − ε ≤ pr(|∑ s_i T_i| ≤ t)}`, with `T` distributed as `studentTVec ν`,
  the product of Student t laws `studentT (ν i)`; `studentT ν` is defined as the law of Z/√(V/ν) for independent
  Z ~ N(0, 1) and V ~ χ²_ν = Gamma(ν/2, rate 1/2).
- For ε ≥ 1 the statement is trivial; for 0 < ε < 1 it is the claim.

The `variable` block of that section fixes `[Fintype ι]`, `n : ι → ℕ`, `μ : ι → ℝ`, `σ : ι → ℝ≥0`,
`Y : (i : ι) → Ω → Fin (n i) → ℝ` and `[IsProbabilityMeasure P]`. The degrees of freedom `n i - 1` use
natural-number subtraction, which is exact under `n i ≥ 2`.

### The concentration condition (`BehrensFisher.Concentration`)

For a "norm" `N` (`PosHom N`: measurable, `N ≥ 0`, `N(a x) = a N(x)` for `a > 0`), a law `μ` of `X` on `ℝ^ι` and
weights `w`, `Concentration N μ w` says: `w` is a probability vector, and for every `c ∈ (0, ∞)^ι` and every `t ≥ 0`,

  pr(N(∑ c_i X_i) ≤ t) ≤ pr(N(c̃ · ∑ X_i) ≤ t),  c̃ = ∏ c_i^{w_i},

that is, `c̃ ∑ X_i` is more peaked (Birnbaum 1948) than `∑ c_i X_i`. The condition depends on `N`.

### Other statements

| Lean | Content |
| --- | --- |
| `behrensFisher_conservative_oneSided_samples` | one-sided **lower** confidence bound: `∑ a_i x̄_i − θ ≤ d₊(S)`, i.e. `θ ≥ ∑ a_i x̄_i − d₊(S)`, with probability ≥ 1 − ε, where `d₊` (`fiducialUpperWidth`) is the (1 − ε)-quantile of `∑ S_i T_i`, truncated at 0. The upper bound follows by applying it to `−a`, since `S` depends only on `\|a_i\|` (not stated separately in Lean) |
| `behrensFisher_conservative`, `behrensFisher_conservative_oneSided` | the same two results from the sufficient statistics: `(x̄_i, s_i)` independent across groups, `x̄_i ⊥ s_i`, `x̄_i ~ N(μ_i, σ_i²/n_i)`, `(n_i − 1)s_i²/σ_i² ~ χ²_{n_i−1}`, `s_i ≥ 0` |
| `plugin_inequality` | **Taraldsen's Theorem 1** for real location errors and any `PosHom N` (covering `\|·\|` and `max(·, 0)`): if `X_i`, `S_i` are measurable, `X ⊥ S` (as vectors), `S > 0` a.s., the law of `X` satisfies `Concentration N · w` for some `w`, and display (1), `pr(N(∑ s_i X_i/S_i) ≤ d(s)) ≥ 1 − ε`, holds for every `s > 0`, then display (2), `pr(N(∑ X_i) ≤ d(S)) ≥ 1 − ε`, holds (both as outer measures; `d` arbitrary) |
| `bf_threshold` | the Behrens–Fisher statement for the smallest admissible threshold of a general `PosHom N`, from the sufficient statistics; both corollaries above are derived from it |
| `gaussian_concentration` | **Proposition 1**: for a nonempty `ι` and any `PosHom N`, independent N(0, v_i), v_i > 0, satisfy `Concentration N` with `w_i = v_i / ∑ v_j` |
| `fiducialHalfWidth_spec` | **Lemma 1** for d\* (for `ν_i > 0`, `ε > 0`): nonnegative, attained, minimal, and `d*(c s) = c d*(s)` for `c > 0`. No separate Lemma 1 is stated for `d₊`; the general `threshold_mem`, `threshold_le`, `threshold_smul` cover any `PosHom N` |
| `ProbabilityTheory.map_pi_gaussianReal_sampleMean_sampleVariance` | Student's theorem, joint law: `(x̄, (n − 1)s²/v) ~ N(μ, v/n) ⊗ χ²_{n−1}` |
| `ProbabilityTheory.HasLaw.sampleMean_sampleVariance_gaussianSample`, `…indepFun_sampleMean_sampleVariance`, `…sampleMean_gaussianSample`, `…sampleVariance_gaussianSample` | the same for a random sample |
| `ProbabilityTheory.map_pi_gaussianReal_sum_sq` | `∑_{j<m} Z_j² ~ χ²_m` for i.i.d. N(0, 1), m ≥ 1 |
| `MeasureTheory.Measure.ext_of_mgf_eqOn` | probability measures on ℝ whose mgfs are finite and equal on an open interval around 0 are equal |

### Caveats: exactly what is and is not proved

- **Coverage is a lower bound on the outer measure.** The conclusion is `ENNReal.ofReal (1 − ε) ≤ P {ω | …}`.
  In Mathlib a measure applied to an arbitrary set is its outer measure, and the Lean development does not prove
  that the coverage event is measurable (it does not prove that d\* is a measurable function of s). The event is
  in fact measurable (d\* is a quantile function of s, which we expect to be measurable, but this is not
  formalized), so we regard this as a gap in what is formalized rather than in the mathematics; but formally the theorem does
  not give P(non-coverage) ≤ ε. Taraldsen's Theorem 1 itself is formalized for arbitrary, possibly non-measurable
  thresholds `d`, for which outer measure is the natural statement.
- **Lemma 1 is formalized only as quantile properties.** `fiducialHalfWidth_spec` (and the general
  `threshold_*` lemmas) prove that d\* is nonnegative, attained, minimal and positively homogeneous. The
  measurability part of Taraldsen's Lemma 1 (d\* measurable in s) is not formalized; the proof of Theorem 1 is
  arranged so that it is not needed, at the price of the outer-measure statement above.
- **The samples must be measurable.** `hYm : ∀ i, Measurable (Y i)` is assumed in addition to `HasLaw`, which
  alone gives only a.e.-measurability. The sufficient-statistic forms (`behrensFisher_conservative`,
  `…_oneSided`, `bf_threshold`) likewise assume the statistics `x̄_i` and `s_i` measurable and `s_i ≥ 0`
  everywhere.
- **The one-sided result is the fiducial bound for 0 < ε ≤ 1/2.** `fiducialUpperWidth` is the (1 − ε)-quantile
  of ∑ S_i T_i truncated at 0. For 0 < ε ≤ 1/2 that quantile is nonnegative (by symmetry of the t laws; it is 0
  at ε = 1/2), the truncation does nothing, and the theorem is about the one-sided fiducial bound, boundary case
  included. For ε > 1/2 the theorem still holds, but for the truncated bound, which is not the fiducial bound;
  nothing is claimed about the untruncated bound there.
- **Scope of Theorem 1.** Location errors are real (`E = ℝ`), where Taraldsen allows a Banach space. In the other
  direction the Lean version is slightly more general than stated in the paper: `S > 0` only almost surely, `d`
  need not be measurable, and ε is unrestricted.
- **Coefficients.** Any `a` is allowed. Groups with `a_i = 0` are removed inside the proof: their terms vanish and
  `S_i = 0` drops them from d\* (`sInf_studentTVec_restrict`).
- `ε > 0` is needed: at ε = 0 the quantile set is empty whenever `s ≠ 0`, and `sInf ∅ = 0` in Lean, so the
  statement would be false. For ε < 0 the claim is false since `ofReal (1 − ε) > 1`.

### Palomar entry

The same formalization is registered, with a separate `Challenge.lean` restating the claims and checked by
`lake comparator`, as the Palomar entry **`palomar/taraldsen-behrens-fisher`** in
[koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar/tree/main/palomar/taraldsen-behrens-fisher)
(commit `979de27`). Its reviewers' points (the ε = 1/2 boundary, the outer-measure and measurability caveats, the
scope of Lemma 1) are reflected above.

## 5. Numerical confirmation (k = 2), `numerics/`

With the proof in hand, these are sanity checks, not evidence for the theorem.

- **`bf.py`** computes the exact coverage for k = 2 as a one-dimensional integral (closed-form inner probability,
  quantiles by bisection, tanh-sinh and Gauss–Legendre quadrature). Its accuracy was checked against the Cauchy
  (ν₁ = ν₂ = 1) closed form, a Monte Carlo run and `scipy.integrate.quad`; the total probability mass is 1 to
  within 9e-14 at every grid point (last column of `grid.txt`). It also computes the
  intermediate bound (8) of Taraldsen's proof. Grid: n₁ ≤ n₂ in {2, 3, 4, 5, 7, 10, 20, 50}; variance-of-mean
  ratios ρ from 1e-6 to 1 − 1e-6; ε in {0.2, 0.1, 0.05, 0.01}; two-sided and one-sided; 5,472 points. Raw table:
  `grid.txt`; summary (`summarize.py`): `summary.txt`.
  - No point lies below nominal. The smallest margin, coverage − (1 − ε), is +2.5e-9, at n = (50, 50), ρ = 1e-6,
    ε = 0.01, one-sided, where coverage tends to nominal as ρ → 0.
  - At interior ρ in [0.01, 0.99] the smallest margin is +2.5e-5.
  - Bound (8) is ≥ 1 − ε and ≤ the coverage at every point, as the proof's chain of inequalities requires.
  - Two-sided 95% coverage at equal variances: 0.99608 for (2, 2), 0.98942 for (3, 3), 0.97613 for (5, 5),
    0.96275 for (10, 10), 0.95236 for (50, 50).
- **`bf_check_quad.py`** is an independent re-implementation with adaptive QUADPACK (`scipy.integrate.quad`) at
  every level and no shared quadrature code. **Its runs at three grid points are still in progress** at the time of
  this release, so it is not yet counted as confirmation; the `bf.py` values to compare against are 0.996081052345 at (n₁, n₂, ρ, ε) = (2, 2, 0.5, 0.05),
  0.978197339136 at (3, 10, 0.2, 0.05) and 0.998382027676 at (2, 50, 0.01, 0.01). Usage:
  `python3 bf_check_quad.py n1 n2 rho eps`.
- **`thm1_discrete.py`** stress-tests Theorem 1 beyond the Behrens–Fisher setting: independent normal X with random
  variances, and S a positive random vector independent of X with 2–5 random atoms (dependent, discrete
  coordinates), k ∈ {2, 3}, ε ∈ {0.5, 0.3, 0.2, 0.1, 0.05, 0.01}. Over 20,000 random laws (each tested two-sided
  and one-sided) the smallest margin is −3e-16 (rounding). As a control (every 10th law, 2,000 in all),
  Rademacher-type X, which fails the concentration condition, gives margins down to −0.245 (two-sided), so the
  concentration hypothesis cannot be dropped. Output: `thm1_discrete.out`
  (`python3 thm1_discrete.py 7 20000`).

Requirements: Python 3 with `numpy` and `scipy`. `python3 bf.py` writes the grid to standard output
(`python3 bf.py part nparts` runs one share of it).

## 6. Proof structure

- `Threshold.lean`: attainment of the quantile infimum (right-continuity) and nonemptiness.
- `PlugIn.lean`: Theorem 1. Displays (6)/(7) via the product law of (X, S) and Tonelli: for a fixed scale vector v
  and each value u of S, the concentration condition is applied at c_i = v_i ũ/u_i, where ũ = ∏ u_i^{w_i}, so that
  c̃ = ṽ (weighted geometric means); (8) by continuity from above.
- `Gaussian.lean`: Proposition 1, via the Gaussian law of ∑ c_i X_i, weighted AM–GM and Cauchy–Schwarz.
- `Model.lean`: Lemma 1, the Student pivot laws, independence of X and S, and the reduction to the groups with
  a_i ≠ 0.
- `Student.lean`: Student's theorem. Complete n^{-1/2}(1, …, 1) to an orthonormal basis, use rotation invariance of
  the standard Gaussian, split off the first coordinate, and identify the χ² law of ∑ Z_j² by moment generating
  functions and analytic continuation of the complex mgf.

## 7. References

- G. Taraldsen. Validity of the Behrens–Fisher solution. arXiv:2611.06987 v2 (2026).
  doi:[10.48550/arXiv.2611.06987](https://doi.org/10.48550/arXiv.2611.06987). **The theorem and proof formalized here.**
- G. K. Robinson. Properties of Student's t and of the Behrens–Fisher solution to the two means problem.
  Ann. Statist. 4(5) (1976) 963–971. doi:[10.1214/aos/1176343594](https://doi.org/10.1214/aos/1176343594).
- E. L. Lehmann, J. P. Romano. Testing Statistical Hypotheses, 4th ed. Springer, 2022, §10.6.
  doi:[10.1007/978-3-030-70578-7](https://doi.org/10.1007/978-3-030-70578-7). (3rd ed. 2005, §10.6 and Problem 5.42.)
- G. S. James. The Behrens–Fisher distribution and weighted means. J. R. Stat. Soc. B 21(1) (1959) 73–90.
  doi:[10.1111/j.2517-6161.1959.tb00316.x](https://doi.org/10.1111/j.2517-6161.1959.tb00316.x).
- Z. W. Birnbaum. On random variables with comparable peakedness. Ann. Math. Statist. 19(1) (1948) 76–81.
  doi:[10.1214/aoms/1177730293](https://doi.org/10.1214/aoms/1177730293).
- R. A. Fisher. The fiducial argument in statistical inference. Ann. Eugenics 6 (1935) 391–398.

## 8. Credits and citation

- Mathematics: Gunnar Taraldsen (arXiv:2611.06987).
- Formalization and numerics: Ming-Chih Kao ([ORCID 0000-0001-7274-9430](https://orcid.org/0000-0001-7274-9430)).
  The Lean code, scripts and text were written by Claude Code agents directed by the author, who is responsible for
  the work.
- Libraries: Mathlib (Apache-2.0).

Please cite Taraldsen's paper for the result. To cite the formalization, see `CITATION.cff` or the Zenodo record.
License: Apache-2.0 (`LICENSE`).
