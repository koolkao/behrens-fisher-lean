# Behrens–Fisher fiducial intervals are conservative: a Lean 4 formalization of Taraldsen's proof

**The theorem and its proof are due to Gunnar Taraldsen**: G. Taraldsen, *Validity of the Behrens–Fisher
solution*, arXiv:[2611.06987](https://arxiv.org/abs/2611.06987) v2 (November 2026); see also his companion note
*The Behrens–Fisher problem is solved*, preprint (2026),
doi:[10.13140/RG.2.2.29622.25927](https://doi.org/10.13140/RG.2.2.29622.25927). This repository does not
contain a new proof. It contains a machine-checked Lean 4 / Mathlib formalization of Taraldsen's argument, plus
independent numerical checks.

**Version 1.1 states coverage directly**, as Taraldsen's paper does: the coverage event is measurable and its
probability is at least 1 − ε. Measurability of the fiducial half-width d\* is now formalized, following
Taraldsen's Lemma 1 (Tonelli and sections). Versions 1.0.0 and 1.0.1 stated coverage as a lower bound on an outer
measure. That was a limitation of those versions of the formalization only, never of Taraldsen's proof: his
Lemma 1 proves the measurability, and his coverage statement is the direct one.

Zenodo: version 1.1.0 DOI [10.5281/zenodo.24693173](https://doi.org/10.5281/zenodo.24693173); concept DOI
[10.5281/zenodo.24681562](https://doi.org/10.5281/zenodo.24681562) (all versions).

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
coefficients and every level. (For exactly what the Lean version proves, see §4.) His Theorem 1 is a general "plug-in inequality" for a location error X independent
of a positive scale vector S, under a concentration (peakedness) condition on X. His Proposition 1 shows that
independent centred normals satisfy that condition.

## 2. What this repository adds

1. **A Lean 4 formalization** (about 1,920 lines; Lean v4.36.0, Mathlib `fc4f59e`) of Taraldsen's Theorem 1,
   Proposition 1, Lemma 1 (including the measurability of d\*) and the Behrens–Fisher corollary. The main theorem
   is stated from the **raw normal samples**, for **any coefficients** (zero allowed) and **any finite number of
   groups**, two-sided and one-sided. Each coverage theorem says that the coverage event is measurable and has
   probability at least 1 − ε.
2. **A self-contained Student's theorem module** (`BehrensFisher/Student.lean`, about 470 lines, imports only
   Mathlib). For an i.i.d. N(μ, v) sample with n ≥ 2 and v ≠ 0, x̄ and s² are independent, x̄ ~ N(μ, v/n) and
   (n − 1)s²/v ~ χ²_{n−1}. The proof uses a Helmert-type orthonormal basis.
3. **Independent numerical confirmation** for k = 2 (`numerics/`, see §5).
4. **A technical report** (`report/Kao2026-Behrens-Fisher-Lean-technical-report.pdf`, 9 pages): the formal
   statements in mathematical notation, what is and is not formalized, and the numerical confirmation. It
   contains no new mathematics.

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
    MeasurableSet {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))}
```

- The conclusion has two parts about the same coverage event `E`: `E` is measurable, and `P E ≥ 1 − ε`. Since `E`
  is measurable, `P E` is its probability, so this is the coverage statement of Taraldsen's paper,
  pr(|∑ a_i x̄_i − θ| ≤ d\*(S)) ≥ 1 − ε, and it gives P(non-coverage) ≤ ε.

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
| `behrensFisher_interval_samples` | **new in 1.1.** The main theorem with the event written as an interval: `θ ∈ [∑ a_i x̄_i − d*(S), ∑ a_i x̄_i + d*(S)]`, `θ = ∑ a_i μ_i`, is measurable and has probability ≥ 1 − ε |
| `behrensFisher_lowerBound_samples` | **new in 1.1.** The one-sided theorem with the event written as `θ ∈ [∑ a_i x̄_i − d₊(S), ∞)`: measurable, probability ≥ 1 − ε |
| `behrensFisher_conservative_oneSided_samples` | **changed in 1.1** (measurability added). One-sided **lower** confidence bound: the event `∑ a_i x̄_i − θ ≤ d₊(S)`, i.e. `θ ≥ ∑ a_i x̄_i − d₊(S)`, is measurable and has probability ≥ 1 − ε, where `d₊` (`fiducialUpperWidth`) is the (1 − ε)-quantile of `∑ S_i T_i`, truncated at 0. The upper bound follows by applying it to `−a`, since `S` depends only on `\|a_i\|` (not stated separately in Lean) |
| `behrensFisher_conservative`, `behrensFisher_conservative_oneSided` | **changed in 1.1** (measurability added). The same two results from the sufficient statistics: `(x̄_i, s_i)` independent across groups, `x̄_i ⊥ s_i`, `x̄_i ~ N(μ_i, σ_i²/n_i)`, `(n_i − 1)s_i²/σ_i² ~ χ²_{n_i−1}`, `s_i ≥ 0` |
| `plugin_inequality` | **Taraldsen's Theorem 1** for real location errors and any `PosHom N` (covering `\|·\|` and `max(·, 0)`): if `X_i`, `S_i` are measurable, `X ⊥ S` (as vectors), `S > 0` a.s., the law of `X` satisfies `Concentration N · w` for some `w`, and display (1), `pr(N(∑ s_i X_i/S_i) ≤ d(s)) ≥ 1 − ε`, holds for every `s > 0`, then display (2), `pr(N(∑ X_i) ≤ d(S)) ≥ 1 − ε`, holds. Here `d` is an arbitrary function, not assumed measurable, so both displays are outer-measure bounds; this is more general than the paper. Unchanged in 1.1 |
| `plugin_inequality_measurable` | **new in 1.1. Theorem 1 as Taraldsen states it**, for a measurable `d`: the event in display (2) is measurable and has probability ≥ 1 − ε |
| `measurable_threshold`, `measurable_fiducialHalfWidth`, `measurable_fiducialUpperWidth` | **new in 1.1. Lemma 1, measurability**: `s ↦ d*(s)` is measurable on `ℝ^ι` (so on `(0, ∞)^ι`), for any measurable `N`, any finite law of `T` and any level; in particular d\* and d₊ are measurable (for `ν_i ≥ 1`) |
| `measurable_cdf_scaledSum`, `threshold_le_iff_of_lt_one`, `fiducialHalfWidth_le_iff` | **new in 1.1.** The two steps of Taraldsen's proof of that measurability: `(s, t) ↦ F_s(t) = pr(N(∑ s_i T_i) ≤ t)` is jointly measurable (Tonelli); and, because the infimum is attained, `{s : d*(s) ≤ t} = {s : F_s(t) ≥ a}` for `t ≥ 0`, a section of a measurable set |
| `measurableSet_threshold_event` | **new in 1.1.** Events `{N(Z) ≤ d*(S)}` are measurable for measurable `Z`, `S` |
| `bf_threshold` | **changed in 1.1** (measurability added). The Behrens–Fisher statement for the smallest admissible threshold of a general `PosHom N`, from the sufficient statistics; both corollaries above are derived from it |
| `gaussian_concentration` | **Proposition 1**: for a nonempty `ι` and any `PosHom N`, independent N(0, v_i), v_i > 0, satisfy `Concentration N` with `w_i = v_i / ∑ v_j` |
| `fiducialHalfWidth_spec` | **Lemma 1, quantile properties** for d\* (for `ν_i > 0`, `ε > 0`): nonnegative, attained, minimal, and `d*(c s) = c d*(s)` for `c > 0`. No separate statement of these is given for `d₊`; the general `threshold_mem`, `threshold_le`, `threshold_smul` cover any `PosHom N`. Unchanged in 1.1 |
| `ProbabilityTheory.map_pi_gaussianReal_sampleMean_sampleVariance` | Student's theorem, joint law: `(x̄, (n − 1)s²/v) ~ N(μ, v/n) ⊗ χ²_{n−1}` |
| `ProbabilityTheory.HasLaw.sampleMean_sampleVariance_gaussianSample`, `…indepFun_sampleMean_sampleVariance`, `…sampleMean_gaussianSample`, `…sampleVariance_gaussianSample` | the same for a random sample |
| `ProbabilityTheory.map_pi_gaussianReal_sum_sq` | `∑_{j<m} Z_j² ~ χ²_m` for i.i.d. N(0, 1), m ≥ 1 |
| `MeasureTheory.Measure.ext_of_mgf_eqOn` | probability measures on ℝ whose mgfs are finite and equal on an open interval around 0 are equal |

### Exactly what is and is not proved

- **Coverage is stated directly.** Every Behrens–Fisher theorem (`behrensFisher_conservative*`,
  `behrensFisher_interval_samples`, `behrensFisher_lowerBound_samples`, `bf_threshold`) concludes
  `MeasurableSet E ∧ ENNReal.ofReal (1 − ε) ≤ P E` for the coverage event `E`. The event is measurable, so `P E`
  is its probability and not an outer measure, and P(non-coverage) ≤ ε follows.
- **Lemma 1 is formalized with its measurability conclusion**, by Taraldsen's argument: the set
  `{(s, t, T) : N(∑ s_i T_i) ≤ t}` is measurable, so `(s, t) ↦ F_s(t)` is measurable by Tonelli, and since the
  infimum is attained, `{s : d*(s) ≤ t}` is a section of the measurable set `{(s, t) : F_s(t) ≥ a}`.
  The quantile properties (nonnegative, attained, minimal, positively homogeneous) are `fiducialHalfWidth_spec`
  and the general `threshold_*` lemmas.
- **History of the outer-measure wording.** Versions 1.0.0 and 1.0.1 of this repository concluded only
  `ENNReal.ofReal (1 − ε) ≤ P {ω | …}` without proving the event measurable, which in Mathlib is a bound on an
  outer measure. That was a gap in what had been formalized, not in the mathematics: Taraldsen's paper proves
  measurability of d\* (Lemma 1) and states coverage directly. Version 1.1 formalizes that step. The older
  statements are the second components of the new ones, so nothing was weakened. The only remaining
  outer-measure statement is the general form of Theorem 1 (`plugin_inequality`), which allows a threshold `d`
  that is not measurable and so goes beyond the paper; `plugin_inequality_measurable` is the paper's statement.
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

The same formalization (this version, ported to the module system) is prepared, with a separate `Challenge.lean`
restating twelve of the theorems and checked by `lake comparator`, as the Palomar entry
**`palomar/taraldsen-behrens-fisher`** in
[koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar/tree/main/palomar/taraldsen-behrens-fisher)
(commit `e8fd8a0`). Its statements are the measurable-and-probability forms above.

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
- **`bf_check_quad.py`** is an independent re-implementation: adaptive QUADPACK (`scipy.integrate.quad`) for both
  integrals and Brent's method for the quantile. It shares no quadrature code with `bf.py`, but uses the same
  one-dimensional formula for the coverage and the same SciPy special functions. At three grid points (two-sided)
  the printed values (12 decimals; output in `bf_check_quad.out`) differ from `bf.py` by less than 1e-12. This is
  observed agreement, not a certified error bound: QUADPACK's own error estimate, which covers only the outer
  integral, is larger than that at the first point (last column). Three points are checked, not the whole grid.

  | (n₁, n₂, ρ, ε) | `bf.py` (`grid.txt`) | `bf_check_quad.py` | QUADPACK estimate (outer integral only) |
  |---|---|---|---|
  | (2, 2, 0.5, 0.05) | 0.996081052345 | 0.996081052345 | 3.6e-11 |
  | (3, 10, 0.2, 0.05) | 0.978197339136 | 0.978197339136 | 4.3e-14 |
  | (2, 50, 0.01, 0.01) | 0.998382027676 | 0.998382027676 | 1.5e-14 |

  **Correction (30 November 2026, after v1.1.0).** The version of this script in v1.0.0–v1.1.0 never finished
  at these points: at extreme ratios of the two standard errors (including the first outer node at all three points),
  QUADPACK missed the peak of the inner integrand, and the loop that brackets the quantile never ended. The docstring describes the fix. The v1.1.0 technical
  report and the Zenodo archives of v1.0.0–v1.1.0 predate it, so they say that the check is still running or include
  the old script. `bf.py`, its results and the Lean code are unchanged. Usage (about 5–15 s per point):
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
- `Model.lean`: Lemma 1 (attainment, minimality, homogeneity), the Student pivot laws, independence of X and S,
  and the reduction to the groups with a_i ≠ 0.
- `Measurability.lean`: Lemma 1, measurability of d\*, by Taraldsen's argument. The set
  {(s, t, T) : N(∑ s_i T_i) ≤ t} is measurable, so (s, t) ↦ F_s(t) is measurable by Tonelli
  (`measurable_measure_prodMk_left`). The infimum is attained, so {s : d\*(s) ≤ t} is the t-section
  {s : F_s(t) ≥ a} (`threshold_le_iff_of_lt_one`); then `measurable_of_Iic`. For a general finite law and level
  the admissible set may be empty (`sInf ∅ = 0` in Lean); `threshold_le_iff` handles that case with a countable
  intersection.
- `Main.lean`: the Behrens–Fisher theorems, each with the measurability of its coverage event.
- `Student.lean`: Student's theorem. Complete n^{-1/2}(1, …, 1) to an orthonormal basis, use rotation invariance of
  the standard Gaussian, split off the first coordinate, and identify the χ² law of ∑ Z_j² by moment generating
  functions and analytic continuation of the complex mgf.

## 7. References

- G. Taraldsen. Validity of the Behrens–Fisher solution. arXiv:2611.06987 v2 (2026).
  doi:[10.48550/arXiv.2611.06987](https://doi.org/10.48550/arXiv.2611.06987). **The theorem and proof formalized here.**
- G. Taraldsen. The Behrens–Fisher problem is solved. Preprint (2026).
  doi:[10.13140/RG.2.2.29622.25927](https://doi.org/10.13140/RG.2.2.29622.25927). His companion note.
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

- Mathematics: Gunnar Taraldsen (arXiv:2611.06987; companion note doi:10.13140/RG.2.2.29622.25927). The theorem
  and its proof are his, including the measurability argument of Lemma 1 that version 1.1 formalizes.
- Formalization and numerics: Ming-Chih Kao ([ORCID 0000-0001-7274-9430](https://orcid.org/0000-0001-7274-9430)).
  The Lean code, scripts and text were written by Claude Code agents directed by the author, who is responsible for
  the work.
- Libraries: Mathlib (Apache-2.0).

Please cite Taraldsen's paper (arXiv:2611.06987) for the result. To cite the formalization, see `CITATION.cff` or the Zenodo record.
License: Apache-2.0 (`LICENSE`).
