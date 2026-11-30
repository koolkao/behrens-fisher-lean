/-
Copyright (c) 2026 Ming-Chih Kao. Released under the Apache 2.0 license (see LICENSE).
Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution", arXiv:2611.06987 v2 (2026).
-/
import BehrensFisher.Student

/-!
# Definitions for Taraldsen's plug-in inequality and the Behrens–Fisher fiducial interval

We work with real-valued location errors (Taraldsen's `E = ℝ`).  Taraldsen's norm `|·|` is
replaced by any measurable, nonnegative, positively homogeneous `N : ℝ → ℝ`; this covers the
two-sided case `N = |·|` and the one-sided case `N x = max x 0`, as Taraldsen remarks after
Theorem 1.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-- Taraldsen's "norm" hypotheses: `N` is measurable, `N ≥ 0`, and `N (a x) = a N x` for `a > 0`. -/
structure PosHom (N : ℝ → ℝ) : Prop where
  measurable : Measurable N
  nonneg : ∀ x, 0 ≤ N x
  hom : ∀ a x, 0 < a → N (a * x) = a * N x

/-- The weighted geometric mean `c̃ = ∏ i, c i ^ w i`. -/
noncomputable def geomMean (w c : ι → ℝ) : ℝ := ∏ i, c i ^ w i

/-- **The concentration condition** (Taraldsen §2) for a random vector `X` with law `μ` on `ℝ^k`
and probability vector `w`: for every `c ∈ (0,∞)^k`, `c̃ · ∑ X_i` is more concentrated
(Birnbaum peakedness, display (4)) than `∑ c_i X_i`, i.e.
`pr(N(∑ c_i X_i) ≤ t) ≤ pr(N(c̃ ∑ X_i) ≤ t)` for all `t ≥ 0`. -/
def Concentration (N : ℝ → ℝ) (μ : Measure (ι → ℝ)) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
  ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∀ t : ℝ, 0 ≤ t →
    μ {x | N (∑ i, c i * x i) ≤ t} ≤ μ {x | N (geomMean w c * ∑ i, x i) ≤ t}

/-- The smallest admissible threshold, Taraldsen's (3)/(5):
`d*(s) = inf {t ≥ 0 : pr(N(∑ s_i T_i) ≤ t) ≥ a}`, where `T` has law `ν` on `ℝ^k`. -/
noncomputable def threshold (N : ℝ → ℝ) (ν : Measure (ι → ℝ)) (a : ℝ≥0∞)
    (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ a ≤ ν {T | N (∑ i, s i * T i) ≤ t}}

/-! ## The Behrens–Fisher (Fisher 1935, Sukhatme, James 1959) fiducial interval -/

/-- Student's `t` law with `ν ≥ 1` degrees of freedom (junk for `ν = 0`): the law of `Z / √(V/ν)` where
`Z ~ N(0,1)` and `V ~ χ²_ν` are independent. -/
noncomputable def studentT (ν : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSquared ν)).map (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν))

/-- The law of `(T_1, …, T_k)`, independent with `T_i ~ t_{ν_i}`. -/
noncomputable def studentTVec (ν : ι → ℕ) : Measure (ι → ℝ) :=
  Measure.pi fun i => studentT (ν i)

/-- **The fiducial half-width** `d*(s)`: the `(1-ε)`-quantile of `|∑ s_i T_i|`, with
`T_i ~ t_{ν_i}` independent (Taraldsen (3) with `X_i/S_i` the Student pivots).
The two-sided fiducial interval for `θ = ∑ a_i μ_i` is `∑ a_i x̄_i ± d*(S)`,
`S_i = |a_i| s_i / √n_i`. -/
noncomputable def fiducialHalfWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ t}}

/-- The one-sided fiducial width: the `(1-ε)`-quantile of `∑ s_i T_i`, truncated at `0`.
For `0 < ε ≤ 1/2` the quantile is nonnegative, so the truncation has no effect and `∑ a_i x̄_i - d₊(S)` is the
one-sided fiducial lower bound for `θ`. -/
noncomputable def fiducialUpperWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | ∑ i, s i * T i ≤ t}}

end BehrensFisher
