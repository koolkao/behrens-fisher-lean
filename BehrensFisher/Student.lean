/-
Copyright (c) 2026 Ming-Chih Kao. Released under the Apache 2.0 license (see LICENSE).
-/
import Mathlib

/-!
# Student's theorem for normal samples

For an i.i.d. sample `Y_1, …, Y_n` from `N(μ, v)`, `n ≥ 2`, the sample mean
`Ȳ = (∑ Y_j) / n` and the sample variance `s² = ∑ (Y_j - Ȳ)² / (n - 1)` are independent,
`Ȳ ~ N(μ, v / n)` and `(n - 1) s² / v ~ χ²_{n-1}` (Student 1908, Fisher 1925, Cochran 1934).

## Main definitions

* `ProbabilityTheory.chiSquared ν`: the chi-squared law with `ν` degrees of freedom,
  `Gamma(ν/2, rate 1/2)`.
* `ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`.

## Main results

* `MeasureTheory.Measure.ext_of_mgf_eqOn`: two probability measures on `ℝ` whose
  moment-generating functions are finite and agree on an open interval around `0` are equal.
* `ProbabilityTheory.mgf_gammaMeasure`: the moment-generating function of `Gamma(a, r)`.
* `ProbabilityTheory.map_pi_gaussianReal_sum_sq`: the sum of squares of `m ≥ 1` independent
  standard normal variables has the `χ²_m` law.
* `ProbabilityTheory.map_pi_gaussianReal_sampleMean_sampleVariance`: the joint law of
  `(Ȳ, (n-1) s² / v)` for a normal sample is `N(μ, v/n) ⊗ χ²_{n-1}`.
* `ProbabilityTheory.HasLaw.indepFun_sampleMean_sampleVariance`,
  `ProbabilityTheory.HasLaw.sampleMean_gaussianSample`,
  `ProbabilityTheory.HasLaw.sampleVariance_gaussianSample`: Student's theorem for a random sample.

## Proof

The standard proof by an orthogonal (Helmert) change of coordinates: complete
`u = n^{-1/2} (1, …, 1)` to an orthonormal basis `b` of `ℝⁿ`. The standard Gaussian measure is
invariant under the linear isometry `b.repr` (`stdGaussian_map`), so the coordinates
`W_i = ⟪b_i, Z⟫` of a standard normal vector `Z` are again i.i.d. standard normal. Now
`W_0 = √n Z̄` and `∑_{i ≠ 0} W_i² = ‖Z‖² - W_0² = ∑ (Z_j - Z̄)²`. The chi-squared law of a sum of
squares is identified through moment-generating functions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open ProbabilityTheory in
/-- Two probability measures on `ℝ` are equal if their moment-generating functions are finite and
agree on an open interval containing `0`. -/
theorem ext_of_mgf_eqOn {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hμ : ∀ t ∈ Ioo a b, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t ∈ Ioo a b, Integrable (fun x => Real.exp (t * x)) ν)
    (h : ∀ t ∈ Ioo a b, mgf id μ t = mgf id ν t) : μ = ν := by
  set U : Set ℂ := {z | z.re ∈ Ioo a b} with hUdef
  have hsubμ : Ioo a b ⊆ interior (integrableExpSet id μ) :=
    interior_maximal (fun t ht => hμ t ht) isOpen_Ioo
  have hsubν : Ioo a b ⊆ interior (integrableExpSet id ν) :=
    interior_maximal (fun t ht => hν t ht) isOpen_Ioo
  have hfμ : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hsubμ hz
  have hfν : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hsubν hz
  have hU : IsPreconnected U := ((convex_Ioo a b).linear_preimage Complex.reLm).isPreconnected
  have h0U : (0 : ℂ) ∈ U := by simp [hUdef, ha, hb]
  have heq : EqOn (complexMGF id μ) (complexMGF id ν) U := by
    refine hfμ.eqOn_of_preconnected_of_frequently_eq hfν hU h0U ?_
    have h_real : ∃ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), complexMGF id μ x = complexMGF id ν x := by
      have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ Ioo a b :=
        nhdsWithin_le_nhds (Ioo_mem_nhds ha hb)
      refine (hev.mono fun x hx => ?_).frequently
      rw [complexMGF_ofReal, complexMGF_ofReal, h x hx]
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n => (xs n : ℂ), ?_, fun n => hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · have := (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
      simpa [Function.comp_def] using this
    · filter_upwards [hx_tendsto.2] with n hn
      simpa using hn
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simp [hUdef, ha, hb])

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ## The chi-squared law -/

/-- The chi-squared law with `ν` degrees of freedom: Gamma with shape `ν/2` and rate `1/2`.
Meant for `ν ≥ 1`; `chiSquared 0` is the zero measure, not `δ₀`. -/
noncomputable def chiSquared (ν : ℕ) : Measure ℝ := gammaMeasure ((ν : ℝ) / 2) (1 / 2)

lemma isProbabilityMeasure_chiSquared {ν : ℕ} (hν : 0 < ν) :
    IsProbabilityMeasure (chiSquared ν) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)

/-- The moment-generating function of the Gamma law: `E e^{tX} = (r / (r - t))^a` for `t < r`,
where it is finite. -/
theorem mgf_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    Integrable (fun x => Real.exp (t * x)) (gammaMeasure a r) ∧
      mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have hrt : 0 < r - t := sub_pos.2 ht
  have hval : ∫ x, Real.exp (t * x) ∂(gammaMeasure a r) = (r / (r - t)) ^ a := by
    rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
      (f := gammaPDF a r) (measurable_gammaPDFReal a r).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h1 : (fun x => (gammaPDF a r x).toReal • Real.exp (t * x)) =
        fun x => gammaPDFReal a r x * Real.exp (t * x) := by
      funext x
      rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
      rw [gammaPDFReal, ite_eq_right (by simpa using hx), zero_mul]), integral_Ici_eq_integral_Ioi]
    have h2 : ∀ x ∈ Ioi (0 : ℝ), gammaPDFReal a r x * Real.exp (t * x) =
        r ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp (-((r - t) * x))) := by
      intro x hx
      rw [gammaPDFReal, ite_eq_left (le_of_lt hx), mul_assoc, mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hrt]
    have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    rw [Real.div_rpow hr.le hrt.le, one_div, Real.inv_rpow hrt.le]
    field_simp
  have hpos : 0 < (r / (r - t)) ^ a := Real.rpow_pos_of_pos (div_pos hr hrt) a
  refine ⟨Integrable.of_integral_ne_zero (by rw [hval]; exact hpos.ne'), ?_⟩
  simpa [mgf] using hval

/-- The moment-generating function of `Z²`, `Z ~ N(0,1)`: `E e^{tZ²} = (1/(1 - 2t))^{1/2}` for
`t < 1/2`, written in the Gamma form `((1/2) / (1/2 - t))^{1/2}`. -/
theorem mgf_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      mgf (fun x => x ^ 2) (gaussianReal 0 1) t = ((1 / 2) / (1 / 2 - t)) ^ (1 / 2 : ℝ) := by
  have hb : 0 < 1 / 2 - t := sub_pos.2 ht
  have hval : ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
      ((1 / 2) / (1 / 2 - t)) ^ (1 / 2 : ℝ) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h1 : (fun x => gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
      funext x
      rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      · simp
      · push_cast; ring
    rw [h1, integral_const_mul, integral_gaussian, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
    congr 1
    field_simp
  have hpos : 0 < ((1 / 2) / (1 / 2 - t)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (by norm_num) hb) _
  refine ⟨Integrable.of_integral_ne_zero (by rw [hval]; exact hpos.ne'), ?_⟩
  simpa [mgf] using hval

/-- **The chi-squared law as a sum of squares.** The sum of squares of `m ≥ 1` independent
standard normal variables has the `χ²_m` law. -/
theorem map_pi_gaussianReal_sum_sq {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun z => ∑ j, z j ^ 2) =
      chiSquared m := by
  have := isProbabilityMeasure_chiSquared hm
  set γ := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hγ
  have hSm : Measurable fun z : Fin m → ℝ => ∑ j, z j ^ 2 := by fun_prop
  have : IsProbabilityMeasure (γ.map fun z => ∑ j, z j ^ 2) :=
    ⟨by rw [Measure.map_apply hSm MeasurableSet.univ]; simp⟩
  have hind : iIndepFun (fun j (z : Fin m → ℝ) => z j ^ 2) γ :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x ^ 2) (fun _ => by fun_prop)
  have hcoord : ∀ t j, mgf (fun z : Fin m → ℝ => z j ^ 2) γ t =
      mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) t := by
    intro t j
    have hj := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) j
    have hmj : Measurable fun z : Fin m → ℝ => z j ^ 2 := by fun_prop
    rw [← mgf_id_map hmj.aemeasurable,
      ← mgf_id_map (μ := gaussianReal 0 1) (by fun_prop : Measurable fun x : ℝ => x ^ 2).aemeasurable]
    congr 1
    rw [← hj.map_eq, Measure.map_map (by fun_prop : Measurable fun x : ℝ => x ^ 2)
      (measurable_pi_apply j)]
    rfl
  have hsum : ∀ t, mgf (fun z : Fin m → ℝ => ∑ j, z j ^ 2) γ t =
      ∏ j : Fin m, mgf (fun z : Fin m → ℝ => z j ^ 2) γ t := by
    intro t
    rw [← hind.mgf_sum (fun j => by fun_prop) Finset.univ]
    congr 1
    funext z
    simp [Finset.sum_apply]
  have key : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2), mgf id (γ.map fun z => ∑ j, z j ^ 2) t =
      ((1 / 2) / (1 / 2 - t)) ^ ((m : ℝ) / 2) := by
    intro t ht
    have hc : 0 ≤ (1 / 2) / (1 / 2 - t) := div_nonneg (by norm_num) (by linarith [ht.2])
    rw [mgf_id_map hSm.aemeasurable, hsum]
    simp_rw [hcoord, (mgf_sq_gaussianReal ht.2).2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Real.rpow_mul_natCast hc]
    congr 1
    ring
  refine Measure.ext_of_mgf_eqOn (a := -1) (b := 1 / 2) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro t ht
    have hpos : 0 < mgf id (γ.map fun z => ∑ j, z j ^ 2) t := by
      rw [key t ht]
      exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith [ht.2])) _
    exact mgf_pos_iff.1 hpos
  · intro t ht
    exact (mgf_gammaMeasure (by positivity) (by norm_num) ht.2).1
  · intro t ht
    rw [key t ht, chiSquared, (mgf_gammaMeasure (by positivity) (by norm_num) ht.2).2]

/-! ## The orthogonal change of coordinates -/

/-- The standard Gaussian measure on `ℝ^ι` is invariant under an orthonormal change of
coordinates: if `Z` has i.i.d. standard normal coordinates, so has `(⟪b_i, Z⟫)_i`. -/
theorem map_pi_gaussianReal_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => (b.repr (WithLp.toLp 2 z)).ofLp) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have h1 : γ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hrepr : Measurable b.repr := b.repr.continuous.measurable
  have hcomp : (fun z => (b.repr (WithLp.toLp 2 z)).ofLp) =
      WithLp.ofLp ∘ (b.repr ∘ WithLp.toLp 2) := rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_ofLp 2 _) (hrepr.comp (by fun_prop)),
    ← Measure.map_map hrepr (by fun_prop), h1, stdGaussian_map, ← h1,
    Measure.map_map (WithLp.measurable_ofLp 2 _) (by fun_prop)]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → ι → ℝ) = id := rfl
  rw [this, Measure.map_id]

/-- The unit vector `n^{-1/2} (1, …, 1)` of `ℝⁿ`. -/
noncomputable def unitConst (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun _ => (1 : ℝ))

lemma inner_unitConst (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (unitConst n) x = (Real.sqrt n)⁻¹ * ∑ j, x.ofLp j := by
  simp [unitConst, PiLp.inner_apply, Finset.sum_mul, mul_comm]

lemma norm_unitConst {n : ℕ} (hn : 0 < n) : ‖unitConst n‖ = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [unitConst, norm_smul, EuclideanSpace.norm_eq]
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hn')]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 hn').ne'

/-- A Helmert-type orthonormal basis of `ℝ^{m+1}`: its first vector is `n^{-1/2} (1, …, 1)`. -/
lemma exists_orthonormalBasis_unitConst (m : ℕ) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      b 0 = unitConst (m + 1) := by
  classical
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (m + 1))) (ι := Fin (m + 1)) (by simp)
    (v := fun _ => unitConst (m + 1)) (s := {0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [norm_unitConst (Nat.succ_pos m)])
  exact ⟨b, hb 0 rfl⟩

/-! ## Sample mean and sample variance -/

/-- The sample mean `(∑ x_j) / n` of `x : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ j, x j) / n

/-- The (unbiased) sample variance `∑ (x_j - x̄)² / (n - 1)` of `x : Fin n → ℝ`. -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ j, (x j - sampleMean x) ^ 2) / ((n - 1 : ℕ) : ℝ)

@[fun_prop]
lemma measurable_sampleMean (n : ℕ) : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
  unfold sampleMean; fun_prop

@[fun_prop]
lemma measurable_sampleVariance (n : ℕ) : Measurable (sampleVariance : (Fin n → ℝ) → ℝ) := by
  unfold sampleVariance; fun_prop

lemma sampleVariance_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleVariance x := by
  unfold sampleVariance; positivity

lemma sum_sq_sub_sampleMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ j, (x j - sampleMean x) ^ 2 = ∑ j, x j ^ 2 - (∑ j, x j) ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

lemma sampleMean_affine {n : ℕ} (hn : 0 < n) (c μ : ℝ) (z : Fin n → ℝ) :
    sampleMean (fun i => c * z i + μ) = c * sampleMean z + μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_sq_sub_sampleMean_affine {n : ℕ} (hn : 0 < n) (c μ : ℝ) (z : Fin n → ℝ) :
    ∑ j, (c * z j + μ - sampleMean (fun i => c * z i + μ)) ^ 2 =
      c ^ 2 * ∑ j, (z j - sampleMean z) ^ 2 := by
  rw [sampleMean_affine hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Student's theorem -/

lemma gaussianReal_std_map_affine (d μ : ℝ) :
    (gaussianReal 0 1).map (fun x => d * x + μ) = gaussianReal μ (d ^ 2).toNNReal := by
  have : (fun x : ℝ => d * x + μ) = (fun y => y + μ) ∘ (fun x => d * x) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [sq_nonneg]

/-- Student's theorem for a standard normal sample of size `m + 1`: `√n Z̄` and
`∑ (Z_j - Z̄)²` are independent, standard normal and `χ²_m`. -/
theorem map_pi_gaussianReal_std {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
        (fun z => (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) =
      (gaussianReal 0 1).prod (chiSquared m) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_unitConst m
  set R : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun z => (b.repr (WithLp.toLp 2 z)).ofLp
    with hRdef
  set H : (Fin (m + 1) → ℝ) → ℝ × ℝ := fun w => (w 0, ∑ j : Fin m, w j.succ ^ 2) with hHdef
  have hRm : Measurable R :=
    (WithLp.measurable_ofLp 2 _).comp (b.repr.continuous.measurable.comp (by fun_prop))
  have hHm : Measurable H := by fun_prop
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
  have hsqne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hfac : (fun z : Fin (m + 1) → ℝ =>
      (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) = H ∘ R := by
    funext z
    have h0 : R z 0 = (Real.sqrt (m + 1 : ℕ))⁻¹ * ∑ j, z j := by
      simp only [hRdef, OrthonormalBasis.repr_apply_apply, hb, inner_unitConst]
    have hnorm : ∑ j, R z j ^ 2 = ∑ j, z j ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq (b.repr (WithLp.toLp 2 z))
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq] at h
      simpa [hRdef] using h.symm
    rw [Fin.sum_univ_succ] at hnorm
    simp only [hHdef, Function.comp, Prod.mk.injEq]
    constructor
    · rw [h0, sampleMean]
      field_simp
      rw [hsq]
      ring
    · rw [sum_sq_sub_sampleMean (Nat.succ_pos m), ← hnorm, h0]
      field_simp
      rw [hsq]
      ring
  have hSm : Measurable fun y : Fin m → ℝ => ∑ j, y j ^ 2 := by fun_prop
  have hHe : H = Prod.map id (fun y : Fin m → ℝ => ∑ j, y j ^ 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext w
    simp [hHdef, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  rw [hfac, ← Measure.map_map hHm hRm, map_pi_gaussianReal_orthonormalBasis b, hHe,
    ← Measure.map_map (measurable_id.prodMap hSm) (MeasurableEquiv.measurable _),
    (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0).map_eq,
    ← Measure.map_prod_map _ _ measurable_id hSm, Measure.map_id, map_pi_gaussianReal_sum_sq hm]

/-- **Student's theorem** (joint law). For an i.i.d. `N(μ, v)` sample of size `n ≥ 2`, `v ≠ 0`,
the pair `(x̄, (n-1) s² / v)` has law `N(μ, v/n) ⊗ χ²_{n-1}`: the sample mean and the sample
variance are independent, `x̄ ~ N(μ, v/n)` and `(n-1) s²/v ~ χ²_{n-1}`. -/
theorem map_pi_gaussianReal_sampleMean_sampleVariance {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => gaussianReal μ v).map
        (fun y => (sampleMean y, ((n - 1 : ℕ) : ℝ) * sampleVariance y / v)) =
      (gaussianReal μ (v / n)).prod (chiSquared (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have := isProbabilityMeasure_chiSquared hm
  simp only [Nat.add_sub_cancel]
  set c : ℝ := Real.sqrt v with hc
  have hvpos : (0 : ℝ) < v := by positivity
  have hcpos : 0 < c := Real.sqrt_pos.2 hvpos
  have hc2 : c ^ 2 = v := Real.sq_sqrt hvpos.le
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
  have hsqne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  -- the sample as an affine image of a standard normal sample
  have hA : (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
      (fun z i => c * z i + μ) = Measure.pi fun _ : Fin (m + 1) => gaussianReal μ v := by
    rw [Measure.pi_map_pi (f := fun _ (x : ℝ) => c * x + μ) (fun _ => by fun_prop)]
    congr 1
    funext i
    rw [gaussianReal_std_map_affine, hc2, Real.toNNReal_coe]
  set d : ℝ := c / Real.sqrt (m + 1 : ℕ) with hd
  have hfac : (fun y : Fin (m + 1) → ℝ => (sampleMean y, ((m : ℕ) : ℝ) * sampleVariance y / v)) ∘
      (fun z i => c * z i + μ) = Prod.map (fun p => d * p + μ) id ∘
      (fun z : Fin (m + 1) → ℝ =>
        (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) := by
    funext z
    simp only [Function.comp, Prod.map, id, sampleVariance, Nat.add_sub_cancel,
      Prod.mk.injEq]
    constructor
    · rw [sampleMean_affine (Nat.succ_pos m), hd]
      field_simp
    · rw [sum_sq_sub_sampleMean_affine (Nat.succ_pos m), hc2]
      field_simp
  have hAm : Measurable fun (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) => c * z i + μ := by fun_prop
  rw [← hA, Measure.map_map (by fun_prop) hAm, hfac,
    ← Measure.map_map (by fun_prop : Measurable (Prod.map (fun p : ℝ => d * p + μ) (id : ℝ → ℝ)))
      (by fun_prop), map_pi_gaussianReal_std hm,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    gaussianReal_std_map_affine]
  congr 2
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), hd, div_pow, hc2, hsq]
  simp

/-- **Student's theorem** for a random sample: if `Y = (Y_1, …, Y_n)`, `n ≥ 2`, has i.i.d.
`N(μ, v)` coordinates with `v ≠ 0`, then `(Ȳ, (n-1) s² / v)` has law `N(μ, v/n) ⊗ χ²_{n-1}`. -/
theorem HasLaw.sampleMean_sampleVariance_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => (sampleMean (Y ω), ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v))
      ((gaussianReal μ (v / n)).prod (chiSquared (n - 1))) P := by
  have hF : HasLaw (fun y : Fin n → ℝ => (sampleMean y, ((n - 1 : ℕ) : ℝ) * sampleVariance y / v))
      ((gaussianReal μ (v / n)).prod (chiSquared (n - 1)))
      (Measure.pi fun _ => gaussianReal μ v) :=
    ⟨by fun_prop, map_pi_gaussianReal_sampleMean_sampleVariance hn μ hv⟩
  exact hF.comp hY

/-- **Student's theorem**: the sample mean of a normal sample is `N(μ, v/n)`. -/
theorem HasLaw.sampleMean_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => sampleMean (Y ω)) (gaussianReal μ (v / n)) P := by
  have := isProbabilityMeasure_chiSquared (ν := n - 1) (by omega)
  have h := hY.sampleMean_sampleVariance_gaussianSample hn hv
  have h2 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal μ (v / n))
      ((gaussianReal μ (v / n)).prod (chiSquared (n - 1))) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact h2.comp h

/-- **Student's theorem**: `(n-1) s² / v ~ χ²_{n-1}` for a normal sample. -/
theorem HasLaw.sampleVariance_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v) (chiSquared (n - 1)) P := by
  have := isProbabilityMeasure_chiSquared (ν := n - 1) (by omega)
  have h := hY.sampleMean_sampleVariance_gaussianSample hn hv
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (chiSquared (n - 1))
      ((gaussianReal μ (v / n)).prod (chiSquared (n - 1))) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact h2.comp h

/-- **Student's theorem**: the sample mean and the sample variance of a normal sample are
independent. -/
theorem HasLaw.indepFun_sampleMean_sampleVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    IndepFun (fun ω => sampleMean (Y ω)) (fun ω => sampleVariance (Y ω)) P := by
  have hq := hY.sampleVariance_gaussianSample hn hv
  have hind : IndepFun (fun ω => sampleMean (Y ω))
      (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hY.sampleMean_gaussianSample hn hv) hq).2
      (hY.sampleMean_sampleVariance_gaussianSample hn hv)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have := hind.comp (φ := id) (ψ := fun q => q * v / ((n - 1 : ℕ) : ℝ)) measurable_id
    (by fun_prop)
  have heq : (fun ω => sampleVariance (Y ω)) = (fun q => q * v / ((n - 1 : ℕ) : ℝ)) ∘
      (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v) := by
    funext ω
    simp only [Function.comp]
    field_simp
  rw [heq]
  exact this

end ProbabilityTheory
