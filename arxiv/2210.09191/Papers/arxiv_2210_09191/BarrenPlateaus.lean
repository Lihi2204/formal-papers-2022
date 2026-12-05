module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Escaping barren plateaus in approximate quantum compiling",
   arXiv:2210.09191, https://arxiv.org/abs/2210.09191. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2210_09191.TruncatedCost

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact Barren-Plateau Gradient Variance for Truncated Local Costs

Formalizes the analytical gradient variance results of Section 3 (Equations (19)–(20) and
Equations (27)–(29)) of Robertson, Akhriev, Vala, and Zhuk,
*"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`), under the
product uniform probability measure on `[0, 2π]^n`.

## Main definitions

* `unifCircleMeasure`, `unifAnglesMeasure`: the uniform probability measure on `[0, 2π]` and its
  `n`-fold product probability measure on `[0, 2π]^n`.
* `partialDeriv`: coordinate partial derivative `∂f / ∂θ_j`.

## Main results

* `partialDeriv_truncatedLocalCost_productRx_optimal`: explicit coordinate gradient formula.
* `integral_partialDeriv_truncatedLocalCost_eq_zero`: zero mean of the gradient.
* `variance_partialDeriv_truncatedLocalCost`: master exact closed-form gradient variance for all
  `0 ≤ k < n`.
* `variance_partialDeriv_stateGlobalCost`, `variance_partialDeriv_stateLocalCost`: Equations (19)
  and (20) (`(1/8)(3/8)^{n-1}` and `1/(8n²)`).
* `variance_partialDeriv_truncatedLocalCost_one`, `variance_partialDeriv_truncatedLocalCost_two`,
  `tendsto_variance_partialDeriv_truncatedLocalCost_div`: exact formulas and asymptotic
  `(1/8)(2/3)^k (3/8)^{n-k-1}` scaling for Equations (27)–(29).
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

/-! ### Uniform product measure on `[0, 2π]^n` and one-dimensional trig moments -/

/-- Uniform probability measure on `[0, 2π]`, defined as `(2π)⁻¹ • volume.restrict (Ioc 0 (2π))`. -/
noncomputable def unifCircleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance instIsProbabilityMeasureUnifCircle : IsProbabilityMeasure unifCircleMeasure := by
  constructor
  unfold unifCircleMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- Product uniform probability measure on `[0, 2π]^n` for `n` independent angles `θ_1, …, θ_n`. -/
noncomputable def unifAnglesMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ unifCircleMeasure)

instance instIsProbabilityMeasureUnifAngles (n : ℕ) :
    IsProbabilityMeasure (unifAnglesMeasure n) := by
  unfold unifAnglesMeasure
  infer_instance

private theorem integral_unifCircle (f : ℝ → ℝ) :
    ∫ t, f t ∂unifCircleMeasure = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  unfold unifCircleMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private theorem integral_unifCircle_sin :
    ∫ t, Real.sin t ∂unifCircleMeasure = 0 := by
  rw [integral_unifCircle, integral_sin, Real.cos_zero, Real.cos_two_pi]
  ring

private theorem integral_unifCircle_sin_sq :
    ∫ t, Real.sin t ^ 2 ∂unifCircleMeasure = 1 / 2 := by
  rw [integral_unifCircle, integral_sin_sq, Real.sin_zero, Real.sin_two_pi]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

private theorem integral_unifCircle_cos_half_sq :
    ∫ t, Real.cos (t / 2) ^ 2 ∂unifCircleMeasure = 1 / 2 := by
  have hrew : (fun t : ℝ ↦ Real.cos (t / 2) ^ 2) = fun t : ℝ ↦ (1 : ℝ) / 2 + Real.cos t / 2 := by
    ext t
    have h := Real.cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) / 2) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos t / 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.div_const 2).intervalIntegrable _ _
  rw [integral_unifCircle, hrew, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_cos,
    Real.sin_zero, Real.sin_two_pi]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

private theorem integral_unifCircle_cos_half_pow_four :
    ∫ t, Real.cos (t / 2) ^ 4 ∂unifCircleMeasure = 3 / 8 := by
  have hrew : (fun t : ℝ ↦ Real.cos (t / 2) ^ 4) =
      fun t : ℝ ↦ (1 : ℝ) / 4 + Real.cos t / 2 + Real.cos t ^ 2 / 4 := by
    ext t
    have h := Real.cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    calc Real.cos (t / 2) ^ 4 = (Real.cos (t / 2) ^ 2) ^ 2 := by ring
      _ = (1 / 2 + Real.cos t / 2) ^ 2 := by rw [h]
      _ = 1 / 4 + Real.cos t / 2 + Real.cos t ^ 2 / 4 := by ring
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) / 4) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos t / 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.div_const 2).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ Real.cos t ^ 2 / 4) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).div_const 4).intervalIntegrable _ _
  rw [integral_unifCircle, hrew,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_div, integral_cos,
    intervalIntegral.integral_div, integral_cos_sq,
    Real.sin_zero, Real.sin_two_pi]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-! ### Partial derivatives and exact gradient variance (Equations (19)–(20), (27)–(29)) -/

/-- Coordinate partial derivative `∂f / ∂θ_j` of a function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (θ : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update θ j t)) (θ j)

private theorem hasDerivAt_cos_half_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2) ^ 2) (-(1 / 2 : ℝ) * Real.sin t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2)) (-Real.sin (t / 2) * (1 / 2 : ℝ)) t :=
    HasDerivAt.cos h1
  have h3 := h2.pow 2
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h
  convert h3 using 1
  rw [hsin]
  ring

/-- Explicit coordinate partial derivative of `C_L^{(k)}(α^*)` on the product `R_x` ansatz. -/
theorem partialDeriv_truncatedLocalCost_productRx_optimal {n k : ℕ} (hkn : k ≤ n)
    (j : Fin n) (θ : Fin n → ℝ) :
    partialDeriv
      (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n)) j θ =
      (1 / (2 * ((n.choose k : ℕ) : ℝ))) * Real.sin (θ j) *
        ∑ U ∈ (Finset.univ.erase j).powersetCard k,
          ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2 := by
  unfold partialDeriv
  have hfun : (fun t : ℝ ↦ truncatedLocalCost k (optimalAlpha n k)
      (productRxUnitary (Function.update θ j t)) (ketZero n)) =
      fun t : ℝ ↦ 1 - (1 / ((n.choose k : ℕ) : ℝ)) *
        (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∏ m ∈ Uᶜ, Real.cos (Function.update θ j t m / 2) ^ 2) := by
    ext t
    exact truncatedLocalCost_productRx_optimal hkn (Function.update θ j t)
  rw [hfun]
  have hsplit : ∀ t : ℝ,
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∏ m ∈ Uᶜ, Real.cos (Function.update θ j t m / 2) ^ 2 =
      Real.cos (t / 2) ^ 2 *
        (∑ U ∈ (Finset.univ.erase j).powersetCard k,
          ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2) +
      ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun U ↦ j ∈ U),
        ∏ m ∈ Uᶜ, Real.cos (θ m / 2) ^ 2 := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin n)).powersetCard k) (fun U ↦ j ∉ U)]
    congr 1
    · have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun U ↦ j ∉ U) =
          (Finset.univ.erase j).powersetCard k := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨⟨_, hcard⟩, hjU⟩
          exact ⟨fun m hmU hmj ↦ hjU (hmj ▸ hmU), hcard⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨fun _ _ ↦ trivial, hcard⟩, fun hjU ↦ hsub hjU rfl⟩
      rw [hfilt, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have hjU : j ∉ U := fun hj ↦ by
        have := (Finset.mem_powersetCard.mp hU).1 hj
        simp at this
      have hjc : j ∈ Uᶜ := Finset.mem_compl.mpr hjU
      have herase : Uᶜ.erase j = (Finset.univ.erase j) \ U := by
        ext m; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
          and_true]
      rw [← Finset.mul_prod_erase Uᶜ _ hjc, Function.update_self, herase]
      congr 1
      apply Finset.prod_congr rfl
      intro m hm
      have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1
      rw [Function.update_of_ne hmj]
    · apply Finset.sum_congr (by ext U; simp)
      intro U hU
      have hjU : j ∈ U := (Finset.mem_filter.mp hU).2
      apply Finset.prod_congr rfl
      intro m hm
      have hmj : m ≠ j := fun h ↦ (Finset.mem_compl.mp hm) (h ▸ hjU)
      rw [Function.update_of_ne hmj]
  simp_rw [hsplit]
  set S : ℝ := ∑ U ∈ (Finset.univ.erase j).powersetCard k,
    ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2
  set C : ℝ := ∑ U ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun U ↦ j ∈ U),
    ∏ m ∈ Uᶜ, Real.cos (θ m / 2) ^ 2
  have hd : HasDerivAt
      (fun t : ℝ ↦ 1 - (1 / ((n.choose k : ℕ) : ℝ)) * (Real.cos (t / 2) ^ 2 * S + C))
      ((1 / (2 * ((n.choose k : ℕ) : ℝ))) * Real.sin (θ j) * S) (θ j) := by
    have h1 := ((hasDerivAt_cos_half_sq (θ j)).mul_const S).add_const C
    have h2 := h1.const_mul (1 / ((n.choose k : ℕ) : ℝ))
    have h3 := (hasDerivAt_const (θ j) (1 : ℝ)).sub h2
    convert h3 using 1
    ring
  exact hd.deriv

private theorem integral_prod_sub_unifAngles {n : ℕ} (f : Fin n → ℝ → ℝ) :
    ∫ θ : Fin n → ℝ, (∏ m : Fin n, f m (θ m)) ∂unifAnglesMeasure n =
      ∏ m : Fin n, ∫ t, f m t ∂unifCircleMeasure := by
  exact MeasureTheory.integral_fintype_prod_eq_prod f

private theorem integral_sin_mul_prod_cos_sq_eq_zero {n : ℕ} {j : Fin n}
    {A : Finset (Fin n)} (hj : j ∉ A) :
    ∫ θ : Fin n → ℝ, (Real.sin (θ j) * ∏ m ∈ A, Real.cos (θ m / 2) ^ 2) ∂unifAnglesMeasure n =
      0 := by
  let g : Fin n → ℝ → ℝ := fun m t ↦
    if m = j then Real.sin t else if m ∈ A then Real.cos (t / 2) ^ 2 else 1
  have hfun : (fun θ : Fin n → ℝ ↦ Real.sin (θ j) * ∏ m ∈ A, Real.cos (θ m / 2) ^ 2) =
      fun θ : Fin n → ℝ ↦ ∏ m : Fin n, g m (θ m) := by
    ext θ
    rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ g m (θ m)) (Finset.mem_univ j)]
    simp only [g, ↓reduceIte]
    congr 1
    have hprod : ∏ m ∈ Finset.univ.erase j,
        (if m = j then Real.sin (θ m) else if m ∈ A then Real.cos (θ m / 2) ^ 2 else 1) =
        ∏ m ∈ Finset.univ.erase j, if m ∈ A then Real.cos (θ m / 2) ^ 2 else 1 := by
      apply Finset.prod_congr rfl
      intro m hm
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      simp only [hmj, ↓reduceIte]
    rw [hprod, ← Finset.prod_filter]
    apply Finset.prod_congr _ (fun _ _ ↦ rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ ⟨fun hmj ↦ hj (hmj ▸ h), h⟩, fun h ↦ h.2⟩
  rw [hfun, integral_prod_sub_unifAngles]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [g, ↓reduceIte, integral_unifCircle_sin]

private theorem integral_sin_sq_mul_prod_prod {n : ℕ} {j : Fin n}
    {A B : Finset (Fin n)} (hjA : j ∉ A) (hjB : j ∉ B) :
    ∫ θ : Fin n → ℝ,
      (Real.sin (θ j) ^ 2 *
        ((∏ m ∈ A, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ B, Real.cos (θ m / 2) ^ 2)))
      ∂unifAnglesMeasure n =
      (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (A ∩ B).card * (1 / 2 : ℝ) ^ (symmDiff A B).card := by
  let g : Fin n → ℝ → ℝ := fun m t ↦
    if m = j then Real.sin t ^ 2
    else if m ∈ A ∩ B then Real.cos (t / 2) ^ 4
    else if m ∈ symmDiff A B then Real.cos (t / 2) ^ 2
    else 1
  have hfun : (fun θ : Fin n → ℝ ↦
      Real.sin (θ j) ^ 2 *
        ((∏ m ∈ A, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ B, Real.cos (θ m / 2) ^ 2))) =
      fun θ : Fin n → ℝ ↦ ∏ m : Fin n, g m (θ m) := by
    ext θ
    have hAB : (∏ m ∈ A, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ B, Real.cos (θ m / 2) ^ 2) =
        (∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 4) *
          (∏ m ∈ symmDiff A B, Real.cos (θ m / 2) ^ 2) := by
      have hA : A = (A ∩ B) ∪ (A \ B) := by ext m; simp
      have hB : B = (A ∩ B) ∪ (B \ A) := by ext m; simp; tauto
      have hd1 : Disjoint (A ∩ B) (A \ B) := by rw [Finset.disjoint_left]; intro m; simp; tauto
      have hd2 : Disjoint (A ∩ B) (B \ A) := by rw [Finset.disjoint_left]; intro m; simp; tauto
      have hd3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
      have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
      have hprodA : ∏ m ∈ A, Real.cos (θ m / 2) ^ 2 =
          (∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ A \ B, Real.cos (θ m / 2) ^ 2) := by
        conv_lhs => rw [hA]
        exact Finset.prod_union hd1
      have hprodB : ∏ m ∈ B, Real.cos (θ m / 2) ^ 2 =
          (∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ B \ A, Real.cos (θ m / 2) ^ 2) := by
        conv_lhs => rw [hB]
        exact Finset.prod_union hd2
      have hpow4 : (∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 2) *
          (∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 2) =
          ∏ m ∈ A ∩ B, Real.cos (θ m / 2) ^ 4 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _; ring
      rw [hprodA, hprodB, hsym, Finset.prod_union hd3]
      linear_combination (∏ m ∈ A \ B, Real.cos (θ m / 2) ^ 2) *
        (∏ m ∈ B \ A, Real.cos (θ m / 2) ^ 2) * hpow4
    rw [hAB]
    have hdisj_j_inter : j ∉ A ∩ B := fun h ↦ hjA (Finset.mem_inter.mp h).1
    have hdisj_j_symm : j ∉ symmDiff A B := by rw [Finset.mem_symmDiff]; tauto
    have hdisj_inter_symm : Disjoint (A ∩ B) (symmDiff A B) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_inter] at hm1; rw [Finset.mem_symmDiff] at hm2; tauto
    have hdisj_j : Disjoint ({j} : Finset (Fin n)) ((A ∩ B) ∪ symmDiff A B) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union]; tauto
    have hprod_rest : ∏ m ∈ ({j} ∪ ((A ∩ B) ∪ symmDiff A B))ᶜ, g m (θ m) = 1 := by
      apply Finset.prod_eq_one
      intro m hm
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, not_or] at hm
      simp only [g, hm.1, hm.2.1, hm.2.2, ↓reduceIte]
    rw [← Finset.prod_mul_prod_compl ({j} ∪ ((A ∩ B) ∪ symmDiff A B)), hprod_rest, mul_one,
      Finset.prod_union hdisj_j, Finset.prod_singleton, Finset.prod_union hdisj_inter_symm]
    simp only [g, ↓reduceIte]
    congr 1
    congr 1
    · apply Finset.prod_congr rfl
      intro m hm
      have hmj : m ≠ j := fun h ↦ hdisj_j_inter (h ▸ hm)
      simp only [hmj, hm, ↓reduceIte]
    · apply Finset.prod_congr rfl
      intro m hm
      have hmj : m ≠ j := fun h ↦ hdisj_j_symm (h ▸ hm)
      have hm1 : m ∉ A ∩ B := Finset.disjoint_right.mp hdisj_inter_symm hm
      simp only [hmj, hm1, hm, ↓reduceIte]
  rw [hfun, integral_prod_sub_unifAngles]
  have hdisj_j_inter : j ∉ A ∩ B := fun h ↦ hjA (Finset.mem_inter.mp h).1
  have hdisj_j_symm : j ∉ symmDiff A B := by rw [Finset.mem_symmDiff]; tauto
  have hdisj_inter_symm : Disjoint (A ∩ B) (symmDiff A B) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_inter] at hm1; rw [Finset.mem_symmDiff] at hm2; tauto
  have hdisj_j : Disjoint ({j} : Finset (Fin n)) ((A ∩ B) ∪ symmDiff A B) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]; tauto
  have hprod_rest : ∏ m ∈ ({j} ∪ ((A ∩ B) ∪ symmDiff A B))ᶜ,
      ∫ t, g m t ∂unifCircleMeasure = 1 := by
    apply Finset.prod_eq_one
    intro m hm
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, not_or] at hm
    simp only [g, hm.1, hm.2.1, hm.2.2, ↓reduceIte, integral_const, probReal_univ, one_smul]
  rw [← Finset.prod_mul_prod_compl ({j} ∪ ((A ∩ B) ∪ symmDiff A B)), hprod_rest, mul_one,
    Finset.prod_union hdisj_j, Finset.prod_singleton, Finset.prod_union hdisj_inter_symm]
  have h1 : ∫ t, g j t ∂unifCircleMeasure = 1 / 2 := by
    simp only [g, ↓reduceIte, integral_unifCircle_sin_sq]
  have h2 : ∏ m ∈ A ∩ B, ∫ t, g m t ∂unifCircleMeasure = (3 / 8 : ℝ) ^ (A ∩ B).card := by
    have : ∀ m ∈ A ∩ B, ∫ t, g m t ∂unifCircleMeasure = 3 / 8 := by
      intro m hm
      have hmj : m ≠ j := fun h ↦ hdisj_j_inter (h ▸ hm)
      simp only [g, hmj, hm, ↓reduceIte, integral_unifCircle_cos_half_pow_four]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  have h3 : ∏ m ∈ symmDiff A B, ∫ t, g m t ∂unifCircleMeasure =
      (1 / 2 : ℝ) ^ (symmDiff A B).card := by
    have : ∀ m ∈ symmDiff A B, ∫ t, g m t ∂unifCircleMeasure = 1 / 2 := by
      intro m hm
      have hmj : m ≠ j := fun h ↦ hdisj_j_symm (h ▸ hm)
      have hm1 : m ∉ A ∩ B := Finset.disjoint_right.mp hdisj_inter_symm hm
      simp only [g, hmj, hm1, hm, ↓reduceIte, integral_unifCircle_cos_half_sq]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  rw [h1, h2, h3, mul_assoc]

private theorem card_powersetCard_filter_sdiff {α : Type*} [DecidableEq α]
    {E U : Finset α} {k t : ℕ} (hUE : U ⊆ E) (hUk : U.card = k) (htk : t ≤ k) :
    ((E.powersetCard k).filter (fun V ↦ (U \ V).card = t)).card =
      k.choose t * (E.card - k).choose t := by
  have hcard1 : (U.powersetCard (k - t)).card = k.choose t := by
    rw [Finset.card_powersetCard, hUk, Nat.choose_symm htk]
  have hcard2 : ((E \ U).powersetCard t).card = (E.card - k).choose t := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hUE, hUk]
  rw [← hcard1, ← hcard2, ← Finset.card_product]
  refine Finset.card_bij (fun V _ ↦ (V ∩ U, V \ U)) ?_ ?_ ?_
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hV
    rcases hV with ⟨⟨hVE, hVk⟩, hUVt⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hUinter : (V ∩ U).card = k - t := by
      have hsum := Finset.card_sdiff_add_card_inter U V
      rw [hUk, hUVt, Finset.inter_comm] at hsum
      omega
    have hVsdiff : (V \ U).card = t := by
      have hsum := Finset.card_sdiff_add_card_inter V U
      rw [hVk, hUinter] at hsum
      omega
    refine ⟨⟨Finset.inter_subset_right, hUinter⟩, ⟨?_, hVsdiff⟩⟩
    intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    exact ⟨hVE hx.1, hx.2⟩
  · intro V₁ _ V₂ _ heq
    simp only [Prod.mk.injEq] at heq
    calc V₁ = (V₁ \ U) ∪ (V₁ ∩ U) := (Finset.sdiff_union_inter V₁ U).symm
      _ = (V₂ \ U) ∪ (V₂ ∩ U) := by rw [heq.1, heq.2]
      _ = V₂ := Finset.sdiff_union_inter V₂ U
  · rintro ⟨V₁, V₂⟩ hmem
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hmem
    rcases hmem with ⟨⟨hV₁U, hV₁c⟩, ⟨hV₂EU, hV₂c⟩⟩
    have hdisj : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hV₂EU hx2)).2 (hV₁U hx1)
    have hdisj2U : Disjoint V₂ U := by
      rw [Finset.disjoint_left]
      intro x hx2 hxU
      exact (Finset.mem_sdiff.mp (hV₂EU hx2)).2 hxU
    refine ⟨V₁ ∪ V₂, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hV₁U.trans hUE) (hV₂EU.trans Finset.sdiff_subset), ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hV₁c, hV₂c]; omega
      · have hsdiff : U \ (V₁ ∪ V₂) = U \ V₁ := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
          exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun hx2 ↦
            (Finset.mem_sdiff.mp (hV₂EU hx2)).2 h.1⟩⟩
        rw [hsdiff, Finset.card_sdiff_of_subset hV₁U, hUk, hV₁c]
        omega
    · ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun h ↦ h.1.elim id (fun hx2 ↦ absurd h.2 (Finset.disjoint_left.mp hdisj2U hx2)),
          fun hx1 ↦ ⟨Or.inl hx1, hV₁U hx1⟩⟩
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h ↦ h.1.elim (fun hx1 ↦ absurd (hV₁U hx1) h.2) id,
          fun hx2 ↦ ⟨Or.inr hx2, Finset.disjoint_left.mp hdisj2U hx2⟩⟩

/-- Mean of the partial derivative `∂ C_L^{(k)}(α^*) / ∂θ_j` is zero under the product uniform
measure on `[0, 2π]^n`. -/
theorem integral_partialDeriv_truncatedLocalCost_eq_zero {n k : ℕ} (hkn : k ≤ n) (j : Fin n) :
    ∫ θ, partialDeriv
      (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n)) j θ
      ∂unifAnglesMeasure n = 0 := by
  have hfun : (fun θ ↦ partialDeriv
      (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n)) j θ) =
      fun θ ↦ (1 / (2 * ((n.choose k : ℕ) : ℝ))) *
        ∑ U ∈ (Finset.univ.erase j).powersetCard k,
          Real.sin (θ j) * ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2 := by
    ext θ
    rw [partialDeriv_truncatedLocalCost_productRx_optimal hkn j θ, mul_assoc, Finset.mul_sum]
  rw [hfun, integral_const_mul, MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_eq_zero]
    · ring
    · intro U _
      apply integral_sin_mul_prod_cos_sq_eq_zero
      simp
  · intro U _
    have hcont : Continuous (fun θ : Fin n → ℝ ↦
        Real.sin (θ j) * ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2) := by
      fun_prop
    have hbdd : ∀ θ : Fin n → ℝ,
        ‖Real.sin (θ j) * ∏ m ∈ (Finset.univ.erase j) \ U, Real.cos (θ m / 2) ^ 2‖ ≤ 1 := by
      intro θ
      rw [norm_mul, Real.norm_eq_abs, norm_prod]
      have h1 : |Real.sin (θ j)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : ∏ m ∈ (Finset.univ.erase j) \ U, ‖Real.cos (θ m / 2) ^ 2‖ ≤ 1 := by
        apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        intro m _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.cos_sq_le_one (θ m / 2)
      nlinarith [abs_nonneg (Real.sin (θ j)), Finset.prod_nonneg (s := (Finset.univ.erase j) \ U)
        (f := fun m ↦ ‖Real.cos (θ m / 2) ^ 2‖) (fun _ _ ↦ norm_nonneg _)]
    exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbdd)

/-- **Master Exact Gradient Variance Theorem (Equations (19)–(20), (27)–(29))**:
For all `n ≥ 1`, `0 ≤ k < n`, and `j : Fin n`, the variance of `∂ C_L^{(k)}(α^*) / ∂θ_j` under
independent uniform angles `θ_1, …, θ_n ~ Unif[0, 2π]` equals
`(1 / (8 C(n, k)²)) * C(n - 1, k) * (3 / 8)^{n - k - 1} *
  ∑_{t=0}^{min(k, n-1-k)} C(k, t) C(n - 1 - k, t) (2 / 3)^t`. -/
theorem variance_partialDeriv_truncatedLocalCost {n k : ℕ} (hkn : k < n) (j : Fin n) :
    ProbabilityTheory.variance
      (partialDeriv
        (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n)) j)
      (unifAnglesMeasure n) =
      (1 / (8 * ((n.choose k : ℕ) : ℝ) ^ 2)) * (((n - 1).choose k : ℕ) : ℝ) *
        (3 / 8 : ℝ) ^ (n - k - 1) *
        ∑ t ∈ Finset.range (min k (n - 1 - k) + 1),
          (((k.choose t : ℕ) : ℝ) * (((n - 1 - k).choose t : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t) := by
  let E : Finset (Fin n) := Finset.univ.erase j
  have hEcard : E.card = n - 1 := by simp [E]
  let c : ℝ := 1 / (2 * ((n.choose k : ℕ) : ℝ))
  let F : (Fin n → ℝ) → ℝ := partialDeriv
    (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n)) j
  have hF_eq : ∀ θ, F θ = c * Real.sin (θ j) *
      ∑ U ∈ E.powersetCard k, ∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2 := fun θ ↦
    partialDeriv_truncatedLocalCost_productRx_optimal hkn.le j θ
  have hF_cont : Continuous F := by
    have : F = fun θ ↦ c * Real.sin (θ j) *
        ∑ U ∈ E.powersetCard k, ∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2 := funext hF_eq
    rw [this]; fun_prop
  have hmean : ∫ θ, F θ ∂unifAnglesMeasure n = 0 :=
    integral_partialDeriv_truncatedLocalCost_eq_zero hkn.le j
  rw [ProbabilityTheory.variance_of_integral_eq_zero hF_cont.measurable.aemeasurable hmean]
  have hsq : (fun θ ↦ F θ ^ 2) = fun θ ↦ c ^ 2 *
      ∑ U ∈ E.powersetCard k, ∑ V ∈ E.powersetCard k,
        Real.sin (θ j) ^ 2 *
          ((∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2)) := by
    ext θ
    rw [hF_eq θ, mul_pow, mul_pow, sq (∑ U ∈ E.powersetCard k, _), Finset.sum_mul_sum,
      mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.mul_sum]
  have hint_pair : ∀ U V : Finset (Fin n),
      Integrable (fun θ : Fin n → ℝ ↦
        Real.sin (θ j) ^ 2 *
          ((∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2)))
        (unifAnglesMeasure n) := by
    intro U V
    have hcont : Continuous (fun θ : Fin n → ℝ ↦
        Real.sin (θ j) ^ 2 *
          ((∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2))) := by
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ ?_)
    have hprod_le : ∀ S : Finset (Fin n), ‖∏ m ∈ S, Real.cos (θ m / 2) ^ 2‖ ≤ 1 := by
      intro S
      rw [norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      intro m _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Real.cos_sq_le_one (θ m / 2)
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs]
    have hs : |Real.sin (θ j)| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (θ j), abs_nonneg (Real.sin (θ j))]
    have h1 := hprod_le (E \ U)
    have h2 := hprod_le (E \ V)
    have h12 : ‖∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2‖ *
        ‖∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2‖ ≤ 1 := by
      nlinarith [norm_nonneg (∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2),
        norm_nonneg (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2)]
    nlinarith [sq_nonneg |Real.sin (θ j)|,
      mul_nonneg (norm_nonneg (∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2))
        (norm_nonneg (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2))]
  rw [hsq, integral_const_mul, MeasureTheory.integral_finsetSum]
  · have hpair : ∀ U ∈ E.powersetCard k,
        ∫ θ, (∑ V ∈ E.powersetCard k,
          Real.sin (θ j) ^ 2 *
            ((∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2)))
          ∂unifAnglesMeasure n =
        (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) *
          ∑ t ∈ Finset.range (min k (n - 1 - k) + 1),
            (((k.choose t : ℕ) : ℝ) * (((n - 1 - k).choose t : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t) := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUE, hUk⟩
      rw [MeasureTheory.integral_finsetSum _ (fun V _ ↦ hint_pair U V)]
      have heval : ∀ V ∈ E.powersetCard k,
          ∫ θ, (Real.sin (θ j) ^ 2 *
            ((∏ m ∈ E \ U, Real.cos (θ m / 2) ^ 2) * (∏ m ∈ E \ V, Real.cos (θ m / 2) ^ 2)))
            ∂unifAnglesMeasure n =
          (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) * (2 / 3 : ℝ) ^ (U \ V).card := by
        intro V hV
        rcases Finset.mem_powersetCard.mp hV with ⟨hVE, hVk⟩
        have hjU : j ∉ E \ U := by simp [E]
        have hjV : j ∉ E \ V := by simp [E]
        rw [integral_sin_sq_mul_prod_prod hjU hjV]
        have hinter : (E \ U) ∩ (E \ V) = E \ (U ∪ V) := by
          ext m; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto
        have hsym : symmDiff (E \ U) (E \ V) = symmDiff U V := by
          ext m
          simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
            · right; exact ⟨by tauto, h1⟩
            · left; exact ⟨by tauto, h1⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · right; exact ⟨⟨hUE h1, h2⟩, by tauto⟩
            · left; exact ⟨⟨hVE h1, h2⟩, by tauto⟩
        have hUV_eq : (V \ U).card = (U \ V).card := by
          have h1 := Finset.card_sdiff_add_card_inter U V
          have h2 := Finset.card_sdiff_add_card_inter V U
          rw [hUk] at h1
          rw [hVk, Finset.inter_comm V U] at h2
          omega
        have hsym_card : (symmDiff U V).card = 2 * (U \ V).card := by
          rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, hUV_eq]
          ring
        have hunion_card : (U ∪ V).card = k + (U \ V).card := by
          have h1 := Finset.card_union_add_card_inter U V
          have h2 := Finset.card_sdiff_add_card_inter U V
          rw [hUk, hVk] at h1; rw [hUk] at h2
          omega
        have hle_union : k + (U \ V).card ≤ n - 1 := by
          rw [← hunion_card, ← hEcard]
          exact Finset.card_le_card (Finset.union_subset hUE hVE)
        have hinter_card : (E \ (U ∪ V)).card = n - k - 1 - (U \ V).card := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hUE hVE), hEcard, hunion_card]
          omega
        rw [hinter, hsym, hinter_card, hsym_card]
        set t := (U \ V).card
        have ht_le : t ≤ n - k - 1 := by omega
        have hpow_split : (3 / 8 : ℝ) ^ (n - k - 1) =
            (3 / 8 : ℝ) ^ (n - k - 1 - t) * (3 / 8 : ℝ) ^ t := by
          rw [← pow_add, Nat.sub_add_cancel ht_le]
        rw [hpow_split, pow_mul]
        have h23 : (3 / 8 : ℝ) ^ t * (2 / 3 : ℝ) ^ t = ((1 / 2 : ℝ) ^ 2) ^ t := by
          rw [← mul_pow]
          congr 1
          norm_num
        linear_combination -(1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1 - t) * h23
      rw [Finset.sum_congr rfl heval]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun V ↦ (U \ V).card)
        (t := Finset.range (min k (n - 1 - k) + 1))]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htk : t ≤ k := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact this.trans (min_le_left _ _)
        have hconst : ∑ V ∈ (E.powersetCard k).filter (fun V ↦ (U \ V).card = t),
            (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) * (2 / 3 : ℝ) ^ (U \ V).card =
            (((E.powersetCard k).filter (fun V ↦ (U \ V).card = t)).card : ℝ) *
              ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) * (2 / 3 : ℝ) ^ t) := by
          have h1 : ∀ V ∈ (E.powersetCard k).filter (fun V ↦ (U \ V).card = t),
              (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) * (2 / 3 : ℝ) ^ (U \ V).card =
                (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) * (2 / 3 : ℝ) ^ t := fun V hV ↦ by
            rw [(Finset.mem_filter.mp hV).2]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hconst, card_powersetCard_filter_sdiff hUE hUk htk, hEcard, Nat.cast_mul]
        ring
      · intro V hV
        rcases Finset.mem_powersetCard.mp hV with ⟨hVE, hVk⟩
        rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
        constructor
        · exact (Finset.card_le_card Finset.sdiff_subset).trans hUk.le
        · have hunion : (U ∪ V).card ≤ n - 1 := by
            rw [← hEcard]; exact Finset.card_le_card (Finset.union_subset hUE hVE)
          have h1 := Finset.card_union_add_card_inter U V
          have h2 := Finset.card_sdiff_add_card_inter U V
          rw [hUk, hVk] at h1; rw [hUk] at h2
          omega
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_powersetCard, hEcard,
      nsmul_eq_mul]
    dsimp only [c]
    ring
  · intro U _
    exact MeasureTheory.integrable_finsetSum _ (fun V _ ↦ hint_pair U V)

/-- **Equation (19) (`var_grad`)**: For `n ≥ 1` and `j : Fin n`,
`Var[∂ C_hs^state / ∂θ_j] = (1 / 8) * (3 / 8)^{n - 1}`. -/
theorem variance_partialDeriv_stateGlobalCost {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ProbabilityTheory.variance
      (partialDeriv (fun φ ↦ stateGlobalCost (productRxUnitary φ) (ketZero n)) j)
      (unifAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) := by
  have heq : (fun φ ↦ stateGlobalCost (productRxUnitary φ) (ketZero n)) =
      fun φ ↦ truncatedLocalCost 0 (optimalAlpha n 0) (productRxUnitary φ) (ketZero n) := by
    ext φ; exact (truncatedLocalCost_zero _ _ _).symm
  rw [heq, variance_partialDeriv_truncatedLocalCost hn j]
  simp

/-- **Equation (20)**: For `n ≥ 1` and `j : Fin n`,
`Var[∂ C_lhs^state / ∂θ_j] = 1 / (8 n²)`. -/
theorem variance_partialDeriv_stateLocalCost {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ProbabilityTheory.variance
      (partialDeriv (fun φ ↦ stateLocalCost (productRxUnitary φ) (ketZero n)) j)
      (unifAnglesMeasure n) =
      1 / (8 * (n : ℝ) ^ 2) := by
  have heq : (fun φ ↦ stateLocalCost (productRxUnitary φ) (ketZero n)) =
      fun φ ↦ truncatedLocalCost (n - 1) (optimalAlpha n (n - 1))
        (productRxUnitary φ) (ketZero n) := by
    ext φ
    rw [← truncatedLocalCost_full hn, truncatedLocalCost_eq_one_sub_sum,
      truncatedLocalCost_eq_one_sub_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨_, hrn⟩
    have hα : optimalAlpha n (n - 1) r = (n - r : ℝ) / (n : ℝ) := by
      rw [optimalAlpha_eq_choose_div]
      have h1 : n - 1 - r = (n - r) - 1 := by omega
      have h2 : (n - r).choose (n - 1 - r) = n - r := by
        rw [h1, Nat.choose_symm_of_eq_add (show n - r = (n - r - 1) + 1 by omega),
          Nat.choose_one_right]
      have h3 : n.choose (n - 1) = n := by
        rw [Nat.choose_symm_of_eq_add (show n = (n - 1) + 1 by omega), Nat.choose_one_right]
      rw [h2, h3, Nat.cast_sub (by omega : r ≤ n)]
    rw [hα]
  rw [heq, variance_partialDeriv_truncatedLocalCost (by omega : n - 1 < n) j]
  have hchoose : n.choose (n - 1) = n := by
    rw [Nat.choose_symm_of_eq_add (show n = (n - 1) + 1 by omega), Nat.choose_one_right]
  have hsub : n - (n - 1) - 1 = 0 := by omega
  simp [hchoose, hsub]

/-- **Equation (27) (`var_cl1`) — exact formula**: For `n ≥ 2` and `j : Fin n`,
`Var[∂ C_L^{(1)}(1/n) / ∂θ_j] = ((n - 1)(2n - 1) / (24 n²)) * (3 / 8)^{n - 2}`. -/
theorem variance_partialDeriv_truncatedLocalCost_one {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ProbabilityTheory.variance
      (partialDeriv (fun φ ↦ truncatedLocalCost1 (1 / (n : ℝ)) (productRxUnitary φ) (ketZero n)) j)
      (unifAnglesMeasure n) =
      (((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / (24 * (n : ℝ) ^ 2)) * (3 / 8 : ℝ) ^ (n - 2) := by
  have heq : (fun φ ↦ truncatedLocalCost1 (1 / (n : ℝ)) (productRxUnitary φ) (ketZero n)) =
      fun φ ↦ truncatedLocalCost 1 (optimalAlpha n 1) (productRxUnitary φ) (ketZero n) := by
    ext φ
    rw [truncatedLocalCost1_eq, truncatedLocalCost_eq_one_sub_sum]
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton, optimalAlpha_one (by omega), Finset.powersetCard_one,
      Finset.sum_map]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.Embedding.coeFn_mk, pauliXAt_eq_pauliXSubset_singleton]
  rw [heq, variance_partialDeriv_truncatedLocalCost (by omega : 1 < n) j]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [Nat.choose_one_right, Nat.reduceSub, min_eq_right (Nat.zero_le 1), zero_add,
      Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero]
    norm_num
  · have h3 : 3 ≤ n := by omega
    have hmin : min 1 (n - 1 - 1) = 1 := min_eq_left (by omega)
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
    have hsub : n - 1 - 1 = n - 2 := by omega
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, pow_one,
      mul_one, one_mul, hsub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
    ring

/-- **Equation (28) (`var_cl2`) — exact formula**: For `n ≥ 5` and `j : Fin n`,
`Var[∂ C_L^{(2)}(α^*) / ∂θ_j]` equals an explicit rational function of `n` times `(3 / 8)^{n - 3}`
whose leading prefactor approaches `1 / 18` as `n → ∞`. -/
theorem variance_partialDeriv_truncatedLocalCost_two {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    ProbabilityTheory.variance
      (partialDeriv
        (fun φ ↦ truncatedLocalCost 2 (optimalAlpha n 2) (productRxUnitary φ) (ketZero n)) j)
      (unifAnglesMeasure n) =
      (1 / (8 * ((n.choose 2 : ℕ) : ℝ) ^ 2)) * (((n - 1).choose 2 : ℕ) : ℝ) *
        (1 + (4 / 3 : ℝ) * ((n : ℝ) - 3) + (4 / 9 : ℝ) * (((n - 3).choose 2 : ℕ) : ℝ)) *
        (3 / 8 : ℝ) ^ (n - 3) := by
  rw [variance_partialDeriv_truncatedLocalCost (by omega : 2 < n) j]
  have hmin : min 2 (n - 1 - 2) = 2 := min_eq_left (by omega)
  have hsub1 : n - 2 - 1 = n - 3 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hmin, hsub1, hsub2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul, Nat.cast_sub (by omega : 3 ≤ n)]
  ring

private theorem tendsto_choose_sub_div_choose (c k : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n - c).choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (((n - c).choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (c : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ)) := by
    filter_upwards [eventually_ge_atTop (c + k)] with n hn
    have hdesc1 : (((n - c).choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (c : ℝ) - (i : ℝ)) := by
      have h1 : (n - c).descFactorial k = k.factorial * (n - c).choose k :=
        Nat.descFactorial_eq_factorial_mul_choose (n - c) k
      have h2 : (((n - c).descFactorial k : ℕ) : ℝ) =
          ∏ i ∈ Finset.range k, ((n : ℝ) - (c : ℝ) - (i : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        rw [Nat.cast_sub (by omega : i ≤ n - c), Nat.cast_sub (by omega : c ≤ n)]
      rw [← h2, h1, Nat.cast_mul, mul_comm]
    have hdesc2 : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      have h1 : n.descFactorial k = k.factorial * n.choose k :=
        Nat.descFactorial_eq_factorial_mul_choose n k
      have h2 : ((n.descFactorial k : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        rw [Nat.cast_sub (by omega : i ≤ n)]
      rw [← h2, h1, Nat.cast_mul, mul_comm]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Finset.prod_div_distrib, ← hdesc1, ← hdesc2, mul_div_mul_right _ _ hfac]
  rw [tendsto_congr' hev]
  have hterm : ∀ i ∈ Finset.range k,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) - (c : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) atTop (𝓝 1) := by
    intro i _
    have hev_i : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) - (c : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ)) =
          (1 - ((c : ℝ) + (i : ℝ)) / (n : ℝ)) / (1 - (i : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (i + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hni : (n : ℝ) - (i : ℝ) ≠ 0 := by
        have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn0, hni]
      ring
    rw [tendsto_congr' hev_i]
    have hnum : Tendsto (fun n : ℕ ↦ 1 - ((c : ℝ) + (i : ℝ)) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((c : ℝ) + (i : ℝ)))
    have hden : Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    have hdiv := hnum.div hden (by norm_num : (1 - 0 : ℝ) ≠ 0)
    simpa [Pi.div_def] using hdiv
  simpa using tendsto_finsetProd (Finset.range k) hterm

private theorem nat_le_choose {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m) : m ≤ m.choose r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero => omega
    | succ r' =>
      rw [Nat.choose_succ_succ]
      by_cases hr'0 : r' = 0
      · subst hr'0; simp
      · by_cases hlast : r' + 1 = m
        · have hprev : m.choose r' = m := by
            rw [Nat.choose_symm_of_eq_add (show m = r' + 1 by omega), Nat.choose_one_right]
          have hself : m.choose r'.succ = 1 := by
            rw [Nat.succ_eq_add_one, hlast, Nat.choose_self]
          omega
        · have h1 : m ≤ m.choose r'.succ := by
            rw [Nat.succ_eq_add_one]
            exact ih (r := r' + 1) (by omega) (by omega)
          have h2 : 1 ≤ m.choose r' := Nat.choose_pos (by omega)
          omega

private theorem tendsto_choose_sub_div_choose_zero {c t k : ℕ} (htk : t < k) :
    Tendsto (fun n : ℕ ↦ (((n - c).choose t : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (((n - c).choose t : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) =
        (((n - c).choose t : ℕ) : ℝ) / ((n.choose t : ℕ) : ℝ) *
          (((k.choose t : ℕ) : ℝ) / (((n - t).choose (k - t) : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (c + k)] with n hn
    have hmul : n.choose k * k.choose t = n.choose t * (n - t).choose (k - t) :=
      Nat.choose_mul (n := n) htk.le
    have hmulR : ((n.choose k : ℕ) : ℝ) * ((k.choose t : ℕ) : ℝ) =
        ((n.choose t : ℕ) : ℝ) * (((n - t).choose (k - t) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have h1 : ((n.choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n)).ne'
    have h2 : ((n.choose t : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : t ≤ n)).ne'
    have h3 : (((n - t).choose (k - t) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - t ≤ n - t)).ne'
    field_simp [h1, h2, h3]
    linear_combination -(((n - c).choose t : ℕ) : ℝ) * hmulR
  rw [tendsto_congr' hev]
  have h1 := tendsto_choose_sub_div_choose c t
  have h2 : Tendsto (fun n : ℕ ↦ ((k.choose t : ℕ) : ℝ) / (((n - t).choose (k - t) : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ ((k.choose t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hge : n - t ≤ (n - t).choose (k - t) :=
        nat_le_choose (by omega : 1 ≤ k - t) (by omega : k - t + 1 ≤ n - t)
      have hgeR : ((n - t : ℕ) : ℝ) ≤ (((n - t).choose (k - t) : ℕ) : ℝ) := by exact_mod_cast hge
      have hpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hgeR
    · have hev2 : ∀ᶠ n : ℕ in atTop,
          ((k.choose t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) =
            ((k.choose t : ℕ) : ℝ) * ((n : ℝ) - (t : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop t] with n hn
        rw [Nat.cast_sub hn, div_eq_mul_inv]
      rw [tendsto_congr' hev2]
      have hsub_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (t : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_inv_atTop_zero.comp hsub_tend).const_mul ((k.choose t : ℕ) : ℝ)
  simpa using h1.mul h2

/-- **Equation (29) (`var_clk`) — asymptotic scaling**: For every fixed truncation level `k : ℕ`,
as the number of qubits `n → ∞`, the gradient variance of `C_L^{(k)}(α^*)` scales asymptotically as
`(1 / 8) * (2 / 3)^k * (3 / 8)^{n - k - 1}` (in particular `Θ((3 / 8)^{n - k - 1})`, improving the
global barren-plateau variance `(1/8)(3/8)^{n-1}` by the asymptotic factor `(16/9)^k`). -/
theorem tendsto_variance_partialDeriv_truncatedLocalCost_div (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        if h : k < n then
          ProbabilityTheory.variance
            (partialDeriv
              (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n))
              ⟨0, by omega⟩)
            (unifAnglesMeasure n) / (3 / 8 : ℝ) ^ (n - k - 1)
        else 0)
      atTop (𝓝 ((1 / 8 : ℝ) * (2 / 3 : ℝ) ^ k)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (if h : k < n then
          ProbabilityTheory.variance
            (partialDeriv
              (fun φ ↦ truncatedLocalCost k (optimalAlpha n k) (productRxUnitary φ) (ketZero n))
              ⟨0, by omega⟩)
            (unifAnglesMeasure n) / (3 / 8 : ℝ) ^ (n - k - 1)
        else 0) =
      (1 / 8 : ℝ) * ((((n - 1).choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range (k + 1),
          ((k.choose t : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t *
            ((((n - 1 - k).choose t : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
    have hkn : k < n := by omega
    simp only [hkn, ↓reduceDIte]
    rw [variance_partialDeriv_truncatedLocalCost hkn]
    have hmin : min k (n - 1 - k) = k := min_eq_left (by omega)
    rw [hmin]
    have h38 : (3 / 8 : ℝ) ^ (n - k - 1) ≠ 0 := by positivity
    have hch : ((n.choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn.le).ne'
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    field_simp [h38, hch]
  rw [tendsto_congr' hev]
  have hpref : Tendsto
      (fun n : ℕ ↦ (1 / 8 : ℝ) * ((((n - 1).choose k : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)))
      atTop (𝓝 ((1 / 8 : ℝ) * 1)) :=
    (tendsto_choose_sub_div_choose 1 k).const_mul (1 / 8 : ℝ)
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ t ∈ Finset.range (k + 1),
        ((k.choose t : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t *
          ((((n - 1 - k).choose t : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)))
      atTop (𝓝 (∑ t ∈ Finset.range (k + 1), if t = k then (2 / 3 : ℝ) ^ k else 0)) := by
    apply tendsto_finsetSum
    intro t ht
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub_eq : ∀ n : ℕ, n - 1 - k = n - (1 + k) := fun n ↦ by omega
    simp_rw [hsub_eq]
    by_cases h : t = k
    · subst h
      simp only [Nat.choose_self, Nat.cast_one, one_mul, ↓reduceIte]
      simpa using (tendsto_choose_sub_div_choose (1 + t) t).const_mul ((2 / 3 : ℝ) ^ t)
    · simp only [h, ↓reduceIte]
      have hlt : t < k := lt_of_le_of_ne htk h
      simpa using (tendsto_choose_sub_div_choose_zero (c := 1 + k) hlt).const_mul
        (((k.choose t : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t)
  have hlim := hpref.mul hsum
  simpa using hlim

end Papers.arxiv_2210_09191
