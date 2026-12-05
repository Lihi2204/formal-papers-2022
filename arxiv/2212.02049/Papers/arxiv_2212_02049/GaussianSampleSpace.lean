module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2212_02049.SystemModel
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Canonical I.I.D. Round Sample Space and Standard Gaussian Moments

This module formalizes the canonical i.i.d. product probability space across agents and samples
within a round (`roundSampleSpace`), together with second- and fourth-order standard Gaussian
inner-product and norm moment identities on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2212_02049.roundSampleSpace`,
  `Papers.arxiv_2212_02049.instIsProbabilityMeasureRoundSampleSpace`,
  `Papers.arxiv_2212_02049.hasLaw_roundSampleSpace_eval`,
  `Papers.arxiv_2212_02049.iIndepFun_roundSampleSpace`: canonical product probability space
  for i.i.d. agent minibatches within a round.
* `Papers.arxiv_2212_02049.holderTriple_four_four_two`,
  `Papers.arxiv_2212_02049.integral_inner_sq_stdGaussian`,
  `Papers.arxiv_2212_02049.integral_inner_smul_stdGaussian`,
  `Papers.arxiv_2212_02049.memLp_inner_right_stdGaussian`,
  `Papers.arxiv_2212_02049.memLp_norm_sq_stdGaussian`,
  `Papers.arxiv_2212_02049.integral_norm_sq_stdGaussian`,
  `Papers.arxiv_2212_02049.integral_inner_sq_mul_norm_sq_stdGaussian`: standard Gaussian
  moment identities on `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

Formalized from `02_System_Model.tex` and
`05_Experiments.tex` (,
`arXiv:2212.02049v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2212_02049

section RoundSampleSpace

/-- Canonical product probability space `(Fin K × Fin n → 𝒵, Measure.pi (fun _ ↦ 𝒟))`
representing i.i.d. draws from `𝒟` across `K` agents and `n` available samples per agent in a
round. -/
noncomputable def roundSampleSpace (K n : ℕ) {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Measure 𝒵) : Measure (Fin K × Fin n → 𝒵) :=
  Measure.pi fun _ ↦ 𝒟

/-- Definitional unfolding of `roundSampleSpace`. -/
theorem roundSampleSpace_def (K n : ℕ) {𝒵 : Type*} [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) :
    roundSampleSpace K n 𝒟 = Measure.pi fun _ ↦ 𝒟 :=
  rfl

/-- When `𝒟` is a probability measure, `roundSampleSpace K n 𝒟` is a probability measure. -/
instance instIsProbabilityMeasureRoundSampleSpace (K n : ℕ) {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟] :
    IsProbabilityMeasure (roundSampleSpace K n 𝒟) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin K × Fin n ↦ 𝒟))

/-- Each coordinate projection `(ω ↦ ω (k, i))` on `roundSampleSpace K n 𝒟` has law `𝒟`. -/
theorem hasLaw_roundSampleSpace_eval (K n : ℕ) {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟] (k : Fin K) (i : Fin n) :
    ProbabilityTheory.HasLaw (fun ω : Fin K × Fin n → 𝒵 ↦ ω (k, i)) 𝒟
      (roundSampleSpace K n 𝒟) :=
  ⟨(measurePreserving_eval (fun _ : Fin K × Fin n ↦ 𝒟) (k, i)).aemeasurable,
    (measurePreserving_eval (fun _ : Fin K × Fin n ↦ 𝒟) (k, i)).map_eq⟩

/-- The coordinate projections `fun k i ω ↦ ω (k, i)` on `roundSampleSpace K n 𝒟` are mutually
independent. -/
theorem iIndepFun_roundSampleSpace (K n : ℕ) {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟] :
    ProbabilityTheory.iIndepFun
      (Function.uncurry fun (k : Fin K) (i : Fin n) (ω : Fin K × Fin n → 𝒵) ↦ ω (k, i))
      (roundSampleSpace K n 𝒟) := by
  rw [roundSampleSpace_def]
  exact ProbabilityTheory.iIndepFun_pi (fun _ : Fin K × Fin n ↦ aemeasurable_id)

end RoundSampleSpace

section GaussianMoments

/-- Hölder conjugate triple `(4, 4, 2)` for `L⁴ × L⁴ → L²` multiplication. -/
lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1; norm_num

private lemma integral_inner_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  have h := (innerSL ℝ x).integral_comp_comm
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d))))
  simp only [id_eq, integral_id_stdGaussian, map_zero, innerSL_apply_apply] at h
  exact h

private lemma integral_inner_mul_inner_stdGaussian {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ * ⟪y, u⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ⟪x, y⟫ := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hx : MemLp (fun u ↦ ⟪x, u⟫) 2 μ := (innerSL ℝ x).comp_memLp' IsGaussian.memLp_two_id
  have hy : MemLp (fun u ↦ ⟪y, u⟫) 2 μ := (innerSL ℝ y).comp_memLp' IsGaussian.memLp_two_id
  have hcov := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id x y
  rw [covarianceBilin_stdGaussian] at hcov
  change ⟪x, y⟫ = cov[fun u ↦ ⟪x, u⟫, fun u ↦ ⟪y, u⟫; μ] at hcov
  rw [covariance_eq_sub hx hy, integral_inner_stdGaussian, integral_inner_stdGaussian,
    mul_zero, sub_zero] at hcov
  exact hcov.symm

/-- Second moment of a linear functional `⟪x, u⟫` under the standard Gaussian law on
`EuclideanSpace ℝ (Fin d)`. -/
lemma integral_inner_sq_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ‖x‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using integral_inner_mul_inner_stdGaussian x x

/-- Vector-valued second-moment identity `∫ ⟪x, u⟫ • u ∂stdGaussian = x`. -/
lemma integral_inner_smul_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ • u ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = x := by
  have hx : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) 2 (stdGaussian _) :=
    (innerSL ℝ x).comp_memLp' IsGaussian.memLp_two_id
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ • u) (stdGaussian _) :=
    (hx.smul IsGaussian.memLp_two_id).integrable le_rfl
  apply ext_inner_left ℝ
  intro y
  have h := (innerSL ℝ y).integral_comp_comm hint
  simp only [innerSL_apply_apply] at h
  rw [← h]
  simp_rw [inner_smul_right, integral_inner_mul_inner_stdGaussian, real_inner_comm y x]

private lemma memLp_coord_pair_stdGaussian {d : ℕ} (a b : Fin d) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u a * u b) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have := holderTriple_four_four_two
  have ha : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u a) 4
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [EuclideanSpace.coe_proj] using
      IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.proj (𝕜 := ℝ) a) 4 (by simp)
  have hb : MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u b) 4
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [EuclideanSpace.coe_proj] using
      IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace.proj (𝕜 := ℝ) b) 4 (by simp)
  exact ha.mul hb

/-- `Lᵖ` membership of `u ↦ ⟪u, x⟫` under the standard Gaussian measure for any `p ≠ ⊤`. -/
lemma memLp_inner_right_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) p
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) = ⇑(innerSL ℝ x) := by
    ext u
    simp [innerSL_apply_apply, real_inner_comm]
  rw [h]
  exact IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ x) p hp

/-- Square-integrability of `u ↦ ‖u‖²` under the standard Gaussian measure. -/
lemma memLp_norm_sq_stdGaussian (d : ℕ) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hpt : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) =
      fun u ↦ ∑ i : Fin d, u i * u i := by
    ext u
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hpt]
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_coord_pair_stdGaussian i i

/-- Expected squared norm `∫ ‖u‖² ∂stdGaussian = d` on `EuclideanSpace ℝ (Fin d)`. -/
lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u i ^ 2) (stdGaussian _) := by
    intro i
    simpa [sq] using (memLp_coord_pair_stdGaussian i i).integrable one_le_two
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hcoord : ∀ i : Fin d,
      ∫ u : EuclideanSpace ℝ (Fin d), u i ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
    intro i
    have hproj : ∀ u : EuclideanSpace ℝ (Fin d), u i = ⟪EuclideanSpace.single i (1 : ℝ), u⟫ := by
      intro u
      simp [EuclideanSpace.inner_single_left]
    simp_rw [hproj, integral_inner_sq_stdGaussian]
    simp
  simp [hcoord]

/-- Fourth-order Isserlis identity `∫ ⟪x, u⟫² ‖u‖² ∂stdGaussian = (d + 2) ‖x‖²`. -/
lemma integral_inner_sq_mul_norm_sq_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ ^ 2 * ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) + 2) * ‖x‖ ^ 2 := by
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d), ⟪x, u⟫ ^ 2 * ‖u‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (x i * x j) * (u i * u j * u k * u k) := by
    intro u
    have hinner : ⟪x, u⟫ = ∑ i : Fin d, x i * u i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hnorm : ‖u‖ ^ 2 = ∑ k : Fin d, u k * u k := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    have h12 : (∑ i : Fin d, x i * u i) * (∑ j : Fin d, x j * u j) =
        ∑ i : Fin d, ∑ j : Fin d, x i * x j * (u i * u j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, hnorm, sq, h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ i j k : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (x i * x j) * (u i * u j * u k * u k)) (stdGaussian _) := by
    intro i j k
    have h4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u j * u k * u k)
        (stdGaussian _) :=
      ((memLp_coord_pair_stdGaussian i j).integrable_mul
        (memLp_coord_pair_stdGaussian k k)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    exact h4.const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint i j k]
  have hisserlis : ∀ i j k : Fin d,
      (∫ u : EuclideanSpace ℝ (Fin d), u i * u j * u k * u k
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        (if i = j then 1 else 0) + 2 * (if i = k ∧ j = k then 1 else 0) := by
    intro i j k
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian Matrix.PosSemidef.one i j k k]
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [Matrix.one_apply, hij, hik, hjk] <;> norm_num
  have hsum_step : ∀ i : Fin d,
      (∫ u : EuclideanSpace ℝ (Fin d), ∑ j : Fin d, ∑ k : Fin d,
        (x i * x j) * (u i * u j * u k * u k) ∂stdGaussian _) =
      ∑ j : Fin d, ∑ k : Fin d, (x i * x j) *
        ((if i = j then 1 else 0) + 2 * (if i = k ∧ j = k then 1 else 0)) := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint i j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint i j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hisserlis]
  simp_rw [hsum_step, mul_add, Finset.sum_add_distrib]
  have hnormx : ‖x‖ ^ 2 = ∑ i : Fin d, x i * x i := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ _k : Fin d,
      (x i * x j) * (if i = j then (1 : ℝ) else 0)) = (d : ℝ) * ‖x‖ ^ 2 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← hnormx]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (x i * x j) * (2 * if i = k ∧ j = k then (1 : ℝ) else 0)) = 2 * ‖x‖ ^ 2 := by
    have hpt2 : ∀ i j k : Fin d,
        (x i * x j) * (2 * if i = k ∧ j = k then (1 : ℝ) else 0) =
          if i = k then (if j = k then 2 * (x k * x k) else 0) else 0 := by
      intro i j k
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]; ring
    simp_rw [hpt2]
    rw [Finset.sum_comm]
    have hinner2 : ∀ j : Fin d, (∑ k : Fin d, ∑ i : Fin d,
        if i = k then (if j = k then 2 * (x k * x k) else 0) else 0) =
        2 * (x j * x j) := by
      intro j
      have hstep : ∀ k : Fin d, (∑ i : Fin d,
          if i = k then (if j = k then 2 * (x k * x k) else 0) else 0) =
          if j = k then 2 * (x k * x k) else 0 := fun k ↦ by
        simp
      simp_rw [hstep]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have houter2 : (∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
        if i = k then (if j = k then 2 * (x k * x k) else 0) else 0) =
        ∑ j : Fin d, 2 * (x j * x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact hinner2 j
    rw [houter2, ← Finset.mul_sum, ← hnormx]
  rw [h1, h2]
  ring

end GaussianMoments

end Papers.arxiv_2212_02049
