module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.ProductStateSchwinger
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BOV12 Lemma 2.1 for `d = 3` and Hypergeometric Bounds (`arXiv:2209.02589`, Section 5)

This module proves unconditionally under standard Lean axioms the `d = 3` Briët–de Oliveira
Filho–Vallentin (BOV12) unit-vector correlation identity
`integral_correlatedGaussianPi_fin3_unit_inner` for all `|ρ| ≤ 1`:
```
𝔼[(X · Y) / (‖X‖ ‖Y‖)] = (8 / (3 π)) * ρ * ₂F₁(1/2, 1/2; 5/2; ρ²),
```
along with `summable_hyp2F1HalfCoeff`, `hyp2F1_half_one : ₂F₁(1/2, 1/2; 5/2; 1) = 3 π / 8`, and
exact polynomial upper/lower bounds on `₂F₁(1/2, 1/2; 5/2; z)` for `z ∈ [0, 1]` and `z = -1`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2209_02589

section CorrelatedUnitInner

/-- Measurability helper for dot products of `Fin 3 → ℝ`-valued maps. -/
private theorem measurable_dotProduct_fin3 {α : Type*} [MeasurableSpace α]
    {a b : α → Fin 3 → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p ↦ a p ⬝ᵥ b p) := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((measurable_pi_apply (0 : Fin 3)).comp ha).mul
    ((measurable_pi_apply (0 : Fin 3)).comp hb)).add
    (((measurable_pi_apply (1 : Fin 3)).comp ha).mul
      ((measurable_pi_apply (1 : Fin 3)).comp hb)) |>.add
    (((measurable_pi_apply (2 : Fin 3)).comp ha).mul
      ((measurable_pi_apply (2 : Fin 3)).comp hb))

/-- Measurability of the unit-normalized inner product `(x · y) / (‖x‖ ‖y‖)` on `(Fin 3 → ℝ)²`. -/
private theorem measurable_unitInner_fin3 :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) :=
  (measurable_dotProduct_fin3 measurable_fst measurable_snd).div
    ((Real.continuous_sqrt.measurable.comp
        (measurable_dotProduct_fin3 measurable_fst measurable_fst)).mul
      (Real.continuous_sqrt.measurable.comp
        (measurable_dotProduct_fin3 measurable_snd measurable_snd)))

/-- Measurability of the coordinatewise unzip map `(Fin 3 → ℝ × ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
private theorem measurable_unzip_fin3 :
    Measurable (fun q : Fin 3 → ℝ × ℝ ↦ (fun k : Fin 3 ↦ (q k).1, fun k : Fin 3 ↦ (q k).2)) :=
  (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k))

private theorem correlatedGaussianPi_fin3_ae_nonzero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∀ᵐ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂correlatedGaussianPi (Fin 3) ρ,
      0 < p.1 ⬝ᵥ p.1 ∧ 0 < p.2 ⬝ᵥ p.2 := by
  have h0_g : gaussianReal 0 1 ({(0 : ℝ)} : Set ℝ) = 0 :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
  have heval_meas : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (p.1 0, p.2 0)) :=
    ((measurable_pi_apply (0 : Fin 3)).comp measurable_fst).prodMk
      ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd)
  have hm1_meas : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0) :=
    (measurable_pi_apply (0 : Fin 3)).comp measurable_fst
  have hm2_meas : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 0) :=
    (measurable_pi_apply (0 : Fin 3)).comp measurable_snd
  have h1 : ∀ᵐ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂correlatedGaussianPi (Fin 3) ρ, p.1 0 ≠ 0 := by
    have hm : (correlatedGaussianPi (Fin 3) ρ).map (fun p ↦ p.1 0) = gaussianReal 0 1 := by
      have he := correlatedGaussianPi_map_eval (ι := Fin 3) ρ 0
      rw [← correlatedGaussian_map_fst ρ, ← he, Measure.map_map measurable_fst heval_meas]
      rfl
    rw [ae_iff]
    have hset : {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ¬ p.1 0 ≠ 0} =
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0) ⁻¹' {0} := by ext p; simp
    rw [hset, ← Measure.map_apply hm1_meas (measurableSet_singleton 0), hm, h0_g]
  have h2 : ∀ᵐ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂correlatedGaussianPi (Fin 3) ρ, p.2 0 ≠ 0 := by
    have hm : (correlatedGaussianPi (Fin 3) ρ).map (fun p ↦ p.2 0) = gaussianReal 0 1 := by
      have he := correlatedGaussianPi_map_eval (ι := Fin 3) ρ 0
      rw [← correlatedGaussian_map_snd hρ, ← he, Measure.map_map measurable_snd heval_meas]
      rfl
    rw [ae_iff]
    have hset : {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ¬ p.2 0 ≠ 0} =
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 0) ⁻¹' {0} := by ext p; simp
    rw [hset, ← Measure.map_apply hm2_meas (measurableSet_singleton 0), hm, h0_g]
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [dotProduct, Fin.sum_univ_three]
  exact ⟨by nlinarith [sq_pos_of_ne_zero hp1, sq_nonneg (p.1 1), sq_nonneg (p.1 2)],
    by nlinarith [sq_pos_of_ne_zero hp2, sq_nonneg (p.2 1), sq_nonneg (p.2 2)]⟩

/-- Cauchy-Schwarz bound `|x · y| ≤ √(x · x) * √(y · y)` on `Fin 3 → ℝ`. -/
private theorem abs_dotProduct_le_sqrt_mul_sqrt_fin3 (x y : Fin 3 → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hy : 0 ≤ y ⬝ᵥ y := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hsq : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hid : (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) -
        (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 =
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 +
        (x 1 * y 2 - x 2 * y 1) ^ 2 := by ring
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hrhs : (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hnn : 0 ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by positivity
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (x ⬝ᵥ y)]

/-- Coordinatewise bound `|x i * y i| ≤ √(x · x) * √(y · y)` on `Fin 3 → ℝ`. -/
private theorem abs_coord_mul_le_sqrt_mul_sqrt_fin3 (x y : Fin 3 → ℝ) (i : Fin 3) :
    |x i * y i| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hx : |x i| ≤ Real.sqrt (x ⬝ᵥ x) := by
    have h1 : x i ^ 2 ≤ x ⬝ᵥ x := by
      fin_cases i
      · change x 0 ^ 2 ≤ x ⬝ᵥ x
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · change x 1 ^ 2 ≤ x ⬝ᵥ x
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · change x 2 ^ 2 ≤ x ⬝ᵥ x
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  have hy : |y i| ≤ Real.sqrt (y ⬝ᵥ y) := by
    have h1 : y i ^ 2 ≤ y ⬝ᵥ y := by
      fin_cases i
      · change y 0 ^ 2 ≤ y ⬝ᵥ y
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      · change y 1 ^ 2 ≤ y ⬝ᵥ y
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      · change y 2 ^ 2 ≤ y ⬝ᵥ y
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Schwinger identity:
`1 / (√a * √b) = (1 / π) * ∫_{s>0} ∫_{t>0} s^{-1/2} t^{-1/2} e^{-(a s + b t)}`. -/
private theorem schwinger_inv_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (Real.sqrt a * Real.sqrt b) =
      (1 / Real.pi) *
        ∫ st : ℝ × ℝ,
          st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * st.1 + b * st.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h1d (r : ℝ) (hr : 0 < r) :
      ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * s)) =
        Real.sqrt Real.pi / Real.sqrt r := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r) (by norm_num) hr
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one] at h
    rw [h]
    ring
  have hprod_eq : (fun st : ℝ × ℝ ↦
      st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * st.1 + b * st.2))) =
      fun st ↦ (st.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * st.1))) *
        (st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * st.2))) := by
    funext st
    rw [neg_add, Real.exp_add]
    ring
  rw [hprod_eq,
    MeasureTheory.integral_prod_mul (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * s)))
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * t))),
    h1d a ha, h1d b hb]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  field_simp [hpi, hsa, hsb]
  linarith [hsqpi]

/-- BOV12 Lemma 2.1 for `d = 3` on the open interval `|ρ| < 1`. -/
private theorem integral_correlatedGaussianPi_fin3_unit_inner_of_abs_lt_one
    {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))
      ∂correlatedGaussianPi (Fin 3) ρ =
    (8 / (3 * Real.pi)) * ρ * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρ ^ 2) := by
  have hρ_le : |ρ| ≤ 1 := le_of_lt hρ
  let μ := correlatedGaussianPi (Fin 3) ρ
  let μs : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_meas (j : Fin 3) : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      (p.1 j * p.2 j) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) :=
    (((measurable_pi_apply j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)).div
      ((Real.continuous_sqrt.measurable.comp
          (measurable_dotProduct_fin3 measurable_fst measurable_fst)).mul
        (Real.continuous_sqrt.measurable.comp
          (measurable_dotProduct_fin3 measurable_snd measurable_snd)))
  -- Step 1: symmetry across the 3 coordinates
  have hcoord_eq (i : Fin 3) :
      ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 i * p.2 i) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) ∂μ =
      ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 0 * p.2 0) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) ∂μ := by
    let φ : (Fin 3 → ℝ × ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun q ↦ (fun k ↦ (q k).1, fun k ↦ (q k).2)
    dsimp only [μ]
    rw [correlatedGaussianPi_eq_map_pi,
      MeasureTheory.integral_map measurable_unzip_fin3.aemeasurable
        (hf_meas i).aestronglyMeasurable,
      MeasureTheory.integral_map measurable_unzip_fin3.aemeasurable
        (hf_meas 0).aestronglyMeasurable]
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ × ℝ) σ
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (μ := fun _ : Fin 3 ↦ correlatedGaussian ρ) σ
    rw [← hmp.integral_comp e.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hdot_perm (g : Fin 3 → ℝ) :
        (fun k ↦ g (σ.symm k)) ⬝ᵥ (fun k ↦ g (σ.symm k)) = g ⬝ᵥ g := by
      dsimp only [dotProduct]
      exact Equiv.sum_comp σ.symm (fun k ↦ g k * g k)
    have h0 : σ.symm i = 0 := by simp [σ]
    have heval (k : Fin 3) :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ × ℝ) σ) q k = q (σ.symm k) := by
      have h1 := Equiv.piCongrLeft_apply (fun _ : Fin 3 ↦ ℝ × ℝ) σ q k
      simpa [MeasurableEquiv.coe_piCongrLeft] using h1
    dsimp only [φ]
    simp_rw [heval, h0]
    rw [hdot_perm (fun k ↦ (q k).1), hdot_perm (fun k ↦ (q k).2)]
  have hint_coord (i : Fin 3) : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      (p.1 i * p.2 i) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) μ := by
    refine Integrable.of_bound (hf_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    by_cases hden : Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2) = 0
    · rw [hden, div_zero]; norm_num
    · have hpos : 0 < Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2) :=
        lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
      rw [div_le_one hpos]
      exact abs_coord_mul_le_sqrt_mul_sqrt_fin3 p.1 p.2 i
  have hsymm :
      ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) ∂μ =
      3 * ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 0 * p.2 0) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) ∂μ := by
    have h01 : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (p.1 0 * p.2 0) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) +
        (p.1 1 * p.2 1) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) μ :=
      (hint_coord 0).add (hint_coord 1)
    have hsplit_fun : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) =
        fun p ↦
          ((p.1 0 * p.2 0) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) +
           (p.1 1 * p.2 1) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) +
           (p.1 2 * p.2 2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) := by
      funext p; simp only [dotProduct, Fin.sum_univ_three]; ring
    rw [hsplit_fun, integral_add h01 (hint_coord 2),
      integral_add (hint_coord 0) (hint_coord 1), hcoord_eq 1, hcoord_eq 2]
    ring
  rw [hsymm]
  -- Step 2: Schwinger representation + Tonelli-Fubini interchange
  let G : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) → ℝ := fun q ↦
    q.2.1 ^ (-(1 / 2 : ℝ)) * q.2.2 ^ (-(1 / 2 : ℝ)) *
      (q.1.1 0 * q.1.2 0 * Real.exp (-(q.1.1 ⬝ᵥ q.1.1 * q.2.1 + q.1.2 ⬝ᵥ q.1.2 * q.2.2)))
  have hG_meas : Measurable G := by
    have ms : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    have mt : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) ↦ q.2.2) :=
      measurable_snd.comp measurable_snd
    have mp1 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) ↦ q.1.1) :=
      measurable_fst.comp measurable_fst
    have mp2 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × ℝ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    exact ((ms.pow_const _).mul (mt.pow_const _)).mul
      ((((measurable_pi_apply (0 : Fin 3)).comp mp1).mul
        ((measurable_pi_apply (0 : Fin 3)).comp mp2)).mul
        (Real.continuous_exp.measurable.comp
          ((((measurable_dotProduct_fin3 mp1 mp1).mul ms).add
            ((measurable_dotProduct_fin3 mp2 mp2).mul mt)).neg)))
  have hG_int : Integrable G (μ.prod (μs.prod μs)) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hG_meas.eNorm.aemeasurable]
    have hle_pi : ∀ᵐ p ∂μ,
        ∫⁻ st, ‖G (p, st)‖ₑ ∂(μs.prod μs) ≤ ENNReal.ofReal Real.pi := by
      filter_upwards [correlatedGaussianPi_fin3_ae_nonzero hρ_le] with p ⟨ha, hb⟩
      have hmem : ∀ᵐ st ∂(μs.prod μs), st ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      have hfactor : ∀ᵐ st ∂(μs.prod μs),
          ‖G (p, st)‖ₑ = ENNReal.ofReal (|p.1 0 * p.2 0| *
            (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)))) := by
        filter_upwards [hmem] with st hst
        rw [Real.eNorm_eq_ofReal_abs]
        congr 1
        dsimp only [G]
        have hs_nn : 0 ≤ st.1 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hst.1) _
        have ht_nn : 0 ≤ st.2 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hst.2) _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs_nn, abs_of_nonneg ht_nn,
          abs_of_pos (Real.exp_pos _)]
        ring
      rw [lintegral_congr_ae hfactor]
      have hint_pos : Integrable (fun st : ℝ × ℝ ↦ |p.1 0 * p.2 0| *
          (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)))) (μs.prod μs) := by
        have h1d (r : ℝ) (hr : 0 < r) :
            Integrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-(r * s))) μs := by
          have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r) (by norm_num) hr
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.Gamma_one_half_eq] at h
          exact integrable_of_integral_ne_zero (by dsimp only [μs]; rw [h]; positivity)
        have hmul := (h1d (p.1 ⬝ᵥ p.1) ha).mul_prod (h1d (p.2 ⬝ᵥ p.2) hb)
        have heq : (fun st : ℝ × ℝ ↦ |p.1 0 * p.2 0| *
            (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)))) =
            fun st ↦ |p.1 0 * p.2 0| *
              ((st.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.1 ⬝ᵥ p.1 * st.1))) *
               (st.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ⬝ᵥ p.2 * st.2)))) := by
          funext st; rw [neg_add, Real.exp_add]; ring
        rw [heq]
        exact hmul.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (by
        filter_upwards [hmem] with st hst
        have hs_nn : 0 ≤ st.1 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hst.1) _
        have ht_nn : 0 ≤ st.2 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hst.2) _
        positivity)]
      rw [integral_const_mul]
      have hsch := schwinger_inv_sqrt_mul ha hb
      have hint_val : ∫ st : ℝ × ℝ,
          st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)) ∂(μs.prod μs) =
          Real.pi / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        dsimp only [μs] at hsch ⊢
        field_simp [hpi] at hsch ⊢
        linarith
      rw [hint_val]
      apply ENNReal.ofReal_le_ofReal
      have hbd := abs_coord_mul_le_sqrt_mul_sqrt_fin3 p.1 p.2 0
      have hden_pos : 0 < Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2) := by positivity
      calc
        |p.1 0 * p.2 0| * (Real.pi / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) =
            Real.pi * (|p.1 0 * p.2 0| / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) := by
          ring
        _ ≤ Real.pi * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hbd) (le_of_lt Real.pi_pos)
        _ = Real.pi := mul_one _
    calc
      ∫⁻ p, ∫⁻ st, ‖G (p, st)‖ₑ ∂(μs.prod μs) ∂μ ≤
          ∫⁻ _p, ENNReal.ofReal Real.pi ∂μ := lintegral_mono_ae hle_pi
      _ = ENNReal.ofReal Real.pi := by simp [μ]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hrew_G :
      ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 0 * p.2 0) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2)) ∂μ =
      (1 / Real.pi) * ∫ q, G q ∂(μ.prod (μs.prod μs)) := by
    rw [MeasureTheory.integral_prod G hG_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [correlatedGaussianPi_fin3_ae_nonzero hρ_le] with p ⟨ha, hb⟩
    have hsch := schwinger_inv_sqrt_mul ha hb
    have hinner : ∫ st, G (p, st) ∂(μs.prod μs) =
        (p.1 0 * p.2 0) * ∫ st : ℝ × ℝ,
          st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)) ∂(μs.prod μs) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun st ↦ ?_)
      dsimp only [G]; ring
    rw [hinner]
    dsimp only [μs] at hsch ⊢
    linear_combination (p.1 0 * p.2 0) * hsch
  rw [hrew_G, MeasureTheory.integral_prod_symm G hG_int]
  -- Step 3: evaluate the inner integral over μ for each (s, t) ∈ (0, ∞)^2
  have hinner_mu : ∀ᵐ st ∂(μs.prod μs),
      ∫ p, G (p, st) ∂μ =
        ρ * (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
          (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ))) := by
    have hmem : ∀ᵐ st ∂(μs.prod μs), st ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with st ⟨hs, ht⟩
    rw [Set.mem_Ioi] at hs ht
    have hpull : ∫ p, G (p, st) ∂μ =
        st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
          ∫ p, p.1 0 * p.2 0 *
            Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2)) ∂μ := by
      rw [← integral_const_mul]
    rw [hpull]
    have hmeas_p : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        p.1 0 * p.2 0 * Real.exp (-(p.1 ⬝ᵥ p.1 * st.1 + p.2 ⬝ᵥ p.2 * st.2))) :=
      (((measurable_pi_apply (0 : Fin 3)).comp measurable_fst).mul
        ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd)).mul
        (Real.continuous_exp.measurable.comp
          ((((measurable_dotProduct_fin3 measurable_fst measurable_fst).mul measurable_const).add
            ((measurable_dotProduct_fin3 measurable_snd measurable_snd).mul measurable_const)).neg))
    dsimp only [μ]
    rw [correlatedGaussianPi_eq_map_pi,
      MeasureTheory.integral_map measurable_unzip_fin3.aemeasurable hmeas_p.aestronglyMeasurable]
    let fcoord : Fin 3 → (ℝ × ℝ) → ℝ := fun k x ↦
      if k = 0 then x.1 * x.2 * Real.exp (-(x.1 ^ 2 * st.1 + x.2 ^ 2 * st.2))
      else Real.exp (-(x.1 ^ 2 * st.1 + x.2 ^ 2 * st.2))
    have hprod_eq : (fun q : Fin 3 → ℝ × ℝ ↦
        (q 0).1 * (q 0).2 *
          Real.exp (-((fun k ↦ (q k).1) ⬝ᵥ (fun k ↦ (q k).1) * st.1 +
            (fun k ↦ (q k).2) ⬝ᵥ (fun k ↦ (q k).2) * st.2))) =
        fun q ↦ ∏ k : Fin 3, fcoord k (q k) := by
      funext q
      simp only [Fin.prod_univ_three, fcoord, ite_true,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false,
        dotProduct, Fin.sum_univ_three]
      simp only [mul_assoc, ← Real.exp_add]
      congr 2; congr 1; ring
    rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod fcoord]
    simp only [Fin.prod_univ_three, fcoord, ite_true,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    rw [integral_correlatedGaussian_mul_exp_quad hρ hs ht,
      integral_correlatedGaussian_exp_quad hρ hs ht]
    have h1mρ : 0 < 1 - ρ ^ 2 := by have := abs_lt.mp hρ; nlinarith
    have hD_pos : 0 < 1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2) := by positivity
    have hDpow :
        (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(3 / 2 : ℝ)) *
        (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)) *
        (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)) =
        (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
      congr 1; norm_num
    calc
      st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
          (ρ * (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(3 / 2 : ℝ)) *
            (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)) *
            (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ))) =
        ρ * (st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(3 / 2 : ℝ)) *
           (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)) *
           (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)))) := by
        ring
      _ = _ := by rw [hDpow]
  rw [integral_congr_ae hinner_mu, integral_const_mul]
  have hint_st : Integrable (fun st : ℝ × ℝ ↦
      st.1 ^ (-(1 / 2 : ℝ)) * st.2 ^ (-(1 / 2 : ℝ)) *
        (1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ)))
      (μs.prod μs) := by
    by_cases hρ0 : ρ = 0
    · have h1d : Integrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * (1 + 2 * s) ^ (-(5 / 2 : ℝ))) μs := by
        have hI : ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * (1 + 2 * s) ^ (-(5 / 2 : ℝ)) =
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / ((1 / 2 : ℝ) * (3 / 2 : ℝ))) := by
          rw [integral_Ioi_change_var_half]
          have hcongr : ∫ u in Ioo (0 : ℝ) 1,
              (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
                (1 + 2 * (u / (2 * (1 - u)))) ^ (-(5 / 2 : ℝ)) =
              ∫ u in Ioo (0 : ℝ) 1,
                (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u ^ ((0 : ℕ) - 1 / 2 : ℝ) * (1 - u)) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            have h1u : 0 < 1 - u := by linarith [hu.2]
            have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u
            have h12 : 1 + 2 * (u / (2 * (1 - u))) = (1 - u)⁻¹ := by
              field_simp [h1u_ne]; ring
            rw [h12, Real.inv_rpow (le_of_lt h1u), Real.rpow_neg (le_of_lt h1u),
              Real.rpow_neg (le_of_lt h1u), inv_inv]
            have hpow : (1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (5 / 2 : ℝ) = 1 - u := by
              rw [← Real.rpow_add h1u]; norm_num
            simp only [Nat.cast_zero, zero_sub]
            calc
              (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * ((1 - u) ^ (3 / 2 : ℝ))⁻¹ *
                  (1 - u) ^ (5 / 2 : ℝ) =
                (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) *
                  ((1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (5 / 2 : ℝ)) := by
                rw [Real.rpow_neg (le_of_lt h1u)]; ring
              _ = _ := by rw [hpow]; ring
          rw [hcongr, integral_const_mul, integral_Ioo_rpow_mul_one_sub 0]
          simp
        exact integrable_of_integral_ne_zero (by dsimp only [μs]; rw [hI]; positivity)
      have hmul := h1d.mul_prod h1d
      refine hmul.congr ?_
      have hmem : ∀ᵐ st ∂(μs.prod μs), st ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hmem] with st ⟨hs, ht⟩
      rw [Set.mem_Ioi] at hs ht
      rw [hρ0]
      have hfac : 1 + 2 * st.1 + 2 * st.2 + 4 * st.1 * st.2 * (1 - (0 : ℝ) ^ 2) =
          (1 + 2 * st.1) * (1 + 2 * st.2) := by ring
      rw [hfac, Real.mul_rpow (by linarith) (by linarith)]
      ring
    · have hsc := (hG_int.integral_prod_right.congr hinner_mu).const_mul ρ⁻¹
      refine hsc.congr (Filter.Eventually.of_forall fun st ↦ ?_)
      simp [inv_mul_cancel_left₀ hρ0]
  rw [MeasureTheory.integral_prod _ hint_st]
  dsimp only [μs]
  rw [schwinger_double_integral_eq_hyp2F1 hρ]
  ring

/-- Summability of the hypergeometric coefficients `hyp2F1HalfCoeff n` and exact evaluation
`₂F₁(1/2, 1/2; 5/2; 1) = 3 π / 8`. -/
theorem summable_hyp2F1HalfCoeff_and_tsum :
    Summable hyp2F1HalfCoeff ∧ ∑' n : ℕ, hyp2F1HalfCoeff n = 3 * Real.pi / 8 := by
  let ν : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
  let ρSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hρ_pos (k : ℕ) : 0 < ρSeq k := by
    dsimp only [ρSeq]
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hρ_lt (k : ℕ) : ρSeq k < 1 := by
    dsimp only [ρSeq]
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρ_abs (k : ℕ) : |ρSeq k| < 1 := by
    rw [abs_of_pos (hρ_pos k)]; exact hρ_lt k
  have hρ_tendsto : Tendsto ρSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun k ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [ρSeq, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let f : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun k q ↦
    let y : Fin 3 → ℝ := fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i
    (q.1 ⬝ᵥ y) / (Real.sqrt (q.1 ⬝ᵥ q.1) * Real.sqrt (y ⬝ᵥ y))
  have hφ_cont (k : ℕ) : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      (q.1, fun i : Fin 3 ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i)) :=
    continuous_fst.prodMk (continuous_pi fun i ↦
      (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
        (continuous_const.mul ((continuous_apply i).comp continuous_snd)))
  have hf_int_eq (k : ℕ) :
      ∫ q, f k q ∂(ν.prod ν) =
        (8 / (3 * Real.pi)) * ρSeq k * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρSeq k ^ 2) := by
    rw [← integral_correlatedGaussianPi_fin3_unit_inner_of_abs_lt_one (hρ_abs k),
      correlatedGaussianPi_eq_map,
      MeasureTheory.integral_map (hφ_cont k).measurable.aemeasurable
        measurable_unitInner_fin3.aestronglyMeasurable]
  have hf_bound (k : ℕ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ‖f k q‖ ≤ 1 := by
    dsimp only [f]
    set y : Fin 3 → ℝ := fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    by_cases hden : Real.sqrt (q.1 ⬝ᵥ q.1) * Real.sqrt (y ⬝ᵥ y) = 0
    · rw [hden, div_zero]; norm_num
    · have hpos : 0 < Real.sqrt (q.1 ⬝ᵥ q.1) * Real.sqrt (y ⬝ᵥ y) :=
        lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
      rw [div_le_one hpos]
      exact abs_dotProduct_le_sqrt_mul_sqrt_fin3 q.1 y
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) (ν.prod ν) :=
    (measurable_unitInner_fin3.comp (hφ_cont k).measurable).aestronglyMeasurable
  have hae_q1_pos : ∀ᵐ q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂(ν.prod ν), 0 < q.1 ⬝ᵥ q.1 := by
    have h0_g : gaussianReal 0 1 ({(0 : ℝ)} : Set ℝ) = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
    have h1 : ∀ᵐ x : Fin 3 → ℝ ∂ν, x 0 ≠ 0 := by
      rw [ae_iff]
      have hset : {x : Fin 3 → ℝ | ¬ x 0 ≠ 0} = (fun x : Fin 3 → ℝ ↦ x 0) ⁻¹' {0} := by
        ext x; simp
      rw [hset, ← Measure.map_apply (measurable_pi_apply (0 : Fin 3)) (measurableSet_singleton 0),
        Measure.pi_map_eval]
      simp [h0_g]
    have h2 : ∀ᵐ q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂(ν.prod ν), q.1 0 ≠ 0 :=
      (MeasureTheory.measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with q hq
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_pos_of_ne_zero hq, sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have hf_lim : ∀ᵐ q ∂(ν.prod ν), Tendsto (fun k ↦ f k q) atTop (𝓝 1) := by
    filter_upwards [hae_q1_pos] with q hq
    have hσ_lim : Tendsto (fun k ↦ Real.sqrt (1 - ρSeq k ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 1 - ρSeq k ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hρ_tendsto.pow 2)
      have h2 : Tendsto (fun k ↦ Real.sqrt (1 - ρSeq k ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h2
    have hy_lim (i : Fin 3) :
        Tendsto (fun k ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i)
          atTop (𝓝 (q.1 i)) := by
      simpa using (hρ_tendsto.mul_const (q.1 i)).add (hσ_lim.mul_const (q.2 i))
    have hnum_lim : Tendsto (fun k ↦
        q.1 ⬝ᵥ (fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i))
        atTop (𝓝 (q.1 ⬝ᵥ q.1)) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((tendsto_const_nhds.mul (hy_lim 0)).add (tendsto_const_nhds.mul (hy_lim 1))).add
        (tendsto_const_nhds.mul (hy_lim 2))
    have hden_y : Tendsto (fun k ↦
        (fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i) ⬝ᵥ
          (fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i))
        atTop (𝓝 (q.1 ⬝ᵥ q.1)) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hy_lim 0).mul (hy_lim 0)).add ((hy_lim 1).mul (hy_lim 1))).add
        ((hy_lim 2).mul (hy_lim 2))
    have hden_lim : Tendsto (fun k ↦ Real.sqrt (q.1 ⬝ᵥ q.1) *
        Real.sqrt ((fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i) ⬝ᵥ
          (fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i)))
        atTop (𝓝 (q.1 ⬝ᵥ q.1)) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (q.1 ⬝ᵥ q.1) *
          Real.sqrt ((fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i) ⬝ᵥ
            (fun i ↦ ρSeq k * q.1 i + Real.sqrt (1 - ρSeq k ^ 2) * q.2 i)))
          atTop (𝓝 (Real.sqrt (q.1 ⬝ᵥ q.1) * Real.sqrt (q.1 ⬝ᵥ q.1))) :=
        (tendsto_const_nhds (x := Real.sqrt (q.1 ⬝ᵥ q.1))).mul
          ((Real.continuous_sqrt.tendsto (q.1 ⬝ᵥ q.1)).comp hden_y)
      rwa [Real.mul_self_sqrt (le_of_lt hq)] at h1
    have hdiv : Tendsto (fun k ↦ f k q) atTop (𝓝 ((q.1 ⬝ᵥ q.1) / (q.1 ⬝ᵥ q.1))) :=
      hnum_lim.div hden_lim (ne_of_gt hq)
    rw [div_self (ne_of_gt hq)] at hdiv
    exact hdiv
  have hI_lim : Tendsto (fun k ↦
      (8 / (3 * Real.pi)) * ρSeq k * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρSeq k ^ 2)) atTop (𝓝 1) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hf_meas (integrable_const 1) (fun k ↦ Filter.Eventually.of_forall (hf_bound k)) hf_lim
    simp_rw [hf_int_eq] at h
    simpa [ν] using h
  have hpart_le (N : ℕ) : ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n ≤ 3 * Real.pi / 8 := by
    have hsum_k (k : ℕ) : Summable (fun n : ℕ ↦ hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n) := by
      have hgeom : Summable (fun n : ℕ ↦ (ρSeq k ^ 2) ^ n) :=
        summable_geometric_of_lt_one (sq_nonneg _) (by
          have := hρ_pos k; have := hρ_lt k; nlinarith)
      refine Summable.of_nonneg_of_le (fun n ↦ by
        have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity) (fun n ↦ ?_) hgeom
      have hc : hyp2F1HalfCoeff n ≤ 1 :=
        (hyp2F1HalfCoeff_anti (Nat.zero_le n)).trans_eq hyp2F1HalfCoeff_zero
      nlinarith [pow_nonneg (sq_nonneg (ρSeq k)) n]
    have hle_k (k : ℕ) :
        (8 / (3 * Real.pi)) * ρSeq k *
          (∑ n ∈ Finset.range N, hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n) ≤
        (8 / (3 * Real.pi)) * ρSeq k * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρSeq k ^ 2) := by
      rw [hyp2F1_half_eq_tsum]
      refine mul_le_mul_of_nonneg_left ?_ (by have := hρ_pos k; positivity)
      exact (hsum_k k).sum_le_tsum (Finset.range N) fun n _ ↦ by
        have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity
    have hsum_lim : Tendsto (fun k ↦ ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n)
        atTop (𝓝 (∑ n ∈ Finset.range N, hyp2F1HalfCoeff n)) := by
      clear hle_k
      induction N with
      | zero => simp
      | succ M ih =>
        simp_rw [Finset.sum_range_succ]
        have hterm : Tendsto (fun k ↦ hyp2F1HalfCoeff M * (ρSeq k ^ 2) ^ M)
            atTop (𝓝 (hyp2F1HalfCoeff M)) := by
          simpa using (tendsto_const_nhds (x := hyp2F1HalfCoeff M)).mul ((hρ_tendsto.pow 2).pow M)
        exact ih.add hterm
    have hlim_lhs : Tendsto (fun k ↦ (8 / (3 * Real.pi)) * ρSeq k *
          (∑ n ∈ Finset.range N, hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n))
        atTop (𝓝 ((8 / (3 * Real.pi)) * ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n)) := by
      simpa using (tendsto_const_nhds.mul hρ_tendsto).mul hsum_lim
    have hlim_le : (8 / (3 * Real.pi)) * ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n ≤ 1 :=
      le_of_tendsto_of_tendsto hlim_lhs hI_lim (Filter.Eventually.of_forall hle_k)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc
      ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n =
          (3 * Real.pi / 8) * ((8 / (3 * Real.pi)) * ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n) := by
        field_simp [ne_of_gt hpi]
      _ ≤ (3 * Real.pi / 8) * 1 := mul_le_mul_of_nonneg_left hlim_le (by positivity)
      _ = 3 * Real.pi / 8 := mul_one _
  have hsummable : Summable hyp2F1HalfCoeff :=
    summable_of_sum_range_le (fun n ↦ le_of_lt (hyp2F1HalfCoeff_pos n)) hpart_le
  have htsum_le : ∑' n : ℕ, hyp2F1HalfCoeff n ≤ 3 * Real.pi / 8 :=
    hsummable.tsum_le_of_sum_range_le hpart_le
  have htsum_ge : 3 * Real.pi / 8 ≤ ∑' n : ℕ, hyp2F1HalfCoeff n := by
    have hle_k (k : ℕ) :
        (8 / (3 * Real.pi)) * ρSeq k * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρSeq k ^ 2) ≤
        (8 / (3 * Real.pi)) * ∑' n : ℕ, hyp2F1HalfCoeff n := by
      rw [hyp2F1_half_eq_tsum]
      have hterm_le (n : ℕ) : hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n ≤ hyp2F1HalfCoeff n := by
        have h1 : (ρSeq k ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg _) (by
          have := hρ_pos k; have := hρ_lt k; nlinarith)
        have hc := le_of_lt (hyp2F1HalfCoeff_pos n)
        nlinarith
      have hsum_k : Summable (fun n : ℕ ↦ hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n) :=
        Summable.of_nonneg_of_le (fun n ↦ by have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity)
          hterm_le hsummable
      have hts := hsum_k.tsum_le_tsum hterm_le hsummable
      have hnn : 0 ≤ ∑' n : ℕ, hyp2F1HalfCoeff n :=
        tsum_nonneg fun n ↦ le_of_lt (hyp2F1HalfCoeff_pos n)
      have hρ_le1 : ρSeq k ≤ 1 := le_of_lt (hρ_lt k)
      have hρ_nn : 0 ≤ ρSeq k := le_of_lt (hρ_pos k)
      have h8 : 0 ≤ 8 / (3 * Real.pi) := by positivity
      calc
        (8 / (3 * Real.pi)) * ρSeq k * ∑' n : ℕ, hyp2F1HalfCoeff n * (ρSeq k ^ 2) ^ n ≤
            (8 / (3 * Real.pi)) * ρSeq k * ∑' n : ℕ, hyp2F1HalfCoeff n :=
          mul_le_mul_of_nonneg_left hts (mul_nonneg h8 hρ_nn)
        _ ≤ (8 / (3 * Real.pi)) * 1 * ∑' n : ℕ, hyp2F1HalfCoeff n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le1 h8) hnn
        _ = (8 / (3 * Real.pi)) * ∑' n : ℕ, hyp2F1HalfCoeff n := by rw [mul_one]
    have h1_le : 1 ≤ (8 / (3 * Real.pi)) * ∑' n : ℕ, hyp2F1HalfCoeff n :=
      le_of_tendsto hI_lim (Filter.Eventually.of_forall hle_k)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc
      3 * Real.pi / 8 = (3 * Real.pi / 8) * 1 := (mul_one _).symm
      _ ≤ (3 * Real.pi / 8) * ((8 / (3 * Real.pi)) * ∑' n : ℕ, hyp2F1HalfCoeff n) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = ∑' n : ℕ, hyp2F1HalfCoeff n := by field_simp [ne_of_gt hpi]
  exact ⟨hsummable, le_antisymm htsum_le htsum_ge⟩

theorem summable_hyp2F1HalfCoeff : Summable hyp2F1HalfCoeff :=
  summable_hyp2F1HalfCoeff_and_tsum.1

theorem hyp2F1_half_one : hyp2F1 (1 / 2) (1 / 2) (5 / 2) 1 = 3 * Real.pi / 8 := by
  rw [hyp2F1_half_eq_tsum]
  simpa using summable_hyp2F1HalfCoeff_and_tsum.2

theorem summable_hyp2F1_half {z : ℝ} (hz : |z| ≤ 1) :
    Summable (fun n : ℕ ↦ hyp2F1HalfCoeff n * z ^ n) := by
  refine Summable.of_norm_bounded summable_hyp2F1HalfCoeff fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hyp2F1HalfCoeff_pos n), abs_pow]
  have h1 : |z| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  nlinarith [hyp2F1HalfCoeff_pos n]

/-- **BOV12 Lemma 2.1 for `d = 3`** (`main.tex:355, 364`): for EVERY `|ρ| ≤ 1` and
`(X, Y) ~ correlatedGaussianPi (Fin 3) ρ`,
```
𝔼[(X · Y) / (‖X‖ ‖Y‖)] = (8 / (3 π)) * ρ * ₂F₁(1/2, 1/2; 5/2; ρ²).
``` -/
theorem integral_correlatedGaussianPi_fin3_unit_inner {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))
      ∂correlatedGaussianPi (Fin 3) ρ =
    (8 / (3 * Real.pi)) * ρ * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρ ^ 2) := by
  have hpos1 :
      ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))
        ∂correlatedGaussianPi (Fin 3) 1 = 1 := by
    rw [correlatedGaussianPi_one]
    let ν : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
    have hdiag_meas : Measurable (fun z : Fin 3 → ℝ ↦ (z, z)) := measurable_id.prodMk measurable_id
    rw [MeasureTheory.integral_map hdiag_meas.aemeasurable
      measurable_unitInner_fin3.aestronglyMeasurable]
    have hae : ∀ᵐ z : Fin 3 → ℝ ∂ν, 0 < z ⬝ᵥ z := by
      have h0_g : gaussianReal 0 1 ({(0 : ℝ)} : Set ℝ) = 0 :=
        (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
      have h0 : ∀ᵐ z : Fin 3 → ℝ ∂ν, z 0 ≠ 0 := by
        rw [ae_iff]
        have hset : {z : Fin 3 → ℝ | ¬ z 0 ≠ 0} = (fun z : Fin 3 → ℝ ↦ z 0) ⁻¹' {0} := by
          ext z; simp
        rw [hset, ← Measure.map_apply (measurable_pi_apply (0 : Fin 3))
          (measurableSet_singleton 0), Measure.pi_map_eval]
        simp [h0_g]
      filter_upwards [h0] with z hz
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (z 1), sq_nonneg (z 2)]
    have hcongr : ∫ z : Fin 3 → ℝ,
        (z ⬝ᵥ z) / (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z)) ∂ν =
        ∫ _z : Fin 3 → ℝ, (1 : ℝ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [Real.mul_self_sqrt (le_of_lt hz), div_self (ne_of_gt hz)]
    change ∫ z : Fin 3 → ℝ, (z ⬝ᵥ z) / (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z)) ∂ν = 1
    rw [hcongr]
    simp [ν]
  rcases eq_or_lt_of_le hρ with hbd | hlt
  · rcases eq_or_eq_neg_of_abs_eq hbd with rfl | rfl
    · rw [hpos1, one_pow, hyp2F1_half_one]
      field_simp [ne_of_gt Real.pi_pos]
    · have hneg1 : (8 / (3 * Real.pi)) * (-1) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) ((-1 : ℝ) ^ 2) =
          -1 := by
        rw [neg_one_sq, hyp2F1_half_one]
        field_simp [ne_of_gt Real.pi_pos]
      rw [hneg1]
      have hneg_snd_meas :
          Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (p.1, -p.2)) :=
        measurable_fst.prodMk measurable_snd.neg
      have hmap_neg : correlatedGaussianPi (Fin 3) (-1) =
          (correlatedGaussianPi (Fin 3) 1).map (fun p ↦ (p.1, -p.2)) := by
        rw [correlatedGaussianPi_eq_map_pi (ι := Fin 3) (-1 : ℝ),
          correlatedGaussianPi_eq_map_pi (ι := Fin 3) (1 : ℝ),
          Measure.map_map hneg_snd_meas measurable_unzip_fin3]
        have hpi_neg : (Measure.pi fun _ : Fin 3 ↦ correlatedGaussian (-1)) =
            (Measure.pi fun _ : Fin 3 ↦ correlatedGaussian 1).map
              (fun q k ↦ ((q k).1, -(q k).2)) := by
          have h := Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ correlatedGaussian 1)
            (f := fun _ (p : ℝ × ℝ) ↦ (p.1, -p.2))
            (fun _ ↦ (measurable_fst.prodMk measurable_snd.neg).aemeasurable)
          rw [h]
          congr 1; funext k
          exact (correlatedGaussian_map_neg_snd 1).symm
        have hcoord_neg_meas : Measurable (fun q : Fin 3 → ℝ × ℝ ↦
            fun k : Fin 3 ↦ ((q k).1, -(q k).2)) :=
          measurable_pi_iff.mpr fun k ↦
            (measurable_fst.comp (measurable_pi_apply k)).prodMk
              (measurable_snd.comp (measurable_pi_apply k)).neg
        rw [hpi_neg, Measure.map_map measurable_unzip_fin3 hcoord_neg_meas]
        rfl
      rw [hmap_neg, MeasureTheory.integral_map hneg_snd_meas.aemeasurable
        measurable_unitInner_fin3.aestronglyMeasurable]
      have hneg_fn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          (p.1 ⬝ᵥ (-p.2)) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt ((-p.2) ⬝ᵥ (-p.2)))) =
          fun p ↦ -((p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))) := by
        funext p
        rw [dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg, neg_div]
      rw [hneg_fn, integral_neg, hpos1]
  · exact integral_correlatedGaussianPi_fin3_unit_inner_of_abs_lt_one hlt

/-! ### Exact polynomial upper/lower bounds on `₂F₁(1/2, 1/2; 5/2; z)` -/

theorem hyp2F1_half_ge_sum_range {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n * z ^ n ≤ hyp2F1 (1 / 2) (1 / 2) (5 / 2) z := by
  rw [hyp2F1_half_eq_tsum]
  have hsum := summable_hyp2F1_half (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  exact hsum.sum_le_tsum (Finset.range N) fun n _ ↦ by
    have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity

theorem hyp2F1_half_le_sum_range_add_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    hyp2F1 (1 / 2) (1 / 2) (5 / 2) z ≤
      (∑ n ∈ Finset.range N, hyp2F1HalfCoeff n * z ^ n) +
        z ^ N * (3 * Real.pi / 8 - ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n) := by
  have hsum := summable_hyp2F1_half (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  rw [hyp2F1_half_eq_tsum, ← hsum.sum_add_tsum_nat_add N]
  have htail_one : ∑' k : ℕ, hyp2F1HalfCoeff (k + N) =
      3 * Real.pi / 8 - ∑ n ∈ Finset.range N, hyp2F1HalfCoeff n := by
    have hsplit := summable_hyp2F1HalfCoeff.sum_add_tsum_nat_add N
    linarith [summable_hyp2F1HalfCoeff_and_tsum.2]
  rw [← htail_one, ← tsum_mul_left]
  have hsum1 : Summable (fun k : ℕ ↦ hyp2F1HalfCoeff (k + N) * z ^ (k + N)) :=
    (summable_nat_add_iff N).mpr hsum
  have hsum2 : Summable (fun k : ℕ ↦ z ^ N * hyp2F1HalfCoeff (k + N)) :=
    ((summable_nat_add_iff N).mpr summable_hyp2F1HalfCoeff).mul_left (z ^ N)
  have htail_le : ∑' k : ℕ, hyp2F1HalfCoeff (k + N) * z ^ (k + N) ≤
      ∑' k : ℕ, z ^ N * hyp2F1HalfCoeff (k + N) := by
    refine hsum1.tsum_le_tsum (fun k ↦ ?_) hsum2
    rw [pow_add]
    have hzk : z ^ k ≤ 1 := pow_le_one₀ hz0 hz1
    have hc := le_of_lt (hyp2F1HalfCoeff_pos (k + N))
    have hzN : 0 ≤ z ^ N := pow_nonneg hz0 N
    calc
      hyp2F1HalfCoeff (k + N) * (z ^ k * z ^ N) =
          (hyp2F1HalfCoeff (k + N) * z ^ N) * z ^ k := by ring
      _ ≤ (hyp2F1HalfCoeff (k + N) * z ^ N) * 1 :=
        mul_le_mul_of_nonneg_left hzk (mul_nonneg hc hzN)
      _ = z ^ N * hyp2F1HalfCoeff (k + N) := by ring
  linarith

/-- Upper bound `₂F₁(1/2, 1/2; 5/2; -1) ≤ 261 / 280` (used to refute the missing square in
`main.tex:355` at `x = 1`). -/
theorem hyp2F1_half_neg_one_le :
    hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) ≤ 261 / 280 := by
  have hsum := summable_hyp2F1_half (z := -1) (by norm_num)
  rw [hyp2F1_half_eq_tsum, ← hsum.sum_add_tsum_nat_add 3]
  have hhead : ∑ n ∈ Finset.range 3, hyp2F1HalfCoeff n * (-1 : ℝ) ^ n = 261 / 280 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hyp2F1HalfCoeff_zero, hyp2F1HalfCoeff_one, hyp2F1HalfCoeff_two]
    norm_num
  have htail_le : ∑' k : ℕ, hyp2F1HalfCoeff (k + 3) * (-1 : ℝ) ^ (k + 3) ≤ 0 := by
    have hsum3 : Summable (fun k : ℕ ↦ hyp2F1HalfCoeff (k + 3) * (-1 : ℝ) ^ (k + 3)) :=
      (summable_nat_add_iff 3).mpr hsum
    have hpair (m : ℕ) :
        hyp2F1HalfCoeff (2 * m + 3) * (-1 : ℝ) ^ (2 * m + 3) +
        hyp2F1HalfCoeff (2 * m + 1 + 3) * (-1 : ℝ) ^ (2 * m + 1 + 3) ≤ 0 := by
      have h1 : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * m + 1 + 3) = 1 := by
        rw [show 2 * m + 1 + 3 = 2 * (m + 2) by ring, pow_mul]; norm_num
      rw [h1, h2]
      have hanti := hyp2F1HalfCoeff_anti (show 2 * m + 3 ≤ 2 * m + 1 + 3 by omega)
      linarith
    have hsum_even : ∀ M : ℕ,
        ∑ k ∈ Finset.range (2 * M), hyp2F1HalfCoeff (k + 3) * (-1 : ℝ) ^ (k + 3) ≤ 0 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
        have hp := hpair M
        linarith
    have hlim : Tendsto (fun M : ℕ ↦
        ∑ k ∈ Finset.range (2 * M), hyp2F1HalfCoeff (k + 3) * (-1 : ℝ) ^ (k + 3))
        atTop (𝓝 (∑' k : ℕ, hyp2F1HalfCoeff (k + 3) * (-1 : ℝ) ^ (k + 3))) :=
      hsum3.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
        (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hsum_even)
  linarith

end CorrelatedUnitInner

end Papers.arxiv_2209_02589
