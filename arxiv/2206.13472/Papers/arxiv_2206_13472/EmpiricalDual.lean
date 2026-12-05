module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio

/-!
# Empirical Entropic Optimal Transport and Canonical Dual Extensions

Finite-sample (`Fin n`) Sinkhorn fixed point, canonical extensions to `EuclideanSpace ℝ (Fin d)`,
joint measurability, optimality of the empirical Gibbs coupling, and the empirical half of
Proposition 2 (`prop:bded_dual`) from Rigollet–Stromme (arXiv:2206.13472).

## Main declarations

* Empirical measure: `empMeasure`, `isProbabilityMeasure_empMeasure`, `integral_empMeasure`,
  `lintegral_empMeasure`, `integrable_empMeasure`.
* Finite Sinkhorn fixed point: `empPotVecF`, `empPotVecG`, `measurable_empPotVecF`,
  `measurable_empPotVecG`, `sum_empPotVecG_eq_zero`, `empPotVec_row_avg_eq_one`,
  `empPotVec_col_avg_eq_one`, `eq_empPotVec_of_schroedinger`.
* Extensions & coupling: `empDualPotentialF`, `empDualPotentialG`, `empDensity`,
  `empBarycentricMap`, `empEntropicCost`, `empOptimalCoupling`, `empDensity_row_avg_eq_one`,
  `empOptimalCoupling_isCoupling`, `empOptimalCoupling_isOptimal`,
  `toReal_entropicTransportCost_empMeasure_eq`, `integral_empOptimalCoupling`.
* Proposition 2 (empirical): `abs_empPotVecF_le_one`, `abs_empPotVecG_le_one`,
  `neg_one_le_empDualPotentialF`, `empDualPotentialF_le_two`, `neg_one_le_empDualPotentialG`,
  `empDualPotentialG_le_two`, `exp_neg_five_eta_le_empDensity`, `empDensity_le_exp_five_eta`.

## Source correspondence

* `main.tex`: Sections 2.2–2.3 (eqs. (11)–(15)),
  Section 5.1 Proposition 2 (`prop:bded_dual`), Appendix B.1 (`subsec:bded_dual`).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_13472

variable {d n : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### Empirical measure on `ℝ^d` -/

/-- The empirical measure `(1 / n) ∑ i, δ_{x i}` of a finite sample in `ℝ^d`. -/
noncomputable def empMeasure (x : Fin n → ℝᵈ) : Measure ℝᵈ :=
  (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝᵈ)

/-- For `0 < n`, `empMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_empMeasure (hn : 0 < n) (x : Fin n → ℝᵈ) :
    IsProbabilityMeasure (empMeasure x) :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure x

/-- Integrating any function against `empMeasure x` is averaging over the sample. -/
theorem integral_empMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (x : Fin n → ℝᵈ) (f : ℝᵈ → F) :
    ∫ u, f u ∂empMeasure x = (n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) := by
  simpa [empMeasure] using
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass (x := x) f

/-- The Lebesgue integral of a measurable function against `empMeasure x` is the sample average. -/
theorem lintegral_empMeasure (x : Fin n → ℝᵈ) {f : ℝᵈ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂empMeasure x = (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, f (x i) := by
  simpa [empMeasure] using TauCeti.Probability.lintegral_empiricalFiniteMeasure (x := x) hf

/-- Every function on `ℝ^d` is integrable against `empMeasure x`. -/
theorem integrable_empMeasure {F : Type*} [NormedAddCommGroup F] (x : Fin n → ℝᵈ)
    (f : ℝᵈ → F) : Integrable f (empMeasure x) := by
  rw [empMeasure, TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  have : Nonempty (Fin n) := ⟨i⟩
  exact (integrable_dirac (by simp)).smul_measure (by simp [(Fin.pos i).ne'])

/-! ### Finite `Fin n` Sinkhorn iteration and fixed point -/

private noncomputable def finStepA (η : ℝ) (x y : Fin n → ℝᵈ) (β : Fin n → ℝ) (i : Fin n) : ℝ :=
  -Real.log ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 + β j))

private noncomputable def finNormSweep (η : ℝ) (x y : Fin n → ℝᵈ) (β : Fin n → ℝ) (j : Fin n) :
    ℝ := finStepA η y x (finStepA η x y β) j -
      (n : ℝ)⁻¹ * ∑ l : Fin n, finStepA η y x (finStepA η x y β) l

private theorem avg_mul_exp (a : ℝ) (f : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (a + f j) =
      Real.exp a * ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (f j)) := by
  simp_rw [Real.exp_add, ← Finset.mul_sum]; ring

private theorem avg_exp_pos (hn : 0 < n) (η : ℝ) (y : Fin n → ℝᵈ) (β : Fin n → ℝ) (u : ℝᵈ) :
    0 < (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - y j‖ ^ 2 + β j) :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))

private theorem le_double_sum_abs (f : Fin n → Fin n → ℝ) (i j : Fin n) :
    |f i j| ≤ ∑ a : Fin n, ∑ b : Fin n, |f a b| :=
  (Finset.single_le_sum (f := fun b ↦ |f i b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, |f a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

private theorem sum_finNormSweep (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) (β : Fin n → ℝ) :
    ∑ j : Fin n, finNormSweep η x y β j = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [finNormSweep, Finset.sum_sub_distrib, nsmul_eq_mul]; field_simp [hn0]; ring

private theorem finStepA_osc_contract (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) {M ω : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i j, |-η * ‖x i - y j‖ ^ 2| ≤ M) {u v : Fin n → ℝ}
    (hω : ∀ j₁ j₂, (u j₁ - v j₁) - (u j₂ - v j₂) ≤ ω) (i₁ i₂ : Fin n) :
    (finStepA η x y u i₁ - finStepA η x y v i₁) -
      (finStepA η x y u i₂ - finStepA η x y v i₂) ≤ (1 - Real.exp (-(4 * M))) * ω := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  set m := Finset.univ.inf' hne (fun j ↦ u j - v j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ u j - v j)
  have hlo : ∀ j, m ≤ u j - v j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  have hhi : ∀ j, u j - v j ≤ m + ω := fun j ↦ by linarith [hω j j₀, hj₀]
  set K : Fin n → Fin n → ℝ := fun a b ↦ -η * ‖x a - y b‖ ^ 2
  have hKd : ∀ a b j, -(2 * M) ≤ K a j - K b j := fun a b j ↦ by
    linarith [(abs_le.mp (hM a j)).1, (abs_le.mp (hM b j)).2]
  have hle : ∀ {c : ℝ} {f g : Fin n → ℝ}, (∀ j, c + f j ≤ g j) →
      Real.exp c * ((n : ℝ)⁻¹ * ∑ j, Real.exp (f j)) ≤ (n : ℝ)⁻¹ * ∑ j, Real.exp (g j) :=
    fun h ↦ avg_mul_exp _ _ ▸
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (h j)) hn0
  have hrew : ∀ i, ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i j + u j)) -
      Real.exp m * ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i j + v j)) =
      (n : ℝ)⁻¹ * ∑ j, Real.exp (K i j) * (Real.exp (u j) - Real.exp (m + v j)) := fun i ↦ by
    rw [← avg_mul_exp m, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Real.exp_add]; ring
  have hBA : Real.exp (-(2 * M)) * (((n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + u j)) -
      Real.exp m * ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + v j))) ≤
      ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i₁ j + u j)) -
      Real.exp m * ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i₁ j + v j)) := by
    rw [hrew i₂, hrew i₁, mul_left_comm (Real.exp (-(2 * M))), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hn0
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hKd i₁ i₂ j]))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hlo j])))
  have hA₁hi : (n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + u j) ≤
      Real.exp (m + ω) * ((n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + v j)) := by
    rw [← avg_mul_exp]; exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (by linarith [hhi j])) hn0
  set A₁ := (n : ℝ)⁻¹ * ∑ j, Real.exp (K i₁ j + u j)
  set B₁ := (n : ℝ)⁻¹ * ∑ j, Real.exp (K i₁ j + v j)
  set A₂ := (n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + u j)
  set B₂ := (n : ℝ)⁻¹ * ∑ j, Real.exp (K i₂ j + v j)
  have hA₁ : 0 < A₁ := avg_exp_pos hn η y u (x i₁)
  have hB₁ : 0 < B₁ := avg_exp_pos hn η y v (x i₁)
  have hA₂ : 0 < A₂ := avg_exp_pos hn η y u (x i₂)
  have hB₂ : 0 < B₂ := avg_exp_pos hn η y v (x i₂)
  have hA₂_lo : Real.exp m * B₂ ≤ A₂ := hle fun j ↦ by linarith [hlo j]
  have hB₁_hi : B₁ ≤ Real.exp (2 * M) * B₂ := by
    have h := hle (c := -(2 * M)) (f := fun j ↦ K i₁ j + v j) (g := fun j ↦ K i₂ j + v j)
      fun j ↦ by linarith [hKd i₂ i₁ j]
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * M)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  set q := Real.exp (-(4 * M))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hr₁_ge : (1 - q) * Real.exp m + q * (A₂ / B₂) ≤ A₁ / B₁ := by
    have hdiff : 0 ≤ A₂ - Real.exp m * B₂ := sub_nonneg.mpr hA₂_lo
    have hq_eq : q = Real.exp (-(2 * M)) * Real.exp (-(2 * M)) := by
      dsimp only [q]
      rw [← Real.exp_add]; congr 1; ring
    have h2 : q * (A₂ - Real.exp m * B₂) / B₂ ≤ (A₁ - Real.exp m * B₁) / B₁ := by
      calc q * (A₂ - Real.exp m * B₂) / B₂
          = Real.exp (-(2 * M)) * (A₂ - Real.exp m * B₂) * (Real.exp (-(2 * M)) / B₂) := by
            rw [hq_eq]; ring
        _ ≤ (A₁ - Real.exp m * B₁) * (Real.exp (-(2 * M)) / B₂) :=
            mul_le_mul_of_nonneg_right hBA (by positivity)
        _ ≤ (A₁ - Real.exp m * B₁) * (1 / B₁) := by
            have hA₁_sub : 0 ≤ A₁ - Real.exp m * B₁ :=
              le_trans (mul_nonneg (Real.exp_pos _).le hdiff) hBA
            refine mul_le_mul_of_nonneg_left ?_ hA₁_sub
            rw [div_le_div_iff₀ hB₂ hB₁, one_mul, mul_comm, Real.exp_neg]
            calc B₁ * (Real.exp (2 * M))⁻¹ ≤ (Real.exp (2 * M) * B₂) * (Real.exp (2 * M))⁻¹ :=
                  mul_le_mul_of_nonneg_right hB₁_hi (by positivity)
              _ = B₂ := by rw [mul_right_comm, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
        _ = (A₁ - Real.exp m * B₁) / B₁ := by ring
    rw [mul_div_assoc, sub_div, mul_sub, mul_div_cancel_right₀ _ hB₂.ne',
      sub_div, mul_div_cancel_right₀ _ hB₁.ne'] at h2
    linarith
  have hlog_le : (1 - q) * m + q * Real.log (A₂ / B₂) ≤ Real.log (A₁ / B₁) := by
    have hconv := convexOn_exp.2 (Set.mem_univ m) (Set.mem_univ (Real.log (A₂ / B₂)))
      h1mq hq0 (by ring)
    simp only [smul_eq_mul, Real.exp_log (div_pos hA₂ hB₂)] at hconv
    exact (Real.log_exp _).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) (hconv.trans hr₁_ge))
  have hlog_hi : Real.log (A₂ / B₂) ≤ m + ω :=
    (Real.log_le_log (div_pos hA₂ hB₂) ((div_le_iff₀ hB₂).mpr hA₁hi)).trans_eq (Real.log_exp _)
  have hbr : Real.log A₂ - Real.log B₂ - (Real.log A₁ - Real.log B₁) ≤ (1 - q) * ω := by
    rw [← Real.log_div hA₂.ne' hB₂.ne', ← Real.log_div hA₁.ne' hB₁.ne']
    have h1 : Real.log (A₂ / B₂) - Real.log (A₁ / B₁) ≤ (1 - q) * (Real.log (A₂ / B₂) - m) := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) h1mq)
  simp only [finStepA]; linarith

private theorem finNormSweep_osc_contract (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) {M ω : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i j, |-η * ‖x i - y j‖ ^ 2| ≤ M) {u v : Fin n → ℝ}
    (hω : ∀ j₁ j₂, (u j₁ - v j₁) - (u j₂ - v j₂) ≤ ω) (j₁ j₂ : Fin n) :
    (finNormSweep η x y u j₁ - finNormSweep η x y v j₁) -
      (finNormSweep η x y u j₂ - finNormSweep η x y v j₂) ≤ (1 - Real.exp (-(4 * M))) * ω := by
  have hM' : ∀ j i, |-η * ‖y j - x i‖ ^ 2| ≤ M := fun j i ↦ by rw [norm_sub_rev]; exact hM i j
  have hstepB := finStepA_osc_contract hn η y x hM0 hM'
    (finStepA_osc_contract hn η x y hM0 hM hω) j₁ j₂
  have hq0 : 0 ≤ 1 - Real.exp (-(4 * M)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hq1 : 1 - Real.exp (-(4 * M)) ≤ 1 := by linarith [Real.exp_pos (-(4 * M))]
  have hle := hstepB.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith [hω j₁ j₁]) hq1) hq0)
  simp only [finNormSweep]; linarith

private theorem tendsto_finNormSweep_iterate (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) :
    ∃ β : Fin n → ℝ, Tendsto (fun k ↦ (finNormSweep η x y)^[k] 0) atTop (𝓝 β) := by
  set M := ∑ i : Fin n, ∑ j : Fin n, |-η * ‖x i - y j‖ ^ 2|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set q := 1 - Real.exp (-(4 * M))
  have hq0 : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hq1 : q < 1 := by linarith [Real.exp_pos (-(4 * M))]
  set χ : ℕ → Fin n → ℝ := fun k ↦ (finNormSweep η x y)^[k] 0
  set ω₀ := ∑ j₁ : Fin n, ∑ j₂ : Fin n, |(χ 1 j₁ - χ 0 j₁) - (χ 1 j₂ - χ 0 j₂)|
  have hosc : ∀ k j₁ j₂, (χ (k + 1) j₁ - χ k j₁) - (χ (k + 1) j₂ - χ k j₂) ≤ q ^ k * ω₀ := by
    intro k; induction k with
    | zero =>
      intro j₁ j₂; rw [pow_zero, one_mul]
      exact (le_abs_self _).trans
        (le_double_sum_abs (fun a b ↦ (χ 1 a - χ 0 a) - (χ 1 b - χ 0 b)) j₁ j₂)
    | succ k ih =>
      intro j₁ j₂; have h1 := finNormSweep_osc_contract hn η x y hM0
        (le_double_sum_abs fun i j ↦ -η * ‖x i - y j‖ ^ 2) ih j₁ j₂
      have hs : ∀ m, finNormSweep η x y (χ m) = χ (m + 1) := fun m ↦
        (Function.iterate_succ_apply' (finNormSweep η x y) m 0).symm
      rw [hs (k + 1), hs k] at h1; rw [pow_succ', mul_assoc]; exact h1
  have hsum0 : ∀ k, ∑ j : Fin n, χ k j = 0
    | 0 => by simp [χ]
    | k + 1 => by simp_rw [χ, Function.iterate_succ_apply']; exact sum_finNormSweep hn η x y _
  have hdist : ∀ k, dist (χ k) (χ (k + 1)) ≤ ω₀ * q ^ k := fun k ↦ by
    have hω₀ : 0 ≤ ω₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [dist_pi_le_iff (mul_nonneg hω₀ (pow_nonneg hq0 k))]
    intro j₁; rw [Real.dist_eq, abs_sub_comm]
    have hmean : (n : ℝ) * (χ (k + 1) j₁ - χ k j₁) =
        ∑ j₂ : Fin n, ((χ (k + 1) j₁ - χ k j₁) - (χ (k + 1) j₂ - χ k j₂)) := by
      simp [Finset.sum_sub_distrib, nsmul_eq_mul, hsum0]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlo : -(n : ℝ) * (q ^ k * ω₀) ≤ (n : ℝ) * (χ (k + 1) j₁ - χ k j₁) := by
      rw [hmean]; calc -(n : ℝ) * (q ^ k * ω₀) = ∑ _ : Fin n, -(q ^ k * ω₀) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j₂ _ ↦ by linarith [hosc k j₂ j₁]
    have hhi : (n : ℝ) * (χ (k + 1) j₁ - χ k j₁) ≤ (n : ℝ) * (q ^ k * ω₀) := by
      rw [hmean]; calc _ ≤ ∑ _ : Fin n, (q ^ k * ω₀) := Finset.sum_le_sum fun j₂ _ ↦ hosc k j₁ j₂
        _ = (n : ℝ) * (q ^ k * ω₀) := by simp
    rw [abs_le]; constructor <;> nlinarith
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q ω₀ hq1 hdist)

private theorem continuous_finStepA (hn : 0 < n) (η : ℝ) {α : Type*} [TopologicalSpace α]
    {x y : α → Fin n → ℝᵈ} {β : α → Fin n → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hβ : Continuous β) :
    Continuous (fun a ↦ finStepA η (x a) (y a) (β a)) := by
  refine continuous_pi fun i ↦ (Continuous.log ?_
    (fun a ↦ (avg_exp_pos hn η (y a) (β a) (x a i)).ne')).neg
  refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp ?_)
  have hxi := (continuous_apply i).comp hx; have hyj := (continuous_apply j).comp hy
  have hβj := (continuous_apply j).comp hβ; fun_prop

private theorem continuous_finNormSweep (hn : 0 < n) (η : ℝ) {α : Type*} [TopologicalSpace α]
    {x y : α → Fin n → ℝᵈ} {β : α → Fin n → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hβ : Continuous β) :
    Continuous (fun a ↦ finNormSweep η (x a) (y a) (β a)) := by
  have hB := continuous_finStepA hn η hy hx (continuous_finStepA hn η hx hy hβ)
  refine continuous_pi fun j ↦ ((continuous_apply j).comp hB).sub
    (continuous_const.mul (continuous_finsetSum _ fun l _ ↦ (continuous_apply l).comp hB))

private theorem continuous_finNormSweep_iterate (hn : 0 < n) (η : ℝ) : ∀ k : ℕ,
    Continuous (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ (finNormSweep η p.1 p.2)^[k] 0)
  | 0 => continuous_const
  | k + 1 => by
      simp_rw [Function.iterate_succ_apply']
      exact continuous_finNormSweep hn η continuous_fst continuous_snd
        (continuous_finNormSweep_iterate hn η k)

/-- The second finite empirical Schrödinger potential vector `g_n` on `Fin n`, normalized to
have zero sum `∑ j, empPotVecG η x y j = 0`. -/
noncomputable def empPotVecG (η : ℝ) (x y : Fin n → ℝᵈ) : Fin n → ℝ :=
  fun j ↦ η⁻¹ * limUnder atTop (fun k ↦ (finNormSweep η x y)^[k] 0 j)

/-- The first finite empirical Schrödinger potential vector `f_n` on `Fin n`. -/
noncomputable def empPotVecF (η : ℝ) (x y : Fin n → ℝᵈ) : Fin n → ℝ :=
  fun i ↦ η⁻¹ * finStepA η x y (fun j ↦ η * empPotVecG η x y j) i

private theorem tendsto_finNormSweep_empPotVecG (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) :
    Tendsto (fun k ↦ (finNormSweep η x y)^[k] 0) atTop
      (𝓝 (fun j ↦ limUnder atTop (fun k ↦ (finNormSweep η x y)^[k] 0 j))) := by
  obtain ⟨β, hβ⟩ := tendsto_finNormSweep_iterate hn η x y
  rwa [show β = _ from funext fun j ↦ (((continuous_apply j).tendsto β).comp hβ).limUnder_eq.symm]
    at hβ

/-- The finite potential vector `empPotVecG` is measurable in `(x, y)`. -/
theorem measurable_empPotVecG (η : ℝ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empPotVecG η p.1 p.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Measurable.of_eval fun j ↦ Fin.elim0 j
  · have hlim := measurable_of_tendsto_metrizable
      (fun k ↦ (continuous_finNormSweep_iterate (d := d) hn η k).measurable)
      (tendsto_pi_nhds.mpr fun p ↦ tendsto_finNormSweep_empPotVecG hn η p.1 p.2)
    exact Measurable.of_eval fun j ↦ measurable_const.mul ((measurable_pi_apply j).comp hlim)

private theorem measurable_logSumExp_ext {α : Type*} [MeasurableSpace α] (η : ℝ)
    {pts : α → Fin n → ℝᵈ} {pot : α → Fin n → ℝ} {eval : α → ℝᵈ}
    (hpts : Measurable pts) (hpot : Measurable pot) (heval : Measurable eval) :
    Measurable (fun a ↦ -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.exp (-η * ‖eval a - pts a j‖ ^ 2 + η * pot a j))) := by
  refine measurable_const.mul (Real.measurable_log.comp (measurable_const.mul ?_))
  refine Finset.measurable_sum _ fun j _ ↦ Real.measurable_exp.comp ?_
  have hpj := (measurable_pi_apply j).comp hpts; have hqj := (measurable_pi_apply j).comp hpot
  fun_prop

/-- The finite potential vector `empPotVecF` is measurable in `(x, y)`. -/
theorem measurable_empPotVecF (η : ℝ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empPotVecF η p.1 p.2) := by
  have hG := measurable_empPotVecG (d := d) (n := n) η
  refine Measurable.of_eval fun i ↦ ?_
  have h := measurable_logSumExp_ext η measurable_snd hG
    ((measurable_pi_apply i).comp measurable_fst)
  convert h using 1; funext p; simp only [empPotVecF, finStepA, one_div, Function.comp_apply]; ring

/-- Normalization equation: the second empirical potential vector has zero sum. -/
theorem sum_empPotVecG_eq_zero (hn : 0 < n) (η : ℝ) (x y : Fin n → ℝᵈ) :
    ∑ j : Fin n, empPotVecG η x y j = 0 := by
  have hsum : Tendsto (fun k ↦ ∑ j : Fin n, (finNormSweep η x y)^[k] 0 j) atTop
      (𝓝 (∑ j : Fin n, limUnder atTop (fun k ↦ (finNormSweep η x y)^[k] 0 j))) :=
    tendsto_finsetSum _ fun j _ ↦
      ((continuous_apply j).tendsto _).comp (tendsto_finNormSweep_empPotVecG hn η x y)
  have hzero : ∀ k, ∑ j : Fin n, (finNormSweep η x y)^[k] 0 j = 0
    | 0 => by simp
    | k + 1 => by simp_rw [Function.iterate_succ_apply']; exact sum_finNormSweep hn η x y _
  simp_rw [hzero] at hsum
  simp only [empPotVecG, ← Finset.mul_sum, tendsto_nhds_unique hsum tendsto_const_nhds, mul_zero]

/-- Row-sum Schrödinger equation for `(empPotVecF, empPotVecG)`. -/
theorem empPotVec_row_avg_eq_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    (i : Fin n) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 +
      η * empPotVecF η x y i + η * empPotVecG η x y j) = 1 := by
  set S := (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * empPotVecG η x y j)
  have hS : 0 < S := avg_exp_pos hn η y (fun j ↦ η * empPotVecG η x y j) (x i)
  have hf : η * empPotVecF η x y i = -Real.log S := by
    simp only [empPotVecF, finStepA, S]; field_simp [hη.ne']
  have hsplit : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 +
      η * empPotVecF η x y i + η * empPotVecG η x y j) = Real.exp (η * empPotVecF η x y i) * S := by
    rw [← avg_mul_exp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  rw [hsplit, hf, Real.exp_neg, Real.exp_log hS, inv_mul_cancel₀ hS.ne']

/-- Column-sum Schrödinger equation for `(empPotVecF, empPotVecG)`. -/
theorem empPotVec_col_avg_eq_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    (j : Fin n) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 +
      η * empPotVecF η x y i + η * empPotVecG η x y j) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set β : Fin n → ℝ := fun l ↦ limUnder atTop (fun k ↦ (finNormSweep η x y)^[k] 0 l)
  have ht := tendsto_finNormSweep_empPotVecG hn η x y
  have hfix : finNormSweep η x y β = β := tendsto_nhds_unique
    (((continuous_finNormSweep hn η continuous_const continuous_const continuous_id).tendsto β
      ).comp ht) ((ht.comp (tendsto_add_atTop_nat 1)).congr fun k ↦
      Function.iterate_succ_apply' (finNormSweep η x y) k 0)
  have hβG : ∀ l, η * empPotVecG η x y l = β l := fun l ↦ by
    simp [empPotVecG, β, mul_inv_cancel_left₀ hη.ne']
  have hαF : ∀ i, η * empPotVecF η x y i = finStepA η x y β i := fun i ↦ by
    simp [empPotVecF, hβG, mul_inv_cancel_left₀ hη.ne']
  set c := (n : ℝ)⁻¹ * ∑ l : Fin n, finStepA η y x (finStepA η x y β) l
  set p : Fin n → Fin n → ℝ := fun i l ↦
    Real.exp (-η * ‖x i - y l‖ ^ 2 + η * empPotVecF η x y i + η * empPotVecG η x y l)
  have hcol_c : ∀ l : Fin n, (n : ℝ)⁻¹ * ∑ i : Fin n, p i l = Real.exp (-c) := fun l ↦ by
    set T := (n : ℝ)⁻¹ * ∑ i, Real.exp (-η * ‖y l - x i‖ ^ 2 + finStepA η x y β i)
    have hT : 0 < T := avg_exp_pos hn η x (finStepA η x y β) (y l)
    have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n, p i l = Real.exp (β l) * T := by
      rw [← avg_mul_exp]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [p]; rw [hαF i, hβG l, norm_sub_rev]; congr 1; ring
    have hβl : β l = -Real.log T - c := by
      simpa [finNormSweep, finStepA, T, c] using (congr_fun hfix l).symm
    rw [hsplit, hβl, Real.exp_sub, Real.exp_neg, Real.exp_log hT, div_eq_mul_inv,
      mul_assoc, mul_left_comm T⁻¹, inv_mul_cancel₀ hT.ne', mul_one, Real.exp_neg]
  change (n : ℝ)⁻¹ * ∑ i : Fin n, p i j = 1
  calc (n : ℝ)⁻¹ * ∑ i, p i j = Real.exp (-c) := hcol_c j
    _ = (n : ℝ)⁻¹ * ∑ l, (n : ℝ)⁻¹ * ∑ i, p i l := by
          simp [hcol_c, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0]
    _ = (n : ℝ)⁻¹ * ∑ i, (n : ℝ)⁻¹ * ∑ l, p i l := by
          simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
    _ = 1 := by simp only [p, empPotVec_row_avg_eq_one hn hη x y, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]

/-- Uniqueness of the finite Schrödinger potentials solving the row/column marginal equations
and the zero-sum normalization on `g`. -/
theorem eq_empPotVec_of_schroedinger (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    {a b : Fin n → ℝ}
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.exp (-η * ‖x i - y j‖ ^ 2 + η * a i + η * b j) = 1)
    (hcol : ∀ j : Fin n, (n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.exp (-η * ‖x i - y j‖ ^ 2 + η * a i + η * b j) = 1)
    (hsum : ∑ j : Fin n, b j = 0) :
    a = empPotVecF η x y ∧ b = empPotVecG η x y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set f₀ := empPotVecF η x y; set g₀ := empPotVecG η x y
  set p : Fin n → Fin n → ℝ := fun i j ↦
    Real.exp (-η * ‖x i - y j‖ ^ 2 + η * f₀ i + η * g₀ j)
  have hp_row : ∀ i, (n : ℝ)⁻¹ * ∑ j, p i j = 1 := empPotVec_row_avg_eq_one hn hη x y
  have hp_col : ∀ j, (n : ℝ)⁻¹ * ∑ i, p i j = 1 := empPotVec_col_avg_eq_one hn hη x y
  have hrew : ∀ i j, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * a i + η * b j) =
      p i j * Real.exp (η * ((a i - f₀ i) + (b j - g₀ j))) := fun i j ↦ by
    simp only [p, ← Real.exp_add]; congr 1; ring
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i ↦ a i - f₀ i) hne
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ (fun j ↦ b j - g₀ j) hne
  set m := a i₁ - f₀ i₁; set M := b j₁ - g₀ j₁
  have hmM_le : m + M ≤ 0 := by
    have h1 : Real.exp (η * (m + M)) ≤ 1 := by
      rw [← hcol j₁]
      calc Real.exp (η * (m + M))
          = (n : ℝ)⁻¹ * ∑ i, p i j₁ * Real.exp (η * (m + M)) := by
              rw [← Finset.sum_mul, ← mul_assoc, hp_col j₁, one_mul]
        _ ≤ (n : ℝ)⁻¹ * ∑ i, p i j₁ * Real.exp (η * ((a i - f₀ i) + M)) := by
              gcongr with i _; exact hi₁ i (Finset.mem_univ i)
        _ = _ := by congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hrew i j₁).symm
    have := Real.exp_le_one_iff.mp h1; nlinarith
  have hmM_ge : 0 ≤ m + M := by
    have h1 : 1 ≤ Real.exp (η * (m + M)) := by
      rw [← hrow i₁]
      calc _ = (n : ℝ)⁻¹ * ∑ j, p i₁ j * Real.exp (η * (m + (b j - g₀ j))) := by
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ hrew i₁ j
        _ ≤ (n : ℝ)⁻¹ * ∑ j, p i₁ j * Real.exp (η * (m + M)) := by
              gcongr with j _; exact hj₁ j (Finset.mem_univ j)
        _ = Real.exp (η * (m + M)) := by rw [← Finset.sum_mul, ← mul_assoc, hp_row i₁, one_mul]
    have := Real.one_le_exp_iff.mp h1; nlinarith
  have hmM : m + M = 0 := le_antisymm hmM_le hmM_ge
  have hdiff0 : ∑ j : Fin n, p i₁ j * (1 - Real.exp (η * (m + (b j - g₀ j)))) = 0 := by
    have hA : ∑ j, p i₁ j = (n : ℝ) := by have := hp_row i₁; field_simp [hn0] at this; linarith
    have hB : ∑ j, p i₁ j * Real.exp (η * (m + (b j - g₀ j))) = (n : ℝ) := by
      have := hrow i₁; simp_rw [hrew] at this; field_simp [hn0] at this; linarith
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hA, hB, sub_self]
  have hb_const : ∀ j : Fin n, b j - g₀ j = M := fun j ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        have := hj₁ l (Finset.mem_univ l); nlinarith [hmM])))).mp hdiff0 j (Finset.mem_univ j)
    have h1 : Real.exp (η * (m + (b j - g₀ j))) = 1 :=
      (mul_eq_zero.mp h0).elim (fun h ↦ absurd h (Real.exp_pos _).ne') (fun h ↦ by linarith)
    exact (mul_eq_zero.mp (Real.exp_injective (h1.trans Real.exp_zero.symm))).elim
      (fun h ↦ absurd h hη.ne') (fun h ↦ by linarith)
  have hM0 : M = 0 := (mul_eq_zero.mp (by
    simpa [hb_const, nsmul_eq_mul] using show ∑ j, (b j - g₀ j) = 0 by
      rw [Finset.sum_sub_distrib, hsum, sum_empPotVecG_eq_zero hn η x y, sub_self]
    )).resolve_left hn0
  have hb : b = g₀ := by ext j; linarith [hb_const j, hM0]
  refine ⟨funext fun i ↦ ?_, hb⟩
  set S := (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * g₀ j)
  have hfac : ∀ u : ℝ, (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * u + η * g₀ j) =
      Real.exp (η * u) * S := fun u ↦ by
    rw [← avg_mul_exp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  have ha1 : Real.exp (η * a i) * S = Real.exp (η * f₀ i) * S := by
    rw [← hfac, ← hfac, hp_row i, ← hb, hrow i]
  exact mul_left_cancel₀ hη.ne' (Real.exp_injective (mul_right_cancel₀
    (avg_exp_pos hn η y (fun j ↦ η * g₀ j) (x i)).ne' ha1))

/-! ### Canonical extensions, density, barycentric map, and optimal coupling -/

/-- Canonical extension of the first empirical dual potential to all `u ∈ ℝ^d` (eq. (12)). -/
noncomputable def empDualPotentialF (η : ℝ) (x y : Fin n → ℝᵈ) (u : ℝᵈ) : ℝ :=
  -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - y j‖ ^ 2 + η * empPotVecG η x y j))

/-- Canonical extension of the second empirical dual potential to all `v ∈ ℝ^d` (eq. (13)). -/
noncomputable def empDualPotentialG (η : ℝ) (x y : Fin n → ℝᵈ) (v : ℝᵈ) : ℝ :=
  -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ i, Real.exp (-η * ‖x i - v‖ ^ 2 + η * empPotVecF η x y i))

/-- The empirical Gibbs density `p_n(u, v) = exp (-η (‖u - v‖² - f_n(u) - g_n(v)))`. -/
noncomputable def empDensity (η : ℝ) (x y : Fin n → ℝᵈ) (u v : ℝᵈ) : ℝ :=
  Real.exp (-η * (‖u - v‖ ^ 2 - empDualPotentialF η x y u - empDualPotentialG η x y v))

/-- The empirical entropic barycentric map `b_n(u) = (1 / n) ∑ j, p_n(u, y_j) y_j`. -/
noncomputable def empBarycentricMap (η : ℝ) (x y : Fin n → ℝᵈ) (u : ℝᵈ) : ℝᵈ :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, empDensity η x y u (y j) • y j

/-- The empirical entropic optimal transport cost `S_η(μ_n, ν_n)` as a real number. -/
noncomputable def empEntropicCost (η : ℝ) (x y : Fin n → ℝᵈ) : ℝ :=
  (TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
    η⁻¹.toNNReal (empMeasure x) (empMeasure y)).toReal

/-- The empirical optimal entropic coupling `π_n = p_n (μ_n ⊗ ν_n)`. -/
noncomputable def empOptimalCoupling (η : ℝ) (x y : Fin n → ℝᵈ) : Measure (ℝᵈ × ℝᵈ) :=
  ((empMeasure x).prod (empMeasure y)).withDensity
    (fun z ↦ ENNReal.ofReal (empDensity η x y z.1 z.2))

/-- The empirical density is strictly positive everywhere. -/
theorem empDensity_pos (η : ℝ) (x y : Fin n → ℝᵈ) (u v : ℝᵈ) : 0 < empDensity η x y u v :=
  Real.exp_pos _

/-- The canonical extension `empDualPotentialF` agrees with `empPotVecF` on the sample `x`. -/
theorem empDualPotentialF_apply_sample (η : ℝ) (x y : Fin n → ℝᵈ) (i : Fin n) :
    empDualPotentialF η x y (x i) = empPotVecF η x y i := by
  simp only [empDualPotentialF, empPotVecF, finStepA, one_div]; ring

/-- The canonical extension `empDualPotentialG` agrees with `empPotVecG` on the sample `y`. -/
theorem empDualPotentialG_apply_sample (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    (j : Fin n) : empDualPotentialG η x y (y j) = empPotVecG η x y j := by
  set S := (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * empPotVecF η x y i)
  have hmul : Real.exp (η * empPotVecG η x y j) * S = 1 := by
    rw [← empPotVec_col_avg_eq_one hn hη x y j, ← avg_mul_exp]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring
  have hS : S = Real.exp (-(η * empPotVecG η x y j)) :=
    (Real.exp_neg _).symm ▸ eq_inv_of_mul_eq_one_right hmul
  simp only [empDualPotentialG, S, hS, Real.log_exp]; field_simp [hη.ne']

private theorem avg_logSumExp_density_eq_one (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (pts : Fin n → ℝᵈ) (pot : Fin n → ℝ) (u : ℝᵈ) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * (‖u - pts j‖ ^ 2 -
      (-(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ l : Fin n,
        Real.exp (-η * ‖u - pts l‖ ^ 2 + η * pot l))) - pot j)) = 1 := by
  set S := (n : ℝ)⁻¹ * ∑ l : Fin n, Real.exp (-η * ‖u - pts l‖ ^ 2 + η * pot l)
  have hS : 0 < S := avg_exp_pos hn η pts (fun l ↦ η * pot l) u
  have hlog : η * (-(1 / η) * Real.log S) = -Real.log S := by field_simp [hη.ne']
  have hsplit : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * (‖u - pts j‖ ^ 2 -
      (-(1 / η) * Real.log S) - pot j)) = Real.exp (-Real.log S) * S := by
    rw [← avg_mul_exp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hlog]; congr 1; ring
  rw [hsplit, Real.exp_neg, Real.exp_log hS, inv_mul_cancel₀ hS.ne']

/-- Row-sum normalization eq. (15): `(1 / n) ∑ j, p_n(u, y_j) = 1` for every `u ∈ ℝ^d`. -/
theorem empDensity_row_avg_eq_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    (u : ℝᵈ) : (n : ℝ)⁻¹ * ∑ j : Fin n, empDensity η x y u (y j) = 1 := by
  simpa only [empDensity, empDualPotentialF, empDualPotentialG_apply_sample hn hη x y] using
    avg_logSumExp_density_eq_one hn hη y (empPotVecG η x y) u

/-- Column-sum normalization: `(1 / n) ∑ i, p_n(x_i, v) = 1` for every `v ∈ ℝ^d`. -/
theorem empDensity_col_avg_eq_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ)
    (v : ℝᵈ) : (n : ℝ)⁻¹ * ∑ i : Fin n, empDensity η x y (x i) v = 1 := by
  convert avg_logSumExp_density_eq_one hn hη x (empPotVecF η x y) v using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [empDensity, empDualPotentialG, empDualPotentialF_apply_sample η x y i, norm_sub_rev]
  congr 1; ring

/-! ### Joint measurability of canonical extensions, density, and barycentric map -/

private theorem measurable_empDualPotentialF_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u : α → ℝᵈ} (hx : Measurable x) (hy : Measurable y)
    (hu : Measurable u) : Measurable (fun a ↦ empDualPotentialF η (x a) (y a) (u a)) := by
  have hG : Measurable (fun a ↦ empPotVecG η (x a) (y a)) := by
    simpa only [Function.comp_def] using
      (measurable_empPotVecG (d := d) (n := n) η).comp (hx.prodMk hy)
  exact measurable_logSumExp_ext η hy hG hu

private theorem empDualPotentialG_eq_rev (η : ℝ) (x y : Fin n → ℝᵈ) (v : ℝᵈ) :
    empDualPotentialG η x y v = -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.exp (-η * ‖v - x i‖ ^ 2 + η * empPotVecF η x y i)) := by
  simp only [empDualPotentialG]; congr 4; ext i; rw [norm_sub_rev]

private theorem measurable_empDualPotentialG_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {v : α → ℝᵈ} (hx : Measurable x) (hy : Measurable y)
    (hv : Measurable v) : Measurable (fun a ↦ empDualPotentialG η (x a) (y a) (v a)) := by
  have hF : Measurable (fun a ↦ empPotVecF η (x a) (y a)) := by
    simpa only [Function.comp_def] using
      (measurable_empPotVecF (d := d) (n := n) η).comp (hx.prodMk hy)
  simp_rw [empDualPotentialG_eq_rev]; exact measurable_logSumExp_ext (d := d) (n := n) η hx hF hv

/-- Joint measurability of `empDualPotentialF` in `((x, y), u)`. -/
theorem measurable_empDualPotentialF (η : ℝ) :
    Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦ empDualPotentialF η p.1.1 p.1.2 p.2) :=
  measurable_empDualPotentialF_comp η (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

/-- Joint measurability of `empDualPotentialF η x y u` in `(x, y)` for fixed `u`. -/
theorem measurable_empDualPotentialF_sample (η : ℝ) (u : ℝᵈ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empDualPotentialF η p.1 p.2 u) :=
  measurable_empDualPotentialF_comp η measurable_fst measurable_snd measurable_const

/-- Joint measurability of `empDualPotentialG` in `((x, y), v)`. -/
theorem measurable_empDualPotentialG (η : ℝ) :
    Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦ empDualPotentialG η p.1.1 p.1.2 p.2) :=
  measurable_empDualPotentialG_comp η (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

/-- Joint measurability of `empDualPotentialG η x y v` in `(x, y)` for fixed `v`. -/
theorem measurable_empDualPotentialG_sample (η : ℝ) (v : ℝᵈ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empDualPotentialG η p.1 p.2 v) :=
  measurable_empDualPotentialG_comp η measurable_fst measurable_snd measurable_const

private theorem measurable_empDensity_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u v : α → ℝᵈ} (hx : Measurable x) (hy : Measurable y)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ empDensity η (x a) (y a) (u a) (v a)) :=
  (((((hu.sub hv).norm.pow_const 2).sub (measurable_empDualPotentialF_comp η hx hy hu)).sub
    (measurable_empDualPotentialG_comp η hx hy hv)).const_mul (-η)).exp

/-- Joint measurability of `empDensity` in `((x, y), (u, v))`. -/
theorem measurable_empDensity (η : ℝ) :
    Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × (ℝᵈ × ℝᵈ) ↦
      empDensity η p.1.1 p.1.2 p.2.1 p.2.2) :=
  measurable_empDensity_comp η (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

/-- Joint measurability of `empDensity η x y u v` in `(x, y)` for fixed `(u, v)`. -/
theorem measurable_empDensity_sample (η : ℝ) (u v : ℝᵈ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empDensity η p.1 p.2 u v) :=
  measurable_empDensity_comp η measurable_fst measurable_snd measurable_const measurable_const

private theorem measurable_empBarycentricMap_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u : α → ℝᵈ} (hx : Measurable x) (hy : Measurable y)
    (hu : Measurable u) : Measurable (fun a ↦ empBarycentricMap η (x a) (y a) (u a)) :=
  (Finset.measurable_sum (Finset.univ : Finset (Fin n))
    (f := fun j a ↦ empDensity η (x a) (y a) (u a) (y a j) • y a j) fun j _ ↦
    (measurable_empDensity_comp η hx hy hu ((measurable_pi_apply j).comp hy)).smul
      ((measurable_pi_apply j).comp hy)).const_smul ((n : ℝ)⁻¹)

/-- Joint measurability of `empBarycentricMap` in `((x, y), u)`. -/
theorem measurable_empBarycentricMap (η : ℝ) :
    Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦ empBarycentricMap η p.1.1 p.1.2 p.2) :=
  measurable_empBarycentricMap_comp η (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

/-- Joint measurability of `empBarycentricMap η x y u` in `(x, y)` for fixed `u`. -/
theorem measurable_empBarycentricMap_sample (η : ℝ) (u : ℝᵈ) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empBarycentricMap η p.1 p.2 u) :=
  measurable_empBarycentricMap_comp η measurable_fst measurable_snd measurable_const

/-! ### Optimality and integration of the empirical coupling -/

private theorem measurable_ofReal_empDensity (η : ℝ) (x y : Fin n → ℝᵈ) :
    Measurable (fun z : ℝᵈ × ℝᵈ ↦ ENNReal.ofReal (empDensity η x y z.1 z.2)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_empDensity_comp η measurable_const measurable_const measurable_fst measurable_snd)

/-- `empOptimalCoupling η x y` is a coupling of `empMeasure x` and `empMeasure y`. -/
theorem empOptimalCoupling_isCoupling (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ) :
    TauCeti.IsCoupling (empOptimalCoupling η x y) (empMeasure x) (empMeasure y) := by
  have : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure hn x
  have : IsProbabilityMeasure (empMeasure y) := isProbabilityMeasure_empMeasure hn y
  have hmeas := measurable_ofReal_empDensity η x y
  have hofReal : ∀ {f : Fin n → ℝ}, (∀ i, 0 ≤ f i) → (n : ℝ)⁻¹ * ∑ i, f i = 1 →
      (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f i) = 1 := fun hf h1 ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hf i), ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)), h1, ENNReal.ofReal_one]
  refine TauCeti.isCoupling_withDensity_of_lintegral_eq (by simp) hmeas.aemeasurable
    (ae_of_all _ fun u ↦ ?_) (κ := 1) (ae_of_all _ fun v ↦ ?_)
  · have hm : Measurable (fun v : ℝᵈ ↦ ENNReal.ofReal (empDensity η x y u v)) :=
      ENNReal.measurable_ofReal.comp (measurable_empDensity_comp η measurable_const
        measurable_const measurable_const measurable_id)
    dsimp only; rw [lintegral_empMeasure y hm]
    exact hofReal (fun j ↦ (empDensity_pos η x y u (y j)).le)
      (empDensity_row_avg_eq_one hn hη x y u)
  · have hm : Measurable (fun u : ℝᵈ ↦ ENNReal.ofReal (empDensity η x y u v)) :=
      ENNReal.measurable_ofReal.comp (measurable_empDensity_comp η measurable_const
        measurable_const measurable_id measurable_const)
    dsimp only; rw [lintegral_empMeasure x hm]
    exact hofReal (fun i ↦ (empDensity_pos η x y (x i) v).le)
      (empDensity_col_avg_eq_one hn hη x y v)

private theorem empOptimalCoupling_eq_withDensity_gibbs {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ) :
    empOptimalCoupling η x y = ((empMeasure x).prod (empMeasure y)).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((empDualPotentialF η x y z.1 + empDualPotentialG η x y z.2 -
        (ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)).toReal) / (η⁻¹.toNNReal : ℝ))) := by
  unfold empOptimalCoupling empDensity; congr 1; funext z
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hη.le), ENNReal.toReal_ofReal (sq_nonneg _),
    div_inv_eq_mul]; congr 2; ring

private theorem aemeasurable_sq_norm_cost (μ : Measure (ℝᵈ × ℝᵈ)) :
    AEMeasurable (fun z : ℝᵈ × ℝᵈ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) μ :=
  (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable

private theorem inv_toNNReal_ne_zero {η : ℝ} (hη : 0 < η) : η⁻¹.toNNReal ≠ 0 := by
  simp [Real.toNNReal_eq_zero, not_le.mpr (inv_pos.mpr hη)]

/-- `empOptimalCoupling η x y` attains the empirical entropic transport cost. -/
theorem empOptimalCoupling_isOptimal (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂empOptimalCoupling η x y +
        (η⁻¹.toNNReal : ℝ≥0∞) *
          InformationTheory.klDiv (empOptimalCoupling η x y) ((empMeasure x).prod (empMeasure y)) =
      TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
        η⁻¹.toNNReal (empMeasure x) (empMeasure y) := by
  have : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure hn x
  exact (empOptimalCoupling_isCoupling hn hη x y
    ).lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    (aemeasurable_sq_norm_cost _) (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    (inv_toNNReal_ne_zero hη) (empOptimalCoupling_eq_withDensity_gibbs hη x y)
    (integrable_empMeasure x _) (integrable_empMeasure y _)

/-- The sample mean of the first empirical potential vector is nonnegative. -/
theorem mean_empPotVecF_nonneg (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, empPotVecF η x y i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set p : Fin n → Fin n → ℝ := fun i j ↦
    Real.exp (-η * ‖x i - y j‖ ^ 2 + η * empPotVecF η x y i + η * empPotVecG η x y j)
  have hp_row : ∀ i, ∑ j, p i j = (n : ℝ) := fun i ↦ by
    simpa [p, ← mul_assoc, mul_inv_cancel₀ hn0] using
      congrArg ((n : ℝ) * ·) (empPotVec_row_avg_eq_one hn hη x y i)
  have hp_col : ∀ j, ∑ i, p i j = (n : ℝ) := fun j ↦ by
    simpa [p, ← mul_assoc, mul_inv_cancel₀ hn0] using
      congrArg ((n : ℝ) * ·) (empPotVec_col_avg_eq_one hn hη x y j)
  have hpt : ∀ i j, p i j - 1 ≤ p i j * (η * empPotVecF η x y i + η * empPotVecG η x y j) := by
    intro i j; set t := -η * ‖x i - y j‖ ^ 2 + η * empPotVecF η x y i + η * empPotVecG η x y j
    have h1 : p i j * (1 - t) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - t ≤ Real.exp (-t) by
        linarith [Real.add_one_le_exp (-t)]) (Real.exp_pos t).le
      rwa [show p i j * Real.exp (-t) = 1 by
        simp only [p, t, ← Real.exp_add, add_neg_cancel, Real.exp_zero]] at h2
    have h3 : p i j * t ≤ p i j * (η * empPotVecF η x y i + η * empPotVecG η x y j) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hη.le (sq_nonneg ‖x i - y j‖)])
        (Real.exp_pos t).le
    linarith
  have hsum_lhs : ∑ i, ∑ j, (p i j - 1) = 0 := by
    simp [Finset.sum_sub_distrib, hp_row]
  have hsum_rhs : ∑ i, ∑ j, p i j * (η * empPotVecF η x y i + η * empPotVecG η x y j) =
      (n : ℝ) * η * ∑ i, empPotVecF η x y i := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_row]
    have h2 : ∑ i, ∑ j, p i j * (η * empPotVecG η x y j) = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.sum_mul, hp_col, ← Finset.mul_sum,
        sum_empPotVecG_eq_zero hn η x y]
    rw [h2, add_zero, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hle : (0 : ℝ) ≤ (n : ℝ) * η * ∑ i, empPotVecF η x y i :=
    hsum_lhs ▸ hsum_rhs ▸ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
  have hsum_nn : 0 ≤ ∑ i : Fin n, empPotVecF η x y i :=
    nonneg_of_mul_nonneg_right hle (mul_pos (Nat.cast_pos.mpr hn) hη)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_nn

/-- The empirical entropic optimal transport cost equals the sample mean of `empPotVecF`. -/
theorem toReal_entropicTransportCost_empMeasure_eq (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) :
    (TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
        η⁻¹.toNNReal (empMeasure x) (empMeasure y)).toReal =
      (n : ℝ)⁻¹ * ∑ i : Fin n, empPotVecF η x y i := by
  have : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure hn x
  rw [TauCeti.entropicTransportCost_eq_ofReal_of_eq_withDensity
    (empOptimalCoupling_isCoupling hn hη x y) (aemeasurable_sq_norm_cost _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top) (inv_toNNReal_ne_zero hη)
    (empOptimalCoupling_eq_withDensity_gibbs hη x y)
    (integrable_empMeasure x _) (integrable_empMeasure y _)]
  have hdual : TauCeti.kantorovichDualValue (empMeasure x) (empMeasure y)
      (empDualPotentialF η x y) (empDualPotentialG η x y) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, empPotVecF η x y i := by
    rw [TauCeti.kantorovichDualValue_def, integral_empMeasure, integral_empMeasure]
    simp only [smul_eq_mul, empDualPotentialF_apply_sample η x y,
      empDualPotentialG_apply_sample hn hη x y, sum_empPotVecG_eq_zero hn η x y,
      mul_zero, add_zero]
  rw [hdual, ENNReal.toReal_ofReal (mean_empPotVecF_nonneg hn hη x y)]

/-- Explicit formula for `empEntropicCost` as the sample mean of `empPotVecF`. -/
theorem empEntropicCost_eq (hn : 0 < n) {η : ℝ} (hη : 0 < η) (x y : Fin n → ℝᵈ) :
    empEntropicCost η x y = (n : ℝ)⁻¹ * ∑ i : Fin n, empPotVecF η x y i :=
  toReal_entropicTransportCost_empMeasure_eq hn hη x y

/-- Joint measurability of `empEntropicCost` in `(x, y)` for `0 < n` and `0 < η`. -/
theorem measurable_empEntropicCost (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ empEntropicCost η p.1 p.2) := by
  simp_rw [empEntropicCost_eq hn hη]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_pi_apply i).comp (measurable_empPotVecF (d := d) (n := n) η))

private theorem empOptimalCoupling_eq_sum_dirac (η : ℝ) (x y : Fin n → ℝᵈ) :
    empOptimalCoupling η x y = ∑ p : Fin n × Fin n,
      (((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) *
        ENNReal.ofReal (empDensity η x y (x p.1) (y p.2))) • Measure.dirac (x p.1, y p.2) := by
  have : IsFiniteMeasure (empMeasure x) := (TauCeti.Probability.empiricalFiniteMeasure x).2
  have : IsFiniteMeasure (empMeasure y) := (TauCeti.Probability.empiricalFiniteMeasure y).2
  have hmeas := measurable_ofReal_empDensity η x y
  ext s hs
  set g := s.indicator (fun z ↦ ENNReal.ofReal (empDensity η x y z.1 z.2))
  have hg : Measurable g := hmeas.indicator hs
  rw [empOptimalCoupling, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ hg.aemeasurable]
  have hinner : ∀ u, ∫⁻ v, g (u, v) ∂empMeasure y = (n : ℝ≥0∞)⁻¹ * ∑ j, g (u, y j) := fun u ↦
    lintegral_empMeasure y (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have houter : Measurable (fun u : ℝᵈ ↦ (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, g (u, y j)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      hg.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_empMeasure x houter]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Fintype.sum_prod_type]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmem : (x i, y j) ∈ s <;> simp [g, hmem, mul_assoc]

/-- Integrating any `φ : ℝ^d × ℝ^d → ℝ` against `empOptimalCoupling η x y` is the weighted
double average over `(x i, y j)`; no measurability of `φ` is required. -/
theorem integral_empOptimalCoupling (η : ℝ) (x y : Fin n → ℝᵈ) (φ : ℝᵈ × ℝᵈ → ℝ) :
    ∫ z, φ z ∂empOptimalCoupling η x y =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, empDensity η x y (x i) (y j) * φ (x i, y j) := by
  rw [empOptimalCoupling_eq_sum_dirac, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (empDensity_pos η x y (x i) (y j)).le]; ring
  · intro p _; have hi : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [(Fin.pos p.1).ne'])
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hi hi) ENNReal.ofReal_ne_top)

/-! ### Proposition 2 (empirical half, `prop:bded_dual`): uniform bounds under bounded support -/

private theorem norm_sub_sq_le_one {u v : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖u - v‖ ^ 2 ≤ 1 := by
  have : ‖u - v‖ ≤ 1 := (norm_sub_le u v).trans (by linarith); nlinarith [norm_nonneg (u - v)]

private theorem avg_exp_le_exp (hn : 0 < n) {f : Fin n → ℝ} {c : ℝ} (h : ∀ j, f j ≤ c) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (f j) ≤ Real.exp c := by
  simpa [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
    using mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Real.exp_le_exp.mpr (h j)) (inv_nonneg.mpr (Nat.cast_nonneg n))

private theorem exp_le_avg_exp (hn : 0 < n) {f : Fin n → ℝ} {c : ℝ} (h : ∀ j, c ≤ f j) :
    Real.exp c ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (f j) := by
  simpa [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
    using mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Real.exp_le_exp.mpr (h j)) (inv_nonneg.mpr (Nat.cast_nonneg n))

private theorem pot_le_one_of_avg (hn : 0 < n) {η : ℝ} (hη : 0 < η) {u : ℝᵈ} {v : Fin n → ℝᵈ}
    {a : ℝ} {b : Fin n → ℝ} (hu : ‖u‖ ≤ 1 / 2) (hv : ∀ j, ‖v j‖ ≤ 1 / 2)
    (hmean : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, b j)
    (havg : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - v j‖ ^ 2 + η * a + η * b j) = 1) :
    a ≤ 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hjensen : 1 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (η * b j) := by
    calc (1 : ℝ) ≤ 1 + η * ((n : ℝ)⁻¹ * ∑ j, b j) := by linarith [mul_nonneg hη.le hmean]
      _ = (n : ℝ)⁻¹ * ∑ j, (1 + η * b j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            simp [nsmul_eq_mul, inv_mul_cancel₀ hn0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            linarith [Real.add_one_le_exp (η * b j)]) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have h1 : Real.exp (-η + η * a) ≤ 1 := by
    calc Real.exp (-η + η * a)
        ≤ Real.exp (-η + η * a) * ((n : ℝ)⁻¹ * ∑ j, Real.exp (η * b j)) :=
          le_mul_of_one_le_right (Real.exp_pos _).le hjensen
      _ = (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * 1 + η * a + η * b j) := by
          rw [← avg_mul_exp]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
      _ ≤ (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - v j‖ ^ 2 + η * a + η * b j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr <| by
            nlinarith [norm_sub_sq_le_one hu (hv j)]) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 := havg
  have := Real.exp_le_one_iff.mp h1; nlinarith

private theorem neg_one_le_pot_of_avg (hn : 0 < n) {η : ℝ} (hη : 0 < η) {u : ℝᵈ} {v : Fin n → ℝᵈ}
    {a : ℝ} {b : Fin n → ℝ} (hb : ∀ j, b j ≤ 1)
    (havg : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - v j‖ ^ 2 + η * a + η * b j) = 1) :
    -1 ≤ a := by
  have h1 : 1 ≤ Real.exp (η * (a + 1)) := havg ▸ avg_exp_le_exp hn fun j ↦ by
    have := hb j; have := mul_nonneg hη.le (sq_nonneg ‖u - v j‖); nlinarith
  have := Real.one_le_exp_iff.mp h1; nlinarith

private theorem neg_one_le_logSumExp_ext (hn : 0 < n) {η : ℝ} (hη : 0 < η) (pts : Fin n → ℝᵈ)
    {pot : Fin n → ℝ} (hpot : ∀ j, pot j ≤ 1) (u : ℝᵈ) :
    -1 ≤ -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot j)) := by
  have hle : (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot j) ≤ Real.exp η :=
    avg_exp_le_exp hn fun j ↦ by
      have := hpot j; have := mul_nonneg hη.le (sq_nonneg ‖u - pts j‖); nlinarith
  have hlog := (Real.log_le_log (avg_exp_pos hn η pts (fun j ↦ η * pot j) u) hle).trans_eq
    (Real.log_exp _)
  have hleft : -(1 / η) * η = -1 := by field_simp [hη.ne']
  nlinarith [one_div_pos.mpr hη]

private theorem logSumExp_ext_le_two (hn : 0 < n) {η : ℝ} (hη : 0 < η) (pts : Fin n → ℝᵈ)
    {pot : Fin n → ℝ} (hpts : ∀ j, ‖pts j‖ ≤ 1 / 2) (hpot : ∀ j, -1 ≤ pot j)
    {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot j)) ≤ 2 := by
  have hge : Real.exp (-(2 * η)) ≤ (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot j) :=
    exp_le_avg_exp hn fun j ↦ by have := hpot j; nlinarith [norm_sub_sq_le_one hu (hpts j)]
  have hlog := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hge)
  have hright : -(1 / η) * (-(2 * η)) = 2 := by field_simp [hη.ne']
  nlinarith [one_div_pos.mpr hη]

/-- Proposition 2 (`prop:bded_dual`): `|g_n(y_j)| ≤ 1` on the empirical support. -/
theorem abs_empPotVecG_le_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (j : Fin n) :
    |empPotVecG η x y j| ≤ 1 := by
  have hf_le : ∀ i, empPotVecF η x y i ≤ 1 := fun i ↦ pot_le_one_of_avg hn hη (hx i) hy
    (by simp [sum_empPotVecG_eq_zero hn η x y]) (empPotVec_row_avg_eq_one hn hη x y i)
  have hcol : (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-η * ‖y j - x i‖ ^ 2 +
      η * empPotVecG η x y j + η * empPotVecF η x y i) = 1 := by
    convert empPotVec_col_avg_eq_one hn hη x y j using 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_sub_rev]; congr 1; ring
  exact abs_le.mpr ⟨neg_one_le_pot_of_avg hn hη hf_le hcol,
    pot_le_one_of_avg hn hη (hy j) hx (mean_empPotVecF_nonneg hn hη x y) hcol⟩

/-- Proposition 2 (`prop:bded_dual`): `|f_n(x_i)| ≤ 1` on the empirical support. -/
theorem abs_empPotVecF_le_one (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (i : Fin n) :
    |empPotVecF η x y i| ≤ 1 := abs_le.mpr
  ⟨neg_one_le_pot_of_avg hn hη (fun j ↦ (abs_le.mp (abs_empPotVecG_le_one hn hη hx hy j)).2)
    (empPotVec_row_avg_eq_one hn hη x y i),
   pot_le_one_of_avg hn hη (hx i) hy (by simp [sum_empPotVecG_eq_zero hn η x y])
    (empPotVec_row_avg_eq_one hn hη x y i)⟩

/-- Proposition 2 (`prop:bded_dual`): `-1 ≤ f_n(u)` for all `u ∈ ℝ^d`. -/
theorem neg_one_le_empDualPotentialF (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (u : ℝᵈ) :
    -1 ≤ empDualPotentialF η x y u :=
  neg_one_le_logSumExp_ext hn hη y (fun j ↦ (abs_le.mp (abs_empPotVecG_le_one hn hη hx hy j)).2) u

/-- Proposition 2 (`prop:bded_dual`): `f_n(u) ≤ 2` for `‖u‖ ≤ 1 / 2`. -/
theorem empDualPotentialF_le_two (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    empDualPotentialF η x y u ≤ 2 :=
  logSumExp_ext_le_two hn hη y hy (fun j ↦ (abs_le.mp (abs_empPotVecG_le_one hn hη hx hy j)).1) hu

/-- Proposition 2 (`prop:bded_dual`): `|f_n(u)| ≤ 2` for `‖u‖ ≤ 1 / 2`. -/
theorem abs_empDualPotentialF_le_two (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    |empDualPotentialF η x y u| ≤ 2 :=
  abs_le.mpr ⟨by linarith [neg_one_le_empDualPotentialF hn hη hx hy u],
    empDualPotentialF_le_two hn hη hx hy hu⟩

/-- Proposition 2 (`prop:bded_dual`): `-1 ≤ g_n(v)` for all `v ∈ ℝ^d`. -/
theorem neg_one_le_empDualPotentialG (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (v : ℝᵈ) :
    -1 ≤ empDualPotentialG η x y v :=
  empDualPotentialG_eq_rev η x y v ▸ neg_one_le_logSumExp_ext hn hη x
    (fun i ↦ (abs_le.mp (abs_empPotVecF_le_one hn hη hx hy i)).2) v

/-- Proposition 2 (`prop:bded_dual`): `g_n(v) ≤ 2` for `‖v‖ ≤ 1 / 2`. -/
theorem empDualPotentialG_le_two (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {v : ℝᵈ} (hv : ‖v‖ ≤ 1 / 2) :
    empDualPotentialG η x y v ≤ 2 :=
  empDualPotentialG_eq_rev η x y v ▸ logSumExp_ext_le_two hn hη x hx
    (fun i ↦ (abs_le.mp (abs_empPotVecF_le_one hn hη hx hy i)).1) hv

/-- Proposition 2 (`prop:bded_dual`): `|g_n(v)| ≤ 2` for `‖v‖ ≤ 1 / 2`. -/
theorem abs_empDualPotentialG_le_two (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {v : ℝᵈ} (hv : ‖v‖ ≤ 1 / 2) :
    |empDualPotentialG η x y v| ≤ 2 :=
  abs_le.mpr ⟨by linarith [neg_one_le_empDualPotentialG hn hη hx hy v],
    empDualPotentialG_le_two hn hη hx hy hv⟩

/-- Proposition 2 (`prop:bded_dual`, eq. (20)): `exp (-5η) ≤ p_n(u, v)` on the `1/2`-ball. -/
theorem exp_neg_five_eta_le_empDensity (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u v : ℝᵈ}
    (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) : Real.exp (-(5 * η)) ≤ empDensity η x y u v :=
  Real.exp_le_exp.mpr <| by
    nlinarith [neg_one_le_empDualPotentialF hn hη hx hy u,
      neg_one_le_empDualPotentialG hn hη hx hy v, norm_sub_sq_le_one hu hv]

/-- Proposition 2 (`prop:bded_dual`, eq. (20)): `p_n(u, v) ≤ exp (5η)` on the `1/2`-ball. -/
theorem empDensity_le_exp_five_eta (hn : 0 < n) {η : ℝ} (hη : 0 < η) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u v : ℝᵈ}
    (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) : empDensity η x y u v ≤ Real.exp (5 * η) :=
  Real.exp_le_exp.mpr <| by
    nlinarith [empDualPotentialF_le_two hn hη hx hy hu,
      empDualPotentialG_le_two hn hη hx hy hv, sq_nonneg ‖u - v‖]

end Papers.arxiv_2206_13472
