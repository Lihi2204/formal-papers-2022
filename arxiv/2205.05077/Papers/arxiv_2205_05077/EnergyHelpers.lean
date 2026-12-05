module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_05077.CaputoMonotonicity
public import Papers.arxiv_2205_05077.ErrorEquations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Norm Functionals, Weight Thresholds, and Summation Helpers

Formalizes the uniform temporal step-size threshold `stabilityK0`, top-weight bounds,
Young inequalities, dispersion and step-wise energy functionals (`dispEnergy`, `stepEnergy`,
`maxStepEnergy`), weighted discrete Caputo coercivity bounds, and advection-dispersion
cross-term estimates supporting Section 3 of Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- **Step-size threshold**: `stabilityK0`, `stabilityK0_pos`.
- **Discrete energy functionals**: `dispEnergy`, `stepEnergy`, `maxStepEnergy`.
- **Coercivity and cross-term bounds**: `gridInner_weightedDiff_ge`,
  `sum_weighted_normSq_le_maxStepEnergy`, `mixed_advDiff_cross_le`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Uniform Weight Threshold, Young Inequalities, and Energy Norm Helpers -/

section EnergyHelpers

/-- Uniform temporal step-size threshold `k₀(βbar)` ensuring `θ_top ≤ 1 / 5` and `k ≤ 1`
uniformly for every `β ∈ (0, βbar]`, independent of `h`, `M`, `N`, `α`, and `u`. -/
def stabilityK0 (βbar : ℝ) : ℝ :=
  min 1 ((Real.exp (-2) / 25) ^ (1 / (1 - βbar)))

lemma stabilityK0_def (βbar : ℝ) :
    stabilityK0 βbar = min 1 ((Real.exp (-2) / 25) ^ (1 / (1 - βbar))) := by rfl

lemma stabilityK0_pos (βbar : ℝ) : 0 < stabilityK0 βbar := by
  rw [stabilityK0_def]
  exact lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)

private lemma rpow_le_gamma_div_25 {k β βbar : ℝ} (hk : 0 < k) (hβle : β ≤ βbar)
    (hβ1 : βbar < 1) (hk0 : k ≤ stabilityK0 βbar) :
    k ^ (1 - β) ≤ Real.Gamma (2 - β) / 25 := by
  have h1βbar : 0 < 1 - βbar := sub_pos.mpr hβ1
  have hk1 : k ≤ 1 := (hk0.trans_eq (stabilityK0_def βbar)).trans (min_le_left _ _)
  have hk_le : k ≤ (Real.exp (-2) / 25) ^ (1 / (1 - βbar)) :=
    (hk0.trans_eq (stabilityK0_def βbar)).trans (min_le_right _ _)
  have hG : Real.exp (-2) ≤ Real.Gamma (2 - β) := exp_neg_two_le_Gamma (by linarith)
  calc k ^ (1 - β)
        ≤ k ^ (1 - βbar) := Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith)
    _ ≤ ((Real.exp (-2) / 25) ^ (1 / (1 - βbar))) ^ (1 - βbar) :=
          Real.rpow_le_rpow hk.le hk_le h1βbar.le
    _ = Real.exp (-2) / 25 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1βbar.ne', Real.rpow_one]
    _ ≤ Real.Gamma (2 - β) / 25 := div_le_div_of_nonneg_right hG (by norm_num)

private lemma caputoCoeffFull_last_lt_five {α β : ℝ} (hα0 : 0 < α) (hαhi : α < 1 / 2)
    (hβ0 : 0 < β) (hβ23 : β < 2 / 3) (n : ℕ) :
    caputoCoeffFull α β n (2 * n + 1) < 5 := by
  have hβ1 : β < 1 := hβ23.trans (by norm_num)
  have hbd := (caputoCoeffFull_last_bounds hα0 hβ0 hβ1 n).2
  have ha1 : α ^ (1 - β) ≤ 1 := Real.rpow_le_one hα0.le (by linarith) (by linarith)
  have ha2 : 0 ≤ α ^ (2 - β) := Real.rpow_nonneg hα0.le _
  have h1a : (1 + α) ^ (2 - β) ≤ 9 / 4 := by
    calc (1 + α) ^ (2 - β) ≤ (3 / 2 : ℝ) ^ (2 - β) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (3 / 2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 9 / 4 := by norm_num
  have hfrac : 2 / (2 - β) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpos : 0 < 2 / (2 - β) := div_pos (by norm_num) (by linarith)
  nlinarith

lemma thetaWeightFull_last_le_one_fifth {k α β βbar : ℝ} (hk : 0 < k)
    (hk0 : k ≤ stabilityK0 βbar) (hα0 : 0 < α) (hαhi : α < 1 / 2) (hβ0 : 0 < β)
    (hβle : β ≤ βbar) (hβ23 : βbar < 2 / 3) (n : ℕ) :
    thetaWeightFull k α β n (2 * n + 1) ≤ 1 / 5 := by
  have hβ1bar : βbar < 1 := hβ23.trans (by norm_num)
  have hβ23' : β < 2 / 3 := lt_of_le_of_lt hβle hβ23
  have hβ1 : β < 1 := hβ23'.trans (by norm_num)
  have hG : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hsc : k ^ (1 - β) / Real.Gamma (2 - β) ≤ 1 / 25 :=
    (div_le_iff₀ hG).mpr ((rpow_le_gamma_div_25 hk hβle hβ1bar hk0).trans_eq (by ring))
  have hc : caputoCoeffFull α β n (2 * n + 1) ≤ 5 :=
    (caputoCoeffFull_last_lt_five hα0 hαhi hβ0 hβ23' n).le
  rw [thetaWeightFull_def]
  calc k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffFull α β n (2 * n + 1) ≤
        (1 / 25 : ℝ) * 5 := mul_le_mul hsc hc
          ((Real.rpow_pos_of_pos hα0 _).le.trans (caputoCoeffFull_last_bounds hα0 hβ0 hβ1 n).1.le)
          (by positivity)
    _ = 1 / 5 := by norm_num

lemma thetaWeightHalfRepaired_last_le_one_fifth {k α β βbar : ℝ} (hk : 0 < k)
    (hk0 : k ≤ stabilityK0 βbar) (hα0 : 0 < α) (hαhi : α < 1 / 2) (hβ0 : 0 < β)
    (hβle : β ≤ βbar) (hβ23 : βbar < 2 / 3) (n : ℕ) :
    thetaWeightHalfRepaired k α β n (2 * n) ≤ 1 / 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hβ1bar : βbar < 1 := hβ23.trans (by norm_num)
    have hβ1 : β < 1 := lt_of_le_of_lt hβle hβ1bar
    have hG : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
    have hsc : k ^ (1 - β) / Real.Gamma (2 - β) ≤ 1 / 25 :=
      (div_le_iff₀ hG).mpr ((rpow_le_gamma_div_25 hk hβle hβ1bar hk0).trans_eq (by ring))
    have hc : caputoCoeffHalfRepaired α β 0 0 ≤ 1 := by
      rw [caputoCoeffHalfRepaired_zero_zero]
      exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)
    rw [thetaWeightHalfRepaired_def, mul_zero]
    exact (mul_le_mul hsc hc (by rw [caputoCoeffHalfRepaired_zero_zero]; positivity)
      (by norm_num)).trans (by norm_num)
  · rw [thetaWeightHalfRepaired_last_eq_thetaWeightFull_last k α β hn]
    exact thetaWeightFull_last_le_one_fifth hk hk0 hα0 hαhi hβ0 hβle hβ23 n

lemma young_step1 {α x y : ℝ} (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) :
    (1 - 2 * α) * x * y ≤ (1 / 2 : ℝ) * x ^ 2 + (9 / 10 : ℝ) * α * y ^ 2 := by
  have hrem : 0 ≤ (5 * α - 1) * (5 - 4 * α) / 10 * y ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (sq_nonneg y)
  nlinarith [sq_nonneg (x - (1 - 2 * α) * y)]

lemma young_step2 {α x y : ℝ} (hαlo : 1 / 5 ≤ α) :
    |(1 - 4 * α) / 2| * x * y ≤ (9 / 10 : ℝ) * α * x ^ 2 + (2 * α - 1 / 4) * y ^ 2 := by
  have hc : 0 < 2 * α - 1 / 4 := by linarith
  have hpoly : 0 ≤ (64 * α ^ 2 + 22 * α - 5) / 80 := by nlinarith
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * ((1 - 4 * α) / 2) * x * y ≤ (9 / 10 : ℝ) * α * x ^ 2 + (2 * α - 1 / 4) * y ^ 2 := by
    intro s hs
    have hs2 : s ^ 2 = 1 := hs.elim (fun h ↦ by rw [h]; norm_num) (fun h ↦ by rw [h]; norm_num)
    have hsq : 0 ≤ ((2 * α - 1 / 4) * y - s * ((1 - 4 * α) / 4) * x) ^ 2 +
        ((64 * α ^ 2 + 22 * α - 5) / 80) * x ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hpoly (sq_nonneg x))
    have hid0 : ((2 * α - 1 / 4) * y - s * ((1 - 4 * α) / 4) * x) ^ 2 +
        ((64 * α ^ 2 + 22 * α - 5) / 80) * x ^ 2 =
        (2 * α - 1 / 4) * ((9 / 10) * α * x ^ 2 + (2 * α - 1 / 4) * y ^ 2 -
          s * ((1 - 4 * α) / 2) * x * y) +
        (s ^ 2 - 1) * ((1 - 4 * α) ^ 2 / 16) * x ^ 2 := by ring
    have hid : (2 * α - 1 / 4) * ((9 / 10) * α * x ^ 2 + (2 * α - 1 / 4) * y ^ 2 -
        s * ((1 - 4 * α) / 2) * x * y) =
        ((2 * α - 1 / 4) * y - s * ((1 - 4 * α) / 4) * x) ^ 2 +
          ((64 * α ^ 2 + 22 * α - 5) / 80) * x ^ 2 := by
      rw [hid0, hs2, sub_self, zero_mul, zero_mul, add_zero]
    have hnonneg : 0 ≤ (9 / 10) * α * x ^ 2 + (2 * α - 1 / 4) * y ^ 2 -
        s * ((1 - 4 * α) / 2) * x * y :=
      (mul_nonneg_iff_of_pos_left hc).mp (hid ▸ hsq)
    linarith
  rcases abs_choice ((1 - 4 * α) / 2) with h | h
  · rw [h]; simpa using hle 1 (Or.inl rfl)
  · rw [h]; simpa using hle (-1) (Or.inr rfl)

/-- Dispersion energy `(-δ_{2x}^4 w, w)` on `Fin (M + 1) → ℝ`. -/
def dispEnergy (h : ℝ) {M : ℕ} (w : Fin (M + 1) → ℝ) : ℝ :=
  gridInner h (-fourthOrderSecondDiff h w) w

lemma dispEnergy_def (h : ℝ) {M : ℕ} (w : Fin (M + 1) → ℝ) :
    dispEnergy h w = gridInner h (-fourthOrderSecondDiff h w) w := by rfl

lemma dispEnergy_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) {w : Fin (M + 1) → ℝ}
    (hw : HasHomogeneousTwoLayerBC w) : 0 ≤ dispEnergy h w :=
  (gridGradNormSq_nonneg hh w).trans
    (gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh hw)

@[simp] lemma dispEnergy_zero (h : ℝ) (M : ℕ) : dispEnergy h (0 : Fin (M + 1) → ℝ) = 0 := by
  rw [dispEnergy_def, show -fourthOrderSecondDiff h (0 : Fin (M + 1) → ℝ) = 0 by
    ext j; simp [fourthOrderSecondDiff_apply], gridInner_zero_left]

/-- Half-step energy functional `E_m = ‖e^m‖_2^2 + c_m * k * (-δ_{2x}^4 e^m, e^m)`, where
`c_m = 5 / 8` for even `m` and `c_m = α` for odd `m`. -/
def stepEnergy (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (m : ℕ) : ℝ :=
  gridNormSq h (e m) + (if m % 2 = 0 then (5 / 8 : ℝ) else α) * (k * dispEnergy h (e m))

lemma stepEnergy_def (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (m : ℕ) :
    stepEnergy h k α e m =
      gridNormSq h (e m) + (if m % 2 = 0 then (5 / 8 : ℝ) else α) * (k * dispEnergy h (e m)) := by
  rfl

lemma stepEnergy_even (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (n : ℕ) :
    stepEnergy h k α e (2 * n) =
      gridNormSq h (e (2 * n)) + (5 / 8 : ℝ) * (k * dispEnergy h (e (2 * n))) := by
  rw [stepEnergy_def]; simp

lemma stepEnergy_odd (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (n : ℕ) :
    stepEnergy h k α e (2 * n + 1) =
      gridNormSq h (e (2 * n + 1)) + α * (k * dispEnergy h (e (2 * n + 1))) := by
  rw [stepEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

lemma stepEnergy_nonneg {M : ℕ} {h k α : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hα : 0 ≤ α)
    {e : ℕ → Fin (M + 1) → ℝ} {m : ℕ} (hm : HasHomogeneousTwoLayerBC (e m)) :
    0 ≤ stepEnergy h k α e m := by
  rw [stepEnergy_def]
  have hc : 0 ≤ if m % 2 = 0 then (5 / 8 : ℝ) else α := by split_ifs <;> linarith
  exact add_nonneg (gridNormSq_nonneg hh _)
    (mul_nonneg hc (mul_nonneg hk (dispEnergy_nonneg hh hm)))

lemma gridNormSq_le_stepEnergy {M : ℕ} {h k α : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hα : 0 ≤ α)
    {e : ℕ → Fin (M + 1) → ℝ} {m : ℕ} (hm : HasHomogeneousTwoLayerBC (e m)) :
    gridNormSq h (e m) ≤ stepEnergy h k α e m := by
  rw [stepEnergy_def]
  have hc : 0 ≤ if m % 2 = 0 then (5 / 8 : ℝ) else α := by split_ifs <;> linarith
  exact le_add_of_nonneg_right (mul_nonneg hc (mul_nonneg hk (dispEnergy_nonneg hh hm)))

/-- Running maximum `Φ_m = max_{0 ≤ r ≤ m} stepEnergy r`. -/
def maxStepEnergy (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (m : ℕ) : ℝ :=
  (Finset.Icc 0 m).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le m)⟩ (stepEnergy h k α e)

lemma maxStepEnergy_def (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (m : ℕ) :
    maxStepEnergy h k α e m =
      (Finset.Icc 0 m).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le m)⟩ (stepEnergy h k α e) := by
  rfl

lemma maxStepEnergy_zero {M : ℕ} (h k α : ℝ) {e : ℕ → Fin (M + 1) → ℝ} (he0 : e 0 = 0) :
    maxStepEnergy h k α e 0 = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ?_) ?_
  · rw [Finset.mem_Icc] at hr
    obtain rfl : r = 0 := by omega
    simp [stepEnergy_def, he0]
  · have hle : stepEnergy h k α e 0 ≤ maxStepEnergy h k α e 0 :=
      Finset.le_sup' (stepEnergy h k α e) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simpa [stepEnergy_def, he0] using hle

lemma le_maxStepEnergy (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) {r m : ℕ} (hr : r ≤ m) :
    stepEnergy h k α e r ≤ maxStepEnergy h k α e m :=
  Finset.le_sup' (stepEnergy h k α e) (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩)

lemma maxStepEnergy_mono (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : maxStepEnergy h k α e m₁ ≤ maxStepEnergy h k α e m₂ :=
  Finset.sup'_le _ _ fun _ hr ↦ le_maxStepEnergy h k α e ((Finset.mem_Icc.mp hr).2.trans hm)

lemma maxStepEnergy_succ_eq (h k α : ℝ) {M : ℕ} (e : ℕ → Fin (M + 1) → ℝ) (m : ℕ) :
    maxStepEnergy h k α e (m + 1) =
      max (maxStepEnergy h k α e m) (stepEnergy h k α e (m + 1)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ?_)
    (max_le (maxStepEnergy_mono h k α e (Nat.le_succ m)) (le_maxStepEnergy h k α e le_rfl))
  rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp hr).2 with hlt | rfl
  · exact (le_maxStepEnergy h k α e (by omega : r ≤ m)).trans (le_max_left _ _)
  · exact le_max_right _ _

lemma gridInner_weightedDiff_ge {M K : ℕ} {h k : ℝ} (hh : 0 ≤ h) (hk : 0 < k)
    (w : ℕ → ℝ) (e : ℕ → Fin (M + 1) → ℝ) (he0 : e 0 = 0)
    (hpt : ∀ j ∈ Finset.Icc 2 (M - 2),
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range (K + 1),
          w m * ((valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) / (k / 2)) ≤
        valAt (e (K + 1)) j * ∑ m ∈ Finset.range (K + 1),
          w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))) :
    w K * gridNormSq h (e (K + 1)) -
        ∑ m ∈ Finset.range K, (w (m + 1) - w m) * gridNormSq h (e (m + 1)) ≤
      h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt (e (K + 1)) j *
        (k * ∑ m ∈ Finset.range (K + 1),
          w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))) := by
  have hk2 : k / 2 ≠ 0 := (half_pos hk).ne'
  have hsum : h * ∑ j ∈ Finset.Icc 2 (M - 2),
      ∑ m ∈ Finset.range (K + 1), w m * (valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) ≤
      h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt (e (K + 1)) j *
        (k * ∑ m ∈ Finset.range (K + 1),
          w m * ((valAt (e (m + 1)) j - valAt (e m) j) / (k / 2))) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hh
    have hmul := mul_le_mul_of_nonneg_left (hpt j hj) hk.le
    have heq_j : ∑ m ∈ Finset.range (K + 1), w m * (valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) =
        k * ((1 / 2 : ℝ) * ∑ m ∈ Finset.range (K + 1),
          w m * ((valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) / (k / 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hk2]
    exact heq_j.trans_le (hmul.trans_eq (by ring))
  have hlhs : h * ∑ j ∈ Finset.Icc 2 (M - 2),
      ∑ m ∈ Finset.range (K + 1), w m * (valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) =
      w K * gridNormSq h (e (K + 1)) -
        ∑ m ∈ Finset.range K, (w (m + 1) - w m) * gridNormSq h (e (m + 1)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range (K + 1),
        h * ∑ j ∈ Finset.Icc 2 (M - 2),
          w m * (valAt (e (m + 1)) j ^ 2 - valAt (e m) j ^ 2) =
        w m * (gridNormSq h (e (m + 1)) - gridNormSq h (e m)) := fun m _ ↦ by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm h (w m), mul_assoc,
        Finset.sum_sub_distrib, mul_sub, gridNormSq_def, gridInner_def, gridNormSq_def,
        gridInner_def]
      simp_rw [← sq]
    rw [Finset.sum_congr rfl hterm, sum_range_mul_sub_eq w (fun m ↦ gridNormSq h (e m)) K, he0,
      gridNormSq_zero, mul_zero, sub_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  exact hlhs ▸ hsum

lemma sum_weighted_normSq_le_maxStepEnergy {M K : ℕ} {h k α c₀ cK : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hα : 0 ≤ α) (hc₀ : 0 ≤ c₀)
    {w : ℕ → ℝ} (hw : ∀ m < K, w m ≤ w (m + 1))
    {e : ℕ → Fin (M + 1) → ℝ} (hbc : ∀ m ≤ K, HasHomogeneousTwoLayerBC (e m))
    (hstepK : stepEnergy h k α e K = gridNormSq h (e K) + cK * (k * dispEnergy h (e K))) :
    c₀ * gridNormSq h (e K) +
        ∑ m ∈ Finset.range K, (w (m + 1) - w m) * gridNormSq h (e (m + 1)) ≤
      (c₀ + (w K - w 0)) * maxStepEnergy h k α e K - c₀ * cK * (k * dispEnergy h (e K)) := by
  have hsum_le : ∑ m ∈ Finset.range K, (w (m + 1) - w m) * gridNormSq h (e (m + 1)) ≤
      (w K - w 0) * maxStepEnergy h k α e K := by
    calc ∑ m ∈ Finset.range K, (w (m + 1) - w m) * gridNormSq h (e (m + 1))
          ≤ ∑ m ∈ Finset.range K, (w (m + 1) - w m) * maxStepEnergy h k α e K :=
            Finset.sum_le_sum fun m hm ↦ by
              have hmK : m < K := Finset.mem_range.mp hm
              exact mul_le_mul_of_nonneg_left
                ((gridNormSq_le_stepEnergy hh hk hα (hbc (m + 1) (by omega))).trans
                  (le_maxStepEnergy h k α e (by omega)))
                (sub_nonneg.mpr (hw m hmK))
      _ = (∑ m ∈ Finset.range K, (w (m + 1) - w m)) * maxStepEnergy h k α e K :=
            (Finset.sum_mul _ _ _).symm
      _ = (w K - w 0) * maxStepEnergy h k α e K := by rw [Finset.sum_range_sub]
  have hK_le : c₀ * gridNormSq h (e K) ≤
      c₀ * maxStepEnergy h k α e K - c₀ * cK * (k * dispEnergy h (e K)) := by
    have hle := le_maxStepEnergy h k α e (r := K) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left hle hc₀]
  linarith

lemma mixed_advDiff_cross_le {L₀ L k ε c_signed : ℝ} {M : ℕ} (hL : L₀ < L)
    (hM : 0 < M) (hk : 0 < k) (hε : 0 < ε)
    {vp vc res : Fin (M + 1) → ℝ} (hvp : HasHomogeneousTwoLayerBC vp)
    (hvc : HasHomogeneousTwoLayerBC vc) :
    let h := gridStepX L₀ L M
    2 * (c_signed / 2 * k * gridInner h (discreteAdvDiffOp h vp) vc) + 2 * gridInner h res vc ≤
      |c_signed| * Real.sqrt (k * dispEnergy h vp) * Real.sqrt (k * dispEnergy h vc) +
        2 * ε * (k * dispEnergy h vc) +
        ((4 / 3 * |c_signed|) ^ 2 / (4 * ε)) * (k * gridNormSq h vp) +
        ((L - L₀) ^ 2 / ε) * (gridNorm h res ^ 2 / k) := by
  intro h
  have hh : 0 ≤ h := gridStepX_nonneg hL.le
  have hdisp_cs : |c_signed| * k * |gridInner h (-fourthOrderSecondDiff h vp) vc| ≤
      |c_signed| * Real.sqrt (k * dispEnergy h vp) * Real.sqrt (k * dispEnergy h vc) := by
    have hcs := abs_gridInner_neg_fourthOrderSecondDiff_le_sqrt hh hvp hvc
    have hmul : k * (Real.sqrt (dispEnergy h vp) * Real.sqrt (dispEnergy h vc)) =
        Real.sqrt (k * dispEnergy h vp) * Real.sqrt (k * dispEnergy h vc) := by
      rw [Real.sqrt_mul hk.le, Real.sqrt_mul hk.le]
      calc k * (Real.sqrt (dispEnergy h vp) * Real.sqrt (dispEnergy h vc))
            = (Real.sqrt k * Real.sqrt k) *
                (Real.sqrt (dispEnergy h vp) * Real.sqrt (dispEnergy h vc)) := by
              rw [Real.mul_self_sqrt hk.le]
        _ = _ := by ring
    calc |c_signed| * k * |gridInner h (-fourthOrderSecondDiff h vp) vc| ≤
          |c_signed| * k * (Real.sqrt (dispEnergy h vp) * Real.sqrt (dispEnergy h vc)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) hk.le)
      _ = _ := by rw [mul_assoc (|c_signed|), hmul, mul_assoc]
  have hsplit : 2 * (c_signed / 2 * k * gridInner h (discreteAdvDiffOp h vp) vc) =
      c_signed * k * (-gridInner h (-fourthOrderSecondDiff h vp) vc -
        gridInner h (fourthOrderFirstDiff h vp) vc) := by
    have hL_eq : gridInner h (discreteAdvDiffOp h vp) vc =
        -gridInner h (-fourthOrderSecondDiff h vp) vc -
          gridInner h (fourthOrderFirstDiff h vp) vc := by
      rw [show discreteAdvDiffOp h vp = fourthOrderSecondDiff h vp - fourthOrderFirstDiff h vp from
        by ext j; rw [discreteAdvDiffOp_apply, Pi.sub_apply], gridInner_sub_left,
        gridInner_neg_left, neg_neg]
    rw [hL_eq]; ring
  have hcomb : 2 * (c_signed / 2 * k * gridInner h (discreteAdvDiffOp h vp) vc) ≤
      |c_signed| * k * |gridInner h (-fourthOrderSecondDiff h vp) vc| +
        |c_signed| * k * |gridInner h (fourthOrderFirstDiff h vp) vc| := by
    rw [hsplit]
    have h1 := le_abs_self (c_signed * k * (-gridInner h (-fourthOrderSecondDiff h vp) vc -
      gridInner h (fourthOrderFirstDiff h vp) vc))
    rw [abs_mul, abs_mul, abs_of_pos hk] at h1
    have h2 := abs_sub (-gridInner h (-fourthOrderSecondDiff h vp) vc)
      (gridInner h (fourthOrderFirstDiff h vp) vc)
    rw [abs_neg] at h2
    calc c_signed * k * (-gridInner h (-fourthOrderSecondDiff h vp) vc -
          gridInner h (fourthOrderFirstDiff h vp) vc) ≤
          |c_signed| * k * |-gridInner h (-fourthOrderSecondDiff h vp) vc -
            gridInner h (fourthOrderFirstDiff h vp) vc| := h1
      _ ≤ |c_signed| * k * (|gridInner h (-fourthOrderSecondDiff h vp) vc| +
            |gridInner h (fourthOrderFirstDiff h vp) vc|) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) hk.le)
      _ = _ := by ring
  have hgrad_vc : gridGradNorm h vc ≤ Real.sqrt (dispEnergy h vc) := by
    rw [gridGradNorm_def]; exact Real.sqrt_le_sqrt
      (gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh hvc)
  have hdisp_vc : 0 ≤ dispEnergy h vc := dispEnergy_nonneg hh hvc
  have hadv1 : |c_signed| * k * |gridInner h (fourthOrderFirstDiff h vp) vc| ≤
      ((4 / 3) * |c_signed| * (Real.sqrt k * gridNorm h vp)) * Real.sqrt (k * dispEnergy h vc) := by
    have hcs := abs_gridInner_fourthOrderFirstDiff_le hh hvp hvc
    have hmul : k * (gridNorm h vp * gridGradNorm h vc) ≤
        (Real.sqrt k * gridNorm h vp) * Real.sqrt (k * dispEnergy h vc) := by
      rw [Real.sqrt_mul hk.le]
      calc k * (gridNorm h vp * gridGradNorm h vc)
            = (Real.sqrt k * Real.sqrt k) * (gridNorm h vp * gridGradNorm h vc) := by
              rw [Real.mul_self_sqrt hk.le]
        _ = (Real.sqrt k * gridNorm h vp) * (Real.sqrt k * gridGradNorm h vc) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_vc
              (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (gridNorm_nonneg h vp))
    calc |c_signed| * k * |gridInner h (fourthOrderFirstDiff h vp) vc| ≤
          |c_signed| * k * ((4 / 3) * gridNorm h vp * gridGradNorm h vc) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) hk.le)
      _ = (4 / 3) * |c_signed| * (k * (gridNorm h vp * gridGradNorm h vc)) := by ring
      _ ≤ (4 / 3) * |c_signed| *
            ((Real.sqrt k * gridNorm h vp) * Real.sqrt (k * dispEnergy h vc)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hy1 : ((4 / 3) * |c_signed| * (Real.sqrt k * gridNorm h vp)) *
        Real.sqrt (k * dispEnergy h vc) ≤
      ε * (k * dispEnergy h vc) +
        ((4 / 3 * |c_signed|) ^ 2 / (4 * ε)) * (k * gridNormSq h vp) := by
    set a := Real.sqrt (k * dispEnergy h vc)
    set b := (4 / 3) * |c_signed| * (Real.sqrt k * gridNorm h vp)
    have ha2 : a ^ 2 = k * dispEnergy h vc := Real.sq_sqrt (mul_nonneg hk.le hdisp_vc)
    have hb2 : b ^ 2 = (4 / 3 * |c_signed|) ^ 2 * (k * gridNormSq h vp) := by
      dsimp [b]; simp only [mul_pow, Real.sq_sqrt hk.le, sq_gridNorm hh]
    have hsq : 0 ≤ (Real.sqrt ε * a - b / (2 * Real.sqrt ε)) ^ 2 := sq_nonneg _
    have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    rw [sub_sq, mul_pow, hsε, div_pow,
      show (2 * Real.sqrt ε) ^ 2 = 4 * ε by rw [mul_pow, hsε]; norm_num] at hsq
    have hcross : 2 * (Real.sqrt ε * a) * (b / (2 * Real.sqrt ε)) = b * a := by
      field_simp [hε.ne']
    have hdiv : b ^ 2 / (4 * ε) = (4 / 3 * |c_signed|) ^ 2 / (4 * ε) * (k * gridNormSq h vp) := by
      rw [hb2]; ring
    rw [ha2, hcross, hdiv] at hsq; linarith only [hsq]
  have hpoinc : gridNorm h vc ≤ ((L - L₀) / Real.sqrt k) * Real.sqrt (k * dispEnergy h vc) := by
    have hp := gridNorm_le_sub_mul_gridGradNorm hL.le hM
      ((hasHomogeneousTwoLayerBC_iff vc).mp hvc).2.1
    rw [Real.sqrt_mul hk.le, show ((L - L₀) / Real.sqrt k) * (Real.sqrt k *
        Real.sqrt (dispEnergy h vc)) = (L - L₀) * Real.sqrt (dispEnergy h vc) by
      field_simp [(Real.sqrt_pos.mpr hk).ne']]
    exact hp.trans (mul_le_mul_of_nonneg_left hgrad_vc (sub_nonneg.mpr hL.le))
  have hres_cs : 2 * gridInner h res vc ≤
      (2 * ((L - L₀) * gridNorm h res / Real.sqrt k)) * Real.sqrt (k * dispEnergy h vc) := by
    calc 2 * gridInner h res vc ≤ 2 * (gridNorm h res * gridNorm h vc) :=
          mul_le_mul_of_nonneg_left (gridInner_le_mul_gridNorm hh res vc) (by norm_num)
      _ ≤ 2 * (gridNorm h res *
            (((L - L₀) / Real.sqrt k) * Real.sqrt (k * dispEnergy h vc))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoinc (gridNorm_nonneg h res))
            (by norm_num)
      _ = _ := by ring
  have hy2 : (2 * ((L - L₀) * gridNorm h res / Real.sqrt k)) * Real.sqrt (k * dispEnergy h vc) ≤
      ε * (k * dispEnergy h vc) + ((L - L₀) ^ 2 / ε) * (gridNorm h res ^ 2 / k) := by
    set a := Real.sqrt (k * dispEnergy h vc)
    set w := (L - L₀) * gridNorm h res / Real.sqrt k
    have ha2 : a ^ 2 = k * dispEnergy h vc := Real.sq_sqrt (mul_nonneg hk.le hdisp_vc)
    have hw2 : w ^ 2 = (L - L₀) ^ 2 * (gridNorm h res ^ 2 / k) := by
      dsimp [w]; rw [div_pow, mul_pow, Real.sq_sqrt hk.le]; ring
    have hsq : 0 ≤ (Real.sqrt ε * a - w / Real.sqrt ε) ^ 2 := sq_nonneg _
    have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    rw [sub_sq, mul_pow, hsε, div_pow, hsε] at hsq
    have hcross : 2 * (Real.sqrt ε * a) * (w / Real.sqrt ε) = 2 * w * a := by
      field_simp [hε.ne']
    have hdiv : w ^ 2 / ε = (L - L₀) ^ 2 / ε * (gridNorm h res ^ 2 / k) := by rw [hw2]; ring
    rw [ha2, hcross, hdiv] at hsq; linarith only [hsq]
  linarith

/-- Counterexample to the spatially-varying-`β` energy telescoping step `(53)`–`(54)` / `(60)`:
when `β` depends on `x` (`β(x_2) = 1 / 2`, `β(x_3) = 1 / 4` on `[0, 1]` with `M = 5`, `α = 1 / 4`,
`n = 1`), pulling `thetaHatStep1` outside the spatial sum `∑_j` fails for every sufficiently small
`k > 0` (including arbitrarily small `k ≤ stabilityK0 (1 / 2)`). -/
theorem not_spatial_var_beta_weighted_sum_le_maxStepEnergy :
    let h := gridStepX 0 1 5
    let e : ℕ → Fin 6 → ℝ := fun m j ↦
      if m = 1 ∧ j.1 = 2 then 1 else if m = 2 ∧ j.1 = 3 then 1 else 0
    let βx : ℕ → ℝ := fun j ↦ if j = 2 then 1 / 2 else 1 / 4
    e 0 = 0 ∧ (∀ m ≤ 2, HasHomogeneousTwoLayerBC (e m)) ∧
      ∃ k₁ > 0, k₁ ≤ stabilityK0 (1 / 2) ∧ ∀ k, 0 < k → k < k₁ →
        max (gridNormSq h (e 0)) (max (gridNormSq h (e 1)) (gridNormSq h (e 2))) <
          h * ∑ j ∈ Finset.Icc 2 (5 - 2),
            let w := thetaHatStep1 k (1 / 4) (βx j) 1
            (1 - w 2) * valAt (e 2) j ^ 2 +
              ∑ m ∈ Finset.range 2, (w (m + 1) - w m) * valAt (e (m + 1)) j ^ 2 := by
  intro h e βx
  have hh : h = 1 / 5 := by dsimp [h]; rw [gridStepX_def]; norm_num
  have hIcc : Finset.Icc 2 (5 - 2) = {2, 3} := by decide
  have he0 : e 0 = 0 := by ext j; simp [e]
  have hbc : ∀ m ≤ 2, HasHomogeneousTwoLayerBC (e m) := fun m _ ↦ by
    rw [hasHomogeneousTwoLayerBC_iff]
    simp [valAt_of_le, e]
  refine ⟨he0, hbc, ?_⟩
  set c₂ : ℝ := (caputoCoeffFull (1 / 4) (1 / 2) 0 1 -
      caputoCoeffFull (1 / 4) (1 / 2) 0 0) / Real.Gamma (3 / 2)
  set c₃ : ℝ := caputoCoeffFull (1 / 4) (1 / 4) 0 1 / Real.Gamma (7 / 4)
  have hc₂ : 0 < c₂ := by
    have hlt := caputoCoeffFull_strictMono (α := 1 / 4) (β := 1 / 2) (n := 0) (m := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    exact div_pos (sub_pos.mpr hlt) (Real.Gamma_pos_of_pos (by norm_num))
  have hc₃ : 0 < c₃ := by
    have hpos := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) _).trans
      (caputoCoeffFull_last_bounds (α := 1 / 4) (β := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) 0).1
    exact div_pos hpos (Real.Gamma_pos_of_pos (by norm_num))
  set k₁ : ℝ := min (stabilityK0 (1 / 2)) ((c₂ / c₃) ^ 4)
  refine ⟨k₁, lt_min (stabilityK0_pos (1 / 2)) (by positivity), min_le_left _ _, ?_⟩
  intro k hk hkk₁
  have hgn0 : gridNormSq h (e 0) = 0 := by rw [he0, gridNormSq_zero]
  have hgn1 : gridNormSq h (e 1) = h := by
    rw [gridNormSq_def, gridInner_def, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      valAt_of_le _ (by omega : 2 ≤ 5), valAt_of_le _ (by omega : 3 ≤ 5)]
    simp [e]
  have hgn2 : gridNormSq h (e 2) = h := by
    rw [gridNormSq_def, gridInner_def, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      valAt_of_le _ (by omega : 2 ≤ 5), valAt_of_le _ (by omega : 3 ≤ 5)]
    simp [e]
  have hmax : max (gridNormSq h (e 0)) (max (gridNormSq h (e 1)) (gridNormSq h (e 2))) = h := by
    rw [hgn0, hgn1, hgn2, max_self, max_eq_right (by linarith)]
  rw [hmax, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  have he_vals : valAt (e 2) 2 = 0 ∧ valAt (e 1) 2 = 1 ∧ valAt (e 2) 3 = 1 ∧ valAt (e 1) 3 = 0 := by
    simp [valAt_of_le, e]
  have hsum2 : (1 - thetaHatStep1 k (1 / 4) (βx 2) 1 2) * valAt (e 2) 2 ^ 2 +
        ∑ m ∈ Finset.range 2, (thetaHatStep1 k (1 / 4) (βx 2) 1 (m + 1) -
          thetaHatStep1 k (1 / 4) (βx 2) 1 m) * valAt (e (m + 1)) 2 ^ 2 =
      c₂ * k ^ (1 / 2 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, he_vals.1, he_vals.2.1]
    simp only [βx, ↓reduceIte, thetaHatStep1_of_lt (m := 1) (n := 1) k (1 / 4) (1 / 2) (by omega),
      thetaHatStep1_of_lt (m := 0) (n := 1) k (1 / 4) (1 / 2) (by omega),
      thetaWeightFull_def, show (1 - 1 : ℕ) = 0 by omega,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num]
    dsimp only [c₂]; ring
  have hsum3 : (1 - thetaHatStep1 k (1 / 4) (βx 3) 1 2) * valAt (e 2) 3 ^ 2 +
        ∑ m ∈ Finset.range 2, (thetaHatStep1 k (1 / 4) (βx 3) 1 (m + 1) -
          thetaHatStep1 k (1 / 4) (βx 3) 1 m) * valAt (e (m + 1)) 3 ^ 2 =
      1 - c₃ * k ^ (3 / 4 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, he_vals.2.2.1, he_vals.2.2.2]
    have h3 : (3 : ℕ) ≠ 2 := by decide
    simp only [βx, h3, ↓reduceIte,
      thetaHatStep1_of_lt (m := 1) (n := 1) k (1 / 4) (1 / 4) (by omega),
      thetaWeightFull_def, show (1 - 1 : ℕ) = 0 by omega,
      show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show (2 - 1 / 4 : ℝ) = 7 / 4 by norm_num]
    dsimp only [c₃]; ring
  rw [hsum2, hsum3]
  have hk_lt : k < (c₂ / c₃) ^ 4 := lt_of_lt_of_le hkk₁ (min_le_right _ _)
  have hk14 : k ^ (1 / 4 : ℝ) < c₂ / c₃ := by
    calc k ^ (1 / 4 : ℝ) < ((c₂ / c₃) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow hk.le hk_lt (by norm_num)
      _ = c₂ / c₃ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hgap : c₃ * k ^ (3 / 4 : ℝ) < c₂ * k ^ (1 / 2 : ℝ) := by
    have hmul : c₃ * k ^ (1 / 4 : ℝ) < c₂ := (lt_div_iff₀ hc₃).mp hk14 |> fun h ↦ by linarith
    have hsplit : k ^ (3 / 4 : ℝ) = k ^ (1 / 4 : ℝ) * k ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hk]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hk _)
  have hh_pos : 0 < h := by linarith
  nlinarith

end EnergyHelpers


end

end Papers.arxiv_2205_05077
