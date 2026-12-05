module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ConstrainedAux

/-!
# Auxiliary One-Dimensional Objective and Minimal-Value Bound for Constrained ERM

This module formalizes the reduced ERM objective, one-dimensional auxiliary function `g(t)`,
parameter-regime non-emptiness, shared three-event concentration, and
minimal-value upper bound from Section 3.3 and Appendix B of Ma,
Pathak, and Wainwright under standard Lean axioms:

1. **Constants, regularity, and parameter bounds**: `constrainedC1`, `constrainedC2`,
   `constrainedC3`, `constrainedERM_param_nonempty`, `constrainedERM_param_bounds`,
   `isRegularEigenvalues_constrainedEigenval`, `norm_sq_constrainedHardFn`, and
   `norm_constrainedHardFn`.
2. **Reduced objective and auxiliary function `g(t)`**:
   `constrainedReducedObj`, `ermObjective_constrainedMkTheta_sub_hardFn`, `constrainedKeyFun`,
   `constrainedKeyFun_erm_le`, and `constrainedKeyFun_erm_le_sInf_Icc`.
3. **Minimal value upper bound**: `constrainedERM_three_event_prob`,
   `constrained_keyFun_inf_value`, and its measurable good-event refinement.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Universal Constants, Spectrum Regularity, and Parameter Bounds -/

/-- Universal lower-threshold constant `c₁` in `B ∈ [c₁ (log n)², c₂ n^(2/3)]`. -/
def constrainedC1 : ℝ := (10 : ℝ) ^ 18

/-- Definitional formula for `constrainedC1`. -/
theorem constrainedC1_def : constrainedC1 = (10 : ℝ) ^ 18 := by rfl

/-- Universal upper-threshold constant `c₂` in `B ∈ [c₁ (log n)², c₂ n^(2/3)]`. -/
def constrainedC2 : ℝ := 1 / (10 : ℝ) ^ 8

/-- Definitional formula for `constrainedC2`. -/
theorem constrainedC2_def : constrainedC2 = 1 / (10 : ℝ) ^ 8 := by rfl

/-- Universal lower-bound prefactor `c₃` in `ThmConstrainedKRR`. -/
def constrainedC3 : ℝ := (1 / 3000 : ℝ) ^ 6 / 8

/-- Definitional formula for `constrainedC3`. -/
theorem constrainedC3_def : constrainedC3 = (1 / 3000 : ℝ) ^ 6 / 8 := by rfl

/-- Upper bound `constrainedEigenval n j ≤ 1 / (j + 1)^2` for all `n, j : ℕ`. -/
theorem constrainedEigenval_le (n j : ℕ) :
    constrainedEigenval n j ≤ 1 / ((j + 1 : ℝ) ^ 2) := by
  rw [constrainedEigenval_apply]; split_ifs
  · exact le_rfl
  · positivity

/-- Unit squared RKHS norm of the hard target `constrainedHardFn hn`. -/
theorem norm_sq_constrainedHardFn {n : ℕ} (hn : 1 ≤ n) : ‖constrainedHardFn hn‖ ^ 2 = 1 := by
  rw [norm_sq_constrained]
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail : ∑ j ∈ Finset.Ico 1 n,
      (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n))
        (constrainedHardFn hn) j) ^ 2 / constrainedEigenval n j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj0 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      simp [mercerCoord_constrainedHardFn hn, constrainedHardTheta_apply, hj0]
  rw [htail, add_zero]
  have h0 : (0 : ℕ) < n := hn
  simp [mercerCoord_constrainedHardFn hn, constrainedEigenval_apply, h0]

/-- Unit RKHS norm `‖constrainedHardFn hn‖ = 1`. -/
theorem norm_constrainedHardFn {n : ℕ} (hn : 1 ≤ n) : ‖constrainedHardFn hn‖ = 1 := by
  have hsq : ‖constrainedHardFn hn‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_constrainedHardFn hn, one_pow]
  nlinarith [norm_nonneg (constrainedHardFn hn)]

/-- `constrainedEigenval n` is `1`-regular for every `n : ℕ`. -/
theorem isRegularEigenvalues_constrainedEigenval (n : ℕ) :
    RKHS.IsRegularEigenvalues (constrainedEigenval n) 1 := by
  have hμ := isMercerEigenvalueSeq_constrainedEigenval n
  refine (RKHS.isRegularEigenvalues_def (constrainedEigenval n) 1).mpr ⟨hμ, zero_lt_one, ?_⟩
  intro δ hδ
  set d := RKHS.criticalDim (constrainedEigenval n) δ
  have hd1 : 1 ≤ d := RKHS.one_le_criticalDim hμ hδ
  rcases le_or_gt n d with hnd | hdn
  · have hzero : ∀ k : ℕ, (if d ≤ k then constrainedEigenval n k else 0) = 0 := fun k ↦ by
      split_ifs with hdk
      · rw [constrainedEigenval_apply,
          ite_eq_right_iff.mpr fun hkn ↦ absurd (by omega : n ≤ k) (not_le.mpr hkn)]
      · rfl
    simp_rw [hzero]; simp only [tsum_zero]; positivity
  · have hd_lt : d - 1 < n := by omega
    have hμd : 1 / (d : ℝ) ^ 2 ≤ δ ^ 2 := by
      have hle := RKHS.eigenvalue_criticalDim_sub_one_le hμ hδ
      rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hd_lt h] at hle
      have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd1
      rwa [hcast] at hle
    have hvan : ∀ k ∉ Finset.Ico d n,
        (if d ≤ k then constrainedEigenval n k else 0) = 0 := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; split_ifs with hdk
      · rw [constrainedEigenval_apply, ite_eq_right_iff.mpr fun hkn ↦ absurd hkn
          (fun h ↦ hk ⟨hdk, h⟩)]
      · rfl
    rw [tsum_eq_sum hvan]
    have hsum_le : ∑ k ∈ Finset.Ico d n, (if d ≤ k then constrainedEigenval n k else 0) ≤
        ∑ k ∈ Finset.Ico d n, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      simp only [hk.1, ↓reduceIte, constrainedEigenval_apply, hk.2]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by
        push_cast; field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have htele : (∑ k ∈ Finset.Ico d n, 1 / ((k + 1 : ℕ) : ℝ)) -
        (∑ k ∈ Finset.Ico d n, 1 / (k : ℝ)) = 1 / (n : ℝ) - 1 / (d : ℝ) := by
      simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ (1 / (k : ℝ))) hdn.le
    rw [Finset.sum_sub_distrib] at hsum_le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hn_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    have h1 : (∑ k ∈ Finset.Ico d n, if d ≤ k then constrainedEigenval n k else 0) ≤
        1 / (d : ℝ) := by linarith
    have h2 : 1 / (d : ℝ) = 1 * (d : ℝ) * (1 / (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']
    calc (∑ k ∈ Finset.Ico d n, if d ≤ k then constrainedEigenval n k else 0)
        ≤ 1 / (d : ℝ) := h1
      _ = 1 * (d : ℝ) * (1 / (d : ℝ) ^ 2) := h2
      _ ≤ 1 * (d : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_left hμd (by positivity)

/-- Non-emptiness of the parameter regime `1 ≤ B`, `c₁ * (log n)² ≤ B ≤ c₂ * n^(2/3)` for all
sufficiently large sample sizes `n`. -/
theorem constrainedERM_param_nonempty :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ B : ℝ, 1 ≤ B ∧ constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B ∧
        B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨10 ^ 84, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hn_ge : ((10 ^ 84 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (by norm_num) hn)
  have hlog_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 6))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 36 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (Real.log (n : ℝ)) ^ 2
        ≤ (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hn_ge1) hlog_le 2
      _ = 36 * ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) := by ring
      _ = 36 * (n : ℝ) ^ (((1 : ℝ) / 6) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = 36 * (n : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  have hn13_ge : (10 : ℝ) ^ 28 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hp3 : ((10 : ℝ) ^ 28) ^ (3 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      norm_num at hn_ge ⊢; linarith
    by_contra hlt; rw [not_le] at hlt
    linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 3 ≠ 0)]
  have hn23_ge : (10 : ℝ) ^ 8 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow2 : ((10 : ℝ) ^ 28) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hn13_ge 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hpow2
    norm_num at hpow2 ⊢; linarith
  refine ⟨constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3), ?_, ?_, le_rfl⟩
  · rw [constrainedC2_def]; linarith
  · have hprod : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h36 : 36 * constrainedC1 ≤ constrainedC2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [constrainedC1_def, constrainedC2_def]; linarith
    calc constrainedC1 * (Real.log (n : ℝ)) ^ 2
        ≤ constrainedC1 * (36 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hlog_sq (by rw [constrainedC1_def]; positivity)
      _ = (36 * constrainedC1) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ ≤ (constrainedC2 * (n : ℝ) ^ ((1 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h36 (Real.rpow_nonneg hn_pos.le _)
      _ = constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_assoc, hprod]

private lemma rpow_three_halves {B : ℝ} (hB : 0 ≤ B) : B ^ ((3 : ℝ) / 2) = B * Real.sqrt B := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
  rcases hB.eq_or_lt with rfl | hB_pos
  · norm_num
  · rw [Real.rpow_add hB_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Quantitative parameter inequalities derived from `1 ≤ B` and
`c₁ (log n)² ≤ B ≤ c₂ n^(2/3)`. -/
theorem constrainedERM_param_bounds {n : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    10 ^ 12 ≤ n ∧
      (1 : ℝ) ≤ Real.log (n : ℝ) ∧
      (10 : ℝ) ^ 18 ≤ B ∧
      B ^ ((3 : ℝ) / 2) / (n : ℝ) ≤ 1 / (10 : ℝ) ^ 12 ∧
      B / (n : ℝ) ≤ 1 / (10 : ℝ) ^ 12 ∧
      B ^ 3 / (n : ℝ) ^ 2 ≤ 1 / (10 : ℝ) ^ 24 ∧
      Real.log (n : ℝ) ≤ Real.sqrt B / (10 : ℝ) ^ 9 ∧
      Real.sqrt (B / (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 := Nat.eq_zero_of_not_pos h0
    subst hn0; simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] at hB_hi; linarith
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn23_ge : (10 : ℝ) ^ 8 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [constrainedC2_def] at hB_hi; linarith
  have hn2_ge : (10 : ℝ) ^ 24 ≤ (n : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hn23_ge 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_real.le] at hpow
    norm_num at hpow; linarith
  have hn12 : 10 ^ 12 ≤ n := by
    by_contra hlt; rw [not_le] at hlt
    have hsq := pow_lt_pow_left₀ (by exact_mod_cast hlt : (n : ℝ) < (10 : ℝ) ^ 12)
      hn_real.le (by norm_num : 2 ≠ 0)
    norm_num at hsq; linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp 1 ≤ 4 := by
      calc Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 4 := (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2).trans_eq (by norm_num)
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ 12) (by exact_mod_cast hn12)
    simpa using Real.log_le_log (Real.exp_pos 1) (hexp1.trans hn_ge4)
  have hB18 : (10 : ℝ) ^ 18 ≤ B := by
    have hsq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    rw [constrainedC1_def] at hB_lo
    exact le_trans (by norm_num) (le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) hB_lo)
  have hB3_le : B ^ 3 ≤ (1 / (10 : ℝ) ^ 24) * (n : ℝ) ^ 2 := by
    have hp := pow_le_pow_left₀ (by linarith) hB_hi 3
    rw [constrainedC2_def, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hn_real.le] at hp
    norm_num at hp ⊢; linarith
  have hB32_le : B ^ ((3 : ℝ) / 2) / (n : ℝ) ≤ 1 / (10 : ℝ) ^ 12 := by
    have hrpow : B ^ ((3 : ℝ) / 2) ≤ (constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) hB_hi (by positivity)
    rw [Real.mul_rpow (by rw [constrainedC2_def]; positivity) (Real.rpow_nonneg hn_real.le _),
      ← Real.rpow_mul hn_real.le] at hrpow
    have hc2_32 : constrainedC2 ^ ((3 : ℝ) / 2) = 1 / (10 : ℝ) ^ 12 := by
      rw [constrainedC2_def, show (1 / (10 : ℝ) ^ 8) = ((1 / (10 : ℝ) ^ 4) ^ (2 : ℕ)) by norm_num,
        ← Real.rpow_natCast (1 / (10 : ℝ) ^ 4), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hc2_32] at hrpow; norm_num at hrpow; rw [div_le_iff₀ hn_real]; linarith
  have hB_div_n : B / (n : ℝ) ≤ 1 / (10 : ℝ) ^ 12 := by
    have hn_ge12 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn12
    have hcube : (B / (n : ℝ)) ^ 3 ≤ (1 / (10 : ℝ) ^ 12) ^ 3 := by
      rw [div_pow, div_le_iff₀ (pow_pos hn_real 3)]
      have h2 : (1 / (10 : ℝ) ^ 24) ≤ (1 / (10 : ℝ) ^ 12) ^ 3 * (n : ℝ) := by
        have : (1 / (10 : ℝ) ^ 12) ^ 3 * (10 : ℝ) ^ 12 = 1 / (10 : ℝ) ^ 24 := by norm_num
        nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    by_contra hlt; rw [not_le] at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]
  have hB3_n2 : B ^ 3 / (n : ℝ) ^ 2 ≤ 1 / (10 : ℝ) ^ 24 := by
    rw [div_le_iff₀ (sq_pos_of_pos hn_real)]; linarith
  have hlog_le : Real.log (n : ℝ) ≤ Real.sqrt B / (10 : ℝ) ^ 9 := by
    rw [constrainedC1_def] at hB_lo
    have hsq : ((10 : ℝ) ^ 9 * Real.log (n : ℝ)) ^ 2 ≤ B := by
      calc ((10 : ℝ) ^ 9 * Real.log (n : ℝ)) ^ 2 = (10 : ℝ) ^ 18 * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ B := hB_lo
    have h1 : (10 : ℝ) ^ 9 * Real.log (n : ℝ) ≤ Real.sqrt B := by
      nlinarith [Real.sqrt_nonneg B, Real.sq_sqrt (by linarith : 0 ≤ B)]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsqrt_Bn : Real.sqrt (B / (n : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [show (1 / (10 : ℝ) ^ 6 : ℝ) = Real.sqrt (1 / (10 : ℝ) ^ 12) by
      rw [show (1 / (10 : ℝ) ^ 12 : ℝ) = (1 / (10 : ℝ) ^ 6) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hB_div_n
  exact ⟨hn12, hlog1, hB18, hB32_le, hB_div_n, hB3_n2, hlog_le, hsqrt_Bn⟩

/-! ### 2. Reduced ERM Objective and Auxiliary Function `g(t)` -/

private lemma sum_fin_split_nat {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ j : Fin n, f j.1) = f 0 + ∑ j ∈ Finset.Ico 1 n, f j := by
  rw [Fin.sum_univ_eq_sum_range f n]
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]

private lemma sum_fin_split_fin {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    (∑ j : Fin n, g j) =
      g ⟨0, hn⟩ + ∑ j ∈ Finset.Ico 1 n, (if h : j < n then g ⟨j, h⟩ else 0) := by
  have heq : (∑ j : Fin n, g j) = ∑ j : Fin n, (if h : j.1 < n then g ⟨j.1, h⟩ else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [heq, sum_fin_split_nat hn (fun j ↦ if h : j < n then g ⟨j, h⟩ else 0)]
  have h0 : (0 : ℕ) < n := hn
  simp [h0]

/-- Reduced quadratic-linear ERM objective
$\frac{1}{n}\sum_{i=1}^n (f_\theta(x_i) - \phi_0(x_i))^2 - 2\langle v, \theta - e_0\rangle$. -/
def constrainedReducedObj (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2) -
    2 * ∑ j : Fin n, constrainedNoiseVec n x w j.1 * (θ j - if j.1 = 0 then 1 else 0)

/-- Unapplied definitional formula for `constrainedReducedObj`. -/
theorem constrainedReducedObj_def (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) :
    constrainedReducedObj n x w = fun θ : Fin n → ℝ ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2) -
        2 * ∑ j : Fin n,
          constrainedNoiseVec n x w j.1 * (θ j - if j.1 = 0 then 1 else 0) := by rfl

/-- Pointwise evaluation formula for `constrainedReducedObj`. -/
@[simp]
theorem constrainedReducedObj_apply (n : ℕ) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (θ : Fin n → ℝ) :
    constrainedReducedObj n x w θ =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2) -
        2 * ∑ j : Fin n,
          constrainedNoiseVec n x w j.1 * (θ j - if j.1 = 0 then 1 else 0) := by rfl

/-- Exact shift identity relating the empirical squared-loss difference
`ermObjective ... (constrainedMkTheta n θ) - ermObjective ... (constrainedHardFn hn)`
to `constrainedReducedObj n x w θ`. -/
theorem ermObjective_constrainedMkTheta_sub_hardFn {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (θ : Fin n → ℝ) :
    ermObjective (MercerSpace (constrainedMercerSystem n)) x
        (obsResponse (constrainedHardFn hn) x w) (constrainedMkTheta n θ) -
      ermObjective (MercerSpace (constrainedMercerSystem n)) x
        (obsResponse (constrainedHardFn hn) x w) (constrainedHardFn hn) =
      constrainedReducedObj n x w θ := by
  rw [ermObjective_apply, ermObjective_apply, constrainedReducedObj_apply]
  have hsub_i (i : Fin n) :
      (constrainedMkTheta n θ (x i) - obsResponse (constrainedHardFn hn) x w i) ^ 2 -
        (constrainedHardFn hn (x i) - obsResponse (constrainedHardFn hn) x w i) ^ 2 =
      (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2 -
        2 * (w i * (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i))) := by
    rw [obsResponse_apply, constrainedHardFn_apply hn (x i)]; ring
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hsub_i, Finset.sum_sub_distrib]
  rw [mul_sub]; congr 1
  have hsum_d (i : Fin n) : constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i) =
      ∑ j : Fin n, (θ j - if j.1 = 0 then 1 else 0) * lowerBoundEigenfun j.1 (x i) := by
    rw [constrainedMkTheta_apply]
    have h0 : lowerBoundEigenfun 0 (x i) =
        ∑ j : Fin n, (if j.1 = 0 then (1 : ℝ) else 0) * lowerBoundEigenfun j.1 (x i) := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        2 * (w i * (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)))
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          2 * ((w i * lowerBoundEigenfun j.1 (x i)) * (θ j - if j.1 = 0 then 1 else 0)) := by
          congr 2; ext i; rw [hsum_d, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 2 * ∑ j : Fin n,
          constrainedNoiseVec n x w j.1 * (θ j - if j.1 = 0 then 1 else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, constrainedNoiseVec_apply, ← Finset.sum_mul]; ring

/-- Auxiliary one-dimensional function `g(t)` minimizing
`constrainedReducedObj n x w θ` over the unit Mercer ellipsoid slice `θ_0 = t`. -/
def constrainedKeyFun {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (t : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ θ : Fin n → ℝ,
    (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 ∧
    θ ⟨0, hn⟩ = t ∧
    v = constrainedReducedObj n x w θ}

/-- Definitional formula for `constrainedKeyFun`. -/
theorem constrainedKeyFun_def {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ)
    (t : ℝ) :
    constrainedKeyFun hn x w t =
      sInf {v : ℝ | ∃ θ : Fin n → ℝ,
        (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 ∧
        θ ⟨0, hn⟩ = t ∧
        v = constrainedReducedObj n x w θ} := by rfl

private lemma bddBelow_constrainedKeyFun_set {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ)
    (w : Fin n → ℝ) (t : ℝ) :
    BddBelow {v : ℝ | ∃ θ : Fin n → ℝ,
      (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 ∧
      θ ⟨0, hn⟩ = t ∧
      v = constrainedReducedObj n x w θ} := by
  refine ⟨-(2 * ∑ j : Fin n, |constrainedNoiseVec n x w j.1| * 2), ?_⟩
  rintro _ ⟨θ, hθ, _, rfl⟩
  rw [constrainedReducedObj_apply]
  have hsq_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2 := by positivity
  have hlin : ∑ j : Fin n, constrainedNoiseVec n x w j.1 * (θ j - if j.1 = 0 then 1 else 0) ≤
      ∑ j : Fin n, |constrainedNoiseVec n x w j.1| * 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hμ_le1 : constrainedEigenval n j.1 ≤ 1 :=
      (constrainedEigenval_le n j.1).trans
        (div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) j.1]) (by positivity))
    have hμ_pos : 0 < constrainedEigenval n j.1 := by
      rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]; positivity
    have hterm_le : (θ j) ^ 2 / constrainedEigenval n j.1 ≤ 1 :=
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg _)
        (by rw [constrainedEigenval_apply]; split_ifs <;> positivity)) (Finset.mem_univ j)).trans
        hθ
    have hθ_sq : (θ j) ^ 2 ≤ 1 := by
      calc (θ j) ^ 2 = ((θ j) ^ 2 / constrainedEigenval n j.1) * constrainedEigenval n j.1 :=
          (div_mul_cancel₀ _ hμ_pos.ne').symm
        _ ≤ 1 * 1 := mul_le_mul hterm_le hμ_le1 hμ_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hθ_abs : |θ j| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hdiff_abs : |θ j - if j.1 = 0 then 1 else 0| ≤ 2 := by
      have hite : |if j.1 = 0 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      exact (abs_sub _ _).trans (by linarith)
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg _)))
  linarith

private lemma nonempty_constrainedKeyFun_set {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ)
    (w : Fin n → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    {v : ℝ | ∃ θ : Fin n → ℝ,
      (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 ∧
      θ ⟨0, hn⟩ = t ∧
      v = constrainedReducedObj n x w θ}.Nonempty := by
  let θ₀ : Fin n → ℝ := fun j ↦ if j.1 = 0 then t else 0
  refine ⟨constrainedReducedObj n x w θ₀, θ₀, ?_, by simp [θ₀], rfl⟩
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [θ₀, ↓reduceIte, constrainedEigenval_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 0 < n from hn) h]
    norm_num; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · intro j _ hj; simp [θ₀, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Upper bound on `constrainedKeyFun` from any feasible coordinate vector `θ`. -/
theorem constrainedKeyFun_le_of_feasible {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ)
    {t : ℝ} {θ : Fin n → ℝ}
    (hfeas : (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1) (ht : θ ⟨0, hn⟩ = t) :
    constrainedKeyFun hn x w t ≤ constrainedReducedObj n x w θ := by
  rw [constrainedKeyFun_def]
  exact csInf_le (bddBelow_constrainedKeyFun_set hn x w t) ⟨θ, hfeas, ht, rfl⟩

/-- Lower bound on `constrainedKeyFun` from a uniform lower bound over all feasible `θ`. -/
theorem le_constrainedKeyFun_of_forall {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ)
    {t c : ℝ} (ht : |t| ≤ 1)
    (hc : ∀ θ : Fin n → ℝ,
      (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 →
      θ ⟨0, hn⟩ = t →
      c ≤ constrainedReducedObj n x w θ) :
    c ≤ constrainedKeyFun hn x w t := by
  rw [constrainedKeyFun_def]
  refine le_csInf (nonempty_constrainedKeyFun_set hn x w ht) ?_
  rintro _ ⟨θ, hθ, rfl, rfl⟩; exact hc θ hθ rfl

/-- Reconstruction identity for `constrainedMkTheta` from `mercerCoord` on
`MercerSpace (constrainedMercerSystem n)`. -/
theorem constrainedMkTheta_mercerCoord {n : ℕ} (f : MercerSpace (constrainedMercerSystem n)) :
    constrainedMkTheta n (fun j : Fin n ↦
      mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j.1) = f := by
  apply RKHS.ext; intro x
  rw [constrainedMkTheta_apply, constrained_apply_eq_sum f x, ← Fin.sum_univ_eq_sum_range]

/-- Optimality of the first coordinate `t_hat = mercerCoord hM fhat 0` for any constrained ERM
`fhat` over the unit ball: `|t_hat| ≤ 1` and `constrainedKeyFun hn x w t_hat ≤ g(t)` for every
`t ∈ [-1, 1]`. -/
theorem constrainedKeyFun_erm_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ)
    {fhat : MercerSpace (constrainedMercerSystem n)}
    (herm : IsConstrainedERM (MercerSpace (constrainedMercerSystem n)) 1 x
      (obsResponse (constrainedHardFn hn) x w) fhat) :
    let t_hat := mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) fhat 0
    |t_hat| ≤ 1 ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      constrainedKeyFun hn x w t_hat ≤ constrainedKeyFun hn x w t := by
  intro t_hat
  obtain ⟨hnorm, hmin⟩ := (isConstrainedERM_iff _ _ _ _ _).mp herm
  let θ_hat : Fin n → ℝ := fun j ↦
    mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) fhat j.1
  have hf_eq : constrainedMkTheta n θ_hat = fhat := constrainedMkTheta_mercerCoord fhat
  have hfeas_hat : (∑ j : Fin n, (θ_hat j) ^ 2 / constrainedEigenval n j.1) ≤ 1 := by
    rw [← norm_sq_constrainedMkTheta n θ_hat, hf_eq]
    nlinarith [norm_nonneg fhat]
  have ht_abs : |t_hat| ≤ 1 := by
    have hterm : (θ_hat ⟨0, hn⟩) ^ 2 / constrainedEigenval n 0 ≤ 1 :=
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg _)
        (by rw [constrainedEigenval_apply]; split_ifs <;> positivity))
        (Finset.mem_univ ⟨0, hn⟩)).trans hfeas_hat
    have hμ0 : constrainedEigenval n 0 = 1 := by
      simp [constrainedEigenval_apply, show (0 : ℕ) < n from hn]
    rw [hμ0, div_one] at hterm
    change |θ_hat ⟨0, hn⟩| ≤ 1
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨ht_abs, fun t ht ↦ ?_⟩
  have ht_abs' : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  refine (constrainedKeyFun_le_of_feasible hn x w hfeas_hat rfl).trans ?_
  refine le_csInf (nonempty_constrainedKeyFun_set hn x w ht_abs') ?_
  rintro _ ⟨θ, hfeas_θ, _, rfl⟩
  have hnorm_θ : ‖constrainedMkTheta n θ‖ ≤ 1 := by
    have hsq : ‖constrainedMkTheta n θ‖ ^ 2 ≤ 1 := by
      rw [norm_sq_constrainedMkTheta]; exact hfeas_θ
    nlinarith [norm_nonneg (constrainedMkTheta n θ)]
  have hobj_le := hmin (constrainedMkTheta n θ) hnorm_θ
  rw [← ermObjective_constrainedMkTheta_sub_hardFn hn x w θ_hat,
    ← ermObjective_constrainedMkTheta_sub_hardFn hn x w θ, hf_eq]
  linarith

/-- When `t_hat ∈ [0, 1]`, `constrainedKeyFun hn x w t_hat` achieves the infimum over `[0, 1]`. -/
theorem constrainedKeyFun_erm_le_sInf_Icc {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ → ℝ) (w : Fin n → ℝ)
    {fhat : MercerSpace (constrainedMercerSystem n)}
    (herm : IsConstrainedERM (MercerSpace (constrainedMercerSystem n)) 1 x
      (obsResponse (constrainedHardFn hn) x w) fhat)
    (ht01 : mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) fhat 0 ∈
      Set.Icc (0 : ℝ) 1) :
    let t_hat := mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) fhat 0
    constrainedKeyFun hn x w t_hat ≤ sInf (constrainedKeyFun hn x w '' Set.Icc (0 : ℝ) 1) := by
  intro t_hat
  refine le_csInf ⟨constrainedKeyFun hn x w t_hat, t_hat, ht01, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (constrainedKeyFun_erm_le hn x w herm).2 t ⟨by linarith [ht.1], ht.2⟩

/-! ### 3. Shared Good-Event Intersection and Minimal Value -/

/-- Shared high-probability good event combining empirical covariance equivalence, first-coordinate
noise control, and effective-dimension concentration at parameter `α ∈ [1, 2 * 3000²]`. -/
theorem constrainedERM_three_event_prob {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3))
    (α : ℝ) (hα_lo : 1 ≤ α) (hα_hi : α ≤ (2 : ℝ) * 3000 ^ 2) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    let E : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) :=
      {xw | xw.1 ∈ constrainedGoodCovEvent B n ∧
        |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B) ∧
        (3 / 64 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)) ≤
          constrainedEffWeightedSum B α n xw.1 xw.2 ∧
        constrainedEffWeightedSum B α n xw.1 xw.2 ≤
          (45 / 8 : ℝ) * (Real.sqrt (B / α) / (n : ℝ))}
    MeasurableSet E ∧ (3 / 4 : ℝ) ≤ μ_sample.real E := by
  intro μ_sample E
  obtain ⟨hn12, _, hB18, _, hB_div_n, _, _, _⟩ := constrainedERM_param_bounds hB hB_lo hB_hi
  have hn2 : 2 ≤ n := by omega
  have hB_pos : 0 < B := by linarith
  have hα_pos : 0 < α := by linarith
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  let E1 : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) := {xw | xw.1 ∈ constrainedGoodCovEvent B n}
  let E2 : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) :=
    {xw | |constrainedNoiseVec n xw.1 xw.2 0| ≤ 10 / Real.sqrt ((n : ℝ) * B)}
  let E3 : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) :=
    {xw | (3 / 64 : ℝ) * (Real.sqrt (B / α) / (n : ℝ)) ≤
        constrainedEffWeightedSum B α n xw.1 xw.2 ∧
      constrainedEffWeightedSum B α n xw.1 xw.2 ≤
        (45 / 8 : ℝ) * (Real.sqrt (B / α) / (n : ℝ))}
  have hE1_meas : MeasurableSet E1 :=
    (measurableSet_constrainedGoodCovEvent B n).preimage measurable_fst
  obtain ⟨hE2_meas, hE2_prob⟩ := constrained_second_moment hB hn
  have hα_bnd : B / (4 * (n : ℝ) ^ 2) < α ∧ α < B / 4 := by
    refine ⟨?_, by linarith⟩
    have hB_le_n : B ≤ (n : ℝ) := (div_le_one hn_real).mp (by linarith)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlt1 : B / (4 * (n : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  obtain ⟨hE3_meas, hE3_prob⟩ := constrained_effective_dimension hn2 hB hα_bnd
  have hE1_compl : μ_sample.real E1ᶜ ≤ 1 / (100 : ℝ) := by
    have hpre : E1ᶜ = Prod.fst ⁻¹' (constrainedGoodCovEvent B n)ᶜ := rfl
    rw [hpre, Measure.real, ← Measure.fst_apply (measurableSet_constrainedGoodCovEvent B n).compl,
      sampleMeasure_fst]
    have hle := measureReal_constrainedGoodCovEvent_compl_le hB hn2
    rw [Measure.real] at hle
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 100 ≤ n)
    exact hle.trans (one_div_le_one_div_of_le (by norm_num) hn100)
  have hE2_compl : μ_sample.real E2ᶜ ≤ 1 / (100 : ℝ) := by
    linarith [hE2_prob, probReal_compl_eq_one_sub (μ := μ_sample) hE2_meas]
  have hE3_compl : μ_sample.real E3ᶜ ≤ 1 / (8 : ℝ) := by
    have hB_sqrt : (82560 : ℝ) ≤ Real.sqrt (B / α) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hα_pos]; nlinarith
    have hexp_arg : -(1 / 16512 : ℝ) * Real.sqrt (B / α) ≤ -5 := by linarith
    have hexp5 : Real.exp (-5) ≤ 1 / 32 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h32 : (32 : ℝ) ≤ Real.exp 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ zero_le_two h2 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h32
    have h4exp : 4 * Real.exp (-(1 / 16512 : ℝ) * Real.sqrt (B / α)) ≤ 1 / 8 := by
      have := Real.exp_le_exp.mpr hexp_arg; linarith
    linarith [hE3_prob, h4exp, probReal_compl_eq_one_sub (μ := μ_sample) hE3_meas]
  have hE_eq : E = E1 ∩ E2 ∩ E3 := by
    ext xw; simp only [E, E1, E2, E3, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [hE_eq]
  have hE_meas : MeasurableSet (E1 ∩ E2 ∩ E3) := (hE1_meas.inter hE2_meas).inter hE3_meas
  have hE_compl : μ_sample.real (E1 ∩ E2 ∩ E3)ᶜ ≤ 1 / 4 := by
    have hsub : (E1 ∩ E2 ∩ E3)ᶜ = (E1ᶜ ∪ E2ᶜ) ∪ E3ᶜ := by ext x; simp [or_assoc]
    rw [hsub]
    calc μ_sample.real ((E1ᶜ ∪ E2ᶜ) ∪ E3ᶜ)
        ≤ μ_sample.real (E1ᶜ ∪ E2ᶜ) + μ_sample.real E3ᶜ := measureReal_union_le _ _
      _ ≤ (μ_sample.real E1ᶜ + μ_sample.real E2ᶜ) + μ_sample.real E3ᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ 1 / 100 + 1 / 100 + 1 / 8 := add_le_add (add_le_add hE1_compl hE2_compl) hE3_compl
      _ ≤ 1 / 4 := by norm_num
  exact ⟨hE_meas, by linarith [probReal_compl_eq_one_sub (μ := μ_sample) hE_meas]⟩

private lemma constrained_keyFun_inf_value_det {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3))
    {x : Fin n → ℕ → ℝ} {w : Fin n → ℝ}
    (hx_cov : x ∈ constrainedGoodCovEvent B n)
    (hv0 : |constrainedNoiseVec n x w 0| ≤ 10 / Real.sqrt ((n : ℝ) * B))
    (heff : (3 / 64 : ℝ) * (Real.sqrt (B / 1) / (n : ℝ)) ≤
      constrainedEffWeightedSum B 1 n x w) :
    let ω : ℝ := Real.sqrt (1 - B ^ ((3 : ℝ) / 2) / (n : ℝ))
    ω ∈ Set.Icc (0 : ℝ) 1 ∧
      constrainedKeyFun hn x w ω ≤ -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) := by
  intro ω
  obtain ⟨_, _, _, hB32_le, hB_div_n, _, hlog_le, hsqrt_Bn⟩ :=
    constrainedERM_param_bounds hB hB_lo hB_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB_pos : 0 < B := by linarith
  have hB32_pos : 0 < B ^ ((3 : ℝ) / 2) / (n : ℝ) := by positivity
  have h1_ω2_nn : 0 ≤ 1 - B ^ ((3 : ℝ) / 2) / (n : ℝ) := by linarith
  have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
  have hω_le1 : ω ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  refine ⟨⟨hω_nn, hω_le1⟩, ?_⟩
  have hω_sq : ω ^ 2 = 1 - B ^ ((3 : ℝ) / 2) / (n : ℝ) := Real.sq_sqrt h1_ω2_nn
  have h1_sub_ω_le : 1 - ω ≤ B ^ ((3 : ℝ) / 2) / (n : ℝ) := by
    have h1 : 1 - ω ≤ (1 - ω) * (1 + ω) := le_mul_of_one_le_right (by linarith) (by linarith)
    nlinarith [hω_sq]
  let z : Fin n → ℝ := fun j ↦
    if j.1 = 0 then 0
    else constrainedNoiseVec n x w j.1 / (4 * (1 + 1 / (B * constrainedEigenval n j.1)))
  let Z_H2 : ℝ := ∑ j : Fin n, (z j) ^ 2 / constrainedEigenval n j.1
  let E_eff : ℝ := constrainedEffWeightedSum B 1 n x w
  have hμ_pos (j : ℕ) (hj : j < n) : 0 < constrainedEigenval n j := by
    rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]; positivity
  have hE_pos : 0 < E_eff := by
    have hsqrt_pos : 0 < Real.sqrt (B / 1) / (n : ℝ) := by positivity
    linarith [heff]
  have hz_inner : ∑ j : Fin n, constrainedNoiseVec n x w j.1 * z j = (1 / 4 : ℝ) * E_eff := by
    dsimp [E_eff]; rw [sum_fin_split_fin hn, constrainedEffWeightedSum_def, Finset.mul_sum]
    have hz0 : z ⟨0, hn⟩ = 0 := by simp [z]
    rw [hz0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    simp only [hjn, ↓reduceDIte, z, hj1, ↓reduceIte]
    have hμj := hμ_pos j hjn
    have hden_pos : 0 < 1 + 1 / (B * constrainedEigenval n j) := by positivity
    field_simp [hden_pos.ne']
  have hz_l2 : ∑ j : Fin n, (z j) ^ 2 ≤ (1 / 16 : ℝ) * E_eff := by
    dsimp [E_eff]; rw [sum_fin_split_fin hn, constrainedEffWeightedSum_def, Finset.mul_sum]
    have hz0 : z ⟨0, hn⟩ = 0 := by simp [z]
    rw [hz0, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    simp only [hjn, ↓reduceDIte, z, hj1, ↓reduceIte]
    have hμj := hμ_pos j hjn
    have hden : 1 ≤ 1 + 1 / (B * constrainedEigenval n j) :=
      le_add_of_nonneg_right (by positivity)
    have hden_pos : 0 < 1 + 1 / (B * constrainedEigenval n j) := by positivity
    rw [div_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (1 / 16 : ℝ) * ((constrainedNoiseVec n x w j) ^ 2 /
        (1 + 1 / (B * constrainedEigenval n j))) =
        (constrainedNoiseVec n x w j) ^ 2 / (16 * (1 + 1 / (B * constrainedEigenval n j))) by
          field_simp [hden_pos.ne']]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    calc 16 * (1 + 1 / (B * constrainedEigenval n j))
        ≤ 16 * (1 + 1 / (B * constrainedEigenval n j)) ^ 2 := by
          gcongr; exact le_self_pow₀ hden (by norm_num)
      _ = 16 * (1 + 1 / (B * constrainedEigenval n j)) ^ 2 := rfl
  have hZH2_le : Z_H2 ≤ (B / 16 : ℝ) * E_eff := by
    dsimp [Z_H2, E_eff]; rw [sum_fin_split_fin hn, constrainedEffWeightedSum_def, Finset.mul_sum]
    have hz0 : z ⟨0, hn⟩ = 0 := by simp [z]
    rw [hz0, zero_pow two_ne_zero, zero_div, zero_add]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    simp only [hjn, ↓reduceDIte, z, hj1, ↓reduceIte]
    have hμj := hμ_pos j hjn
    have hden_ge : 1 / (B * constrainedEigenval n j) ≤ 1 + 1 / (B * constrainedEigenval n j) :=
      by linarith
    have hmul_ge : 1 / B ≤ constrainedEigenval n j * (1 + 1 / (B * constrainedEigenval n j)) := by
      have heq : constrainedEigenval n j * (1 / (B * constrainedEigenval n j)) = 1 / B := by
        field_simp [hB_pos.ne', hμj.ne']
      calc 1 / B = constrainedEigenval n j * (1 / (B * constrainedEigenval n j)) := heq.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge hμj.le
    have hden_pos : 0 < 1 + 1 / (B * constrainedEigenval n j) := by positivity
    have hprod_ge : (16 / B) * (1 + 1 / (B * constrainedEigenval n j)) ≤
        16 * (1 + 1 / (B * constrainedEigenval n j)) ^ 2 * constrainedEigenval n j := by
      have hmul := mul_le_mul_of_nonneg_left hmul_ge
        (by positivity : 0 ≤ 16 * (1 + 1 / (B * constrainedEigenval n j)))
      calc (16 / B) * (1 + 1 / (B * constrainedEigenval n j))
          = 16 * (1 + 1 / (B * constrainedEigenval n j)) * (1 / B) := by ring
        _ ≤ 16 * (1 + 1 / (B * constrainedEigenval n j)) *
            (constrainedEigenval n j * (1 + 1 / (B * constrainedEigenval n j))) := hmul
        _ = 16 * (1 + 1 / (B * constrainedEigenval n j)) ^ 2 * constrainedEigenval n j := by ring
    rw [div_pow, div_div, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (B / 16 : ℝ) * ((constrainedNoiseVec n x w j) ^ 2 /
        (1 + 1 / (B * constrainedEigenval n j))) =
        (constrainedNoiseVec n x w j) ^ 2 /
          ((16 / B) * (1 + 1 / (B * constrainedEigenval n j))) by field_simp [hB_pos.ne']]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod_ge
  have hZH2_pos : 0 < Z_H2 := by
    have hpos_term : ∀ j : Fin n, 0 ≤ (z j) ^ 2 / constrainedEigenval n j.1 := fun j ↦
      div_nonneg (sq_nonneg _) (by rw [constrainedEigenval_apply]; split_ifs <;> positivity)
    rcases (Finset.sum_nonneg fun j _ ↦ hpos_term j).eq_or_lt with h0 | hpos
    · exfalso
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpos_term j).mp h0.symm
      have hv0_all : ∀ j ∈ Finset.Ico 1 n, constrainedNoiseVec n x w j = 0 := fun j hj ↦ by
        have hjn : j < n := (Finset.mem_Ico.mp hj).2
        have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
        have hj_zero := hterm0 ⟨j, hjn⟩ (Finset.mem_univ _)
        have hμj := hμ_pos j hjn
        have hz0 : z ⟨j, hjn⟩ = 0 := by
          by_contra hz_ne
          have : 0 < (z ⟨j, hjn⟩) ^ 2 / constrainedEigenval n j := by positivity
          linarith
        dsimp [z] at hz0; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1] at hz0
        exact (div_eq_zero_iff.mp hz0).resolve_right
          (by positivity : (0 : ℝ) < 4 * (1 + 1 / (B * constrainedEigenval n j))).ne'
      have hE0 : E_eff = 0 := by
        dsimp [E_eff]; rw [constrainedEffWeightedSum_def]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [hv0_all j hj, zero_pow two_ne_zero, zero_div]
      linarith
    · exact hpos
  let s : ℝ := min 1 (Real.sqrt ((B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2))
  have hs_pos : 0 < s := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hB32_pos hZH2_pos))
  have hs_le1 : s ≤ 1 := min_le_left _ _
  let θ : Fin n → ℝ := fun j ↦ if j.1 = 0 then ω else s * z j
  have hfeas : (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 := by
    rw [sum_fin_split_fin hn]
    have h0 : (θ ⟨0, hn⟩) ^ 2 / constrainedEigenval n 0 = ω ^ 2 := by
      simp only [θ, ↓reduceIte, constrainedEigenval_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 0 < n from hn) h]; norm_num
    have htail : ∑ j ∈ Finset.Ico 1 n, (if h : j < n then (θ ⟨j, h⟩) ^ 2 /
        constrainedEigenval n j else 0) = s ^ 2 * Z_H2 := by
      have hZ_split : Z_H2 = ∑ j ∈ Finset.Ico 1 n,
          (if h : j < n then (z ⟨j, h⟩) ^ 2 / constrainedEigenval n j else 0) := by
        dsimp [Z_H2]; rw [sum_fin_split_fin hn]; simp [z]
      rw [hZ_split, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp only [hjn, ↓reduceDIte, θ, hj1, ↓reduceIte]; ring
    have hs_sq_Z : s ^ 2 * Z_H2 ≤ B ^ ((3 : ℝ) / 2) / (n : ℝ) := by
      have hs_le_rt : s ^ 2 ≤ (B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2 := by
        calc s ^ 2 ≤ (Real.sqrt ((B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2)) ^ 2 :=
              pow_le_pow_left₀ hs_pos.le (min_le_right _ _) 2
          _ = (B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2 := Real.sq_sqrt (by positivity)
      exact (mul_le_mul_of_nonneg_right hs_le_rt hZH2_pos.le).trans_eq
        (div_mul_cancel₀ _ hZH2_pos.ne')
    rw [h0, htail]; linarith
  have hobj_le_key := constrainedKeyFun_le_of_feasible hn x w (t := ω) hfeas (by simp [θ])
  have hcov : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2 ≤
      (3 / 2 : ℝ) * ((1 / B) * (ω - 1) ^ 2 + s ^ 2 * ∑ j : Fin n, (z j) ^ 2) +
        2 * (160 * Real.log (n : ℝ) / (n : ℝ)) := by
    let H := MercerSpace (constrainedMercerSystem n)
    let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
    let f : H := constrainedMkTheta n θ
    let f_star : H := constrainedHardFn hn
    have hf_sub_norm : ‖f - f_star‖ ≤ 2 := by
      have hf1 : ‖f‖ ≤ 1 := by
        have hsq : ‖f‖ ^ 2 ≤ 1 := by rw [norm_sq_constrainedMkTheta]; exact hfeas
        nlinarith [norm_nonneg f]
      exact (norm_sub_le f f_star).trans (by linarith [norm_constrainedHardFn hn])
    have hcov0 := constrainedGoodCovEvent_empirical_sq_le hB hx_cov hf_sub_norm
    have hcoord0 : mercerCoord hM (f - f_star) 0 = ω - 1 := by
      rw [mercerCoord_sub, mercerCoord_constrainedMkTheta,
        mercerCoord_constrainedHardFn, constrainedHardTheta_apply]
      have h0n : 0 < n := hn
      simp [h0n, θ]
    have hcoord_tail : ∑ j ∈ Finset.Ico 1 n, (mercerCoord hM (f - f_star) j) ^ 2 =
        s ^ 2 * ∑ j : Fin n, (z j) ^ 2 := by
      have hz_split : ∑ j : Fin n, (z j) ^ 2 =
          ∑ j ∈ Finset.Ico 1 n, (if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) := by
        rw [sum_fin_split_fin hn]; simp [z]
      rw [hz_split, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      rw [mercerCoord_sub, mercerCoord_constrainedMkTheta,
        mercerCoord_constrainedHardFn, constrainedHardTheta_apply]
      simp [θ, hj1, hjn, mul_pow]
    have hemp_eq : ∑ i : Fin n, ((f - f_star) (x i)) ^ 2 =
        ∑ i : Fin n, (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← RKHS.eval_apply (x i), map_sub, RKHS.eval_apply, RKHS.eval_apply,
        constrainedHardFn_apply]
    rwa [hemp_eq, hcoord0, hcoord_tail] at hcov0
  have hlin_split : ∑ j : Fin n, constrainedNoiseVec n x w j.1 *
      (θ j - if j.1 = 0 then 1 else 0) =
      constrainedNoiseVec n x w 0 * (ω - 1) + s * (1 / 4 : ℝ) * E_eff := by
    rw [sum_fin_split_fin hn]
    have h0 : constrainedNoiseVec n x w (⟨0, hn⟩ : Fin n).1 *
        (θ ⟨0, hn⟩ - if (⟨0, hn⟩ : Fin n).1 = 0 then 1 else 0) =
        constrainedNoiseVec n x w 0 * (ω - 1) := by simp [θ]
    have htail : ∑ j ∈ Finset.Ico 1 n, (if h : j < n then
        constrainedNoiseVec n x w (⟨j, h⟩ : Fin n).1 *
          (θ ⟨j, h⟩ - if (⟨j, h⟩ : Fin n).1 = 0 then 1 else 0) else 0) =
        s * ((1 / 4 : ℝ) * E_eff) := by
      rw [← hz_inner, sum_fin_split_fin hn, mul_add, Finset.mul_sum]
      have hz0 : z ⟨0, hn⟩ = 0 := by simp [z]
      rw [hz0, mul_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp only [hjn, ↓reduceDIte, θ, hj1, ↓reduceIte, sub_zero]; ring
    rw [h0, htail]; ring
  have hT1 : (3 / 2 : ℝ) * ((1 / B) * (ω - 1) ^ 2) ≤
      (3 / (2 * (10 : ℝ) ^ 12)) * (Real.sqrt B / (n : ℝ)) := by
    have hsq : (ω - 1) ^ 2 ≤ (B ^ ((3 : ℝ) / 2) / (n : ℝ)) ^ 2 := by
      rw [show (ω - 1) ^ 2 = (1 - ω) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith) h1_sub_ω_le 2
    have heq : (1 / B) * (B ^ ((3 : ℝ) / 2) / (n : ℝ)) ^ 2 =
        (Real.sqrt B / (n : ℝ)) * (B ^ ((3 : ℝ) / 2) / (n : ℝ)) := by
      rw [rpow_three_halves hB_pos.le]; field_simp [hB_pos.ne', hn_pos.ne']
    calc (3 / 2 : ℝ) * ((1 / B) * (ω - 1) ^ 2)
        ≤ (3 / 2 : ℝ) * ((1 / B) * (B ^ ((3 : ℝ) / 2) / (n : ℝ)) ^ 2) := by gcongr
      _ = (3 / 2 : ℝ) * ((Real.sqrt B / (n : ℝ)) * (B ^ ((3 : ℝ) / 2) / (n : ℝ))) := by rw [heq]
      _ ≤ (3 / 2 : ℝ) * ((Real.sqrt B / (n : ℝ)) * (1 / (10 : ℝ) ^ 12)) := by gcongr
      _ = (3 / (2 * (10 : ℝ) ^ 12)) * (Real.sqrt B / (n : ℝ)) := by ring
  have hT2 : -(2 * (constrainedNoiseVec n x w 0 * (ω - 1))) ≤
      (20 / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) := by
    have h1 : -(2 * (constrainedNoiseVec n x w 0 * (ω - 1))) ≤
        2 * |constrainedNoiseVec n x w 0| * (1 - ω) := by
      have habs : constrainedNoiseVec n x w 0 ≤ |constrainedNoiseVec n x w 0| := le_abs_self _
      nlinarith only [habs, show 0 ≤ 1 - ω by linarith]
    have heq : 2 * (10 / Real.sqrt ((n : ℝ) * B)) * (B ^ ((3 : ℝ) / 2) / (n : ℝ)) =
        20 * (Real.sqrt B / (n : ℝ)) * Real.sqrt (B / (n : ℝ)) := by
      rw [rpow_three_halves hB_pos.le, Real.sqrt_mul hn_pos.le B, Real.sqrt_div hB_pos.le]
      field_simp [(Real.sqrt_pos.mpr hB_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
      rw [Real.sq_sqrt hB_pos.le]; ring
    calc -(2 * (constrainedNoiseVec n x w 0 * (ω - 1)))
        ≤ 2 * |constrainedNoiseVec n x w 0| * (1 - ω) := h1
      _ ≤ 2 * (10 / Real.sqrt ((n : ℝ) * B)) * (B ^ ((3 : ℝ) / 2) / (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv0 (by positivity)) h1_sub_ω_le
            (by linarith) (by positivity)
      _ = 20 * (Real.sqrt B / (n : ℝ)) * Real.sqrt (B / (n : ℝ)) := heq
      _ ≤ 20 * (Real.sqrt B / (n : ℝ)) * (1 / (10 : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left hsqrt_Bn (by positivity)
      _ = (20 / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) := by ring
  have h2lam : 2 * (160 * Real.log (n : ℝ) / (n : ℝ)) ≤
      (320 / (10 : ℝ) ^ 9) * (Real.sqrt B / (n : ℝ)) := by
    calc 2 * (160 * Real.log (n : ℝ) / (n : ℝ))
        ≤ 2 * (160 * (Real.sqrt B / (10 : ℝ) ^ 9) / (n : ℝ)) := by gcongr
      _ = (320 / (10 : ℝ) ^ 9) * (Real.sqrt B / (n : ℝ)) := by ring
  have hT3 : (3 / 2 : ℝ) * (s ^ 2 * ∑ j : Fin n, (z j) ^ 2) - 2 * (s * (1 / 4 : ℝ) * E_eff) ≤
      -(3 / 256 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
    have hquad : (3 / 2 : ℝ) * (s ^ 2 * ∑ j : Fin n, (z j) ^ 2) - 2 * (s * (1 / 4 : ℝ) * E_eff) ≤
        -(1 / 4 : ℝ) * (s * E_eff) := by
      have h1 : (3 / 2 : ℝ) * (s ^ 2 * ∑ j : Fin n, (z j) ^ 2) ≤
          (3 / 32 : ℝ) * s ^ 2 * E_eff := by
        have h2 := mul_le_mul_of_nonneg_left hz_l2 (by positivity : 0 ≤ (3 / 2 : ℝ) * s ^ 2)
        linarith only [h2]
      have hs2 : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_le1]
      nlinarith only [hE_pos, h1, hs2]
    refine hquad.trans ?_
    rcases hs_le1.eq_or_lt with hs1 | hs_lt1
    · rw [hs1, one_mul]
      have heff' : (3 / 64 : ℝ) * (Real.sqrt B / (n : ℝ)) ≤ E_eff := by simpa using heff
      linarith only [heff']
    · have hrt_lt1 : Real.sqrt ((B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2) < 1 := by
        by_contra hge; rw [not_lt] at hge
        have : s = 1 := min_eq_left hge
        linarith only [this, hs_lt1]
      have hs_eq : s = Real.sqrt ((B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2) :=
        min_eq_right hrt_lt1.le
      have hZ_gt : B ^ ((3 : ℝ) / 2) / (n : ℝ) < Z_H2 := by
        by_contra hle; rw [not_lt] at hle
        have h1 : 1 ≤ Real.sqrt ((B ^ ((3 : ℝ) / 2) / (n : ℝ)) / Z_H2) :=
          Real.one_le_sqrt.mpr ((one_le_div hZH2_pos).mpr hle)
        rw [← hs_eq] at h1; linarith only [h1, hs_lt1]
      have hsZ : B ^ ((3 : ℝ) / 2) / (n : ℝ) ≤ s * Z_H2 := by
        have hrt_eq : s * Z_H2 =
            Real.sqrt (B ^ ((3 : ℝ) / 2) / (n : ℝ)) * Real.sqrt Z_H2 := by
          rw [hs_eq, Real.sqrt_div hB32_pos.le]
          field_simp [(Real.sqrt_pos.mpr hZH2_pos).ne']
          rw [Real.sq_sqrt hZH2_pos.le]
        rw [hrt_eq]
        calc B ^ ((3 : ℝ) / 2) / (n : ℝ)
            = Real.sqrt (B ^ ((3 : ℝ) / 2) / (n : ℝ)) *
                Real.sqrt (B ^ ((3 : ℝ) / 2) / (n : ℝ)) := (Real.mul_self_sqrt hB32_pos.le).symm
          _ ≤ Real.sqrt (B ^ ((3 : ℝ) / 2) / (n : ℝ)) * Real.sqrt Z_H2 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ_gt.le) (Real.sqrt_nonneg _)
      have hE_ge : (16 / B) * Z_H2 ≤ E_eff := by
        have h := mul_le_mul_of_nonneg_left hZH2_le (by positivity : 0 ≤ 16 / B)
        have hid : (16 / B) * ((B / 16 : ℝ) * E_eff) = E_eff := by
          field_simp [hB_pos.ne']
        linarith only [h, hid]
      have h4 : -(1 / 4 : ℝ) * (s * E_eff) ≤ -(4 / B) * (s * Z_H2) := by
        have h := mul_le_mul_of_nonneg_left hE_ge (by positivity : 0 ≤ (1 / 4 : ℝ) * s)
        have heq : (1 / 4 : ℝ) * s * (16 / B * Z_H2) = (4 / B) * (s * Z_H2) := by ring
        linarith only [h, heq]
      have h5 : -(4 / B) * (s * Z_H2) ≤ -4 * (Real.sqrt B / (n : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hsZ (by positivity : 0 ≤ 4 / B)
        rw [rpow_three_halves hB_pos.le] at h
        have heq : (4 / B) * (B * Real.sqrt B / (n : ℝ)) = 4 * (Real.sqrt B / (n : ℝ)) := by
          field_simp [hB_pos.ne', hn_pos.ne']
        linarith only [h, heq]
      have h6 : -4 * (Real.sqrt B / (n : ℝ)) ≤ -(3 / 256 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
        nlinarith only [show 0 ≤ Real.sqrt B / (n : ℝ) by positivity]
      linarith only [h4, h5, h6]
  have hobj_bound : constrainedReducedObj n x w θ ≤ -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) := by
    rw [constrainedReducedObj_apply, hlin_split]
    have hcoeff : (3 / (2 * (10 : ℝ) ^ 12) + 20 / (10 : ℝ) ^ 6 + 320 / (10 : ℝ) ^ 9 - 3 / 256) *
        (Real.sqrt B / (n : ℝ)) ≤ -(1 / 128 : ℝ) * (Real.sqrt B / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hmul_div : -(1 / 128 : ℝ) * (Real.sqrt B / (n : ℝ)) =
        -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) := by ring
    linarith only [hcov, hT1, hT2, h2lam, hT3, hcoeff, hmul_div]
  exact hobj_le_key.trans hobj_bound

/-- Good-event refinement of `constrained_keyFun_inf_value` returning a measurable event `E` of
probability at least `3/4`. -/
theorem constrained_keyFun_inf_value_goodEvent {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    let ω : ℝ := Real.sqrt (1 - B ^ ((3 : ℝ) / 2) / (n : ℝ))
    ω ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ E : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)),
        MeasurableSet E ∧ (3 / 4 : ℝ) ≤ μ_sample.real E ∧
          ∀ xw ∈ E,
            constrainedKeyFun hn xw.1 xw.2 ω ≤ -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) := by
  intro μ_sample ω
  obtain ⟨_, _, _, hB32_le, _, _, _, _⟩ := constrainedERM_param_bounds hB hB_lo hB_hi
  have hB32_nn : 0 ≤ B ^ ((3 : ℝ) / 2) / (n : ℝ) := by positivity
  have hω_mem : ω ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩
  obtain ⟨hE_meas, hE_prob⟩ :=
    constrainedERM_three_event_prob hn hB hB_lo hB_hi 1 le_rfl (by norm_num)
  refine ⟨hω_mem, _, hE_meas, hE_prob, fun xw hxw ↦ ?_⟩
  exact (constrained_keyFun_inf_value_det hn hB hB_lo hB_hi hxw.1 hxw.2.1 hxw.2.2.1).2

/-- Minimal value upper bound:
at `ω = √(1 - B^(3/2)/n) ∈ [0, 1]`, `g(ω) ≤ -(1/128) √B / n` holds with probability at least
`3/4`. -/
theorem constrained_keyFun_inf_value {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    let ω : ℝ := Real.sqrt (1 - B ^ ((3 : ℝ) / 2) / (n : ℝ))
    ω ∈ Set.Icc (0 : ℝ) 1 ∧
      (3 / 4 : ℝ) ≤ μ_sample.real {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
        constrainedKeyFun hn xw.1 xw.2 ω ≤ -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ)} := by
  intro μ_sample ω
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  obtain ⟨hω, E, _, hE_prob, hE_sub⟩ := constrained_keyFun_inf_value_goodEvent hn hB hB_lo hB_hi
  exact ⟨hω, hE_prob.trans (measureReal_mono hE_sub)⟩

end

end Papers.arxiv_2205_02986
