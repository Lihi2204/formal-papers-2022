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

public import Papers.arxiv_2205_05077.SpatialOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_05077.CaputoConsistency
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Instability Counterexamples Refuting Literal Theorem 3.1 at Small α

Formalizes the counterexamples to literal Theorem 3.1 (`\label{t}`, eqs. `(50)`–`(51)`) at
`α = 1 / 16` and `β̄ = 1 / 2`, the invalid limit remarks in `(60a)`–`(61)` and `(73)`–`(74)`,
and standing-hypothesis non-vacuity for the smooth quadratic-in-time PDE solution under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `invalid_limit_alpha_dissipation_coeffs`: distinctness of the limit targets `1 / 4 ≠ 1 / 2` and
  strict positivity of `(1 - 2 * α)^2 / α + (1 - 4 * α)^2 / (1 + 4 * α)` on `(0, 1 / 2)`.
- `counterexampleU`, `counterexampleF`, `IsCounterexampleTwoStepSol`: smooth PDE solution
  `u(x, t) = t^2 x (1 - x)`, exact forcing, and exact two-layer discrete counterexample solution
  predicate at `α = 1 / 16`, `β̄ = 1 / 2`.
- `instabilityCounterexample_standing_nonvacuity`: standing-hypothesis non-vacuity for
  `counterexampleU` on `[0, 1] × [0, 2]`.
- `not_theorem31_literal_err_α_one_sixteenth`: refutation of literal Theorem 3.1 error estimate
  `(51)` at `α = 1 / 16` even with constants `(C, h₀, k₀)` allowed to depend on the problem data.
- `not_theorem31_literal_stability_α_one_sixteenth`: refutation of literal Theorem 3.1 stability
  estimate `(50)` at `α = 1 / 16`.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Matrix

/-! ### 1. Invalid Limit Remarks and β = 1 / 2 Caputo Weight Bounds -/

section InvalidLimitsAndCaputoWeights

/-- Non-contradiction and nonvanishing of the dissipation coefficients in `(60a)`–`(61)` and
`(73)`–`(74)`: the two simultaneous limit targets `1 / 4` and `1 / 2` are distinct, and the
combined dissipation weight `(1 - 2 * α)^2 / α + (1 - 4 * α)^2 / (1 + 4 * α)` is strictly
positive for every `α ∈ (0, 1 / 2)`. -/
theorem invalid_limit_alpha_dissipation_coeffs :
    (1 / 4 : ℝ) ≠ 1 / 2 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < (1 - 2 * α) ^ 2 / α + (1 - 4 * α) ^ 2 / (1 + 4 * α) :=
  ⟨by norm_num, fun _ hα ↦ add_pos_of_pos_of_nonneg
    (div_pos (sq_pos_of_pos (by linarith [hα.2])) hα.1)
    (div_nonneg (sq_nonneg _) (by linarith [hα.1]))⟩

private lemma gridStepT_le_one {N : ℕ} (hN : 0 < N) : gridStepT 1 N ≤ 1 :=
  (gridStepT_def 1 N).symm ▸ div_le_self zero_le_one (by exact_mod_cast hN)
private lemma gridStepX_le_one {M : ℕ} (hM : 0 < M) : gridStepX 0 1 M ≤ 1 := by
  rw [gridStepX_def, sub_zero]; exact div_le_self zero_le_one (by exact_mod_cast hM)
private lemma gridStepX_le_sixteenth {M : ℕ} (hM : 16 ≤ M) : gridStepX 0 1 M ≤ 1 / 16 := by
  rw [gridStepX_def, sub_zero, div_le_iff₀ (by positivity)]
  linarith [show (16 : ℝ) ≤ M by exact_mod_cast hM]
private lemma rpow_neg_half_sixteenth : (1 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) = 4 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show Real.sqrt (1 / 16 : ℝ) = 1 / 4 from
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)]; norm_num
private lemma gamma_three_halves_eq : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring
private lemma gamma_three_halves_gt_four_fifths : (4 / 5 : ℝ) < Real.Gamma (3 / 2 : ℝ) := by
  rw [gamma_three_halves_eq]; linarith [Real.lt_sqrt_of_sq_lt
    (by linarith [Real.pi_gt_three] : (17 / 10 : ℝ) ^ 2 < Real.pi)]

private lemma caputoHalf_pair {X : ℝ} (hX : 1 < X) :
    0 < caputoTF X (1 / 2) ∧ 0 < caputoTD X (1 / 2) - caputoTF X (1 / 2) := by
  set a := Real.sqrt (X - 1); set b := Real.sqrt X
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = X - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = X := Real.sq_sqrt (by linarith)
  have rp (y : ℝ) (hy : 0 < y) : y ^ (1 - (1 / 2 : ℝ)) = Real.sqrt y ∧
      y ^ (2 - (1 / 2 : ℝ)) = y * Real.sqrt y := ⟨by rw [show (1 - (1 / 2 : ℝ)) = 1 / 2
        by norm_num, ← Real.sqrt_eq_rpow], by rw [show (2 - (1 / 2 : ℝ)) = 1 + 1 / 2
          by norm_num, Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow]⟩
  obtain ⟨hXa, hXa3⟩ := rp (X - 1) (by linarith); obtain ⟨hXb, hXb3⟩ := rp X (by linarith)
  have htf : 6 * caputoTF X (1 / 2) * (b + a) = 4 * a ^ 2 + 5 - 4 * a * b := by
    rw [caputoTF_def, hXa, hXa3, hXb, hXb3, show (2 / (2 - (1 / 2 : ℝ))) = 4 / 3 by norm_num]
    linear_combination (8 * X - 3) * hb2 - (8 * X + 5) * ha2
  have htd : 6 * (caputoTD X (1 / 2) - caputoTF X (1 / 2)) * (b + a) = 1 + 4 * a * (b - a) := by
    rw [caputoTD_def, caputoTF_def, hXa, hXa3, hXb, hXb3, show (2 / (2 - (1 / 2 : ℝ))) = 4 / 3
      by norm_num]; linear_combination (9 - 8 * X) * hb2 + (8 * X - 1) * ha2
  have : (4 * a * b) ^ 2 < (4 * a ^ 2 + 5) ^ 2 := by nlinarith [ha2, hb2, sq_nonneg a]
  exact ⟨(mul_pos_iff_of_pos_right (add_pos hb0 ha0)).mp
      (by nlinarith [sq_nonneg a, sq_nonneg (4 * a ^ 2 + 5 - 4 * a * b), mul_pos ha0 hb0]),
    (mul_pos_iff_of_pos_right (add_pos hb0 ha0)).mp
      (by nlinarith [ha0, show a < b by nlinarith [ha0, hb0, ha2, hb2], htd])⟩

private lemma caputoCoeffFull_half_nonneg {α : ℝ} (hα : 0 < α) (n m : ℕ) :
    0 ≤ caputoCoeffFull α (1 / 2) n m := by
  by_cases hgt : 2 * n + 1 < m; · rw [caputoCoeffFull_of_gt hgt]
  by_cases hlast : m = 2 * n + 1
  · rw [hlast, caputoCoeffFull_last]
    exact (add_pos (caputoHalf_pair (by linarith)).1 (Real.rpow_pos_of_pos hα _)).le
  rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show i + i = 2 * i by omega, caputoCoeffFull_even (by omega)]
    exact (caputoHalf_pair (by linarith [(Nat.cast_le (α := ℝ)).mpr (by omega : i ≤ n)])).2.le
  · rw [caputoCoeffFull_odd (by omega)]
    exact (caputoHalf_pair (by linarith [hα, (Nat.cast_le (α := ℝ)).mpr (by omega : i ≤ n)])).1.le
private lemma caputoCoeffHalfRepaired_half_nonneg {α : ℝ} (hα : 0 < α) (n m : ℕ) :
    0 ≤ caputoCoeffHalfRepaired α (1 / 2) n m := by
  by_cases hgt : 2 * n < m; · rw [caputoCoeffHalfRepaired_of_gt hgt]
  rcases n with _ | n
  · rw [show m = 0 by omega, caputoCoeffHalfRepaired_zero_zero]; positivity
  rcases m with _ | m'
  · rw [caputoCoeffHalfRepaired_succ_zero, sub_nonneg]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  by_cases hlast : m' + 1 = 2 * (n + 1)
  · rw [hlast, caputoCoeffHalfRepaired_succ_last]
    exact (add_pos (caputoHalf_pair (by linarith)).1 (Real.rpow_pos_of_pos hα _)).le
  rcases Nat.even_or_odd m' with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [show i + i + 1 = 2 * i + 1 by omega, caputoCoeffHalfRepaired_succ_odd (by omega)]
    exact (caputoHalf_pair (by linarith [(Nat.cast_le (α := ℝ)).mpr (by omega : i ≤ n)])).2.le
  · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, caputoCoeffHalfRepaired_succ_even (by omega)]
    exact (caputoHalf_pair (by linarith [hα, (Nat.cast_le (α := ℝ)).mpr (by omega : i ≤ n)])).1.le
private lemma thetaWeightFull_half_nonneg {k α : ℝ} (hk : 0 < k) (hα : 0 < α) (n m : ℕ) :
    0 ≤ thetaWeightFull k α (1 / 2) n m := thetaWeightFull_def k α (1 / 2) n m ▸
  mul_nonneg (by positivity) (caputoCoeffFull_half_nonneg hα n m)
private lemma thetaWeightHalfRepaired_half_nonneg {k α : ℝ} (hk : 0 < k) (hα : 0 < α) (n m : ℕ) :
    0 ≤ thetaWeightHalfRepaired k α (1 / 2) n m := thetaWeightHalfRepaired_def k α (1 / 2) n m ▸
  mul_nonneg (by positivity) (caputoCoeffHalfRepaired_half_nonneg hα n m)
private lemma theta_rpow_sum_le_two {N n : ℕ} (hN : 0 < N) (hn : n < N) {s : ℝ}
    (hs : s ≤ ((n : ℝ) + 1 + 1 / 16) ^ (1 / 2 : ℝ)) :
    gridStepT 1 N ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) * s ≤ 2 := by
  set k := gridStepT 1 N; have hk : 0 < k := gridStepT_pos zero_lt_one hN
  have h1 : k * ((n : ℝ) + 1) ≤ 1 := by
    rw [show k = gridStepT 1 N from rfl, gridStepT_def, one_div, inv_mul_le_one₀ (by positivity)]
    exact_mod_cast hn
  have hle : k ^ (1 / 2 : ℝ) * s ≤ 5 / 4 := (mul_le_mul_of_nonneg_left hs
    (Real.rpow_nonneg hk.le _)).trans_eq (Real.mul_rpow hk.le (by positivity)).symm |>.trans
      (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
          exact ⟨by norm_num, by linarith [gridStepT_le_one hN]⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_trans (by norm_num) gamma_three_halves_gt_four_fifths)]
  linarith [gamma_three_halves_gt_four_fifths]
private lemma thetaWeightFull_sum_le_two {N n : ℕ} (hN : 0 < N) (hn : n < N) :
    ∑ m ∈ Finset.range (2 * n + 2), thetaWeightFull (gridStepT 1 N) (1 / 16) (1 / 2) n m ≤ 2 := by
  simp_rw [thetaWeightFull_def, ← Finset.mul_sum, caputoCoeffFull_sum_eq,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num]
  exact theta_rpow_sum_le_two hN hn le_rfl
private lemma thetaWeightHalfRepaired_sum_le_two {N n : ℕ} (hN : 0 < N) (hn : n < N) :
    ∑ m ∈ Finset.range (2 * n + 1),
      thetaWeightHalfRepaired (gridStepT 1 N) (1 / 16) (1 / 2) n m ≤ 2 := by
  simp_rw [thetaWeightHalfRepaired_def, ← Finset.mul_sum, caputoCoeffHalfRepaired_sum_eq,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num]
  exact theta_rpow_sum_le_two hN hn
    (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
private lemma thetaWeightInitAlpha_le_three {N : ℕ} (hN : 0 < N) :
    thetaWeightInitAlpha (gridStepT 1 N) (1 / 16) (1 / 2) ≤ 3 := by
  have hsqrt_k : gridStepT 1 N ^ (1 - (1 / 2 : ℝ)) ≤ 1 := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [gridStepT_le_one hN]⟩
  rw [thetaWeightInitAlpha_def, rpow_neg_half_sixteenth,
    show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, div_mul_eq_mul_div,
    div_le_iff₀ (lt_trans (by norm_num) gamma_three_halves_gt_four_fifths)]
  nlinarith [gamma_three_halves_gt_four_fifths]

end InvalidLimitsAndCaputoWeights

/-! ### 2. Alternating Perron Eigenvector for `discreteAdvDiffOp` -/

section AlternatingPerronEigenvector

private def perronMatrix (M : ℕ) (h : ℝ) : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ :=
  pentadiagMatrix M (5 / 2) ((16 + 8 * h) / 12) ((1 + h) / 12) ((16 - 8 * h) / 12) ((1 - h) / 12)
private lemma perronMatrix_nonneg {M : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (i j : Fin (M - 3)) : 0 ≤ perronMatrix M h i j := by
  rw [perronMatrix, pentadiagMatrix_apply]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    split_ifs <;> linarith
private lemma sum_fin_ite_eq {K : ℕ} (P : ℕ → Prop) [DecidablePred P] (k₀ : ℤ)
    (hP : ∀ i : Fin K, P i.1 ↔ (i.1 : ℤ) = k₀) (c : ℝ) (f : ℤ → ℝ) :
    (∑ i : Fin K, (if P i.1 then c else 0) * f i.1) =
      if 0 ≤ k₀ ∧ k₀ < K then c * f k₀ else 0 := by
  split_ifs with h0
  · rw [Finset.sum_eq_single ⟨k₀.toNat, by omega⟩ (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr
        fun h ↦ absurd (Fin.ext (by have := (hP i).mp h; dsimp; omega)) hi, zero_mul]) (by simp),
      ite_eq_left_iff.mpr fun h ↦ absurd ((hP _).mpr (by dsimp; omega)) h,
      show ((k₀.toNat : ℕ) : ℤ) = k₀ by omega]
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦
      absurd ⟨by have := (hP i).mp h; omega, by have := (hP i).mp h; have := i.isLt; omega⟩ h0,
      zero_mul]
private lemma sum_perronMatrix_col_eq {M : ℕ} (h : ℝ) (j : Fin (M - 3)) (f : ℤ → ℝ) :
    ∑ i : Fin (M - 3), perronMatrix M h i j * f (i.1 : ℤ) =
      (if 0 ≤ (j.1 : ℤ) + 2 ∧ (j.1 : ℤ) + 2 < ((M - 3 : ℕ) : ℤ) then
        ((1 - h) / 12) * f ((j.1 : ℤ) + 2) else 0) +
      (if 0 ≤ (j.1 : ℤ) + 1 ∧ (j.1 : ℤ) + 1 < ((M - 3 : ℕ) : ℤ) then
        ((16 - 8 * h) / 12) * f ((j.1 : ℤ) + 1) else 0) +
      (if 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < ((M - 3 : ℕ) : ℤ) then (5 / 2) * f (j.1 : ℤ) else 0) +
      (if 0 ≤ (j.1 : ℤ) - 1 ∧ (j.1 : ℤ) - 1 < ((M - 3 : ℕ) : ℤ) then
        ((16 + 8 * h) / 12) * f ((j.1 : ℤ) - 1) else 0) +
      (if 0 ≤ (j.1 : ℤ) - 2 ∧ (j.1 : ℤ) - 2 < ((M - 3 : ℕ) : ℤ) then
        ((1 + h) / 12) * f ((j.1 : ℤ) - 2) else 0) := by
  have hs (P : ℕ → Prop) [DecidablePred P] (k₀ : ℤ) (c : ℝ)
      (hP : ∀ i : Fin (M - 3), P i.1 ↔ (i.1 : ℤ) = k₀) := sum_fin_ite_eq P k₀ hP c f
  simp_rw [perronMatrix, pentadiagMatrix_apply, add_mul, Finset.sum_add_distrib]
  rw [hs (fun i ↦ j.1 + 2 = i) ((j.1 : ℤ) + 2) _ (fun _ ↦ by omega),
    hs (fun i ↦ j.1 + 1 = i) ((j.1 : ℤ) + 1) _ (fun _ ↦ by omega),
    hs (fun i ↦ j.1 = i) (j.1 : ℤ) _ (fun _ ↦ by omega),
    hs (fun i ↦ i + 1 = j.1) ((j.1 : ℤ) - 1) _ (fun _ ↦ by omega),
    hs (fun i ↦ i + 2 = j.1) ((j.1 : ℤ) - 2) _ (fun _ ↦ by omega)]
private lemma perronMatrix_col_sum_le {M : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (j : Fin (M - 3)) : ∑ i : Fin (M - 3), perronMatrix M h i j ≤ 16 / 3 := by
  have hle {P : Prop} [Decidable P] {c : ℝ} (hc : 0 ≤ c) : (if P then c else 0) ≤ c := by
    split_ifs <;> linarith
  have hsum := sum_perronMatrix_col_eq h j (fun _ ↦ 1); simp only [mul_one] at hsum; rw [hsum]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (hle ?_) (hle ?_)) (hle ?_))
    (hle ?_)) (hle ?_)).trans (by linarith) <;> linarith
private def zInt (dim : ℕ) (k : ℤ) : ℝ := ((k : ℝ) + 1) * ((dim : ℝ) - k)
private lemma zInt_le_ite {dim : ℕ} {c : ℝ} (hc : 0 ≤ c) (k : ℤ) :
    c * zInt dim k ≤ if 0 ≤ k ∧ k < dim then c * zInt dim k else 0 := by
  split_ifs with h
  · exact le_rfl
  · rw [zInt]; refine mul_nonpos_of_nonneg_of_nonpos hc ?_
    rcases not_and_or.mp h with hk | hk
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : k + 1 ≤ 0))
        (by exact_mod_cast (by omega : 0 ≤ (dim : ℤ) - k))
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (by omega : 0 ≤ k + 1))
        (by exact_mod_cast (by omega : (dim : ℤ) - k ≤ 0))
private lemma perronMatrix_transpose_mulVec_z {M : ℕ} (hM : 20 ≤ M) :
    let h := gridStepX 0 1 M; let dim := M - 3
    let z : Fin dim → ℝ := fun i ↦ zInt dim (i.1 : ℤ)
    ∀ j : Fin dim, 5 * z j ≤ ((perronMatrix M h)ᵀ *ᵥ z) j := by
  intro h dim z j; have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hh1 : h ≤ 1 := gridStepX_le_one (by omega)
  have hhM : (M : ℝ) * h = 1 := by simpa using mul_gridStepX (L₀ := 0) (L := 1) (by omega : 0 < M)
  have hn_mul : (dim : ℝ) * h ≤ 1 := by
    rw [show dim = M - 3 by rfl, Nat.cast_sub (by omega)]; nlinarith [hhM, hh0]
  have hge : ((1 - h) / 12) * zInt dim ((j.1 : ℤ) + 2) +
      ((16 - 8 * h) / 12) * zInt dim ((j.1 : ℤ) + 1) + (5 / 2) * zInt dim (j.1 : ℤ) +
      ((16 + 8 * h) / 12) * zInt dim ((j.1 : ℤ) - 1) +
      ((1 + h) / 12) * zInt dim ((j.1 : ℤ) - 2) ≤ ((perronMatrix M h)ᵀ *ᵥ z) j := by
    change _ ≤ ∑ i : Fin dim, perronMatrix M h i j * zInt dim i.1; rw [sum_perronMatrix_col_eq]
    refine add_le_add (add_le_add (add_le_add (add_le_add (zInt_le_ite ?_ _) (zInt_le_ite ?_ _))
      (zInt_le_ite ?_ _)) (zInt_le_ite ?_ _)) (zInt_le_ite ?_ _) <;> linarith
  dsimp only [z, zInt] at hge ⊢; push_cast at hge ⊢
  set d : ℝ := (dim : ℝ); set k : ℝ := (j.1 : ℝ)
  have hdim17 : (17 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (by omega : 17 ≤ dim)
  have hk_lt : k + 1 ≤ d := by dsimp [d, k]; exact_mod_cast j.isLt
  have hkd : (17 : ℝ) ≤ (k + 1) * (d - k) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg j.1) (by linarith : 0 ≤ d - 1 - k)]
  nlinarith [hge, hkd, hn_mul, mul_nonneg hh0.le (Nat.cast_nonneg j.1), show
    ((1 - h) / 12 * ((k + 2 + 1) * (d - (k + 2))) + (16 - 8 * h) / 12 * ((k + 1 + 1) *
      (d - (k + 1))) + 5 / 2 * ((k + 1) * (d - k)) + (16 + 8 * h) / 12 * ((k - 1 + 1) *
      (d - (k - 1))) + (1 + h) / 12 * ((k - 2 + 1) * (d - (k - 2)))) - 5 * ((k + 1) * (d - k)) =
      (4 * ((k + 1) * (d - k)) - 40 + 20 * (h * (2 * k + 1 - d))) / 12 by ring]

private lemma exists_perron_eigenvector {M : ℕ} (hM : 20 ≤ M) :
    let h := gridStepX 0 1 M; let dim := M - 3
    ∃ (w : Fin dim → ℝ) (lam : ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ 5 ≤ lam ∧ lam ≤ 16 / 3 ∧
      perronMatrix M h *ᵥ w = lam • w ∧ 1 / ((M : ℝ) * (6 : ℝ) ^ M) ≤ w ⟨0, by omega⟩ := by
  intro h dim; have hdim_pos : 0 < dim := by omega
  have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hh1 : h ≤ 1 / 16 := gridStepX_le_sixteenth (by omega)
  let Δ : Set (Fin dim → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let P := perronMatrix M h; let S : (Fin dim → ℝ) → ℝ := fun w ↦ ∑ i, (P *ᵥ w) i
  have hP_nn (i j : Fin dim) : 0 ≤ P i j := perronMatrix_nonneg hh0.le (by linarith) i j
  have hS_ge : ∀ w ∈ Δ, 5 / 2 ≤ S w := fun w hw ↦ by
    rw [← mul_one (5 / 2 : ℝ), ← hw.2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (5 / 2 : ℝ) * w i = P i i * w i by
      dsimp [P]; rw [perronMatrix, pentadiagMatrix_apply]; split_ifs <;> first | omega | norm_num]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP_nn i j) (hw.1 j)) (Finset.mem_univ i)
  have hΔ_closed : IsClosed Δ := (show Δ = (⋂ i, {w : Fin dim → ℝ | 0 ≤ w i}) ∩
      {w | ∑ i, w i = 1} by ext; simp [Δ]) ▸ (isClosed_iInter fun i ↦
        isClosed_Ici.preimage (continuous_apply i)).inter
          (isClosed_singleton.preimage (by fun_prop))
  have hΔ_sub : Δ ⊆ Metric.closedBall (0 : Fin dim → ℝ) 1 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ (Real.norm_eq_abs _).symm ▸ (abs_of_nonneg (hw.1 i)).symm ▸
      (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  have hΔ_conv : Convex ℝ Δ := fun w₁ hw₁ w₂ hw₂ a b ha hb _ ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2, hw₂.2]; linarith⟩
  have hP_cont : Continuous fun w : Fin dim → ℝ ↦ P *ᵥ w := by
    change Continuous fun w : Fin dim → ℝ ↦ fun i : Fin dim ↦ ∑ j, P i j * w j; fun_prop
  have hS_cont : Continuous S := by change Continuous fun w ↦ ∑ i, (P *ᵥ w) i; fun_prop
  obtain ⟨w, hwΔ, hFw⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    ((isCompact_closedBall 0 1).of_isClosed_subset hΔ_closed hΔ_sub) hΔ_conv
    ⟨Pi.single ⟨0, hdim_pos⟩ 1, fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      by simp⟩
    ((hS_cont.continuousOn.inv₀ fun w hw ↦ by linarith [hS_ge w hw]).smul hP_cont.continuousOn)
    fun w hw ↦ have hSw : 0 < S w := by linarith [hS_ge w hw]
      ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hSw.le) (by
          change 0 ≤ ∑ j, P i j * w j
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_nn i j) (hw.1 j)),
       by change ∑ i, (S w)⁻¹ * (P *ᵥ w) i = 1; rw [← Finset.mul_sum, inv_mul_cancel₀ hSw.ne']⟩
  set lam := S w; have hlam_pos : 0 < lam := by linarith [hS_ge w hwΔ]
  have heig : P *ᵥ w = lam • w := by
    have h1 := congrArg (lam • ·) hFw; change lam • (lam⁻¹ • (P *ᵥ w)) = lam • w at h1
    rwa [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul] at h1
  have hlam_le : lam ≤ 16 / 3 := by
    rw [show lam = ∑ j : Fin dim, w j * ∑ i : Fin dim, P i j by
      simp only [lam, S, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, mul_comm (w _)]; rfl]
    exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (perronMatrix_col_sum_le hh0.le
      (by linarith) j) (hwΔ.1 j)).trans_eq (by rw [← Finset.sum_mul, hwΔ.2, one_mul])
  let z : Fin dim → ℝ := fun i ↦ zInt dim (i.1 : ℤ)
  have hz_pos (i) : 0 < z i := mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast i.isLt))
  have h5lam : 5 ≤ lam := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by_contra fun hno ↦ by
      push Not at hno; linarith [hwΔ.2, Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hno i]
    have hzw_pos : 0 < z ⬝ᵥ w := lt_of_lt_of_le (mul_pos (hz_pos i₀) hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hz_pos i).le (hwΔ.1 i)) (Finset.mem_univ i₀))
    have h1 : 5 * (z ⬝ᵥ w) ≤ (Pᵀ *ᵥ z) ⬝ᵥ w := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (perronMatrix_transpose_mulVec_z hM j) (hwΔ.1 j)
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
      heig, dotProduct_smul, smul_eq_mul] at h1; nlinarith
  have hw_pow (k : ℕ) (hk : k < dim) : w ⟨k, hk⟩ ≤ (6 : ℝ) ^ k * w ⟨0, hdim_pos⟩ := by
    induction k with | zero => simp | succ k ih =>
      have hrow : ∑ j, P ⟨k, by omega⟩ j * w j = lam * w ⟨k, by omega⟩ := congrFun heig _
      have hP_ge : (1 : ℝ) ≤ P ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        dsimp only [P]; rw [perronMatrix, pentadiagMatrix_apply]
        dsimp; split_ifs <;> first | omega | linarith
      have hle := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP_nn ⟨k, by omega⟩ j) (hwΔ.1 j))
        (Finset.mem_univ ⟨k + 1, hk⟩)
      rw [pow_succ']; nlinarith [ih (by omega), hwΔ.1 ⟨k + 1, hk⟩, hwΔ.1 ⟨k, by omega⟩, hrow,
        hP_ge, hle, hlam_le, pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) k]
  have hw0_ge : 1 / ((M : ℝ) * (6 : ℝ) ^ M) ≤ w ⟨0, hdim_pos⟩ := by
    rw [div_le_iff₀ (by positivity)]; have hw00 := hwΔ.1 ⟨0, hdim_pos⟩
    have hbd : (1 : ℝ) ≤ dim * ((6 : ℝ) ^ M * w ⟨0, hdim_pos⟩) := by
      rw [← hwΔ.2]; exact (Finset.sum_le_sum fun i _ ↦ (hw_pow i.1 i.isLt).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (by have := i.isLt; omega : i.1 ≤ M)) hw00)).trans_eq (by simp)
    nlinarith [hbd, (show (dim : ℝ) ≤ M by exact_mod_cast (by omega : dim ≤ M)),
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) M) hw00]
  exact ⟨w, lam, hwΔ.1, hwΔ.2, h5lam, hlam_le, heig, hw0_ge⟩

private def altVec {M : ℕ} (w : Fin (M - 3) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ if hj : 2 ≤ j.1 ∧ j.1 ≤ M - 2 then (-1 : ℝ) ^ j.1 * w ⟨j.1 - 2, by omega⟩ else 0
private lemma valAt_altVec_interior {M j : ℕ} (hj2 : 2 ≤ j) (hjM : j ≤ M - 2)
    (w : Fin (M - 3) → ℝ) : valAt (altVec w) j = (-1 : ℝ) ^ j * w ⟨j - 2, by omega⟩ := by
  rw [valAt_of_le _ (by omega : j ≤ M), altVec]; dsimp only; split_ifs <;> first | rfl | omega
private lemma gridNorm_altVec_le_one {M : ℕ} (hM : 20 ≤ M) {w : Fin (M - 3) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : gridNorm (gridStepX 0 1 M) (altVec w) ≤ 1 := by
  have hsum_w : ∑ j ∈ Finset.Icc 2 (M - 2), valAt (altVec w) j * valAt (altVec w) j ≤ 1 := by
    rw [Finset.sum_bij (fun j hj ↦ ⟨j - 2, by simp only [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ e ↦ by
        simp only [Finset.mem_Icc] at h₁ h₂; have := congrArg Fin.val e; dsimp at this; omega)
      (fun i _ ↦ ⟨i.1 + 2, Finset.mem_Icc.mpr (by omega), Fin.ext (by simp)⟩)
      (g := fun i : Fin (M - 3) ↦ w i ^ 2) fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; rw [valAt_altVec_interior hj.1 hj.2]
        have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        linear_combination w ⟨j - 2, by omega⟩ ^ 2 * hsq]
    exact (Finset.sum_le_sum fun i _ ↦ by nlinarith [hw0 i,
      (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)).trans hw1.le]).trans hw1.le
  rw [gridNorm_def, gridNormSq_def, gridInner_def]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by
    nlinarith [gridStepX_nonneg (L₀ := 0) (L := 1) (M := M) zero_le_one, hsum_w,
      gridStepX_le_one (by omega : 0 < M)]⟩
private lemma valAt_eq_zero_of_not_Icc {M k : ℕ} {v : Fin (M + 1) → ℝ}
    (hv : HasHomogeneousTwoLayerBC v) (hk : ¬(2 ≤ k ∧ k ≤ M - 2)) : valAt v k = 0 := by
  have hbc := (hasHomogeneousTwoLayerBC_iff v).mp hv; by_cases hkM : M < k
  · exact valAt_of_gt v hkM
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = M - 1 ∨ k = M) with rfl | rfl | h1 | h2 <;>
      [exact hbc.1; exact hbc.2.1; exact h1 ▸ hbc.2.2.1; exact h2 ▸ hbc.2.2.2]
private lemma sum_Icc_valAt_shift_pair {M s : ℕ} (hs : s ≤ 2) {v : Fin (M + 1) → ℝ}
    (hv : HasHomogeneousTwoLayerBC v) {f : ℕ → ℝ} (hf : ∀ k, ¬(2 ≤ k ∧ k ≤ M - 2) → f k = 0) :
    (∑ j ∈ Finset.Icc 2 (M - 2), valAt v (j + s) * f j =
      ∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * f (r - s)) ∧
    (∑ j ∈ Finset.Icc 2 (M - 2), valAt v (j - s) * f j =
      ∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * f (r + s)) := by
  have hshift (a b : ℕ → ℝ) (ha : ∀ k, ¬(2 ≤ k ∧ k ≤ M - 2) → a k = 0)
      (hb : ∀ k, ¬(2 ≤ k ∧ k ≤ M - 2) → b k = 0) :
      ∑ j ∈ Finset.Icc 2 (M - 2), a (j + s) * b j =
        ∑ r ∈ Finset.Icc 2 (M - 2), a r * b (r - s) := by
    have hsub (K : ℕ) (hK : M ≤ K) (g : ℕ → ℝ) (hg : ∀ k, ¬(2 ≤ k ∧ k ≤ M - 2) → g k = 0) :=
      Finset.sum_subset (s₁ := Finset.Icc 2 (M - 2)) (s₂ := Finset.range K)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        fun k _ hk ↦ hg k (by simpa only [Finset.mem_Icc] using hk)
    rw [hsub (M + 1) (by omega) _ fun k hk ↦ by rw [hb k hk, mul_zero],
      hsub (s + (M + 1)) (by omega) _ fun k hk ↦ by rw [ha k hk, zero_mul],
      Finset.sum_range_add (fun r ↦ a r * b (r - s)) s (M + 1), Finset.sum_eq_zero
        (s := Finset.range s) fun r hr ↦ by rw [ha r (by simp at hr; omega), zero_mul], zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm s j, Nat.add_sub_cancel]
  exact ⟨hshift (valAt v) f (fun _ ↦ valAt_eq_zero_of_not_Icc hv) hf, by simpa only [mul_comm]
    using (hshift f (valAt v) hf (fun _ ↦ valAt_eq_zero_of_not_Icc hv)).symm⟩
private def extW {M : ℕ} (w : Fin (M - 3) → ℝ) (r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < M - 3 then w ⟨r.toNat, by omega⟩ else 0
private lemma extW_nat {M : ℕ} (w : Fin (M - 3) → ℝ) {k : ℕ} (hk : k < M - 3) :
    extW w (k : ℤ) = w ⟨k, hk⟩ := by dsimp only [extW]; split_ifs <;> [congr 1; omega]
private lemma perronMatrix_row_eq {M : ℕ} (h : ℝ) (w : Fin (M - 3) → ℝ) (i : Fin (M - 3)) :
    (perronMatrix M h *ᵥ w) i = ((1 - h) * extW w ((i.1 : ℤ) - 2) +
      (16 - 8 * h) * extW w ((i.1 : ℤ) - 1) + 30 * extW w (i.1 : ℤ) +
      (16 + 8 * h) * extW w ((i.1 : ℤ) + 1) + (1 + h) * extW w ((i.1 : ℤ) + 2)) / 12 := by
  have hs (P : ℕ → Prop) [DecidablePred P] (k₀ : ℤ) (c : ℝ)
      (hP : ∀ k : Fin (M - 3), P k.1 ↔ (k.1 : ℤ) = k₀) :
      (∑ k : Fin (M - 3), (if P k.1 then c else 0) * extW w k.1) = c * extW w k₀ := by
    rw [sum_fin_ite_eq P k₀ hP]; split_ifs <;> [rfl; (dsimp [extW]; split_ifs <;> [omega; simp])]
  change (∑ k : Fin (M - 3), perronMatrix M h i k * w k) = _
  simp_rw [fun k : Fin (M - 3) ↦ (extW_nat w k.isLt).symm, perronMatrix, pentadiagMatrix_apply,
    add_mul, Finset.sum_add_distrib]
  rw [hs (fun k ↦ k + 2 = i.1) ((i.1 : ℤ) - 2) _ (fun _ ↦ by omega),
    hs (fun k ↦ k + 1 = i.1) ((i.1 : ℤ) - 1) _ (fun _ ↦ by omega),
    hs (fun k ↦ k = i.1) (i.1 : ℤ) _ (fun _ ↦ by omega),
    hs (fun k ↦ i.1 + 1 = k) ((i.1 : ℤ) + 1) _ (fun _ ↦ by omega),
    hs (fun k ↦ i.1 + 2 = k) ((i.1 : ℤ) + 2) _ (fun _ ↦ by omega)]; ring_nf
private lemma gridInner_discreteAdvDiffOp_altVec {M : ℕ} (hM : 20 ≤ M) {w : Fin (M - 3) → ℝ}
    {lam : ℝ} (heig : perronMatrix M (gridStepX 0 1 M) *ᵥ w = lam • w)
    {v : Fin (M + 1) → ℝ} (hv : HasHomogeneousTwoLayerBC v) : let h := gridStepX 0 1 M
    gridInner h (discreteAdvDiffOp h v) (altVec w) =
      -(lam / h ^ 2) * gridInner h v (altVec w) := by
  intro h; have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  let fw : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * extW w ((r : ℤ) - 2)
  have hfw_out : ∀ k, ¬(2 ≤ k ∧ k ≤ M - 2) → fw k = 0 := fun k hk ↦ by
    dsimp only [fw, extW]; split_ifs <;> [omega; simp]
  have hwext (j : ℕ) (hj2 : 2 ≤ j) (hjM : j ≤ M - 2) : valAt (altVec w) j = fw j := by
    rw [valAt_altVec_interior hj2 hjM]; dsimp only [fw]
    rw [← extW_nat w (by omega), show ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 by omega]
  have hterm : ∀ j ∈ Finset.Icc 2 (M - 2),
      valAt (discreteAdvDiffOp h v) j * valAt (altVec w) j = (1 / (12 * h ^ 2)) *
        ((-(1 - h)) * (valAt v (j + 2) * fw j) + (16 - 8 * h) * (valAt v (j + 1) * fw j) +
         (-30) * (valAt v j * fw j) + (16 + 8 * h) * (valAt v (j - 1) * fw j) +
         (-(1 + h)) * (valAt v (j - 2) * fw j)) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [valAt_discreteAdvDiffOp h v (by omega),
      valAt_fourthOrderSecondDiff h v (by omega), valAt_fourthOrderFirstDiff h v (by omega),
      hwext j hj.1 hj.2]; field_simp [hh0.ne']; ring
  obtain ⟨hsh2a, hsh2b⟩ := sum_Icc_valAt_shift_pair (s := 2) le_rfl hv hfw_out
  obtain ⟨hsh1a, hsh1b⟩ := sum_Icc_valAt_shift_pair (s := 1) (by omega) hv hfw_out
  have heig_row (r : ℕ) (hr2 : 2 ≤ r) (hrM : r ≤ M - 2) :
      ((1 - h) * extW w ((r : ℤ) - 4) + (16 - 8 * h) * extW w ((r : ℤ) - 3) +
        30 * extW w ((r : ℤ) - 2) + (16 + 8 * h) * extW w ((r : ℤ) - 1) +
        (1 + h) * extW w (r : ℤ)) / 12 = lam * extW w ((r : ℤ) - 2) := by
    have hrow := congrFun heig ⟨r - 2, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, perronMatrix_row_eq, show gridStepX 0 1 M = h from rfl]
      at hrow
    rw [← extW_nat w (by omega : r - 2 < M - 3), show ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 by omega]
      at hrow; rw [← hrow]; ring_nf
  rw [gridInner_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsh2a, hsh1a, hsh1b, hsh2b, gridInner_def]
  have hcomb : (-(1 - h)) * (∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * fw (r - 2)) +
      (16 - 8 * h) * (∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * fw (r - 1)) +
      (-30) * (∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * fw r) +
      (16 + 8 * h) * (∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * fw (r + 1)) +
      (-(1 + h)) * (∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * fw (r + 2)) =
      -12 * lam * ∑ r ∈ Finset.Icc 2 (M - 2), valAt v r * valAt (altVec w) r := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
    have hp2 : (-1 : ℝ) ^ (r - 2) = (-1 : ℝ) ^ r := by
      nth_rw 2 [← Nat.sub_add_cancel hr.1]; rw [pow_add]; simp
    have hp1 : (-1 : ℝ) ^ (r - 1) = -(-1 : ℝ) ^ r := by
      nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ r)]; rw [pow_succ]; ring
    rw [hwext r hr.1 hr.2]; dsimp only [fw]
    rw [hp2, hp1, Nat.cast_sub hr.1, Nat.cast_sub (by omega : 1 ≤ r), pow_succ, pow_add]
    push_cast; rw [show (r : ℤ) - 2 - 2 = r - 4 by ring, show (r : ℤ) - 1 - 2 = r - 3 by ring,
      show (r : ℤ) + 1 - 2 = r - 1 by ring, show (r : ℤ) + 2 - 2 = r by ring]
    linear_combination -12 * (valAt v r * (-1 : ℝ) ^ r) * heig_row r hr.1 hr.2
  rw [hcomb]; field_simp [hh0.ne']

end AlternatingPerronEigenvector

/-! ### 3. Polynomial Exactness and Boundary Telescoping Against `altVec` -/

section PolynomialBoundaryTelescoping

private def phi (x : ℝ) : ℝ := x * (1 - x)
private def Lphi (x : ℝ) : ℝ := 2 * x - 3
private def L2phi (_ : ℝ) : ℝ := -2

private lemma gridInner_eq_of_interior {M : ℕ} (h : ℝ) (u v z : Fin (M + 1) → ℝ)
    (huv : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt u j = valAt v j) :
    gridInner h u z = gridInner h v z := by
  rw [gridInner_def, gridInner_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [huv j hj.1 hj.2]
private lemma valAt_discreteAdvDiffOp_poly2 {M j : ℕ} (a b c : ℝ) (hj2 : 2 ≤ j)
    (hjM : j + 2 ≤ M) : let h := gridStepX 0 1 M
    valAt (discreteAdvDiffOp h (sampleGrid 0 h M (fun x ↦ a * x ^ 2 + b * x + c))) j =
      2 * a - (2 * a * gridNodeX 0 h j + b) := by
  intro h; obtain ⟨hx1, hx2, hxm1, hxm2⟩ := gridNodeX_stencil_shifts (L₀ := 0) (h := h) hj2
  have hh : h ≠ 0 := (gridStepX_pos (L₀ := 0) (L := 1) (M := M) zero_lt_one (by omega)).ne'
  rw [valAt_discreteAdvDiffOp h _ (by omega), valAt_fourthOrderSecondDiff h _ (by omega),
    valAt_fourthOrderFirstDiff h _ (by omega)]; simp (disch := omega) only [valAt_sampleGrid]
  rw [hx1, hx2, hxm1, hxm2]; field_simp [hh]; ring
private lemma gridInner_discreteAdvDiffOp_poly_eq {M : ℕ} {g Lg : ℝ → ℝ} (w : Fin (M - 3) → ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt (discreteAdvDiffOp (gridStepX 0 1 M)
      (sampleGrid 0 (gridStepX 0 1 M) M g)) j = Lg (gridNodeX 0 (gridStepX 0 1 M) j)) :
    gridInner (gridStepX 0 1 M) (discreteAdvDiffOp (gridStepX 0 1 M)
      (sampleGrid 0 (gridStepX 0 1 M) M g)) (altVec w) =
      gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M Lg) (altVec w) :=
  gridInner_eq_of_interior _ _ _ _ fun j hj2 hjM ↦
    (hg j hj2 hjM).trans (valAt_sampleGrid _ (by omega)).symm
private def splitInt {M : ℕ} (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ if 2 ≤ j.1 ∧ j.1 ≤ M - 2 then v j else 0
private def splitBnd {M : ℕ} (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ if 2 ≤ j.1 ∧ j.1 ≤ M - 2 then 0 else v j
private lemma splitInt_add_splitBnd {M : ℕ} (v : Fin (M + 1) → ℝ) :
    splitInt v + splitBnd v = v := by
  ext j; simp only [Pi.add_apply, splitInt, splitBnd]; split_ifs <;> ring
private lemma hasHomogeneousTwoLayerBC_splitInt {M : ℕ} (hM : 4 ≤ M) (v : Fin (M + 1) → ℝ) :
    HasHomogeneousTwoLayerBC (splitInt v) :=
  have hz {j : ℕ} (hjM : j ≤ M) (hj : ¬(2 ≤ j ∧ j ≤ M - 2)) : valAt (splitInt v) j = 0 := by
    rw [valAt_of_le _ hjM]; simp [splitInt, hj]
  (hasHomogeneousTwoLayerBC_iff _).mpr ⟨hz (by omega) (by omega), hz (by omega) (by omega),
    hz (by omega) (by omega), hz le_rfl (by omega)⟩
private lemma gridInner_splitInt_altVec {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (w : Fin (M - 3) → ℝ) : gridInner h (splitInt v) (altVec w) = gridInner h v (altVec w) :=
  gridInner_eq_of_interior _ _ _ _ fun j hj2 hjM ↦ by
    rw [valAt_of_le (splitInt v) (by omega), valAt_of_le v (by omega), splitInt]; simp [hj2, hjM]
private lemma gridInner_discreteAdvDiffOp_splitBnd_altVec {M : ℕ} (hM : 20 ≤ M)
    (hMeven : Even M) (v : Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) : let h := gridStepX 0 1 M
    gridInner h (discreteAdvDiffOp h (splitBnd v)) (altVec w) = (1 / (12 * h)) *
      (((16 + 8 * h) * valAt v 1 - (1 + h) * valAt v 0) * w ⟨0, by omega⟩ +
       (1 + h) * valAt v 1 * w ⟨1, by omega⟩ + (1 - h) * valAt v (M - 1) * w ⟨M - 5, by omega⟩ +
       ((16 - 8 * h) * valAt v (M - 1) - (1 - h) * valAt v M) * w ⟨M - 4, by omega⟩) := by
  intro h; have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega); obtain ⟨q, rfl⟩ := hMeven
  have hsb0 {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ q + q - 2) : valAt (splitBnd v) k = 0 := by
    rw [valAt_of_le _ (by omega), splitBnd]; simp [hk1, hk2]
  have hsb1 {k : ℕ} (hkM : k ≤ q + q) (hn : ¬(2 ≤ k ∧ k ≤ q + q - 2)) :
      valAt (splitBnd v) k = valAt v k := by
    rw [valAt_of_le _ hkM, valAt_of_le _ hkM, splitBnd]; simp [hn]
  have hL (j : ℕ) (hj2 : 2 ≤ j) (hjM : j ≤ q + q - 2) :
      valAt (discreteAdvDiffOp h (splitBnd v)) j = (-(1 - h) * valAt (splitBnd v) (j + 2) +
        (16 - 8 * h) * valAt (splitBnd v) (j + 1) - 30 * valAt (splitBnd v) j +
        (16 + 8 * h) * valAt (splitBnd v) (j - 1) - (1 + h) * valAt (splitBnd v) (j - 2)) /
        (12 * h ^ 2) := by
    rw [valAt_discreteAdvDiffOp _ _ (by omega), valAt_fourthOrderSecondDiff _ _ (by omega),
      valAt_fourthOrderFirstDiff _ _ (by omega)]; field_simp [hh0.ne']; ring
  have hsub : ({2, 3, q + q - 3, q + q - 2} : Finset ℕ) ⊆ Finset.Icc 2 (q + q - 2) := fun j hj ↦
    by simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj ⊢; omega
  rw [gridInner_def, ← Finset.sum_subset hsub (fun j hj hjn ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hjn
      rw [hL j (by omega) (by omega)]; simp (disch := omega) only [hsb0]; ring),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton, hL 2 (by omega) (by omega),
    hL 3 (by omega) (by omega), hL (q + q - 3) (by omega) (by omega),
    hL (q + q - 2) (by omega) (by omega), show q + q - 3 + 2 = q + q - 1 by omega,
    show q + q - 2 + 2 = q + q by omega, show q + q - 2 + 1 = q + q - 1 by omega]
  simp (disch := omega) only [hsb0, hsb1, valAt_altVec_interior]
  rw [show (⟨q + q - 3 - 2, by omega⟩ : Fin (q + q - 3)) = ⟨q + q - 5, by omega⟩ from
      Fin.ext (by dsimp; omega),
    show (⟨q + q - 2 - 2, by omega⟩ : Fin (q + q - 3)) = ⟨q + q - 4, by omega⟩ from
      Fin.ext (by dsimp; omega),
    show (-1 : ℝ) ^ (q + q - 3) = (-1 : ℝ) ^ (2 * (q - 2) + 1) by congr 1; omega,
    show (-1 : ℝ) ^ (q + q - 2) = (-1 : ℝ) ^ (2 * (q - 1)) by congr 1; omega, pow_succ]
  simp_rw [pow_mul]; norm_num [pow_succ]; field_simp [hh0.ne']; ring
private lemma gridInner_poly_val {M : ℕ} (hM : 20 ≤ M) (hMeven : Even M)
    {w : Fin (M - 3) → ℝ} {lam : ℝ} (heig : perronMatrix M (gridStepX 0 1 M) *ᵥ w = lam • w)
    (g Lg : ℝ → ℝ) (a b c : ℝ) (hg : ∀ x, g x = a * x ^ 2 + b * x + c)
    (hLg : ∀ x, Lg x = 2 * a - (2 * a * x + b)) : let h := gridStepX 0 1 M
    (-(lam / h ^ 2)) * gridInner h (sampleGrid 0 h M g) (altVec w) =
      gridInner h (sampleGrid 0 h M Lg) (altVec w) - (1 / (12 * h)) *
        (((16 + 8 * h) * g h - (1 + h) * g 0) * w ⟨0, by omega⟩ +
         (1 + h) * g h * w ⟨1, by omega⟩ + (1 - h) * g (1 - h) * w ⟨M - 5, by omega⟩ +
         ((16 - 8 * h) * g (1 - h) - (1 - h) * g 1) * w ⟨M - 4, by omega⟩) := by
  intro h; rw [funext hg, funext hLg]
  let sg := sampleGrid 0 h M fun x ↦ a * x ^ 2 + b * x + c
  have hhM : (M : ℝ) * h = 1 := by simpa using mul_gridStepX (L₀ := 0) (L := 1) (by omega : 0 < M)
  have hbr : (-(lam / h ^ 2)) * gridInner h sg (altVec w) =
      gridInner h (sampleGrid 0 h M fun x ↦ 2 * a - (2 * a * x + b)) (altVec w) -
      gridInner h (discreteAdvDiffOp h (splitBnd sg)) (altVec w) := by
    rw [← gridInner_splitInt_altVec, ← gridInner_discreteAdvDiffOp_altVec hM heig
      (hasHomogeneousTwoLayerBC_splitInt (by omega) _), ← gridInner_discreteAdvDiffOp_poly_eq w
        fun j hj2 hjM ↦ valAt_discreteAdvDiffOp_poly2 a b c hj2 (by omega),
      show discreteAdvDiffOp h sg = discreteAdvDiffOp h (splitInt sg) +
        discreteAdvDiffOp h (splitBnd sg) by rw [← discreteAdvDiffOp_add, splitInt_add_splitBnd],
      gridInner_add_left]; ring
  rw [hbr, gridInner_discreteAdvDiffOp_splitBnd_altVec hM hMeven _ w]
  dsimp only [sg]; simp (disch := omega) only [valAt_sampleGrid]
  rw [gridNodeX_zero, gridNodeX_last (L₀ := 0) (L := 1) (by omega : 0 < M),
    show gridNodeX 0 h 1 = h by simp [gridNodeX_def], show gridNodeX 0 h (M - 1) = 1 - h by
      rw [gridNodeX_def, zero_add, Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, hhM]]
private lemma altVec_phi_Lphi_bounds {M : ℕ} (hM : 20 ≤ M) (hMeven : Even M)
    {w : Fin (M - 3) → ℝ} {lam : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hlam5 : 5 ≤ lam)
    (hlam16 : lam ≤ 16 / 3) (heig : perronMatrix M (gridStepX 0 1 M) *ᵥ w = lam • w) :
    let h := gridStepX 0 1 M; gridInner h (sampleGrid 0 h M Lphi) (altVec w) ≤ 0 ∧
      (3 / 256 : ℝ) * h ^ 2 * w ⟨0, by omega⟩ ≤
        gridInner h (sampleGrid 0 h M phi) (altVec w) := by
  intro h; have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hh16 : h ≤ 1 / 16 := gridStepX_le_sixteenth (by omega)
  set w0 := w ⟨0, by omega⟩; set w1 := w ⟨1, by omega⟩
  set wM5 := w ⟨M - 5, by omega⟩; set wM4 := w ⟨M - 4, by omega⟩
  have hw_nn : 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ wM5 ∧ 0 ≤ wM4 := ⟨hw0 _, hw0 _, hw0 _, hw0 _⟩
  have hlam_pos : 0 < lam / h ^ 2 := div_pos (by linarith only [hlam5]) (sq_pos_of_pos hh0)
  have hL2 : -(8 / 15 : ℝ) * h * (w0 + w1 + wM5 + wM4) ≤
      gridInner h (sampleGrid 0 h M L2phi) (altVec w) := by
    set I2 := gridInner h (sampleGrid 0 h M L2phi) (altVec w); set Sbnd := w0 + w1 + wM5 + wM4
    set num2 := (30 + 14 * h) * w0 + (2 + 2 * h) * w1 + (2 - 2 * h) * wM5 + (30 - 14 * h) * wM4
    have h0_in : gridInner h (sampleGrid 0 h M (fun _ ↦ (0 : ℝ))) (altVec w) = 0 := by
      rw [gridInner_def, Finset.sum_eq_zero fun j hj ↦ by
        rw [valAt_sampleGrid _ (by rw [Finset.mem_Icc] at hj; omega), zero_mul], mul_zero]
    have hbr2 : -(lam / h ^ 2) * I2 = num2 / (12 * h) := by
      have h1 := gridInner_poly_val hM hMeven heig L2phi (fun _ ↦ 0) 0 0 (-2)
        (fun _ ↦ by dsimp [L2phi]; ring) (fun _ ↦ by ring)
      dsimp only at h1; rw [show gridStepX 0 1 M = h from rfl, h0_in, zero_sub] at h1
      rw [h1]; dsimp [I2, num2, L2phi, w0, w1, wM5, wM4]; field_simp [hh0.ne']; ring
    have hnum2 : 0 ≤ num2 ∧ num2 ≤ 32 * Sbnd := by
      constructor <;> [dsimp [num2]; dsimp [num2, Sbnd]] <;>
        nlinarith only [hh0, hh16, hw_nn.1, hw_nn.2.1, hw_nn.2.2.1, hw_nn.2.2.2]
    have hI2_nn : 0 ≤ -I2 := nonneg_of_mul_nonneg_right
      (by rw [mul_neg, ← neg_mul, hbr2]; exact div_nonneg hnum2.1 (by positivity)) hlam_pos
    have h1 : lam * (-I2) = h * num2 / 12 := by
      rw [show lam * (-I2) = h ^ 2 * (-(lam / h ^ 2) * I2) by field_simp [hh0.ne'], hbr2]
      field_simp [hh0.ne']
    nlinarith only [hI2_nn, hlam5, h1, hnum2.2, hh0]
  have hLphi_le : gridInner h (sampleGrid 0 h M Lphi) (altVec w) ≤ 0 := by
    set num := (45 - 11 * h - 16 * h ^ 2) * w0 + (3 + h - 2 * h ^ 2) * w1 +
      (1 + h - 2 * h ^ 2) * wM5 + (15 + 25 * h - 16 * h ^ 2) * wM4
    have hbr : -(lam / h ^ 2) * gridInner h (sampleGrid 0 h M Lphi) (altVec w) =
        gridInner h (sampleGrid 0 h M L2phi) (altVec w) + num / (12 * h) := by
      have h1 := gridInner_poly_val hM hMeven heig Lphi L2phi 0 2 (-3)
        (fun _ ↦ by dsimp [Lphi]; ring) (fun _ ↦ by dsimp [L2phi]; ring)
      rw [show gridStepX 0 1 M = h from rfl] at h1; rw [h1]
      dsimp [num, Lphi, w0, w1, wM5, wM4]; field_simp [hh0.ne']; ring
    have hnum_ge : (8 / 15 : ℝ) * h * (w0 + w1 + wM5 + wM4) ≤ num / (12 * h) := by
      rw [le_div_iff₀ (by positivity), show (8 / 15 : ℝ) * h * (w0 + w1 + wM5 + wM4) * (12 * h) =
        (32 / 5 : ℝ) * h ^ 2 * w0 + (32 / 5 : ℝ) * h ^ 2 * w1 + (32 / 5 : ℝ) * h ^ 2 * wM5 +
        (32 / 5 : ℝ) * h ^ 2 * wM4 by ring]; dsimp [num]
      gcongr <;> nlinarith only [hh0, hh16, hw_nn.1, hw_nn.2.1, hw_nn.2.2.1, hw_nn.2.2.2]
    exact neg_nonneg.mp (nonneg_of_mul_nonneg_right
      (by linarith only [hbr, hL2, hnum_ge]) hlam_pos)
  have hphi_ge : (3 / 256 : ℝ) * h ^ 2 * w0 ≤ gridInner h (sampleGrid 0 h M phi) (altVec w) := by
    have hbr : -(lam / h ^ 2) * gridInner h (sampleGrid 0 h M phi) (altVec w) =
        gridInner h (sampleGrid 0 h M Lphi) (altVec w) - (1 - h) / 12 * ((16 + 8 * h) * w0 +
          (1 + h) * w1 + (1 - h) * wM5 + (16 - 8 * h) * wM4) := by
      have h1 := gridInner_poly_val hM hMeven heig phi Lphi (-1) 1 0
        (fun _ ↦ by dsimp [phi]; ring) (fun _ ↦ by dsimp [Lphi]; ring)
      rw [show gridStepX 0 1 M = h from rfl] at h1; rw [h1]
      dsimp [phi, w0, w1, wM5, wM4]; field_simp [hh0.ne']; ring
    have hA : (1 / 16 : ℝ) * w0 ≤ (1 - h) / 12 * (16 + 8 * h) * w0 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hh0, hh16]) hw_nn.1
    have hB : 0 ≤ (1 - h) / 12 * ((1 + h) * w1 + (1 - h) * wM5 + (16 - 8 * h) * wM4) :=
      mul_nonneg (by linarith)
        (by nlinarith only [hh0, hh16, hw_nn.2.1, hw_nn.2.2.1, hw_nn.2.2.2])
    have hmul : (lam / h ^ 2) * ((3 / 256 : ℝ) * h ^ 2 * w0) =
        (3 * lam / 16) * ((1 / 16 : ℝ) * w0) := by field_simp [hh0.ne']; ring
    exact le_of_mul_le_mul_left (by nlinarith only [hmul, hbr, hLphi_le, hA, hB, hlam16, hw_nn.1])
      hlam_pos
  exact ⟨hLphi_le, hphi_ge⟩

end PolynomialBoundaryTelescoping

/-! ### 4. Smooth Solution, Non-Vacuity, and Instability Blowup at `α = 1 / 16` -/

section CounterexampleSolutionAndDisproofs

/-- Smooth counterexample PDE solution `u(x, t) = t^2 x (1 - x)` on `[0, 1] × [0, 2]`. -/
def counterexampleU (x t : ℝ) : ℝ := t ^ 2 * (x * (1 - x))

lemma counterexampleU_def (x t : ℝ) : counterexampleU x t = t ^ 2 * (x * (1 - x)) := by rfl

@[simp, grind =] lemma counterexampleU_apply (x t : ℝ) :
    counterexampleU x t = t ^ 2 * (x * (1 - x)) := by rfl

/-- Exact source term `f(x, t) = u_t + cD_{0t}^{1/2} u - (u_{xx} - u_x)` for `counterexampleU`.
-/
def counterexampleF (x t : ℝ) : ℝ :=
  (2 * t + 8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) * (x * (1 - x)) - t ^ 2 * (2 * x - 3)

lemma counterexampleF_def (x t : ℝ) : counterexampleF x t =
    (2 * t + 8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) * (x * (1 - x)) -
      t ^ 2 * (2 * x - 3) := by rfl

@[simp, grind =] lemma counterexampleF_apply (x t : ℝ) : counterexampleF x t =
    (2 * t + 8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) * (x * (1 - x)) -
      t ^ 2 * (2 * x - 3) := by rfl

/-- Discrete counterexample solution predicate: `U` satisfies `IsTwoStepEulerCNSol` on
`[0, 1] × [0, 1]` with `α = 1 / 16`, `β ≡ 1 / 2`, source `counterexampleF`, homogeneous
initial/Dirichlet boundary data, exact two-layer traces from `counterexampleU`, and zero extension
beyond `2 * N`. -/
def IsCounterexampleTwoStepSol (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) : Prop :=
  let h := gridStepX 0 1 M; let k := gridStepT 1 N
  IsTwoStepEulerCNSol 0 1 1 M N (1 / 16) (fun _ _ ↦ 1 / 2) counterexampleF
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) U ∧
  (∀ m, 1 ≤ m → m ≤ 2 * N →
    valAt (U m) 1 = counterexampleU (gridNodeX 0 h 1) (gridNodeHalfT k m) ∧
    valAt (U m) (M - 1) = counterexampleU (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m)) ∧
  (∀ m, 2 * N < m → U m = 0)

lemma isCounterexampleTwoStepSol_def (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) :
    IsCounterexampleTwoStepSol M N U ↔
      let h := gridStepX 0 1 M; let k := gridStepT 1 N
      IsTwoStepEulerCNSol 0 1 1 M N (1 / 16) (fun _ _ ↦ 1 / 2) counterexampleF
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) U ∧
      (∀ m, 1 ≤ m → m ≤ 2 * N →
        valAt (U m) 1 = counterexampleU (gridNodeX 0 h 1) (gridNodeHalfT k m) ∧
        valAt (U m) (M - 1) = counterexampleU (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m)) ∧
      (∀ m, 2 * N < m → U m = 0) := by rfl

@[simp, grind =] lemma isCounterexampleTwoStepSol_iff (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) :
    IsCounterexampleTwoStepSol M N U ↔
      let h := gridStepX 0 1 M; let k := gridStepT 1 N
      IsTwoStepEulerCNSol 0 1 1 M N (1 / 16) (fun _ _ ↦ 1 / 2) counterexampleF
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) U ∧
      (∀ m, 1 ≤ m → m ≤ 2 * N →
        valAt (U m) 1 = counterexampleU (gridNodeX 0 h 1) (gridNodeHalfT k m) ∧
        valAt (U m) (M - 1) = counterexampleU (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m)) ∧
      (∀ m, 2 * N < m → U m = 0) := by rfl

private lemma caputoDeriv_sq_half {c t : ℝ} (ht : 0 < t) :
    caputoDeriv (1 / 2) 0 (fun s ↦ s ^ 2 * c) t =
      c * (8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) := by
  have hd : deriv (fun s : ℝ ↦ s ^ 2 * c) = c • deriv (fun s : ℝ ↦ s ^ 2) :=
    funext fun s ↦ by simp [smul_eq_mul]; ring
  have hg : riemannLiouvilleIntegral (1 - 1 / 2) 0 (deriv fun s : ℝ ↦ s ^ 2) t =
      riemannLiouvilleIntegral (1 - 1 / 2) 0 (deriv fun s : ℝ ↦ (s - 0) ^ (2 : ℝ)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by
      have h2 := ((hasDerivAt_id' s).sub_const 0).rpow_const (p := (2 : ℝ))
        (Or.inl (sub_ne_zero.mpr hs.1.ne'))
      rw [show deriv (fun y : ℝ ↦ y ^ 2) s = 2 * s by simp, h2.deriv, sub_zero,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
  rw [caputoDeriv_def, hd, riemannLiouvilleIntegral_const_smul, smul_eq_mul, hg,
    ← caputoDeriv_def, caputoDeriv_sub_rpow (by norm_num) (by norm_num) ht,
    show (2 + 1 - 1 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), gamma_three_halves_eq,
    show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
    show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0),
    Real.Gamma_one, sub_zero]; ring
private lemma iteratedDeriv_quad_eq (a b : ℝ) (s : ℕ) (z : ℝ) :
    iteratedDeriv s (fun y : ℝ ↦ a * y ^ 2 + b * y) z = match s with
      | 0 => a * z ^ 2 + b * z | 1 => 2 * a * z + b | 2 => 2 * a | _ + 3 => 0 := by
  have hd1 : deriv (fun y : ℝ ↦ a * y ^ 2 + b * y) = fun y ↦ 2 * a * y + b := funext fun y ↦
    (((hasDerivAt_pow 2 y).const_mul a).add ((hasDerivAt_id' y).const_mul b)).congr_deriv
      (by ring) |>.deriv
  have hd2 : deriv (fun y : ℝ ↦ 2 * a * y + b) = fun _ ↦ 2 * a := funext fun y ↦
    (((hasDerivAt_id' y).const_mul (2 * a)).add_const b).congr_deriv (by simp) |>.deriv
  rcases s with _ | _ | _ | _ <;> [simp; simp [iteratedDeriv_one, hd1];
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2];
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2,
      show deriv (fun _ : ℝ ↦ 2 * a) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      iteratedDeriv_fun_const_zero]]
private lemma iteratedDeriv_phi_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    |iteratedDeriv r phi x| ≤ 2 := by
  rw [show phi = fun y : ℝ ↦ (-1) * y ^ 2 + 1 * y from funext fun y ↦ by simp [phi]; ring,
    iteratedDeriv_quad_eq]; rcases r with _ | _ | _ | _ <;> dsimp only <;>
    exact abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
private lemma iteratedDeriv_sq_mul_le {c t : ℝ} (hc : |c| ≤ 2) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (s : ℕ) : |iteratedDeriv s (fun t' : ℝ ↦ t' ^ 2 * c) t| ≤ 8 := by
  rw [show (fun y : ℝ ↦ y ^ 2 * c) = fun y ↦ c * y ^ 2 + 0 * y from funext fun _ ↦ by ring,
    iteratedDeriv_quad_eq]; have hcb := abs_le.mp hc
  rcases s with _ | _ | _ | _ <;> dsimp only <;> exact abs_le.mpr
    ⟨by nlinarith [ht.1, ht.2, sq_nonneg t, hcb.1, hcb.2],
      by nlinarith [ht.1, ht.2, sq_nonneg t, hcb.1, hcb.2]⟩
private lemma counterexampleU_contDiff63 : IsBoundedContDiff63On 0 1 2 counterexampleU 8 := by
  have hphi_sm : ContDiff ℝ ⊤ phi := contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hut (r : ℕ) (x : ℝ) : (fun t' ↦ iteratedDeriv r (fun y ↦ counterexampleU y t') x) =
      fun t' ↦ t' ^ 2 * iteratedDeriv r phi x := funext fun t' ↦ by
    rw [show (fun y ↦ counterexampleU y t') = fun y ↦ t' ^ 2 * phi y from rfl,
      iteratedDeriv_const_mul (t' ^ 2) (hphi_sm.contDiffAt.of_le le_top)]
  rw [isBoundedContDiff63On_iff]
  refine ⟨by norm_num, fun t _ ↦ (contDiff_const.mul hphi_sm).contDiffOn.of_le le_top,
    fun t ht x hx r _ ↦ by
      rw [congrFun (hut r x) t, abs_mul, abs_of_nonneg (sq_nonneg t)]
      nlinarith [iteratedDeriv_phi_le hx r, abs_nonneg (iteratedDeriv r phi x), ht.1, ht.2],
    fun x _ ↦ ((contDiff_id.pow 2).mul contDiff_const).contDiffOn,
    fun x hx t ht s _ ↦ iteratedDeriv_sq_mul_le
      (by simpa only [iteratedDeriv_zero, phi] using iteratedDeriv_phi_le hx 0) ht s,
    fun r _ x _ ↦ by rw [hut]; exact ((contDiff_id.pow 2).mul contDiff_const).contDiffOn,
    fun r _ s _ x hx t ht ↦ hut r x ▸ iteratedDeriv_sq_mul_le (iteratedDeriv_phi_le hx r) ht s⟩
private lemma counterexampleU_pdeSol :
    IsMobileImmobilePdeSolOn 0 1 2 (fun _ _ ↦ 1 / 2) counterexampleF
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) counterexampleU := by
  rw [isMobileImmobilePdeSolOn_iff]
  refine ⟨fun x _ t ht ↦ ⟨by norm_num, by norm_num, ?_⟩, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hdt : deriv (fun s ↦ counterexampleU x s) t = 2 * t * phi x := by simp [phi]
  have hcap : caputoDeriv (1 / 2) 0 (fun s ↦ counterexampleU x s) t =
      phi x * (8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) := by
    simpa [counterexampleU, phi] using caputoDeriv_sq_half (c := phi x) ht.1
  have hd1 : deriv (fun y : ℝ ↦ counterexampleU y t) = fun y ↦ t ^ 2 * (1 - 2 * y) :=
    funext fun y ↦ (((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub 1)).congr_deriv
      (by ring) |>.const_mul (t ^ 2)).deriv
  have hd2 : deriv (deriv fun y : ℝ ↦ counterexampleU y t) x = -2 * t ^ 2 := hd1 ▸
    (((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul (t ^ 2)).congr_deriv
      (by ring)).deriv
  rw [hdt, hcap, continuousAdvDiffOp_def, hd2, hd1, counterexampleF_apply]; dsimp [phi]; ring
private lemma existsUnique_counterexampleTwoStepSol {M N : ℕ} (hM : 4 ≤ M) (hN : 1 ≤ N) :
    ∃! U : ℕ → Fin (M + 1) → ℝ, IsCounterexampleTwoStepSol M N U := by
  simpa only [isCounterexampleTwoStepSol_iff] using existsUnique_isTwoStepEulerCNSol
    (M := M) (N := N) (α := 1 / 16) zero_lt_one zero_lt_one hM hN (by norm_num)
    (fun _ _ ↦ 1 / 2) counterexampleF (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun m ↦ counterexampleU (gridNodeX 0 (gridStepX 0 1 M) 1) (gridNodeHalfT (gridStepT 1 N) m))
    (fun m ↦ counterexampleU (gridNodeX 0 (gridStepX 0 1 M) (M - 1))
      (gridNodeHalfT (gridStepT 1 N) m)) rfl rfl (fun _ _ _ _ _ ↦ by norm_num)
    fun n _ _ _ _ ↦ caputoCoeffFull_half_nonneg (by norm_num : (0 : ℝ) < 1 / 16) n (2 * n + 1)

/-- Standing-hypothesis non-vacuity witness for the counterexample PDE setup on `[0, 1] × [0, 2]`
with `β̄ = 1 / 2` and `α = 1 / 16`: `counterexampleU` satisfies `IsBoundedContDiff63On` (`B = 8`),
solves `IsMobileImmobilePdeSolOn`, matches homogeneous boundary/initial data, and admits a unique
discrete solution `U` of `IsCounterexampleTwoStepSol` for every `M ≥ 4`, `N ≥ 1`. -/
theorem instabilityCounterexample_standing_nonvacuity :
    IsBoundedContDiff63On 0 1 2 counterexampleU 8 ∧
    IsMobileImmobilePdeSolOn 0 1 2 (fun _ _ ↦ 1 / 2) counterexampleF
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) counterexampleU ∧
    ((fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 ∧ (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0) ∧
    ∀ M N : ℕ, 4 ≤ M → 1 ≤ N → ∃! U : ℕ → Fin (M + 1) → ℝ, IsCounterexampleTwoStepSol M N U :=
  ⟨counterexampleU_contDiff63, counterexampleU_pdeSol, ⟨rfl, rfl⟩,
    fun _ _ hM hN ↦ existsUnique_counterexampleTwoStepSol hM hN⟩

private lemma caputo_sq_consistency {K N n : ℕ} (hK : 640 ≤ K) (hN : N = K ^ 2) (hn : n < N) :
    let k := gridStepT 1 N
    |8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 2) ^ (3 / 2 : ℝ) -
        discreteCaputoFull k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n| ≤
      22 * k / 640 ∧
    |8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 1) ^ (3 / 2 : ℝ) -
        discreteCaputoHalfRepaired k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n| ≤
      22 * k / 640 := by
  intro k; have hN1 : 1 ≤ N := hN ▸ Nat.one_le_pow 2 K (by omega)
  have hk := gridStepT_pos zero_lt_one hN1; have hk1 := gridStepT_le_one hN1
  have hC : caputoConsistencyConst 2 (1 / 2) 4 ≤ 22 := by
    have hpi : (17 / 10 : ℝ) < Real.sqrt Real.pi :=
      Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
    have h1 : 4 / Real.Gamma (3 / 2) ≤ 5 := (div_le_iff₀ (lt_trans (by norm_num)
      gamma_three_halves_gt_four_fifths)).mpr (by linarith [gamma_three_halves_gt_four_fifths])
    rw [caputoConsistencyConst_def, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, Real.Gamma_one_half_eq,
      show max (1 : ℝ) 2 = 2 by norm_num]
    linarith [(div_le_iff₀ (by linarith) : 4 / (4 * Real.sqrt Real.pi) ≤ 10 / 17 ↔ _).mpr
      (by linarith)]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ r ≤ 3, |iteratedDeriv r (fun s : ℝ ↦ s ^ 2) t| ≤ 4 := by
    intro t ht r _; rw [show (fun s : ℝ ↦ s ^ 2) = fun s ↦ 1 * s ^ 2 + 0 * s from
      funext fun _ ↦ by ring, iteratedDeriv_quad_eq]
    rcases r with _ | _ | _ | _ <;> dsimp only <;>
      exact abs_le.mpr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hkr : k ^ (2 - (1 / 2 : ℝ)) = k / (K : ℝ) := by
    rw [show (2 - (1 / 2 : ℝ)) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one,
      ← Real.sqrt_eq_rpow, show k = gridStepT 1 N from rfl, gridStepT_def, one_div, Real.sqrt_inv,
      hN, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg K)]; ring
  have hIoc (m : ℕ) (hm : m ≤ 2 * N) := gridNodeTShift_mem_Ioc (T := 1) (T_ext := 2) (N := N)
    (m := m) (α := 1 / 16) zero_lt_one hN1 (by norm_num) hm (by linarith [hk1])
  have hc {t : ℝ} (ht : 0 < t) := by
    simpa only [mul_one, one_mul] using caputoDeriv_sq_half (c := 1) ht
  have hC_bd : caputoConsistencyConst 2 (1 / 2) 4 * (k / (K : ℝ)) ≤ 22 * k / 640 :=
    ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (mul_div_assoc _ _ _).symm).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hK))
  have h1 := abs_caputoDeriv_sub_discreteCaputoFull_le (g := fun s : ℝ ↦ s ^ 2) (β := 1 / 2)
    hk (by norm_num) (by norm_num) (hIoc (2 * n + 2) (by omega)).2 (by norm_num) (by norm_num)
    ((contDiff_id.pow 2).contDiffOn.of_le le_top) hbd
  have h2 := abs_caputoDeriv_sub_discreteCaputoHalfRepaired_le (g := fun s : ℝ ↦ s ^ 2)
    (β := 1 / 2) hk (by linarith) (by norm_num) (by norm_num) (hIoc (2 * n + 1) (by omega)).2
    (by norm_num) (by norm_num) ((contDiff_id.pow 2).contDiffOn.of_le le_top) hbd
  rw [hc (hIoc (2 * n + 2) (by omega)).1, hkr] at h1
  rw [hc (hIoc (2 * n + 1) (by omega)).1, hkr] at h2; exact ⟨h1.trans hC_bd, h2.trans hC_bd⟩

private def ceGrid (M N m : ℕ) : Fin (M + 1) → ℝ :=
  sampleGrid 0 (gridStepX 0 1 M) M (fun x ↦ counterexampleU x (gridNodeHalfT (gridStepT 1 N) m))
private lemma ceGrid_eq (M N m : ℕ) : ceGrid M N m = (gridNodeHalfT (gridStepT 1 N) m) ^ 2 •
    sampleGrid 0 (gridStepX 0 1 M) M phi := by ext j; simp [ceGrid, phi]
private lemma gridInner_ceGrid (M N m : ℕ) (w : Fin (M - 3) → ℝ) :
    gridInner (gridStepX 0 1 M) (ceGrid M N m) (altVec w) = gridNodeHalfT (gridStepT 1 N) m ^ 2 *
      gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M phi) (altVec w) := by
  rw [ceGrid_eq, gridInner_smul_left]
private lemma gridInner_L_ceGrid {M : ℕ} (hM : 4 ≤ M) (N m : ℕ) (w : Fin (M - 3) → ℝ) :
    let h := gridStepX 0 1 M; gridInner h (discreteAdvDiffOp h (ceGrid M N m)) (altVec w) =
      gridNodeHalfT (gridStepT 1 N) m ^ 2 * gridInner h (sampleGrid 0 h M Lphi) (altVec w) := by
  intro h; rw [ceGrid_eq, discreteAdvDiffOp_smul, gridInner_smul_left]; congr 1
  refine gridInner_discreteAdvDiffOp_poly_eq w fun j hj2 hjM ↦ ?_
  rw [show phi = fun x : ℝ ↦ (-1 : ℝ) * x ^ 2 + 1 * x + 0 from by ext; simp [phi]; ring,
    valAt_discreteAdvDiffOp_poly2 (-1) 1 0 hj2 (by omega)]; dsimp [Lphi]; ring
private lemma gridInner_ceF (M : ℕ) (t : ℝ) (w : Fin (M - 3) → ℝ) : let h := gridStepX 0 1 M
    gridInner h (sampleGrid 0 h M (fun x ↦ counterexampleF x t)) (altVec w) =
      (2 * t + 8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) *
        gridInner h (sampleGrid 0 h M phi) (altVec w) -
      t ^ 2 * gridInner h (sampleGrid 0 h M Lphi) (altVec w) := by
  intro h; rw [show sampleGrid 0 h M (fun x ↦ counterexampleF x t) =
      (2 * t + 8 / (3 * Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ)) • sampleGrid 0 h M phi -
      t ^ 2 • sampleGrid 0 h M Lphi by ext j; simp [phi, Lphi],
    gridInner_sub_left, gridInner_smul_left, gridInner_smul_left]
private def capVec {M : ℕ} (K : ℕ) (θ : ℕ → ℝ) (k : ℝ) (v : ℕ → Fin (M + 1) → ℝ) :
    Fin (M + 1) → ℝ :=
  fun j ↦ ∑ r ∈ Finset.range K, θ r * ((valAt (v (r + 1)) j.1 - valAt (v r) j.1) / (k / 2))
private lemma valAt_discreteCaputoFull_eq {M : ℕ} (k α β : ℝ) (v : ℕ → Fin (M + 1) → ℝ)
    {n j : ℕ} (hj : j ≤ M) : discreteCaputoFull k α β (fun m ↦ valAt (v m) j) n =
      valAt (capVec (2 * n + 2) (thetaWeightFull k α β n) k v) j := by
  rw [valAt_of_le _ hj, capVec, discreteCaputoFull_def]
private lemma valAt_discreteCaputoHalfRepaired_eq {M : ℕ} (k α β : ℝ)
    (v : ℕ → Fin (M + 1) → ℝ) {n j : ℕ} (hj : j ≤ M) :
    discreteCaputoHalfRepaired k α β (fun m ↦ valAt (v m) j) n =
      valAt (capVec (2 * n + 1) (thetaWeightHalfRepaired k α β n) k v) j := by
  rw [valAt_of_le _ hj, capVec, discreteCaputoHalfRepaired_def]
private lemma capVec_sub {M K : ℕ} (θ : ℕ → ℝ) (k : ℝ) (u v : ℕ → Fin (M + 1) → ℝ) :
    capVec K θ k (fun m ↦ u m - v m) = capVec K θ k u - capVec K θ k v := by
  ext j; simp only [capVec, Pi.sub_apply, valAt_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma capVec_ceGrid {M N K : ℕ} (θ : ℕ → ℝ) :
    let k := gridStepT 1 N; let h := gridStepX 0 1 M
    capVec K θ k (ceGrid M N) = (∑ r ∈ Finset.range K,
      θ r * ((gridNodeHalfT k (r + 1) ^ 2 - gridNodeHalfT k r ^ 2) / (k / 2))) •
      sampleGrid 0 h M phi := by
  ext j; simp only [capVec, ceGrid, valAt_fin, sampleGrid_apply, counterexampleU_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [phi]; ring
private lemma half_k_mul_gridInner_capVec {M K : ℕ} {h k : ℝ} (hk : k ≠ 0) (θ : ℕ → ℝ)
    (v : ℕ → Fin (M + 1) → ℝ) (z : Fin (M + 1) → ℝ) :
    (k / 2) * gridInner h (capVec K θ k v) z =
      ∑ r ∈ Finset.range K, θ r * (gridInner h (v (r + 1)) z - gridInner h (v r) z) := by
  have h1 : ∑ j ∈ Finset.Icc 2 (M - 2), valAt (capVec K θ k v) j * valAt z j =
      ∑ j ∈ Finset.Icc 2 (M - 2), ∑ r ∈ Finset.range K,
        θ r * ((valAt (v (r + 1)) j - valAt (v r) j) / (k / 2)) * valAt z j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [valAt_of_le _ (by have := (Finset.mem_Icc.mp hj).2; omega), capVec]
      dsimp only; rw [Finset.sum_mul]
  rw [gridInner_def, h1, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [show ∀ j, θ r * ((valAt (v (r + 1)) j - valAt (v r) j) / (k / 2)) * valAt z j =
      (θ r / (k / 2)) * (valAt (v (r + 1)) j * valAt z j - valAt (v r) j * valAt z j) from
    fun _ ↦ by ring, ← Finset.mul_sum, Finset.sum_sub_distrib, gridInner_def]; field_simp [hk]
private def ceErr (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (m : ℕ) : Fin (M + 1) → ℝ :=
  ceGrid M N m - U m
private def ceY (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) (m : ℕ) : ℝ :=
  gridInner (gridStepX 0 1 M) (ceErr M N U m) (altVec w)
private def ceS (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * ceY M N U w m
private lemma ceY_even (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) (r : ℕ) :
    ceY M N U w (2 * r) = -ceS M N U w (2 * r) := by dsimp [ceS]; rw [pow_succ, pow_mul]; norm_num
private lemma ceY_odd (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) (r : ℕ) :
    ceY M N U w (2 * r + 1) = ceS M N U w (2 * r + 1) := by simp [ceS, pow_add, pow_mul]
private lemma abs_ceY_eq (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) (w : Fin (M - 3) → ℝ) (m : ℕ) :
    |ceY M N U w m| = |ceS M N U w m| := by simp [ceS]
private lemma abs_sum_weights_ceY_diff_le {M N K : ℕ} {w : Fin (M - 3) → ℝ}
    {U : ℕ → Fin (M + 1) → ℝ} {θ : ℕ → ℝ} {S B : ℝ} (hθ : ∀ r ∈ Finset.range K, 0 ≤ θ r)
    (hsum : ∑ r ∈ Finset.range K, θ r ≤ S)
    (hih : ∀ r ≤ K, 0 ≤ ceS M N U w r ∧ ceS M N U w r ≤ B) :
    |∑ r ∈ Finset.range K, θ r * (ceY M N U w (r + 1) - ceY M N U w r)| ≤ S * (2 * B) := by
  have hb (r : ℕ) (hr : r ≤ K) : |ceY M N U w r| ≤ B :=
    abs_ceY_eq M N U w r ▸ abs_le.mpr ⟨by linarith [(hih r hr).1, (hih r hr).2], (hih r hr).2⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun r ↦ θ r * (2 * B))
    fun r hr ↦ by
      have hθr := hθ r hr; rw [Finset.mem_range] at hr; rw [abs_mul, abs_of_nonneg hθr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by linarith [hb r (by omega), hb (r + 1) (by omega)])) hθr).trans ?_)
  rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right hsum ?_
  linarith [(hih 0 (Nat.zero_le K)).1, (hih 0 (Nat.zero_le K)).2]
private abbrev AltPhiBnd (M : ℕ) (hM : 20 ≤ M) (w : Fin (M - 3) → ℝ) : Prop :=
  gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M Lphi) (altVec w) ≤ 0 ∧
  (3 / 256 : ℝ) * (gridStepX 0 1 M) ^ 2 * w ⟨0, by omega⟩ ≤
    gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M phi) (altVec w)
private abbrev CESol (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ) : Prop :=
  IsTwoStepEulerCNSol 0 1 1 M N (1 / 16) (fun _ _ ↦ 1 / 2) counterexampleF
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) U
private lemma altVec_comb_nonneg {M : ℕ} (hM : 20 ≤ M) {w : Fin (M - 3) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hphi : AltPhiBnd M hM w) :
    0 ≤ a * gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M phi) (altVec w) +
      b * gridInner (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M Lphi) (altVec w) :=
  have := hw0 ⟨0, by omega⟩; add_nonneg (le_trans (by positivity)
    (mul_le_mul_of_nonneg_left hphi.2 ha)) (mul_nonneg_of_nonpos_of_nonpos hb hphi.1)
private lemma blowup_step0 {K N M : ℕ} (hN : N = K ^ 2) (hK : 640 ≤ K) (hM : 20 ≤ M)
    {w : Fin (M - 3) → ℝ} {lam : ℝ} {U : ℕ → Fin (M + 1) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw0_ge : 1 / ((M : ℝ) * (6 : ℝ) ^ M) ≤ w ⟨0, by omega⟩)
    (hml : 20 ≤ ((1 / 16 : ℝ) * gridStepT 1 N / (gridStepX 0 1 M) ^ 2) * lam ∧
      ((1 / 16 : ℝ) * gridStepT 1 N / (gridStepX 0 1 M) ^ 2) * lam ≤ 24)
    (he_L : gridInner (gridStepX 0 1 M) (discreteAdvDiffOp (gridStepX 0 1 M) (ceErr M N U 1))
        (altVec w) = -(lam / (gridStepX 0 1 M) ^ 2) * ceY M N U w 1)
    (hphi : AltPhiBnd M hM w) (hU_sol : CESol M N U) :
    1 / (15000 * (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * (6 : ℝ) ^ M) ≤ ceS M N U w 1 := by
  rw [← show ceY M N U w 1 = ceS M N U w 1 by dsimp [ceS]; norm_num]
  set h := gridStepX 0 1 M; set k := gridStepT 1 N; set mu : ℝ := (1 / 16 : ℝ) * k / h ^ 2
  set th0 := thetaWeightInitAlpha k (1 / 16) (1 / 2); set e1 := ceErr M N U 1
  have hN1 : 1 ≤ N := hN ▸ Nat.one_le_pow 2 K (by omega)
  have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hk0 : 0 < k := gridStepT_pos zero_lt_one hN1
  let errLHS := (1 + (1 / 8 : ℝ) * th0) • e1 - ((1 / 16 : ℝ) * k) • discreteAdvDiffOp h e1
  let ceRHS := (1 + (1 / 8 : ℝ) * th0) • ceGrid M N 1 -
    ((1 / 16 : ℝ) * k) • discreteAdvDiffOp h (ceGrid M N 1) -
    (k / 2) • sampleGrid 0 h M (fun x ↦ counterexampleF x (gridNodeTShift k (1 / 16) 0))
  have hpt : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt errLHS j = valAt ceRHS j := fun j hj2 hjM ↦ by
    have hs := hU_sol.step0 hN1 hj2 hjM; dsimp only at hs
    rw [show U 0 = 0 from funext hU_sol.ic, valAt_halfStepTimeDiff _ 0 (U 1) (by omega),
      discreteAdvDiffOp_zero, valAt_zero, sub_zero, mul_zero, add_zero, zero_sub] at hs
    have hth : (1 / 16 : ℝ) * k * th0 * (valAt (U 1) j / (k / 2)) =
        (1 / 8 : ℝ) * th0 * valAt (U 1) j := by field_simp [hk0.ne']; ring
    simp only [errLHS, ceRHS, e1, ceErr, valAt_sub, valAt_smul, discreteAdvDiffOp_sub,
      valAt_sampleGrid _ (by omega : j ≤ M)]
    change _ = _; rw [show h = gridStepX 0 1 M from rfl, show k = gridStepT 1 N from rfl] at *
    linarith only [hs, hth]
  have hin : (1 + (1 / 8 : ℝ) * th0 + mu * lam) * ceY M N U w 1 = ((1 + (1 / 8 : ℝ) * th0) *
      (k / 2) ^ 2 - (k / 2) * (2 * (k / 16) + 8 / (3 * Real.sqrt Real.pi) *
        (k / 16) ^ (3 / 2 : ℝ))) * gridInner h (sampleGrid 0 h M phi) (altVec w) +
      (-(7 / 512 : ℝ) * k ^ 3) * gridInner h (sampleGrid 0 h M Lphi) (altVec w) := by
    have hL : gridInner h errLHS (altVec w) =
        (1 + (1 / 8 : ℝ) * th0 + mu * lam) * ceY M N U w 1 := by
      simp only [errLHS, gridInner_sub_left, gridInner_smul_left,
        show gridInner h e1 (altVec w) = ceY M N U w 1 from rfl, he_L]
      dsimp [mu]; field_simp [hh0.ne']; ring
    rw [← hL, gridInner_eq_of_interior h errLHS ceRHS (altVec w) hpt]; dsimp only [ceRHS]
    rw [show h = gridStepX 0 1 M from rfl, show k = gridStepT 1 N from rfl]
    simp only [gridInner_sub_left, gridInner_smul_left, gridInner_ceGrid,
      gridInner_L_ceGrid (by omega : 4 ≤ M), gridInner_ceF]
    rw [show gridStepT 1 N = k from rfl, show gridStepX 0 1 M = h from rfl,
      show gridNodeHalfT k 1 = k / 2 by rw [gridNodeHalfT_def]; norm_num; ring,
      show gridNodeTShift k (1 / 16) 0 = k / 16 by rw [gridNodeTShift_def]; norm_num; ring]; ring
  have hphi_c : (3 / 16 : ℝ) * k ^ 2 ≤ (1 + (1 / 8 : ℝ) * th0) * (k / 2) ^ 2 - (k / 2) *
      (2 * (k / 16) + 8 / (3 * Real.sqrt Real.pi) * (k / 16) ^ (3 / 2 : ℝ)) := by
    have hth_eq : th0 = 4 * Real.sqrt k / Real.sqrt Real.pi := by
      dsimp only [th0]; rw [thetaWeightInitAlpha_def, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, gamma_three_halves_eq,
        rpow_neg_half_sixteenth, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have h16 : (k / 16) ^ (3 / 2 : ℝ) = k * Real.sqrt k / 64 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (div_pos hk0 (by norm_num)),
        Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hk0.le,
        show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]; ring
    rw [hth_eq, h16]
    linarith only [show 0 ≤ k ^ 2 * Real.sqrt k / Real.sqrt Real.pi by positivity, show
      (1 + (1 / 8 : ℝ) * (4 * Real.sqrt k / Real.sqrt Real.pi)) * (k / 2) ^ 2 - (k / 2) *
        (2 * (k / 16) + 8 / (3 * Real.sqrt Real.pi) * (k * Real.sqrt k / 64)) - (3 / 16 : ℝ) *
        k ^ 2 = (5 / 48 : ℝ) * (k ^ 2 * Real.sqrt k / Real.sqrt Real.pi) by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring]
  have hw0_0 := hw0 ⟨0, by omega⟩
  have hRHS_lb : (9 / 4096 : ℝ) * k ^ 2 * h ^ 2 * w ⟨0, by omega⟩ ≤
      (1 + (1 / 8 : ℝ) * th0 + mu * lam) * ceY M N U w 1 := by
    nlinarith only [hin, mul_le_mul hphi_c hphi.2 (by positivity)
      (le_trans (by positivity) hphi_c), mul_nonneg_of_nonpos_of_nonpos
      (by linarith [pow_pos hk0 3] : -(7 / 512 : ℝ) * k ^ 3 ≤ 0) hphi.1]
  have hy0 : 0 ≤ ceY M N U w 1 := nonneg_of_mul_nonneg_right (le_trans (by positivity) hRHS_lb)
    (by have hth0 : 0 ≤ th0 := by dsimp only [th0]; rw [thetaWeightInitAlpha_def]; positivity
        linarith only [hth0, hml.1])
  set D : ℝ := (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * (6 : ℝ) ^ M; have hD : 0 < D := by positivity
  have h1 : (9 / 4096 : ℝ) / D ≤ 30 * ceY M N U w 1 := (le_trans (by
    rw [show (9 / 4096 : ℝ) / D = (9 / 4096 : ℝ) * k ^ 2 * h ^ 2 * (1 / ((M : ℝ) * 6 ^ M)) by
      rw [show k = gridStepT 1 N from rfl, gridStepT_def 1 N,
        show h = gridStepX 0 1 M from rfl, gridStepX_def]; dsimp [D]; ring]
    gcongr) hRHS_lb).trans (by nlinarith only [thetaWeightInitAlpha_le_three hN1, hml.2, hy0])
  linarith [div_le_div_of_nonneg_right (by norm_num : (1 / 500 : ℝ) ≤ 9 / 4096) hD.le, h1,
    show 1 / (15000 * (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * (6 : ℝ) ^ M) = (1 / 500 : ℝ) / D / 30 by
      dsimp [D]; ring]
private lemma blowup_step1 {K N M n : ℕ} (hK : 640 ≤ K) (hN : N = K ^ 2) (hM : 20 ≤ M)
    (hn1 : 1 ≤ n) (hnN : n < N) {w : Fin (M - 3) → ℝ} {lam : ℝ} {U : ℕ → Fin (M + 1) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i)
    (hml_lo : 20 ≤ ((1 / 16 : ℝ) * gridStepT 1 N / (gridStepX 0 1 M) ^ 2) * lam)
    (he_L : ∀ m ≤ 2 * N, gridInner (gridStepX 0 1 M)
        (discreteAdvDiffOp (gridStepX 0 1 M) (ceErr M N U m)) (altVec w) =
      -(lam / (gridStepX 0 1 M) ^ 2) * ceY M N U w m)
    (hphi : AltPhiBnd M hM w) (hU_sol : CESol M N U)
    (hih : ∀ r ≤ 2 * n, 0 ≤ ceS M N U w r ∧ ceS M N U w r ≤ 2 * ceS M N U w (2 * n)) :
    6 * ceS M N U w (2 * n) ≤ ceS M N U w (2 * n + 1) := by
  set h := gridStepX 0 1 M; set k := gridStepT 1 N; set mu : ℝ := (1 / 16 : ℝ) * k / h ^ 2
  let e := ceErr M N U; let y := ceY M N U w; let s := ceS M N U w
  let θF := thetaWeightFull k (1 / 16) (1 / 2) (n - 1)
  have hN1 : 1 ≤ N := hN ▸ Nat.one_le_pow 2 K (by omega)
  have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hk0 : 0 < k := gridStepT_pos zero_lt_one hN1
  have hc_bd := (caputo_sq_consistency hK hN (by omega : n - 1 < N)).1
  rw [show 2 * (n - 1) + 2 = 2 * n by omega] at hc_bd
  let errLHS := e (2 * n + 1) - ((1 / 16 : ℝ) * k) • discreteAdvDiffOp h (e (2 * n + 1)) -
    e (2 * n) + (k / 2) • capVec (2 * (n - 1) + 2) θF k e -
    ((1 / 2 - 1 / 16 : ℝ) * k) • discreteAdvDiffOp h (e (2 * n))
  let ceRHS := ceGrid M N (2 * n + 1) - ceGrid M N (2 * n) + (k / 2) •
    capVec (2 * (n - 1) + 2) θF k (ceGrid M N) - ((1 / 16 : ℝ) * k) • discreteAdvDiffOp h
    (ceGrid M N (2 * n + 1)) - ((1 / 2 - 1 / 16 : ℝ) * k) •
    discreteAdvDiffOp h (ceGrid M N (2 * n)) -
    (k / 2) • sampleGrid 0 h M (fun x ↦ counterexampleF x (gridNodeTShift k (1 / 16) (2 * n)))
  have hpt : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt errLHS j = valAt ceRHS j := fun j hj2 hjM ↦ by
    have hs := hU_sol.step1 hn1 hnN hj2 hjM; dsimp only at hs
    rw [valAt_discreteCaputoFull_eq (gridStepT 1 N) (1 / 16) (1 / 2) U (by omega),
      show gridStepT 1 N = k from rfl, show gridStepX 0 1 M = h from rfl] at hs
    dsimp only [errLHS, ceRHS]; rw [show e = fun m ↦ ceGrid M N m - U m from rfl, capVec_sub]
    simp only [θF, valAt_add, valAt_sub, valAt_smul, discreteAdvDiffOp_sub,
      valAt_sampleGrid _ (by omega : j ≤ M)]; linarith only [hs]
  have hL_in : gridInner h errLHS (altVec w) = (1 + mu * lam) * s (2 * n + 1) -
      (7 * mu * lam - 1) * s (2 * n) + ∑ r ∈ Finset.range (2 * n), θF r * (y (r + 1) - y r) := by
    simp only [errLHS, gridInner_sub_left, gridInner_add_left, gridInner_smul_left]
    rw [he_L (2 * n + 1) (by omega), he_L (2 * n) (by omega), half_k_mul_gridInner_capVec hk0.ne']
    simp_rw [show ∀ m, gridInner h (e m) (altVec w) = y m from fun _ ↦ rfl]; dsimp only [y, s]
    rw [show 2 * (n - 1) + 2 = 2 * n by omega, ceY_odd, ceY_even]; dsimp [mu]
    field_simp [hh0.ne']; ring
  have hR_in : 0 ≤ gridInner h ceRHS (altVec w) := by
    dsimp only [ceRHS, θF]
    rw [show h = gridStepX 0 1 M from rfl, show k = gridStepT 1 N from rfl]
    simp only [gridInner_sub_left, gridInner_add_left, gridInner_smul_left,
      capVec_ceGrid, gridInner_ceGrid, gridInner_L_ceGrid (by omega : 4 ≤ M), gridInner_ceF,
      ← discreteCaputoFull_def (u := fun m ↦ gridNodeHalfT (gridStepT 1 N) m ^ 2)]
    rw [show gridStepX 0 1 M = h from rfl, show gridStepT 1 N = k from rfl]
    have hc_phi : 0 ≤ (gridNodeHalfT k (2 * n + 1)) ^ 2 - (gridNodeHalfT k (2 * n)) ^ 2 +
        (k / 2) * discreteCaputoFull k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) (n - 1) -
        (k / 2) * (2 * gridNodeTShift k (1 / 16) (2 * n) + 8 / (3 * Real.sqrt Real.pi) *
          gridNodeTShift k (1 / 16) (2 * n) ^ (3 / 2 : ℝ)) := by
      set cF := discreteCaputoFull k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) (n - 1)
      set cD := 8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n) ^ (3 / 2 : ℝ)
      simp only [gridNodeHalfT_def, gridNodeTShift_def, show gridStepT 1 N = k from rfl]
        at hc_bd ⊢
      push_cast at hc_bd ⊢; nlinarith only [hk0, (abs_le.mp hc_bd).2]
    have hc_L : -((1 / 16 : ℝ) * k * (gridNodeHalfT k (2 * n + 1)) ^ 2 +
        (1 / 2 - 1 / 16 : ℝ) * k * (gridNodeHalfT k (2 * n)) ^ 2) +
        (k / 2) * (gridNodeTShift k (1 / 16) (2 * n)) ^ 2 = -(7 / 512 : ℝ) * k ^ 3 := by
      simp only [gridNodeHalfT_def, gridNodeTShift_def]; push_cast; ring
    linear_combination altVec_comb_nonneg hM hw0 hc_phi
      (by linarith [pow_pos hk0 3] : -(7 / 512 : ℝ) * k ^ 3 ≤ 0) hphi -
      gridInner h (sampleGrid 0 h M Lphi) (altVec w) * hc_L
  rw [← gridInner_eq_of_interior h errLHS ceRHS (altVec w) hpt, hL_in] at hR_in
  have htail_bd := (le_abs_self _).trans (abs_sum_weights_ceY_diff_le
    (fun r _ ↦ thetaWeightFull_half_nonneg (α := 1 / 16) hk0 (by norm_num) (n - 1) r)
    ((show 2 * n = 2 * (n - 1) + 2 by omega) ▸ thetaWeightFull_sum_le_two (n := n - 1) hN1
      (by omega)) hih)
  exact le_of_mul_le_mul_left (by nlinarith only [hR_in, htail_bd, hml_lo, (hih (2 * n) le_rfl).1]
    : (1 + mu * lam) * (6 * s (2 * n)) ≤ (1 + mu * lam) * s (2 * n + 1)) (by linarith [hml_lo])
private lemma blowup_step2 {K N M n : ℕ} (hK : 640 ≤ K) (hN : N = K ^ 2) (hM : 20 ≤ M)
    (hnN : n < N) {w : Fin (M - 3) → ℝ} {lam : ℝ} {U : ℕ → Fin (M + 1) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hml_lo : 20 ≤ ((1 / 16 : ℝ) * gridStepT 1 N / (gridStepX 0 1 M) ^ 2) * lam)
    (he_L : ∀ m ≤ 2 * N, gridInner (gridStepX 0 1 M)
        (discreteAdvDiffOp (gridStepX 0 1 M) (ceErr M N U m)) (altVec w) =
      -(lam / (gridStepX 0 1 M) ^ 2) * ceY M N U w m)
    (hphi : AltPhiBnd M hM w) (hU_sol : CESol M N U)
    (hih : ∀ r ≤ 2 * n + 1, 0 ≤ ceS M N U w r ∧ ceS M N U w r ≤ ceS M N U w (2 * n + 1)) :
    ceS M N U w (2 * n + 1) ≤ 2 * ceS M N U w (2 * n + 2) := by
  set h := gridStepX 0 1 M; set k := gridStepT 1 N; set mu : ℝ := (1 / 16 : ℝ) * k / h ^ 2
  let e := ceErr M N U; let y := ceY M N U w; let s := ceS M N U w
  let θF := thetaWeightFull k (1 / 16) (1 / 2) n
  let θH := thetaWeightHalfRepaired k (1 / 16) (1 / 2) n
  have hN1 : 1 ≤ N := hN ▸ Nat.one_le_pow 2 K (by omega)
  have hh0 : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hk0 : 0 < k := gridStepT_pos zero_lt_one hN1
  obtain ⟨hcF_bd, hcH_bd⟩ := caputo_sq_consistency hK hN hnN
  let errLHS := -e (2 * n + 2) + ((1 + 4 * (1 / 16 : ℝ)) / 4 * k) •
    discreteAdvDiffOp h (e (2 * n + 2)) - (1 / 2 : ℝ) • ((k / 2) • capVec (2 * n + 2) θF k e) -
    (1 / 2 : ℝ) • ((k / 2) • capVec (2 * n + 1) θH k e) + e (2 * n + 1) +
    ((1 - 4 * (1 / 16 : ℝ)) / 4 * k) • discreteAdvDiffOp h (e (2 * n + 1))
  let ceRHS := (k / 4) • (sampleGrid 0 h M (fun x ↦ counterexampleF x
      (gridNodeTShift k (1 / 16) (2 * n + 2))) + sampleGrid 0 h M (fun x ↦ counterexampleF x
      (gridNodeTShift k (1 / 16) (2 * n + 1)))) - ceGrid M N (2 * n + 2) + ceGrid M N (2 * n + 1)
    + ((1 + 4 * (1 / 16 : ℝ)) / 4 * k) • discreteAdvDiffOp h (ceGrid M N (2 * n + 2)) +
    ((1 - 4 * (1 / 16 : ℝ)) / 4 * k) • discreteAdvDiffOp h (ceGrid M N (2 * n + 1)) -
    (k / 4) • (capVec (2 * n + 2) θF k (ceGrid M N) + capVec (2 * n + 1) θH k (ceGrid M N))
  have hpt : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt errLHS j = valAt ceRHS j := fun j hj2 hjM ↦ by
    have hs := hU_sol.step2 hnN hj2 hjM; dsimp only at hs
    rw [valAt_discreteCaputoFull_eq (gridStepT 1 N) (1 / 16) (1 / 2) U (by omega),
      valAt_discreteCaputoHalfRepaired_eq (gridStepT 1 N) (1 / 16) (1 / 2) U (by omega),
      show gridStepT 1 N = k from rfl, show gridStepX 0 1 M = h from rfl] at hs
    dsimp only [errLHS, ceRHS]; rw [show e = fun m ↦ ceGrid M N m - U m from rfl, capVec_sub,
      capVec_sub]; simp only [θF, θH, valAt_add, valAt_sub, valAt_neg, valAt_smul,
        discreteAdvDiffOp_sub, valAt_sampleGrid _ (by omega : j ≤ M)]; linarith only [hs]
  set thTop := θF (2 * n + 1)
  have hL_in : gridInner h errLHS (altVec w) = (1 + 5 * mu * lam + (1 / 2) * thTop) *
      s (2 * n + 2) - (3 * mu * lam - 1 - (1 / 2) * thTop) * s (2 * n + 1) -
      (1 / 2) * ∑ r ∈ Finset.range (2 * n + 1), (θF r + θH r) * (y (r + 1) - y r) := by
    simp only [errLHS, gridInner_add_left, gridInner_sub_left, gridInner_neg_left,
      gridInner_smul_left]; rw [he_L (2 * n + 2) (by omega), he_L (2 * n + 1) (by omega),
      half_k_mul_gridInner_capVec hk0.ne', half_k_mul_gridInner_capVec hk0.ne']
    simp_rw [show ∀ m, gridInner h (e m) (altVec w) = y m from fun _ ↦ rfl]; dsimp only [y, s]
    rw [Finset.sum_range_succ, show 2 * n + 1 + 1 = 2 * n + 2 by omega,
      show ceY M N U w (2 * n + 2) = -ceS M N U w (2 * n + 2) from
        (show 2 * n + 2 = 2 * (n + 1) by omega) ▸ ceY_even M N U w (n + 1), ceY_odd]
    simp_rw [add_mul, Finset.sum_add_distrib]; dsimp [mu, thTop]; field_simp [hh0.ne']; ring
  have hR_in : 0 ≤ gridInner h ceRHS (altVec w) := by
    dsimp only [ceRHS, θF, θH]
    rw [show h = gridStepX 0 1 M from rfl, show k = gridStepT 1 N from rfl]
    simp only [gridInner_sub_left, gridInner_add_left, gridInner_smul_left,
      capVec_ceGrid, gridInner_ceGrid, gridInner_L_ceGrid (by omega : 4 ≤ M), gridInner_ceF,
      ← discreteCaputoFull_def (u := fun m ↦ gridNodeHalfT (gridStepT 1 N) m ^ 2),
      ← discreteCaputoHalfRepaired_def (u := fun m ↦ gridNodeHalfT (gridStepT 1 N) m ^ 2)]
    rw [show gridStepX 0 1 M = h from rfl, show gridStepT 1 N = k from rfl]
    have hc_phi : 0 ≤ (k / 4) * ((2 * gridNodeTShift k (1 / 16) (2 * n + 2) +
        8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 2) ^ (3 / 2 : ℝ)) +
        (2 * gridNodeTShift k (1 / 16) (2 * n + 1) +
        8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 1) ^ (3 / 2 : ℝ))) -
        ((gridNodeHalfT k (2 * n + 2)) ^ 2 - (gridNodeHalfT k (2 * n + 1)) ^ 2) -
        (k / 4) * (discreteCaputoFull k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n +
        discreteCaputoHalfRepaired k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n) := by
      set cF1 := discreteCaputoFull k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n
      set cF2 := discreteCaputoHalfRepaired k (1 / 16) (1 / 2) (fun m ↦ gridNodeHalfT k m ^ 2) n
      set cD1 := 8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 2) ^ (3 / 2 : ℝ)
      set cD2 := 8 / (3 * Real.sqrt Real.pi) * gridNodeTShift k (1 / 16) (2 * n + 1) ^ (3 / 2 : ℝ)
      simp only [gridNodeHalfT_def, gridNodeTShift_def, show gridStepT 1 N = k from rfl]
        at hcF_bd hcH_bd ⊢
      push_cast at hcF_bd hcH_bd ⊢
      nlinarith only [hk0, (abs_le.mp hcF_bd).1, (abs_le.mp hcH_bd).1]
    have hc_L : -(k / 4) * ((gridNodeTShift k (1 / 16) (2 * n + 2)) ^ 2 +
        (gridNodeTShift k (1 / 16) (2 * n + 1)) ^ 2) +
        (1 + 4 * (1 / 16 : ℝ)) / 4 * k * (gridNodeHalfT k (2 * n + 2)) ^ 2 +
        (1 - 4 * (1 / 16 : ℝ)) / 4 * k * (gridNodeHalfT k (2 * n + 1)) ^ 2 =
        -(1 / 512 : ℝ) * k ^ 3 := by
      simp only [gridNodeHalfT_def, gridNodeTShift_def]; push_cast; ring
    linear_combination altVec_comb_nonneg hM hw0 hc_phi
      (by linarith [pow_pos hk0 3] : -(1 / 512 : ℝ) * k ^ 3 ≤ 0) hphi -
      gridInner h (sampleGrid 0 h M Lphi) (altVec w) * hc_L
  rw [← gridInner_eq_of_interior h errLHS ceRHS (altVec w) hpt, hL_in] at hR_in
  have hthTop_nn := thetaWeightFull_half_nonneg hk0 (by norm_num : (0 : ℝ) < 1 / 16) n (2 * n + 1)
  have hsum_F : ∑ m ∈ Finset.range (2 * n + 2), θF m ≤ 2 := thetaWeightFull_sum_le_two hN1 hnN
  have hsum_H : ∑ m ∈ Finset.range (2 * n + 1), θH m ≤ 2 :=
    thetaWeightHalfRepaired_sum_le_two hN1 hnN
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Finset.sum_range_succ] at hsum_F
  have hthTop_le : thTop ≤ 2 := by
    have hnn : 0 ≤ ∑ m ∈ Finset.range (2 * n + 1), θF m :=
      Finset.sum_nonneg fun m _ ↦ thetaWeightFull_half_nonneg hk0 (by norm_num) n m
    linarith only [hsum_F, hnn]
  have hs2n1 := (hih (2 * n + 1) le_rfl).1
  have htail_bd : -(∑ r ∈ Finset.range (2 * n + 1), (θF r + θH r) * (y (r + 1) - y r)) ≤
      4 * (2 * s (2 * n + 1)) := (neg_le_abs _).trans (abs_sum_weights_ceY_diff_le (S := 4)
    (fun r _ ↦ add_nonneg (thetaWeightFull_half_nonneg (α := 1 / 16) hk0 (by norm_num) n r)
      (thetaWeightHalfRepaired_half_nonneg (α := 1 / 16) hk0 (by norm_num) n r))
    (by rw [Finset.sum_add_distrib]; linarith only [hsum_F, hsum_H, hthTop_nn]) hih)
  have hs2n2_nn : 0 ≤ s (2 * n + 2) := nonneg_of_mul_nonneg_right
    (a := 1 + 5 * mu * lam + 1 / 2 * thTop)
    (by nlinarith only [hR_in, htail_bd, hthTop_le, hs2n1, hml_lo])
    (by linarith only [hml_lo, hthTop_nn])
  exact le_of_mul_le_mul_left (by nlinarith only [hR_in, htail_bd, hthTop_le, hs2n2_nn, hml_lo,
    hs2n1] : (2 + 5 * mu * lam) * s (2 * n + 1) ≤ (2 + 5 * mu * lam) * (2 * s (2 * n + 2)))
    (by linarith only [hml_lo])
private lemma pow_bound_aux {m_par : ℕ} (hm40 : 40 ≤ m_par) :
    let K := 16 * m_par; let N := K ^ 2; let M := 8 * K + 16
    2 ^ m_par * (90000 * N ^ 2 * M ^ 3 * 6 ^ M) ≤ 3 ^ N := by
  intro K N M; have hm_lt : m_par ≤ 2 ^ m_par := (Nat.lt_two_pow_self (n := m_par)).le
  have hM_le : M ≤ 2 ^ (8 + m_par) := pow_add 2 8 m_par ▸
    (by dsimp [M, K]; omega : M ≤ 2 ^ 8 * m_par).trans (Nat.mul_le_mul_left _ hm_lt)
  have hN_le : N ≤ 2 ^ (8 + 2 * m_par) := (pow_add 2 8 (2 * m_par)).symm ▸ by
    rw [mul_comm 2 m_par, pow_mul]; exact (show N = 2 ^ 8 * m_par ^ 2 by dsimp [N, K]; ring) ▸
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_lt 2)
  have hmul : 2 ^ m_par * (90000 * N ^ 2 * M ^ 3 * 6 ^ M) ≤
      2 ^ (m_par + 17 + 2 * (8 + 2 * m_par) + 3 * (8 + m_par) + 3 * M) :=
    (Nat.mul_le_mul_left (2 ^ m_par) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (by norm_num : 90000 ≤ 2 ^ 17) (Nat.pow_le_pow_left hN_le 2))
      (Nat.pow_le_pow_left hM_le 3)) (Nat.pow_le_pow_left (by norm_num : 6 ≤ 2 ^ 3) M))).trans_eq
      (by simp only [← pow_mul, ← pow_add]; congr 1; ring)
  refine hmul.trans ((Nat.pow_le_pow_right (by norm_num) (by dsimp [M, K]; nlinarith only [hm40] :
    m_par + 17 + 2 * (8 + 2 * m_par) + 3 * (8 + m_par) + 3 * M ≤ 3 * (128 * m_par ^ 2))).trans ?_)
  rw [pow_mul 2 3, show 3 ^ N = (3 ^ 2) ^ (128 * m_par ^ 2) by rw [← pow_mul]; dsimp [N, K]; ring]
  exact Nat.pow_le_pow_left (by norm_num) _
private lemma counterexample_for_thresholds {C h₀ k₀ : ℝ} (hh₀ : 0 < h₀) (hk₀ : 0 < k₀) :
    ∃ (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ),
      4 ≤ M ∧ 1 ≤ N ∧ gridStepX 0 1 M < h₀ ∧ gridStepT 1 N < k₀ ∧
      gridStepX 0 1 M ≤ 1 ∧ gridStepT 1 N ≤ 1 ∧ IsCounterexampleTwoStepSol M N U ∧
      (∀ V : ℕ → Fin (M + 1) → ℝ, IsCounterexampleTwoStepSol M N V → V = U) ∧
      (∀ m ≤ 2 * N, gridNorm (gridStepX 0 1 M) (ceGrid M N m) ≤ 1) ∧
      6 * Real.sqrt (2 * C) < gridNorm (gridStepX 0 1 M) (ceGrid M N (2 * N) - U (2 * N)) ∧
      1 + 4 * Real.sqrt (2 * C) < gridNorm (gridStepX 0 1 M) (U (2 * N)) := by
  obtain ⟨m_par, hm_gt⟩ :=
    exists_nat_gt (max 40 (max (1 / h₀) (max (1 / k₀) (6 * Real.sqrt (2 * C) + 2))))
  simp only [max_lt_iff] at hm_gt; have hm40 : 40 ≤ m_par := by exact_mod_cast hm_gt.1.le
  set K := 16 * m_par; set N := K ^ 2; set M := 8 * K + 16
  set h := gridStepX 0 1 M; set k := gridStepT 1 N
  have ⟨hK640, hM20⟩ : 640 ≤ K ∧ 20 ≤ M := by omega
  have hMeven : Even M := ⟨4 * K + 8, by dsimp [M]; omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; exact Nat.one_le_pow 2 K (by omega)
  have hh0_pos : 0 < h := gridStepX_pos zero_lt_one (by omega)
  have hmu_bd : 4 ≤ (1 / 16 : ℝ) * k / h ^ 2 ∧ (1 / 16 : ℝ) * k / h ^ 2 ≤ 9 / 2 := by
    rw [show (1 / 16 : ℝ) * k / h ^ 2 = (8 * (K : ℝ) + 16) ^ 2 / (16 * (K : ℝ) ^ 2) by
      simp only [h, k, gridStepX_def, gridStepT_def, sub_zero, M, N]; push_cast; field_simp,
      le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hK' : (640 : ℝ) ≤ K := by exact_mod_cast hK640
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨w, lam, hw0, hw1, hlam5, hlam16, heig, hw0_ge⟩ := exists_perron_eigenvector hM20
  have hml : 20 ≤ ((1 / 16 : ℝ) * k / h ^ 2) * lam ∧ ((1 / 16 : ℝ) * k / h ^ 2) * lam ≤ 24 :=
    ⟨by nlinarith [hmu_bd.1, hlam5], by nlinarith [hmu_bd.2, hlam16]⟩
  obtain ⟨U, hU_ce, hU_uniq⟩ := existsUnique_counterexampleTwoStepSol (by omega : 4 ≤ M) hN1
  obtain ⟨hU_sol, hU_bc, _⟩ := (isCounterexampleTwoStepSol_iff M N U).mp hU_ce
  have huGrid_norm : ∀ m ≤ 2 * N, gridNorm h (ceGrid M N m) ≤ 1 := fun m hm ↦ by
    have ht := gridNodeHalfT_mem_Icc (T := 1) zero_le_one hN1 hm
    have hpt : gridNodeHalfT k m ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hle : ∑ j ∈ Finset.Icc 2 (M - 2), valAt (ceGrid M N m) j ^ 2 ≤ (M : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ ?_).trans (by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega))
      have hjM : j ≤ M := by have := (Finset.mem_Icc.mp hj).2; omega
      have hx := gridNodeX_mem_Icc (L₀ := 0) (L := 1) zero_le_one (by omega : 0 < M) hjM
      have hpx : 0 ≤ gridNodeX 0 h j * (1 - gridNodeX 0 h j) ∧
          gridNodeX 0 h j * (1 - gridNodeX 0 h j) ≤ 1 :=
        ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      dsimp only [ceGrid]; rw [valAt_sampleGrid _ hjM, counterexampleU_apply]
      exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    rw [gridNorm_def, gridNormSq_def, gridInner_def]; simp_rw [← sq]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, (mul_le_mul_of_nonneg_left hle hh0_pos.le).trans_eq
      (by rw [mul_comm, mul_gridStepX (by omega : 0 < M), sub_zero, one_pow])⟩
  let e := ceErr M N U; let y := ceY M N U w; let s := ceS M N U w
  have he0 : e 0 = 0 := by ext j; simp [e, ceErr, ceGrid, show U 0 = 0 from funext hU_sol.ic]
  have hs0 : s 0 = 0 := by simp [s, ceS, ceY, show ceErr M N U 0 = 0 from he0]
  have he_bc : ∀ m ≤ 2 * N, HasHomogeneousTwoLayerBC (e m) := fun m hm ↦ by
    rw [hasHomogeneousTwoLayerBC_iff]; rcases Nat.eq_zero_or_pos m with rfl | hm1; · simp [he0]
    have hbu := hU_sol.bc hm; have hbi := hU_bc m hm1 hm; dsimp only [e, ceErr, ceGrid]
    simp (disch := omega) only [valAt_sub, valAt_sampleGrid, show gridStepX 0 1 M = h from rfl,
      show gridStepT 1 N = k from rfl]
    exact ⟨by rw [hbu.1, gridNodeX_zero, counterexampleU_apply]; ring, by rw [hbi.1, sub_self],
      by rw [hbi.2, sub_self],
      by rw [hbu.2, gridNodeX_last (by omega : 0 < M), counterexampleU_apply]; ring⟩
  have he_L : ∀ m ≤ 2 * N, gridInner h (discreteAdvDiffOp h (e m)) (altVec w) =
      -(lam / h ^ 2) * y m := fun m hm ↦ gridInner_discreteAdvDiffOp_altVec hM20 heig (he_bc m hm)
  have hphi := altVec_phi_Lphi_bounds hM20 hMeven hw0 hlam5 hlam16 heig
  have hs1 := blowup_step0 rfl hK640 hM20 hw0 hw0_ge hml (he_L 1 (by omega)) hphi hU_sol
  have hind : ∀ n ≤ N, (∀ r ≤ 2 * n, 0 ≤ s r ∧ s r ≤ 2 * s (2 * n)) ∧
      (1 ≤ n → (1 / 2 : ℝ) * (3 : ℝ) ^ (n - 1) * s 1 ≤ s (2 * n)) := fun n hn ↦ by
    induction n with
    | zero => exact ⟨fun r hr ↦ by rw [show r = 0 by omega, hs0]; norm_num, fun h ↦ by omega⟩
    | succ n ih =>
      obtain ⟨hih, hpow⟩ := ih (by omega); have hs2n := (hih (2 * n) le_rfl).1
      have hodd : 6 * s (2 * n) ≤ s (2 * n + 1) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · rw [hs0, mul_zero]; exact le_trans (by positivity) hs1
        · exact blowup_step1 hK640 rfl hM20 hn1 hn hw0 hml.1 he_L hphi hU_sol hih
      have hodd0 : 0 ≤ s (2 * n + 1) := by linarith only [hs2n, hodd]
      have hih1 : ∀ r ≤ 2 * n + 1, 0 ≤ s r ∧ s r ≤ s (2 * n + 1) := fun r hr ↦
        (eq_or_lt_of_le hr).elim (fun h ↦ by subst h; exact ⟨hodd0, le_rfl⟩)
          fun h ↦ ⟨(hih r (by omega)).1, by linarith only [(hih r (by omega)).2, hodd, hs2n]⟩
      have heven := blowup_step2 hK640 rfl hM20 hn hw0 hml.1 he_L hphi hU_sol hih1
      have hs2n2 : 0 ≤ s (2 * n + 2) := by linarith only [hodd0, heven]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]; refine ⟨fun r hr ↦ ?_, fun _ ↦ ?_⟩
      · rcases Nat.lt_trichotomy r (2 * n + 1) with _ | rfl | _
        · exact ⟨(hih r (by omega)).1, by linarith only [(hih r (by omega)).2, hodd, heven, hs2n]⟩
        · exact ⟨hodd0, heven⟩
        · rw [show r = 2 * n + 2 by omega]; exact ⟨hs2n2, by linarith only [hs2n2]⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hn1; · norm_num; linarith only [heven]
        · rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
          nlinarith only [hpow hn1, hodd, heven]
  have he_ge : (2 : ℝ) ^ m_par ≤ gridNorm h (e (2 * N)) := calc
    (2 : ℝ) ^ m_par ≤ (3 : ℝ) ^ N / (90000 * (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * (6 : ℝ) ^ M) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast pow_bound_aux hm40)
    _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (N - 1) *
        (1 / (15000 * (N : ℝ) ^ 2 * (M : ℝ) ^ 3 * (6 : ℝ) ^ M)) := by
      nth_rw 1 [show N = (N - 1) + 1 by omega, pow_succ]; ring
    _ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (N - 1) * s 1 := by gcongr
    _ ≤ s (2 * N) := (hind N le_rfl).2 hN1
    _ ≤ |y (2 * N)| := by rw [abs_ceY_eq]; exact le_abs_self _
    _ ≤ gridNorm h (e (2 * N)) := (abs_gridInner_le_mul_gridNorm hh0_pos.le _ _).trans
      (mul_le_of_le_one_right (gridNorm_nonneg _ _) (gridNorm_altVec_le_one hM20 hw0 hw1))
  have htri : gridNorm h (e (2 * N)) ≤ gridNorm h (ceGrid M N (2 * N)) + gridNorm h (U (2 * N)) :=
    by simpa only [show e (2 * N) = ceGrid M N (2 * N) + (-U (2 * N)) from sub_eq_add_neg _ _,
      gridNorm_neg] using gridNorm_add_le hh0_pos.le (ceGrid M N (2 * N)) (-U (2 * N))
  have hh_lt : h < h₀ := (show h = 1 / (M : ℝ) by
      rw [show h = gridStepX 0 1 M from rfl, gridStepX_def]; ring) ▸
    (div_lt_comm₀ (by positivity) hh₀).mpr
      (hm_gt.2.1.trans (by exact_mod_cast (by dsimp [M, K]; omega : m_par < M)))
  have hk_lt : k < k₀ := (show k = 1 / (N : ℝ) from gridStepT_def 1 N) ▸
    (div_lt_comm₀ (by positivity) hk₀).mpr
      (hm_gt.2.2.1.trans (by exact_mod_cast (by dsimp [N, K]; nlinarith : m_par < N)))
  have hm_pow : (m_par : ℝ) + 1 ≤ 2 ^ m_par := by exact_mod_cast Nat.lt_two_pow_self (n := m_par)
  exact ⟨M, N, U, by omega, hN1, hh_lt, hk_lt, gridStepX_le_one (by omega), gridStepT_le_one hN1,
    hU_ce, hU_uniq, huGrid_norm,
    (show 6 * Real.sqrt (2 * C) < gridNorm h (e (2 * N)) by
      linarith [hm_pow, he_ge, hm_gt.2.2.2]),
    (show 1 + 4 * Real.sqrt (2 * C) < gridNorm h (U (2 * N)) by
      linarith [Real.sqrt_nonneg (2 * C), hm_pow, he_ge, htri, huGrid_norm (2 * N) le_rfl,
        hm_gt.2.2.2])⟩

/-- Refutation of literal Theorem 3.1 (`\label{t}`, error bound `(51)`) at `α = 1 / 16` and
`β̄ = 1 / 2`: even allowing `(C, h₀, k₀)` to depend arbitrarily on `(u, α, β̄, L₀, L, T)`, there
exist admissible step sizes `(M, N)` (`h < h₀`, `k < k₀`) and a unique discrete solution `U` with
exact two-layer boundary values whose both half-step and integer-step `L^∞(0, T; L^2)` errors
exceed `3 √(2 C T) (k + h^4)`. -/
theorem not_theorem31_literal_err_α_one_sixteenth
    {C h₀ k₀ : ℝ} (hh₀ : 0 < h₀) (hk₀ : 0 < k₀) :
    ∃ (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ),
      4 ≤ M ∧ 1 ≤ N ∧ gridStepX 0 1 M < h₀ ∧ gridStepT 1 N < k₀ ∧
      let h := gridStepX 0 1 M; let k := gridStepT 1 N
      let exactGrid : ℕ → Fin (M + 1) → ℝ := fun m ↦
        sampleGrid 0 h M (fun x ↦ counterexampleU x (gridNodeHalfT k m))
      IsCounterexampleTwoStepSol M N U ∧
      (∀ V : ℕ → Fin (M + 1) → ℝ, IsCounterexampleTwoStepSol M N V → V = U) ∧
      ¬(gridMaxNorm h (2 * N) (fun m ↦ exactGrid m - U m) ≤
          3 * Real.sqrt (2 * C * 1) * (k + h ^ 4)) ∧
      ¬((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun n ↦ gridNorm h (exactGrid (2 * n) - U (2 * n))) ≤
          3 * Real.sqrt (2 * C * 1) * (k + h ^ 4)) := by
  obtain ⟨M, N, U, hM4, hN1, hh_lt, hk_lt, hh1, _, hU_ce, hU_uniq, _, he_gt, _⟩ :=
    counterexample_for_thresholds (C := C) hh₀ hk₀
  have hRHS_bd : 3 * Real.sqrt (2 * C * 1) * (gridStepT 1 N + gridStepX 0 1 M ^ 4) <
      gridNorm (gridStepX 0 1 M) (ceGrid M N (2 * N) - U (2 * N)) := by
    have := pow_le_one₀ (n := 4) (gridStepX_nonneg zero_le_one) hh1
    rw [mul_one]; nlinarith [Real.sqrt_nonneg (2 * C)]
  exact ⟨M, N, U, hM4, hN1, hh_lt, hk_lt, hU_ce, hU_uniq,
    fun hle ↦ not_lt_of_ge ((le_gridMaxNorm (K := 2 * N) _ le_rfl).trans hle) hRHS_bd,
    fun hle ↦ not_lt_of_ge ((Finset.le_sup' (fun n ↦ gridNorm (gridStepX 0 1 M)
      (ceGrid M N (2 * n) - U (2 * n))) (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans
      hle) hRHS_bd⟩

/-- Refutation of literal Theorem 3.1 (`\label{t}`, stability bound `(50)`) at `α = 1 / 16` and
`β̄ = 1 / 2`: for any `(C, h₀, k₀)`, there exist admissible `(M, N)` (`h < h₀`, `k < k₀`) and a
unique discrete solution `U` violating both the full half-step `L^∞(0, T; L^2)` and integer-step
stability estimates against the exact PDE solution. -/
theorem not_theorem31_literal_stability_α_one_sixteenth
    {C h₀ k₀ : ℝ} (hh₀ : 0 < h₀) (hk₀ : 0 < k₀) :
    ∃ (M N : ℕ) (U : ℕ → Fin (M + 1) → ℝ),
      4 ≤ M ∧ 1 ≤ N ∧ gridStepX 0 1 M < h₀ ∧ gridStepT 1 N < k₀ ∧
      let h := gridStepX 0 1 M; let k := gridStepT 1 N
      let exactGrid : ℕ → Fin (M + 1) → ℝ := fun m ↦
        sampleGrid 0 h M (fun x ↦ counterexampleU x (gridNodeHalfT k m))
      IsCounterexampleTwoStepSol M N U ∧
      (∀ V : ℕ → Fin (M + 1) → ℝ, IsCounterexampleTwoStepSol M N V → V = U) ∧
      ¬(gridMaxNorm h (2 * N) U ≤
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
            (fun n ↦ gridNorm h (exactGrid (2 * n))) +
          Real.sqrt (2 * C * 1) * (k + k ^ (3 / 2 : ℝ) + k ^ 2 + h ^ 4)) ∧
      ¬((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
            (fun n ↦ gridNorm h (U (2 * n))) ≤
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
            (fun n ↦ gridNorm h (exactGrid (2 * n))) +
          Real.sqrt (2 * C * 1) * (k + k ^ (3 / 2 : ℝ) + k ^ 2 + h ^ 4)) ∧
      ¬(gridMaxNorm h (2 * N) U ≤
          gridMaxNorm h (2 * N) exactGrid +
          Real.sqrt (2 * C * 1) * (k + k ^ (3 / 2 : ℝ) + k ^ 2 + h ^ 4)) := by
  obtain ⟨M, N, U, hM4, hN1, hh_lt, hk_lt, hh1, hk1, hU_ce, hU_uniq, huG, _, hU_gt⟩ :=
    counterexample_for_thresholds (C := C) hh₀ hk₀
  have hRHS_lt : 1 + Real.sqrt (2 * C * 1) * (gridStepT 1 N + gridStepT 1 N ^ (3 / 2 : ℝ) +
      gridStepT 1 N ^ 2 + gridStepX 0 1 M ^ 4) < gridNorm (gridStepX 0 1 M) (U (2 * N)) := by
    have := Real.rpow_le_one (gridStepT_nonneg zero_le_one) hk1 (by norm_num : (3 / 2 : ℝ) ≥ 0)
    have := pow_le_one₀ (n := 2) (gridStepT_nonneg zero_le_one) hk1
    have := pow_le_one₀ (n := 4) (gridStepX_nonneg zero_le_one) hh1
    rw [mul_one]; nlinarith [Real.sqrt_nonneg (2 * C)]
  have hex : ceGrid M N = fun m ↦ sampleGrid 0 (gridStepX 0 1 M) M
      (fun x ↦ counterexampleU x (gridNodeHalfT (gridStepT 1 N) m)) := rfl
  rw [hex] at huG
  have hsup : (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ gridNorm (gridStepX 0 1 M) (sampleGrid 0 (gridStepX 0 1 M) M
        (fun x ↦ counterexampleU x (gridNodeHalfT (gridStepT 1 N) (2 * n))))) ≤ 1 :=
    Finset.sup'_le _ _ fun n hn ↦ huG (2 * n) (by have := Finset.mem_range.mp hn; omega)
  have hmax := (gridMaxNorm_le_iff (K := 2 * N) (h := gridStepX 0 1 M) _).mpr huG
  exact ⟨M, N, U, hM4, hN1, hh_lt, hk_lt, hU_ce, hU_uniq,
    fun hle ↦ not_lt_of_ge ((le_gridMaxNorm (K := 2 * N) U le_rfl).trans hle)
      ((add_le_add hsup le_rfl).trans_lt hRHS_lt),
    fun hle ↦ not_lt_of_ge ((Finset.le_sup' (fun n ↦ gridNorm (gridStepX 0 1 M) (U (2 * n)))
      (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hle)
      ((add_le_add hsup le_rfl).trans_lt hRHS_lt),
    fun hle ↦ not_lt_of_ge ((le_gridMaxNorm (K := 2 * N) U le_rfl).trans hle)
      ((add_le_add hmax le_rfl).trans_lt hRHS_lt)⟩

end CounterexampleSolutionAndDisproofs

end

end Papers.arxiv_2205_05077
