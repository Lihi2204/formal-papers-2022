module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12740.BivariateApprox
public import Papers.arxiv_2208_12740.UnivariateApprox

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples for Compiled Statement Discrepancies

Compiling Lean counterexamples on genuine carriers satisfying all standing assumptions of
`Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`) for
each of the six statement discrepancies documented in `README.md#formalization-notes`.
All proofs hold under standard Lean axioms.

## Main declarations
- `alphaSchurerBasis_neg_at_neg_one`, `schurerKantorovichOp_not_positive_neg_lambda`,
  `chenOp_not_positive_neg_lambda`: failure of positivity when $\lambda \in [-1, 0)$
  (Section 1, L174 vs. Abstract L159).
- `printed_univariate_e1_ne`, `printed_univariate_e2_ne`: disproofs of the printed raw
  moment formulas in Section 2 (second `\label{lem1.2}`, L241–244).
- `printed_univariate_central1_ne`, `printed_univariate_central2_ne`: disproofs of the
  printed central moment formulas in Section 2 (`\label{lem1.3}`, L253–256).
- `schurerKantorovichOp_not_positive_above_one`,
  `schurerKantorovichOp_centralMoment_two_neg_above_one`,
  `schurerKantorovichOp_univariateDivWitness_at_two`,
  `not_tendsto_schurerKantorovichOp_at_two`,
  `not_tendsto_weightedNorm_on_Icc_add`,
  `schurerKantorovichOp_two_modulus_fails_at_two`,
  `bivariateSchurerKantorovichOp_two_partialModuli_fails_on_I2`: failure of positivity,
  second central moment nonnegativity, uniform convergence, weighted-norm
  convergence, the univariate $2\omega$ bound, and the
  bivariate $2(\omega_1 + \omega_2)$ bound outside $[0, 1]$ / $[0, 1]^2$.
- `printed_bivariate_raw_moments_ne`, `printed_bivariate_central_moments_ne`: disproofs of
  the printed bivariate moment formulas in Section 6.
- `rpow_subadd_fails_gt_one`, `bivariate_lip_bound_fails_tau_four`,
  `bivariate_lip_diverges_on_I2`: failure of subadditivity (L710) and the bivariate
  Lipschitz bound for $\tau > 1$ and on $\mathcal{I}^2 \setminus [0, 1]^2$.

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  L174, L237–262, L278–288, L336–351, L403–428, L489–549, L644–746; companion notes in
  `README.md#formalization-notes`.
-/

public section

open Filter Set Finset BigOperators MeasureTheory
open scoped Topology

namespace Papers.arxiv_2208_12740

/-! ### Private Integral and Growth Helpers -/

private lemma integral_unit_eq_zero_of_forall {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0) :
    ∫ t in (0 : ℝ)..1, f t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact hf t ht, intervalIntegral.integral_zero]

private lemma integral_tent_unit :
    ∫ t in (0 : ℝ)..1, max 0 (1 / 6 - |(2 * t - 1) / 6|) = 1 / 12 := by
  have hc : Continuous fun t : ℝ ↦ max (0 : ℝ) (1 / 6 - |(2 * t - 1) / 6|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), max 0 (1 / 6 - |(2 * t - 1) / 6|) =
      ∫ t in (0 : ℝ)..(1 / 2), t / 3 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hneg : (2 * t - 1) / 6 ≤ 0 := by linarith [ht.2]
    rw [abs_of_nonpos hneg, max_eq_right (by linarith [ht.1])]; ring
  have hR : ∫ t in (1 / 2 : ℝ)..1, max 0 (1 / 6 - |(2 * t - 1) / 6|) =
      ∫ t in (1 / 2 : ℝ)..1, (1 - t) / 3 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    have hpos : 0 ≤ (2 * t - 1) / 6 := by linarith [ht.1]
    rw [abs_of_nonneg hpos, max_eq_right (by linarith [ht.2])]; ring
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume (1 / 2) 1 :=
    continuous_id.intervalIntegrable _ _
  rw [hL, hR, intervalIntegral.integral_div, integral_id, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  norm_num

private lemma two_pow_ge_sq_div_two (n : ℕ) : ((n : ℝ) ^ 2) / 2 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · have hih : ((m + 3 : ℕ) : ℝ) ^ 2 / 2 ≤ (2 : ℝ) ^ (m + 3) := ih
      have hstep : ((m + 4 : ℕ) : ℝ) ^ 2 / 2 ≤ 2 * (((m + 3 : ℕ) : ℝ) ^ 2 / 2) := by
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hpow : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by
        rw [show m + 4 = (m + 3) + 1 by omega, pow_succ']
      exact hstep.trans ((mul_le_mul_of_nonneg_left hih zero_le_two).trans_eq hpow.symm)

private lemma three_halves_pow_ge_sq_div (n : ℕ) :
    ((n : ℝ) ^ 2) / 16 ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hih : ((m + 5 : ℕ) : ℝ) ^ 2 / 16 ≤ (3 / 2 : ℝ) ^ (m + 5) := ih
      have hstep : ((m + 6 : ℕ) : ℝ) ^ 2 / 16 ≤ (3 / 2 : ℝ) * (((m + 5 : ℕ) : ℝ) ^ 2 / 16) := by
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hpow : (3 / 2 : ℝ) ^ (m + 6) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 5) := by
        rw [show m + 6 = (m + 5) + 1 by omega, pow_succ']
      exact hstep.trans ((mul_le_mul_of_nonneg_left hih (by norm_num)).trans_eq hpow.symm)

/-! ### Discrepancy 1: Blending Parameter Range $\lambda \in [-1, 1]$ vs. $[0, 1]$ -/

/-- For $m = 2$, $q = 1$, $\lambda = -1 \in [-1, 1]$, and $y = 1/10 \in (0, 1)$, the blending
basis polynomial $p_{2,1,1}^{-1}(1/10)$ is strictly negative ($-63/1000 < 0$). -/
theorem alphaSchurerBasis_neg_at_neg_one :
    alphaSchurerBasis 2 1 1 (-1) (1 / 10) = -63 / 1000 ∧
      alphaSchurerBasis 2 1 1 (-1) (1 / 10) < 0 := by
  have heq : alphaSchurerBasis 2 1 1 (-1) (1 / 10) = -63 / 1000 := by
    rw [alphaSchurerBasis_def]
    norm_num [Nat.choose]
  exact ⟨heq, by linarith⟩

/-- Failure of positivity of $K_{2,1,\lambda}^1$ at $\lambda = -1 \in [-1, 1]$: for the
nonnegative continuous function $f(s) = \max(0, 1/6 - |s - 1/2|)$ on $[0, 2]$,
$K_{2,1,-1}^1(f; 1/10) = -21/4000 < 0$. -/
theorem schurerKantorovichOp_not_positive_neg_lambda :
    let f : ℝ → ℝ := fun s ↦ max 0 (1 / 6 - |s - 1 / 2|)
    Continuous f ∧ (∀ s, 0 ≤ f s) ∧
      schurerKantorovichOp 2 1 (-1) 1 f (1 / 10) = -21 / 4000 ∧
      schurerKantorovichOp 2 1 (-1) 1 f (1 / 10) < 0 := by
  intro f
  have hcont : Continuous f := by fun_prop
  have hnn : ∀ s, 0 ≤ f s := fun s ↦ le_max_left _ _
  have h0 : ∫ t in (0 : ℝ)..1, f ((0 + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 0 := by
    refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
    have hs : (0 + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) ≤ 1 / 3 := by
      rw [Real.rpow_one]; norm_num; linarith [ht.2]
    dsimp [f]
    rw [max_eq_left]
    have habs : 1 / 6 ≤ |(0 + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) - 1 / 2| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  have h1 : ∫ t in (0 : ℝ)..1, f (((1 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 1 / 12 := by
    have hrew : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        f (((1 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = max 0 (1 / 6 - |(2 * t - 1) / 6|) := by
      intro t _
      dsimp [f]
      rw [Real.rpow_one]
      congr 2; congr 1; norm_num; ring
    rw [intervalIntegral.integral_congr hrew, integral_tent_unit]
  have h2 : ∫ t in (0 : ℝ)..1, f (((2 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 0 := by
    refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
    have hs : 2 / 3 ≤ ((2 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) := by
      rw [Real.rpow_one]; norm_num; linarith [ht.1]
    dsimp [f]
    rw [max_eq_left]
    have habs : 1 / 6 ≤ |((2 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) - 1 / 2| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have h3 : ∫ t in (0 : ℝ)..1, f (((3 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 0 := by
    refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
    have hs : 1 ≤ ((3 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) := by
      rw [Real.rpow_one]; norm_num; linarith [ht.1]
    dsimp [f]
    rw [max_eq_left]
    have habs : 1 / 2 ≤ |((3 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1) - 1 / 2| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have hval : schurerKantorovichOp 2 1 (-1) 1 f (1 / 10) = -21 / 4000 := by
    rw [schurerKantorovichOp_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.cast_zero, h0, h1, h2, h3, alphaSchurerBasis_neg_at_neg_one.1]
    norm_num
  exact ⟨hcont, hnn, hval, by linarith⟩

/-- Failure of positivity of the Chen–Tan–Liu–Xie operator $T_{2,\lambda}$ at
$\lambda = -1 \in [-1, 1]$: for the nonnegative continuous tent function
$g(s) = \max(0, 1/2 - |s - 1/2|)$, $T_{2,-1}(g; 1/2) = -1/4 < 0$. -/
theorem chenOp_not_positive_neg_lambda :
    let g : ℝ → ℝ := fun s ↦ max 0 (1 / 2 - |s - 1 / 2|)
    Continuous g ∧ (∀ s, 0 ≤ g s) ∧
      chenOp 2 (-1) g (1 / 2) = -1 / 4 ∧ chenOp 2 (-1) g (1 / 2) < 0 := by
  intro g
  have hval : chenOp 2 (-1) g (1 / 2) = -1 / 4 := by
    rw [chenOp_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      alphaSchurerBasis_def, g]
    norm_num [Nat.choose]
  exact ⟨by fun_prop, fun _ ↦ le_max_left _ _, hval, by linarith⟩

/-! ### Discrepancy 2: Printed Univariate Raw Moments -/

/-- Counterexample to the printed univariate first raw moment formula at the admissible
parameters $n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$. -/
theorem printed_univariate_e1_ne :
    schurerKantorovichOp 2 1 (1 / 2) 1 (fun s ↦ s) (1 / 2) ≠
      ((2 : ℝ) + 2 * ((1 / 2 : ℝ) - 1)) / ((2 : ℝ) + 1) * (1 / 2) +
        (((1 / 2 : ℝ) + 1) * ((1 : ℝ) + 1) + 1) / (2 * ((1 : ℝ) + 1) * ((2 : ℝ) + 1)) := by
  rw [schurerKantorovichOp_e1 (by omega : 2 ≤ 2 + 1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- Counterexample to the printed univariate second raw moment formula at the admissible
parameters $n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$. -/
theorem printed_univariate_e2_ne :
    schurerKantorovichOp 2 1 (1 / 2) 1 (fun s ↦ s ^ 2) (1 / 2) ≠
      (1 + (4 * (1 / 2 : ℝ) - 3) / 2) * ((2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / ((2 : ℝ) + 1) ^ 2) +
        (((1 : ℝ) + 1) * (2 * (2 * (1 / 2) + 3) + ((1 / 2) - 1) * (2 * (1 / 2) + 7)) +
          4 * ((1 / 2) - 1)) / (((1 : ℝ) + 1) * ((2 : ℝ) + 1) ^ 2) * (1 / 2) +
        (2 * 2 * (2 * (1 : ℝ) + 1) +
          ((1 / 2) + 1) * (2 * (1 : ℝ) + 1) * (((1 / 2) + 2) * ((1 : ℝ) + 1) + 2) +
          ((1 : ℝ) + 1)) / ((2 * (1 : ℝ) + 1) * ((1 : ℝ) + 1) * ((2 : ℝ) + 1) ^ 2) := by
  rw [schurerKantorovichOp_e2 (by omega : 2 ≤ 2 + 1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-! ### Discrepancy 3: Printed Univariate Central Moments -/

/-- Counterexample to the printed univariate first central moment formula at
$n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$. -/
theorem printed_univariate_central1_ne :
    schurerKantorovichOp 2 1 (1 / 2) 1 (fun s ↦ s - 1 / 2) (1 / 2) ≠
      (2 * (1 / 2 : ℝ) - 3) / ((2 : ℝ) + 1) * (1 / 2) +
        (((1 / 2 : ℝ) + 1) * ((1 : ℝ) + 1) + 1) / (((1 : ℝ) + 1) * ((2 : ℝ) + 1)) := by
  rw [schurerKantorovichOp_centralMoment_one (by omega : 2 ≤ 2 + 1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- Counterexample to the printed univariate second central moment formula at
$n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$. -/
theorem printed_univariate_central2_ne :
    schurerKantorovichOp 2 1 (1 / 2) 1 (fun s ↦ (s - 1 / 2) ^ 2) (1 / 2) ≠
      ((1 + (4 * (1 / 2 : ℝ) - 3) / 2) * ((2 : ℝ) ^ 2 / ((2 : ℝ) + 1) ^ 2) -
          (2 * 2 + 4 * (1 / 2) - 1) / ((2 : ℝ) + 1) + 1) * (1 / 2 : ℝ) ^ 2 +
        (((1 : ℝ) + 1) * (2 * (2 * (1 / 2) + 3) + ((1 / 2) - 1) * (2 * (1 / 2) + 7) -
          2 * ((1 / 2) + 1)) + ((1 / 2) - 6)) / (((1 : ℝ) + 1) * ((2 : ℝ) + 1) ^ 2) * (1 / 2) +
        (2 * 2 * (2 * (1 : ℝ) + 1) +
          ((1 / 2) + 1) * (2 * (1 : ℝ) + 1) * (((1 / 2) + 2) * ((1 : ℝ) + 1) + 2) +
          ((1 : ℝ) + 1)) / ((2 * (1 : ℝ) + 1) * ((1 : ℝ) + 1) * ((2 : ℝ) + 1) ^ 2) := by
  rw [schurerKantorovichOp_centralMoment_two (by omega : 2 ≤ 2 + 1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-! ### Discrepancy 4: Evaluation Domain $[0, 1 + q]$ vs. $[0, 1]$ -/

/-- Failure of positivity of $K_{2,1,1}^1$ at $u = 2 \in [0, 1 + 1]$: for the nonnegative
continuous function $f(s) = \max(0, 1/6 - |s - 5/6|)$, $K_{2,1,1}^1(f; 2) = -1 < 0$. -/
theorem schurerKantorovichOp_not_positive_above_one :
    let f : ℝ → ℝ := fun s ↦ max 0 (1 / 6 - |s - 5 / 6|)
    Continuous f ∧ (∀ s, 0 ≤ f s) ∧
      schurerKantorovichOp 2 1 1 1 f 2 = -1 ∧ schurerKantorovichOp 2 1 1 1 f 2 < 0 := by
  intro f
  have hzero : ∀ i : ℕ, i ∈ ({0, 1, 3} : Finset ℕ) →
      ∫ t in (0 : ℝ)..1, f (((i : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 0 := by
    intro i hi
    refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    dsimp [f]; rw [Real.rpow_one, max_eq_left]
    rcases hi with rfl | rfl | rfl
    · have : |(0 + t) / (2 + 1) - 5 / 6| = 5 / 6 - t / 3 := by
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
      norm_num at this ⊢; linarith [ht.2, this]
    · have : |(1 + t) / (2 + 1) - 5 / 6| = 1 / 2 - t / 3 := by
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
      norm_num at this ⊢; linarith [ht.2, this]
    · have : |(3 + t) / (2 + 1) - 5 / 6| = 1 / 6 + t / 3 := by
        rw [abs_of_nonneg (by linarith [ht.1])]; ring
      norm_num at this ⊢; linarith [ht.1, this]
  have h2 : ∫ t in (0 : ℝ)..1, f (((2 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = 1 / 12 := by
    have hrew : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        f (((2 : ℕ) + t ^ (1 : ℝ)) / ((2 : ℕ) + 1)) = max 0 (1 / 6 - |(2 * t - 1) / 6|) := by
      intro t _; dsimp [f]; rw [Real.rpow_one]; congr 2; congr 1; norm_num; ring
    rw [intervalIntegral.integral_congr hrew, integral_tent_unit]
  have hval : schurerKantorovichOp 2 1 1 1 f 2 = -1 := by
    rw [schurerKantorovichOp_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hzero 0 (by decide), hzero 1 (by decide), hzero 3 (by decide), h2, alphaSchurerBasis_one]
    norm_num [Nat.choose]
  exact ⟨by fun_prop, fun _ ↦ le_max_left _ _, hval, by linarith⟩

/-- For every $m \ge 1$, the second central moment $K_{m,1,1}^1((s - 3/2)^2; 3/2)$ is strictly
negative at $u = 3/2 \in (1, 1 + 1)$, so $\delta = \sqrt{K_{m,1,1}^1(\psi_u^2; u)}$ is not
real-valued on $(1, 1 + q)$. -/
theorem schurerKantorovichOp_centralMoment_two_neg_above_one {m : ℕ} (hm : 1 ≤ m) :
    schurerKantorovichOp m 1 1 1 (fun s ↦ (s - 3 / 2) ^ 2) (3 / 2) < 0 := by
  rw [schurerKantorovichOp_centralMoment_two (by omega : 2 ≤ m + 1) (by norm_num : (0 : ℝ) < 1)]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_cast : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have heq :
      ((((1 : ℕ) : ℝ) - 1) ^ 2 - ((m : ℝ) + (1 : ℕ)) - 2 * (1 - 1)) / ((m : ℝ) + 1) ^ 2 *
          (3 / 2 : ℝ) ^ 2 +
        ((((m : ℝ) + (1 : ℕ)) + 2 * (1 - 1)) / ((m : ℝ) + 1) ^ 2 +
          2 * (((1 : ℕ) : ℝ) - 1) / (((1 : ℝ) + 1) * ((m : ℝ) + 1) ^ 2)) * (3 / 2) +
        1 / ((2 * (1 : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) =
      (-9 * ((m : ℝ) + 1) + 4) / (12 * ((m : ℝ) + 1) ^ 2) := by
    push_cast; field_simp [hm1.ne']; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Bounded continuous test function $f(s) = \max(0, \min(s, 2) - 1)$ on $\mathbb{R}$,
satisfying $f \in C([0, 2], \mathbb{R})$ and $\lim_{u \to \infty} f(u)/(1 + u^2) = 0$. -/
def univariateDivWitness (s : ℝ) : ℝ :=
  max 0 (min s 2 - 1)

/-- Definitional equation for `univariateDivWitness`. -/
lemma univariateDivWitness_def (s : ℝ) :
    univariateDivWitness s = max 0 (min s 2 - 1) := by
  unfold univariateDivWitness; rfl

/-- Regularity and Gadjiev weighted-limit admissibility of `univariateDivWitness`: it is
continuous on $\mathbb{R}$, takes values in $[0, 1]$, and satisfies
$f(u)/(1 + u^2) \to 0$ as $u \to \infty$. -/
theorem univariateDivWitness_admissible :
    Continuous univariateDivWitness ∧
      (∀ s, 0 ≤ univariateDivWitness s ∧ univariateDivWitness s ≤ 1) ∧
      Tendsto (fun u : ℝ ↦ univariateDivWitness u / (1 + u ^ 2)) atTop (𝓝 0) := by
  have hcont : Continuous univariateDivWitness := by unfold univariateDivWitness; fun_prop
  have hbd : ∀ s, 0 ≤ univariateDivWitness s ∧ univariateDivWitness s ≤ 1 := fun s ↦ by
    rw [univariateDivWitness_def]
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [min_le_right s 2])⟩
  refine ⟨hcont, hbd, squeeze_zero (fun u ↦ div_nonneg (hbd u).1 (by positivity))
    (fun u ↦ div_le_div_of_nonneg_right (hbd u).2 (by positivity)) ?_⟩
  have h1 : Tendsto (fun u : ℝ ↦ 1 + u ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
  exact tendsto_const_nhds.div_atTop h1

/-- Exact evaluation of $K_{n,1,\lambda}^\rho(\mathtt{univariateDivWitness}; 2)$ for all
$n \ge 1$, $\lambda \in \mathbb{R}$, and $\rho > 0$. -/
theorem schurerKantorovichOp_univariateDivWitness_at_two {n : ℕ} (hn : 1 ≤ n)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    schurerKantorovichOp n 1 lam rho univariateDivWitness 2 =
      (2 : ℝ) ^ n * (1 + lam) / ((rho + 1) * ((n : ℝ) + 1)) := by
  rw [schurerKantorovichOp_def]
  have hzero : ∀ i ∈ range (n + 1 + 1), i ≠ n + 1 →
      alphaSchurerBasis n 1 i lam 2 *
        ∫ t in (0 : ℝ)..1, univariateDivWitness (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) = 0 := by
    intro i hi hne
    have hle : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hint : ∫ t in (0 : ℝ)..1,
        univariateDivWitness (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) = 0 := by
      refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
      have hnode : ((i : ℝ) + t ^ rho) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast hle
        have htp : t ^ rho ≤ 1 := Real.rpow_le_one ht.1 ht.2 hrho.le
        linarith
      rw [univariateDivWitness_def, max_eq_left]
      linarith [min_le_left (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) 2]
    rw [hint, mul_zero]
  rw [Finset.sum_eq_single (n + 1) hzero
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
  have hint_top : ∫ t in (0 : ℝ)..1,
      univariateDivWitness ((((n + 1 : ℕ) : ℝ) + t ^ rho) / ((n : ℝ) + 1)) =
      1 / ((rho + 1) * ((n : ℝ) + 1)) := by
    have hrew : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        univariateDivWitness ((((n + 1 : ℕ) : ℝ) + t ^ rho) / ((n : ℝ) + 1)) =
          t ^ rho / ((n : ℝ) + 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have htp_nn : 0 ≤ t ^ rho := Real.rpow_nonneg ht.1 rho
      have htp_le : t ^ rho ≤ 1 := Real.rpow_le_one ht.1 ht.2 hrho.le
      have hval : (((n + 1 : ℕ) : ℝ) + t ^ rho) / ((n : ℝ) + 1) =
          1 + t ^ rho / ((n : ℝ) + 1) := by
        push_cast; field_simp [hn1.ne']
      have hle2 : 1 + t ^ rho / ((n : ℝ) + 1) ≤ 2 := by
        have hfrac : t ^ rho / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1).mpr (by linarith)
        linarith
      rw [univariateDivWitness_def, hval, min_eq_left hle2, add_sub_cancel_left,
        max_eq_right (div_nonneg htp_nn hn1.le)]
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_div,
      integral_rpow_unit hrho.le, div_div]
  have hbasis : alphaSchurerBasis n 1 (n + 1) lam 2 = (2 : ℝ) ^ n * (1 + lam) := by
    rw [alphaSchurerBasis_def]
    have hge2 : 2 ≤ n + 1 := by omega
    have hch : (n + 1 - 2).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch]
    simp only [hge2, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero, zero_add,
      Nat.choose_self, Nat.add_sub_cancel, tsub_self, pow_zero, mul_one, pow_succ]
    ring
  rw [hint_top, hbasis]
  ring

/-- Divergence at $u = 2 \in [0, 1 + 1]$: for every $\lambda \in [0, 1]$ and $\rho > 0$,
$K_{n,1,\lambda}^\rho(\mathtt{univariateDivWitness}; 2) \to +\infty$ and therefore fails to
converge to $\mathtt{univariateDivWitness}(2) = 1$ on $[0, 1 + q]$. -/
theorem not_tendsto_schurerKantorovichOp_at_two {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    Tendsto (fun n : ℕ ↦ schurerKantorovichOp n 1 lam rho univariateDivWitness 2) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ schurerKantorovichOp n 1 lam rho univariateDivWitness 2)
          atTop (𝓝 (univariateDivWitness 2)) := by
  have hatTop :
      Tendsto (fun n : ℕ ↦ schurerKantorovichOp n 1 lam rho univariateDivWitness 2)
        atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (2 * (rho + 1))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [schurerKantorovichOp_univariateDivWitness_at_two hn lam hrho]
    have h1 : (n : ℝ) ^ 2 / 2 ≤ (2 : ℝ) ^ n * (1 + lam) :=
      (two_pow_ge_sq_div_two n).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [hlam.1]))
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : ((n : ℝ) - 1) / 2 ≤ (2 : ℝ) ^ n * (1 + lam) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]
      nlinarith
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ rho + 1)
    rw [div_div, div_div, mul_comm ((n : ℝ) + 1) (rho + 1)] at h4
    exact h4
  refine ⟨hatTop, fun hlim ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp hatTop) (univariateDivWitness 2 + 2))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have ha := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have hb := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  rw [Real.dist_eq] at hb
  linarith [(abs_sub_le_iff.mp hb.le).1, ha]

/-- Failure of Gadjiev weighted-norm convergence on $[0, 1 + q]$ for $q = 1$:
for `univariateDivWitness`, $\|K_{n,1,\lambda}^\rho(f) - f\|_{1 + u^2, [0, 2]}$ does not tend
to $0$ as $n \to \infty$. -/
theorem not_tendsto_weightedNorm_on_Icc_add {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    ¬ Tendsto (fun n : ℕ ↦
        weightedNorm (Set.Icc (0 : ℝ) (1 + (1 : ℕ)))
          (fun u ↦ schurerKantorovichOp n 1 lam rho univariateDivWitness u -
            univariateDivWitness u))
        atTop (𝓝 0) := by
  intro hlim
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (not_tendsto_schurerKantorovichOp_at_two hlam hrho).1) 7)
  let N := max N₁ N₂
  have hN1 := hN₁ N (le_max_left N₁ N₂)
  have hN2 := hN₂ N (le_max_right N₁ N₂)
  have hbdd : BddAbove ((fun u : ℝ ↦
      |schurerKantorovichOp N 1 lam rho univariateDivWitness u - univariateDivWitness u| /
        (1 + u ^ 2)) '' Set.Icc (0 : ℝ) (1 + (1 : ℕ))) := by
    have hc : Continuous (fun u : ℝ ↦
        |schurerKantorovichOp N 1 lam rho univariateDivWitness u - univariateDivWitness u| /
          (1 + u ^ 2)) := by
      have hK : Continuous (fun u : ℝ ↦
          schurerKantorovichOp N 1 lam rho univariateDivWitness u) := by
        simp_rw [schurerKantorovichOp_def]
        have hterm : ∀ i, Continuous (fun u : ℝ ↦ alphaSchurerBasis N 1 i lam u *
            ∫ t in (0 : ℝ)..1, univariateDivWitness (((i : ℝ) + t ^ rho) / ((N : ℝ) + 1))) :=
          fun i ↦ (continuous_alphaSchurerBasis N 1 i lam).mul continuous_const
        fun_prop
      exact (continuous_abs.comp (hK.sub univariateDivWitness_admissible.1)).div
        (by fun_prop) (fun u ↦ by positivity)
    exact (isCompact_Icc.image hc).bddAbove
  have hmem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 + (1 : ℕ)) := by norm_num
  have hge : |schurerKantorovichOp N 1 lam rho univariateDivWitness 2 - univariateDivWitness 2| /
      (1 + (2 : ℝ) ^ 2) ≤
      weightedNorm (Set.Icc (0 : ℝ) (1 + (1 : ℕ)))
        (fun u ↦ schurerKantorovichOp N 1 lam rho univariateDivWitness u -
          univariateDivWitness u) := by
    rw [weightedNorm_def]; exact le_csSup hbdd ⟨2, hmem, rfl⟩
  have hval2 : univariateDivWitness 2 = 1 := by rw [univariateDivWitness_def]; norm_num
  rw [hval2] at hge
  have habs : 6 ≤ |schurerKantorovichOp N 1 lam rho univariateDivWitness 2 - 1| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _ _)] at hN1
  norm_num at hge hN1
  linarith

/-- Failure of the univariate $2\omega$ quantitative bound at $u = 2 \in [0, 2]$: for
$n = 10$, $q = 1$, $\lambda = 1$, $\rho = 1$, and `univariateDivWitness`, the error at $u = 2$
exceeds $2\omega(f; \delta)$ for every $\delta \in \mathbb{R}$. -/
theorem schurerKantorovichOp_two_modulus_fails_at_two (δ : ℝ) :
    2 * Metric.modulusOfContinuityOn univariateDivWitness (Set.Icc (0 : ℝ) 2) δ <
      |schurerKantorovichOp 10 1 1 1 univariateDivWitness 2 - univariateDivWitness 2| := by
  have hbdd : Bornology.IsBounded (univariateDivWitness '' Set.Icc (0 : ℝ) 2) :=
    (isCompact_Icc.image univariateDivWitness_admissible.1).isBounded
  have hω : Metric.modulusOfContinuityOn univariateDivWitness (Set.Icc (0 : ℝ) 2) δ ≤ 1 :=
    (Metric.modulusOfContinuityOn_le_iff hbdd zero_le_one).mpr fun x _ y _ _ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hx := univariateDivWitness_admissible.2.1 x
      have hy := univariateDivWitness_admissible.2.1 y
      constructor <;> linarith
  rw [schurerKantorovichOp_univariateDivWitness_at_two (by omega : 1 ≤ 10) 1
    (by norm_num : (0 : ℝ) < 1), show univariateDivWitness 2 = 1 by
      rw [univariateDivWitness_def]; norm_num]
  norm_num at hω ⊢
  linarith

/-! ### Discrepancy 5: Printed Bivariate Raw and Central Moments -/

/-- Counterexamples to the printed bivariate raw moment formulas for $e_{1,0}$, $e_{0,1}$,
$e_{1,1}$, $e_{2,0}$, and $e_{0,2}$ at the admissible parameters
$m_1 = 2$, $m_2 = 3$, $q_1 = q_2 = 1$, $\lambda_1 = 1/2$, $\lambda_2 = 1/3$, $\rho = 1$,
$y_1 = y_2 = 1/2$. -/
theorem printed_bivariate_raw_moments_ne :
    let m₁ : ℝ := 2; let m₂ : ℝ := 3; let l₁ : ℝ := 1 / 2; let l₂ : ℝ := 1 / 3
    let r : ℝ := 1; let y₁ : ℝ := 1 / 2; let y₂ : ℝ := 1 / 2
    let p1 (m l y : ℝ) := (m + 2 * (l - 1)) / (m + 1) * y +
      ((l + 1) * (r + 1) + 1) / (2 * (r + 1) * (m + 1))
    let p2 (m l y : ℝ) := (1 + (4 * l - 3) / m) * (m ^ 2 * y ^ 2 / (m + 1) ^ 2) +
      (((r + 1) * (m * (2 * l + 3) + (l - 1) * (2 * l + 7)) + 4 * (l - 1)) /
        ((r + 1) * (m + 1) ^ 2)) * y +
      (2 * m * (2 * r + 1) + (l + 1) * (2 * r + 1) * ((l + 2) * (r + 1) + 2) + (r + 1)) /
        ((2 * r + 1) * (r + 1) * (m + 1) ^ 2)
    bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.1) y₁ y₂ ≠ p1 m₁ l₁ y₁ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.2) y₁ y₂ ≠
        ((m₁ + 2 * (l₁ - 1)) / (m₂ + 1) * y₂ +
          ((l₂ + 1) * (r + 1) + 1) / (2 * (r + 1) * (m₂ + 1))) ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.1 * p.2) y₁ y₂ ≠
        p1 m₁ l₁ y₁ * p1 m₂ l₂ y₂ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.1 ^ 2) y₁ y₂ ≠ p2 m₁ l₁ y₁ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.2 ^ 2) y₁ y₂ ≠ p2 m₂ l₂ y₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bivariateSchurerKantorovichOp_e10 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_e01 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_e11 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_e20 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_e02 (by omega) (by omega) (by norm_num)]; norm_num

/-- Counterexamples to the printed bivariate central moment formulas for $\eta_{1,0}$,
$\eta_{0,1}$, $\eta_{1,1}$, $\eta_{2,0}$, and $\eta_{0,2}$ at
$m_1 = 2$, $m_2 = 3$, $q_1 = q_2 = 1$, $\lambda_1 = 1/2$, $\lambda_2 = 1/3$, $\rho = 1$,
$y_1 = y_2 = 1/2$. -/
theorem printed_bivariate_central_moments_ne :
    let m₁ : ℝ := 2; let m₂ : ℝ := 3; let l₁ : ℝ := 1 / 2; let l₂ : ℝ := 1 / 3
    let r : ℝ := 1; let y₁ : ℝ := 1 / 2; let y₂ : ℝ := 1 / 2
    let c1 (m l y : ℝ) := (2 * l - 3) / (m + 1) * y + ((l + 1) * (r + 1) + 1) / ((r + 1) * (m + 1))
    let c2 (m m' l y : ℝ) :=
      ((1 + (4 * l - 3) / m) * (m ^ 2 / (m + 1) ^ 2) - (2 * m + 4 * l - 1) / (m + 1) + 1) * y ^ 2 +
      (((r + 1) * (m' * (2 * l + 3) + (l - 1) * (2 * l + 7) - 2 * (l + 1)) + (l - 6)) /
        ((r + 1) * (m + 1) ^ 2)) * y +
      (2 * m * (2 * r + 1) + (l + 1) * (2 * r + 1) * ((l + 2) * (r + 1) + 2) + (r + 1)) /
        ((2 * r + 1) * (r + 1) * (m + 1) ^ 2)
    bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.1 - y₁) y₁ y₂ ≠ c1 m₁ l₁ y₁ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ p.2 - y₂) y₁ y₂ ≠
        ((2 * l₁ - 3) / (m₂ + 1) * y₂ + ((l₂ + 1) * (r + 1) + 1) / ((r + 1) * (m₂ + 1))) ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r
          (fun p ↦ (p.1 - y₁) * (p.2 - y₂)) y₁ y₂ ≠ c1 m₁ l₁ y₁ * c1 m₂ l₂ y₂ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ (p.1 - y₁) ^ 2) y₁ y₂ ≠
        c2 m₁ m₁ l₁ y₁ ∧
      bivariateSchurerKantorovichOp 2 3 1 1 l₁ l₂ r (fun p ↦ (p.2 - y₂) ^ 2) y₁ y₂ ≠
        c2 m₂ m₁ l₂ y₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bivariateSchurerKantorovichOp_eta10 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_eta01 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_eta11 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_eta20 (by omega) (by omega) (by norm_num)]; norm_num
  · rw [bivariateSchurerKantorovichOp_eta02 (by omega) (by omega) (by norm_num)]; norm_num

/-! ### Discrepancy 6: Exponent Range $\tau > 1$ and Domain $\mathcal{I}^2$ in Bivariate Bounds -/

/-- Counterexample to the subadditivity inequality $(A + B)^\tau \le A^\tau + B^\tau$ for
$\tau > 1$: at $A = B = 1$ and $\tau = 2$, $(1 + 1)^2 = 4 > 2$. -/
theorem rpow_subadd_fails_gt_one :
    (1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ) < (1 + 1 : ℝ) ^ (2 : ℝ) := by
  norm_num

/-- Counterexample to the bivariate weighted Lipschitz bound with constant $M = 1$ when
$\tau = 4 \in [0, 1 + 3]$ even at $(y_1, y_2) = (0, 0) \in [0, 1]^2$:
$g(t, s) = t^4 s^4 / ((1 + t)^4 (1 + s)^4)$ belongs to $\mathcal{L}_{4,4}(\{0\} \times \{0\})$
with $M = 1$, yet at $m_1 = m_2 = 10$, $q_1 = q_2 = 3$, $\lambda_1 = \lambda_2 = 1$, $\rho = 1$,
the operator error exceeds the claimed right-hand side. -/
theorem bivariate_lip_bound_fails_tau_four :
    let g : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 * p.2 ^ 4 / ((1 + p.1) ^ 4 * (1 + p.2) ^ 4)
    let δ₁sq : ℝ := bivariateSchurerKantorovichOp 10 10 3 3 1 1 1 (fun p ↦ (p.1 - 0) ^ 2) 0 0
    let δ₂sq : ℝ := bivariateSchurerKantorovichOp 10 10 3 3 1 1 1 (fun p ↦ (p.2 - 0) ^ 2) 0 0
    ContinuousOn g (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 4) ∧
      IsBivariateWeightedLip 1 4 {0} {0} (Set.Icc (0 : ℝ) 4) (Set.Icc (0 : ℝ) 4) g ∧
      1 * ((Metric.infDist (0 : ℝ) {0} ^ (4 : ℝ) + δ₁sq ^ ((4 : ℝ) / 2)) *
          (Metric.infDist (0 : ℝ) {0} ^ (4 : ℝ) + δ₂sq ^ ((4 : ℝ) / 2)) +
        Metric.infDist (0 : ℝ) {0} ^ (4 : ℝ) * Metric.infDist (0 : ℝ) {0} ^ (4 : ℝ)) <
      |bivariateSchurerKantorovichOp 10 10 3 3 1 1 1 g 0 0 - g (0, 0)| := by
  intro g δ₁sq δ₂sq
  refine ⟨?_, ?_, ?_⟩
  · exact ((continuous_fst.pow 4).mul (continuous_snd.pow 4)).continuousOn.div
      (((continuous_const.add continuous_fst).pow 4).mul
        ((continuous_const.add continuous_snd).pow 4)).continuousOn fun p hp ↦
      mul_ne_zero (pow_ne_zero 4 (by linarith [hp.1.1])) (pow_ne_zero 4 (by linarith [hp.2.1]))
  · rw [isBivariateWeightedLip_def]
    intro t ht s hs x₀ hx₀ y₀ hy₀
    rcases Set.mem_singleton_iff.mp hx₀ with rfl; rcases Set.mem_singleton_iff.mp hy₀ with rfl
    have hden : 0 < (1 + t) ^ 4 * (1 + s) ^ 4 :=
      mul_pos (pow_pos (by linarith [ht.1]) 4) (pow_pos (by linarith [hs.1]) 4)
    have hgnn : 0 ≤ g (t, s) := div_nonneg (mul_nonneg (by positivity) (by positivity)) hden.le
    rw [show g (0, 0) = 0 by simp [g], sub_zero, sub_zero, sub_zero, abs_of_nonneg hgnn,
      abs_of_nonneg ht.1, abs_of_nonneg hs.1, add_zero]
    norm_cast
    simp only [Nat.cast_one, one_pow, mul_one, one_mul, g]
    rw [mul_div_cancel₀ _ hden.ne']
  · have hδ₁ : δ₁sq = 1 / 363 := by
      dsimp [δ₁sq]; rw [bivariateSchurerKantorovichOp_eta20 (by omega) (by omega) (by norm_num)]
      norm_num
    have hδ₂ : δ₂sq = 1 / 363 := by
      dsimp [δ₂sq]; rw [bivariateSchurerKantorovichOp_eta02 (by omega) (by omega) (by norm_num)]
      norm_num
    have hd : Metric.infDist (0 : ℝ) {0} = 0 := Metric.infDist_zero_of_mem (Set.mem_singleton 0)
    have hsep : g = fun p ↦ (p.1 ^ 4 / (1 + p.1) ^ 4) * (p.2 ^ 4 / (1 + p.2) ^ 4) := by
      ext p; dsimp [g]
      exact mul_div_mul_comm (p.1 ^ 4) (p.2 ^ 4) ((1 + p.1) ^ 4) ((1 + p.2) ^ 4)
    have hK_eq : bivariateSchurerKantorovichOp 10 10 3 3 1 1 1 g 0 0 =
        (∫ t in (0 : ℝ)..1, (t / 11) ^ 4 / (1 + t / 11) ^ 4) ^ 2 := by
      rw [hsep,
        bivariateSchurerKantorovichOp_mul_sep 10 10 3 3 1 1 1
          (fun t ↦ t ^ 4 / (1 + t) ^ 4) (fun s ↦ s ^ 4 / (1 + s) ^ 4) 0 0,
        schurerKantorovichOp_at_zero, sq]
      congr 1 <;> refine intervalIntegral.integral_congr fun t _ ↦ by
        rw [Real.rpow_one]; norm_num
    have hint_ge : 1 / (5 * (12 : ℝ) ^ 4) ≤
        ∫ t in (0 : ℝ)..1, (t / 11) ^ 4 / (1 + t / 11) ^ 4 := by
      have hlow : ∫ t in (0 : ℝ)..1, t ^ 4 / (12 : ℝ) ^ 4 = 1 / (5 * (12 : ℝ) ^ 4) := by
        rw [intervalIntegral.integral_div, integral_pow]; norm_num
      rw [← hlow]
      have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ 4 / (12 : ℝ) ^ 4) (Set.Icc 0 1) := by fun_prop
      have hc2 : ContinuousOn (fun t : ℝ ↦ (t / 11) ^ 4 / (1 + t / 11) ^ 4) (Set.Icc 0 1) :=
        ((continuous_id.div_const 11).pow 4).continuousOn.div
          ((continuous_const.add (continuous_id.div_const 11)).pow 4).continuousOn
          fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1])
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc1.intervalIntegrable_of_Icc zero_le_one)
        (hc2.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
      have hden_le : (1 + t / 11) ^ 4 ≤ (12 / 11 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 4
      have h1 := div_le_div_of_nonneg_left (pow_nonneg (by linarith [ht.1] : 0 ≤ t / 11) 4)
        (pow_pos (by linarith [ht.1] : 0 < 1 + t / 11) 4) hden_le
      have hrew : (t / 11) ^ 4 / (12 / 11 : ℝ) ^ 4 = t ^ 4 / (12 : ℝ) ^ 4 := by ring
      linarith
    have hK_ge : (1 / (5 * (12 : ℝ) ^ 4)) ^ 2 ≤
        bivariateSchurerKantorovichOp 10 10 3 3 1 1 1 g 0 0 := by
      rw [hK_eq]
      exact pow_le_pow_left₀ (by positivity) hint_ge 2
    rw [hδ₁, hδ₂, hd, show g (0, 0) = 0 by simp [g], sub_zero,
      abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / (5 * (12 : ℝ) ^ 4)) ^ 2).trans hK_ge)]
    have hrhs : 1 * (((0 : ℝ) ^ (4 : ℝ) + (1 / 363 : ℝ) ^ ((4 : ℝ) / 2)) *
        ((0 : ℝ) ^ (4 : ℝ) + (1 / 363 : ℝ) ^ ((4 : ℝ) / 2)) +
      (0 : ℝ) ^ (4 : ℝ) * (0 : ℝ) ^ (4 : ℝ)) < (1 / (5 * (12 : ℝ) ^ 4)) ^ 2 := by
      rw [Real.zero_rpow (by norm_num), show (4 : ℝ) / 2 = (2 : ℝ) by norm_num]
      norm_num
    exact hrhs.trans_le hK_ge

/-- Failure of the bivariate weighted Lipschitz bound on $\mathcal{I}^2 = [0, 2)^2$ even for
$\tau = 1$: the function
$g(t, s) = \frac{\max(0, \min(t, 2) - 1)\max(0, \min(s, 2) - 1)}{(1 + t)(1 + s)}$ belongs to
$\mathcal{L}_{1,1}(\{1\} \times \{1\})$ with $M = 4$, yet at $(3/2, 3/2) \in \mathcal{I}^2$,
both bivariate second central moments are strictly negative for all $m \ge 1$ and
$K_{m,m,1,1}^{1,1,1}(g; 3/2, 3/2) \to +\infty$ as $m \to \infty$. -/
theorem bivariate_lip_diverges_on_I2 :
    let h : ℝ → ℝ := fun t ↦ univariateDivWitness t / (1 + t)
    let g : ℝ × ℝ → ℝ := fun p ↦ h p.1 * h p.2
    ContinuousOn g (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ∧
      IsBivariateWeightedLip 4 1 {1} {1} (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) g ∧
      (∀ m : ℕ, 1 ≤ m →
        bivariateSchurerKantorovichOp m m 1 1 1 1 1 (fun p ↦ (p.1 - 3 / 2) ^ 2) (3 / 2) (3 / 2) <
          0) ∧
      Tendsto (fun m : ℕ ↦ bivariateSchurerKantorovichOp m m 1 1 1 1 1 g (3 / 2) (3 / 2))
        atTop atTop := by
  intro h g
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh : ContinuousOn h (Set.Icc (0 : ℝ) 2) :=
      univariateDivWitness_admissible.1.continuousOn.div
        (continuous_const.add continuous_id).continuousOn fun t ht ↦ by linarith [ht.1]
    exact (hh.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ↦ hp.1)).mul
      (hh.comp continuous_snd.continuousOn
        (fun p (hp : p ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ↦ hp.2))
  · rw [isBivariateWeightedLip_def]
    intro t ht s hs x₀ hx₀ y₀ hy₀
    rcases Set.mem_singleton_iff.mp hx₀ with rfl; rcases Set.mem_singleton_iff.mp hy₀ with rfl
    have hg11 : g (1, 1) = 0 := by simp [g, h, univariateDivWitness_def]
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hwt : 0 ≤ univariateDivWitness t := (univariateDivWitness_admissible.2.1 t).1
    have hws : 0 ≤ univariateDivWitness s := (univariateDivWitness_admissible.2.1 s).1
    have hwt_le : univariateDivWitness t ≤ |t - 1| := by
      rw [univariateDivWitness_def]
      exact max_le (abs_nonneg _) ((sub_le_sub_right (min_le_left t 2) 1).trans (le_abs_self _))
    have hws_le : univariateDivWitness s ≤ |s - 1| := by
      rw [univariateDivWitness_def]
      exact max_le (abs_nonneg _) ((sub_le_sub_right (min_le_left s 2) 1).trans (le_abs_self _))
    have hgnn : 0 ≤ g (t, s) := mul_nonneg (div_nonneg hwt h1t.le) (div_nonneg hws h1s.le)
    rw [hg11, sub_zero, abs_of_nonneg hgnn]
    simp only [Real.rpow_one]
    have hlhs : (1 + t) * (1 + s) * (1 + 1) * (1 + 1) * g (t, s) =
        4 * (univariateDivWitness t * univariateDivWitness s) := by
      dsimp [g, h]; field_simp [h1t.ne', h1s.ne']; ring
    rw [hlhs, mul_assoc 4]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hwt_le hws_le hws (abs_nonneg _)) (by norm_num)
  · intro m hm
    rw [bivariateSchurerKantorovichOp_eta20_eq_univariate (by omega : 2 ≤ m + 1)]
    exact schurerKantorovichOp_centralMoment_two_neg_above_one hm
  · have h1d : ∀ m : ℕ, 1 ≤ m → (3 / 2 : ℝ) ^ (m + 1) / (6 * ((m : ℝ) + 1)) ≤
        schurerKantorovichOp m 1 1 1 h (3 / 2) := fun m hm ↦ by
      rw [schurerKantorovichOp_def]
      have hzero : ∀ i ∈ range (m + 1 + 1), i ≠ m + 1 →
          alphaSchurerBasis m 1 i 1 (3 / 2) *
            ∫ t in (0 : ℝ)..1, h (((i : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)) = 0 := by
        intro i hi hne
        have hle : i ≤ m := by have := Finset.mem_range.mp hi; omega
        have hint : ∫ t in (0 : ℝ)..1, h (((i : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)) = 0 := by
          refine integral_unit_eq_zero_of_forall fun t ht ↦ ?_
          have hnode : ((i : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1) ≤ 1 := by
            rw [Real.rpow_one, div_le_one (by positivity)]
            have hi' : (i : ℝ) ≤ m := by exact_mod_cast hle
            linarith [ht.2]
          dsimp [h]; rw [univariateDivWitness_def, max_eq_left, zero_div]
          linarith [min_le_left (((i : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)) 2]
        rw [hint, mul_zero]
      rw [Finset.sum_eq_single (m + 1) hzero
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem),
        alphaSchurerBasis_one]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one]
      have hint_ge : 1 / (6 * ((m : ℝ) + 1)) ≤
          ∫ t in (0 : ℝ)..1, h ((((m + 1 : ℕ) : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlow : ∫ t in (0 : ℝ)..1, t / (3 * ((m : ℝ) + 1)) = 1 / (6 * ((m : ℝ) + 1)) := by
          rw [intervalIntegral.integral_div, integral_id]
          field_simp [hm1.ne']; ring
        rw [← hlow]
        have hc1 : ContinuousOn (fun t : ℝ ↦ t / (3 * ((m : ℝ) + 1))) (Set.Icc 0 1) := by fun_prop
        have hc2 : ContinuousOn
            (fun t : ℝ ↦ h ((((m + 1 : ℕ) : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)))
            (Set.Icc 0 1) := by
          have harg : ContinuousOn
              (fun t : ℝ ↦ (((m + 1 : ℕ) : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1)) (Set.Icc 0 1) :=
            (continuousOn_const.add (fun t _ ↦
              (Real.continuousAt_rpow_const t 1 (Or.inr zero_le_one)).continuousWithinAt)).div_const
              _
          exact (univariateDivWitness_admissible.1.continuousOn.comp harg (Set.mapsTo_univ _ _)).div
            (continuousOn_const.add harg) fun t ht ↦ by
              rw [Real.rpow_one]
              have : 0 ≤ (((m + 1 : ℕ) : ℝ) + t) / ((m : ℝ) + 1) :=
                div_nonneg (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) (m + 1)]) (by positivity)
              linarith
        refine intervalIntegral.integral_mono_on zero_le_one
          (hc1.intervalIntegrable_of_Icc zero_le_one)
          (hc2.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
        have hval : (((m + 1 : ℕ) : ℝ) + t ^ (1 : ℝ)) / ((m : ℝ) + 1) =
            1 + t / ((m : ℝ) + 1) := by
          rw [Real.rpow_one]; push_cast; field_simp [hm1.ne']
        have hle2 : 1 + t / ((m : ℝ) + 1) ≤ 2 := by
          have : t / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by linarith [ht.2])
          linarith
        dsimp [h]
        rw [hval, univariateDivWitness_def, min_eq_left hle2, add_sub_cancel_left,
          max_eq_right (div_nonneg ht.1 hm1.le)]
        have h1 : t / ((m : ℝ) + 1) / 3 ≤ t / ((m : ℝ) + 1) / (1 + (1 + t / ((m : ℝ) + 1))) :=
          div_le_div_of_nonneg_left (div_nonneg ht.1 hm1.le)
            (by linarith [div_nonneg ht.1 hm1.le]) (by linarith)
        have hrew : t / (3 * ((m : ℝ) + 1)) = t / ((m : ℝ) + 1) / 3 := by
          field_simp [hm1.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hint_ge (by positivity : (0 : ℝ) ≤ (3 / 2) ^ (m + 1))
      linarith [show (3 / 2 : ℝ) ^ (m + 1) * (1 / (6 * ((m : ℝ) + 1))) =
        (3 / 2 : ℝ) ^ (m + 1) / (6 * ((m : ℝ) + 1)) by ring]
    have hlow_atTop :
        Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / 96) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num))
    refine tendsto_atTop_mono' atTop ?_ hlow_atTop
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [bivariateSchurerKantorovichOp_mul_sep, ← sq]
    have hstep : ((m : ℝ) + 1) / 96 ≤ (3 / 2 : ℝ) ^ (m + 1) / (6 * ((m : ℝ) + 1)) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpow : (((m + 1 : ℕ) : ℝ) ^ 2) / 16 ≤ (3 / 2 : ℝ) ^ (m + 1) :=
        three_halves_pow_ge_sq_div (m + 1)
      push_cast at hpow
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact pow_le_pow_left₀ (by positivity) (hstep.trans (h1d m hm)) 2

/-- Failure of the bivariate $2(\omega_1 + \omega_2)$ quantitative bound on
$\mathcal{I}^2 = [0, 2)^2$: for the bounded continuous function
$g(t, s) = \frac{\max(0, \min(t, 2) - 1)\max(0, \min(s, 2) - 1)}{(1 + t)(1 + s)}$ on $[0, 2]^2$,
for all sufficiently large $m$ and every choice of scales $\delta_1, \delta_2 \in \mathbb{R}$,
the error at $(3/2, 3/2) \in \mathcal{I}^2$ exceeds
$2(\omega_1(g; \delta_1) + \omega_2(g; \delta_2))$. -/
theorem bivariateSchurerKantorovichOp_two_partialModuli_fails_on_I2 :
    let h : ℝ → ℝ := fun t ↦ univariateDivWitness t / (1 + t)
    let g : ℝ × ℝ → ℝ := fun p ↦ h p.1 * h p.2
    ContinuousOn g (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2) ∧
      ∀ᶠ m : ℕ in atTop, ∀ δ₁ δ₂ : ℝ,
        2 * (partialModulus₁ g (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) δ₁ +
            partialModulus₂ g (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) δ₂) <
          |bivariateSchurerKantorovichOp m m 1 1 1 1 1 g (3 / 2) (3 / 2) - g (3 / 2, 3 / 2)| := by
  intro h g
  have hdiv := bivariate_lip_diverges_on_I2
  dsimp only at hdiv
  refine ⟨hdiv.1, ?_⟩
  have hh_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ h t ∧ h t ≤ 1 := fun t ht ↦ by
    have hw := univariateDivWitness_admissible.2.1 t
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact ⟨div_nonneg hw.1 hpos.le, (div_le_one hpos).mpr (by linarith [hw.2, ht.1])⟩
  have hg_bd : ∀ p ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2, 0 ≤ g p ∧ g p ≤ 1 := fun p hp ↦ by
    have h1 := hh_bd p.1 hp.1
    have h2 := hh_bd p.2 hp.2
    exact ⟨mul_nonneg h1.1 h2.1, by dsimp [g]; nlinarith⟩
  have hω₁ : ∀ δ : ℝ, partialModulus₁ g (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) δ ≤ 1 := fun δ ↦ by
    rw [partialModulus₁_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨y₂, hy₂, rfl⟩
    have hc : ContinuousOn (fun x : ℝ ↦ g (x, y₂)) (Set.Icc (0 : ℝ) 2) :=
      hdiv.1.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hy₂⟩
    refine (Metric.modulusOfContinuityOn_le_iff
      (isCompact_Icc.image_of_continuousOn hc).isBounded zero_le_one).mpr fun x₁ hx₁ x₂ hx₂ _ ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have b1 := hg_bd (x₁, y₂) ⟨hx₁, hy₂⟩
    have b2 := hg_bd (x₂, y₂) ⟨hx₂, hy₂⟩
    constructor <;> linarith
  have hω₂ : ∀ δ : ℝ, partialModulus₂ g (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) δ ≤ 1 := fun δ ↦ by
    rw [partialModulus₂_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨y₁, hy₁, rfl⟩
    have hc : ContinuousOn (fun y : ℝ ↦ g (y₁, y)) (Set.Icc (0 : ℝ) 2) :=
      hdiv.1.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hy₁, hy⟩
    refine (Metric.modulusOfContinuityOn_le_iff
      (isCompact_Icc.image_of_continuousOn hc).isBounded zero_le_one).mpr fun y₁' hy₁' y₂' hy₂' _ ↦
      ?_
    rw [Real.norm_eq_abs, abs_le]
    have b1 := hg_bd (y₁, y₁') ⟨hy₁, hy₁'⟩
    have b2 := hg_bd (y₁, y₂') ⟨hy₁, hy₂'⟩
    constructor <;> linarith
  have hg32 : g (3 / 2, 3 / 2) ≤ 1 := (hg_bd (3 / 2, 3 / 2) ⟨by norm_num, by norm_num⟩).2
  filter_upwards [(tendsto_atTop.mp hdiv.2.2.2) 6] with m hm δ₁ δ₂
  have h1 := hω₁ δ₁
  have h2 := hω₂ δ₂
  have habs : 5 ≤ |bivariateSchurerKantorovichOp m m 1 1 1 1 1 g (3 / 2) (3 / 2) -
      g (3 / 2, 3 / 2)| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

end Papers.arxiv_2208_12740
