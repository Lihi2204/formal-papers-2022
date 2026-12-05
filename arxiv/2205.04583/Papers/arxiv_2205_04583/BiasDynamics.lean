module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2205_04583.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Bias in Decreasing-Parameter SPS Dynamics and Asymptotic Vanishing on 1D Quadratics

This module formalizes the bias counterexample, SGD fixed-point comparison, discrete variation of
constants formula, 1D quadratic bias convergence rate, and Gamma-weighted variance analysis of
`arXiv:2205.04583` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04583.descMatProd`,
  `Papers.arxiv_2205_04583.variation_of_constants_matrix`,
  `Papers.arxiv_2205_04583.variation_of_constants_scalar`: descending matrix products and discrete
  variation-of-constants formulas for time-varying linear recursions.
* `Papers.arxiv_2205_04583.uncappedSpsStep`,
  `Papers.arxiv_2205_04583.counterexample_existsUnique_isMinOn`,
  `Papers.arxiv_2205_04583.counterexample_spsStep_zero`,
  `Papers.arxiv_2205_04583.counterexample_spsStep_one`,
  `Papers.arxiv_2205_04583.counterexample_capped_spsStep_zero`,
  `Papers.arxiv_2205_04583.counterexample_capped_spsStep_one`,
  `Papers.arxiv_2205_04583.counterexample_expected_spsStep`,
  `Papers.arxiv_2205_04583.counterexample_integral_spsStep`,
  `Papers.arxiv_2205_04583.counterexample_expected_spsStep_fixedPoint`,
  `Papers.arxiv_2205_04583.counterexample_integral_sgdStep`,
  `Papers.arxiv_2205_04583.counterexample_expected_sgdStep_fixedPoint`: the 1D two-component
  asymmetric quadratic counterexample showing curvature cancellation in SPS, fixed-point bias
  `0 ≠ 1 / 3`, and unbiased fixed-point preservation for vanilla SGD.
* `Papers.arxiv_2205_04583.quadObj`, `Papers.arxiv_2205_04583.xTilde`,
  `Papers.arxiv_2205_04583.xStar`, `Papers.arxiv_2205_04583.quadBiasIter`,
  `Papers.arxiv_2205_04583.quadBiasIter_mse_eq`,
  `Papers.arxiv_2205_04583.quadBiasIter_true_mse_eq`: exact `O(1 / k)` mean-squared convergence
  of batch-size 1 decreasing-parameter SPS to the unweighted mean `xTilde` and persistent asymptotic
  bias `(xTilde - xStar) ^ 2` relative to the true minimizer `xStar`.
* `Papers.arxiv_2205_04583.weightedMinEstimator`,
  `Papers.arxiv_2205_04583.integral_weightedMinEstimator_eq`,
  `Papers.arxiv_2205_04583.variance_weightedMinEstimator_eq`,
  `Papers.arxiv_2205_04583.integral_gamma_sum_sq_div_sq`,
  `Papers.arxiv_2205_04583.gamma_weighted_estimator_variance`,
  `Papers.arxiv_2205_04583.tendstoInMeasure_weightedMinEstimator`: unbiasedness, exact
  `((k + 1) / (k * n + 1)) * σ_x^2` variance, and convergence in probability of the
  curvature-weighted minimizer under independent Gamma curvatures.

## Source correspondence

*  (Section 4 counterexample & SGD fixed-point remark),
   (Variation of constants),
   (1D quadratic bias convergence rate), and
   (Asymptotic vanishing of the SPS bias in 1D quadratics) in
  `neurips_2022.tex` (`arXiv:2205.04583v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_04583

/-! ### Discrete variation of constants formula -/

section VariationOfConstants

/-- Descending matrix product `A (k - 1) * ⋯ * A m` for `m ≤ k`, and the identity matrix `1`
when `k ≤ m`. -/
def descMatProd {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | k + 1 => if m ≤ k then A k * descMatProd A m k else 1

/-- Defining recursion for `Papers.arxiv_2205_04583.descMatProd`. -/
theorem descMatProd_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (m k : ℕ) :
    descMatProd A m k = match k with
      | 0 => 1
      | j + 1 => if m ≤ j then A j * descMatProd A m j else 1 := by
  cases k <;> rfl

/-- When `k ≤ m`, the descending matrix product `descMatProd A m k` equals the identity `1`. -/
@[simp, grind =]
theorem descMatProd_of_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {m k : ℕ} (h : k ≤ m) :
    descMatProd A m k = 1 := by
  cases k with
  | zero => rfl
  | succ j => simp [descMatProd, show ¬ m ≤ j by omega]

/-- At `k = 0`, `descMatProd A m 0 = 1`. -/
theorem descMatProd_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    descMatProd A m 0 = 1 := rfl

/-- At `k = m`, `descMatProd A m m = 1`. -/
theorem descMatProd_self {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    descMatProd A m m = 1 :=
  descMatProd_of_le A le_rfl

/-- Empty descending product from `k + 1` down to `k` equals `1`. -/
theorem descMatProd_succ_self {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    descMatProd A (k + 1) k = 1 :=
  descMatProd_of_le A (Nat.le_succ k)

/-- Step relation `descMatProd A m (k + 1) = A k * descMatProd A m k` for `m ≤ k`. -/
@[simp]
theorem descMatProd_succ_of_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {m k : ℕ} (h : m ≤ k) :
    descMatProd A m (k + 1) = A k * descMatProd A m k := by
  simp [descMatProd, h]

/-- Discrete matrix variation-of-constants formula for `z (k + 1) = A k *ᵥ z k + ε k`. -/
theorem variation_of_constants_matrix {d : ℕ} (z : ℕ → Fin d → ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (ε : ℕ → Fin d → ℝ)
    (hz : ∀ k, z (k + 1) = (A k).mulVec (z k) + ε k) (k : ℕ) :
    z k = (descMatProd A 0 k).mulVec (z 0) +
      ∑ i ∈ Finset.range k, (descMatProd A (i + 1) k).mulVec (ε i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hz k, ih, Matrix.mulVec_add, Matrix.mulVec_sum, descMatProd_succ_of_le A (Nat.zero_le k),
      Matrix.mulVec_mulVec, Finset.sum_range_succ, descMatProd_self, Matrix.one_mulVec]
    have hsum : ∑ i ∈ Finset.range k, (A k).mulVec ((descMatProd A (i + 1) k).mulVec (ε i)) =
        ∑ i ∈ Finset.range k, (descMatProd A (i + 1) (k + 1)).mulVec (ε i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [descMatProd_succ_of_le A (Finset.mem_range.1 hi), Matrix.mulVec_mulVec]
    rw [hsum, add_assoc]

/-- Discrete scalar variation-of-constants formula for `z (k + 1) = A k * z k + ε k`. -/
theorem variation_of_constants_scalar (z A ε : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = A k * z k + ε k) (k : ℕ) :
    z k = (∏ j ∈ Finset.range k, A j) * z 0 +
      ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Ico (i + 1) k, A j) * ε i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hz k, ih, mul_add, ← mul_assoc, mul_comm (A k) (∏ j ∈ Finset.range k, A j),
      ← Finset.prod_range_succ, Finset.mul_sum, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul]
    have hsum : ∑ i ∈ Finset.range k, A k * ((∏ j ∈ Finset.Ico (i + 1) k, A j) * ε i) =
        ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Ico (i + 1) (k + 1), A j) * ε i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_range.1 hi)]
      ring
    rw [hsum, add_assoc]

private lemma prod_range_div_succ (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), ((j : ℝ) / ((j : ℝ) + 1)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 (Nat.zero_lt_succ k)) (by simp)

private lemma prod_Ico_div_succ {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    ∏ j ∈ Finset.Ico m k, ((j : ℝ) / ((j : ℝ) + 1)) = (m : ℝ) / (k : ℝ) := by
  induction k, hmk using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty, div_self (Nat.cast_ne_zero.2 hm.ne')]
  | succ k hle ih =>
    rw [Finset.prod_Ico_succ_top hle, ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (hm.trans_le hle)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast
    field_simp

end VariationOfConstants

/-! ### 1D quadratic finite-sum setup, Section 4 counterexample, and SGD comparison -/

section CounterexampleAndQuadSetup

/-- Component 1D quadratic objective `f_i(x) = (a_i / 2) * (x - x_i^*)^2`. -/
noncomputable def quadObj {n : ℕ} (a xMin : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (a i / 2) * (x - xMin i) ^ 2

/-- Defining formula for `Papers.arxiv_2205_04583.quadObj`. -/
theorem quadObj_def {n : ℕ} (a xMin : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    quadObj a xMin i x = (a i / 2) * (x - xMin i) ^ 2 := rfl

/-- Exact 1D derivative of `quadObj a xMin i` at `x`. -/
theorem hasDerivAt_quadObj {n : ℕ} (a xMin : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    HasDerivAt (quadObj a xMin i) (a i * (x - xMin i)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - xMin i) ^ 2)
      ((↑2 : ℝ) * (x - xMin i) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const (xMin i)).pow 2
  have h2 : HasDerivAt (quadObj a xMin i)
      ((a i / 2) * ((↑2 : ℝ) * (x - xMin i) ^ (2 - 1) * 1)) x :=
    h1.const_mul (a i / 2)
  convert h2 using 1
  ring

/-- Derivative `deriv (quadObj a xMin i) x = a i * (x - xMin i)`. -/
@[simp, grind =]
theorem deriv_quadObj {n : ℕ} (a xMin : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    deriv (quadObj a xMin i) x = a i * (x - xMin i) :=
  (hasDerivAt_quadObj a xMin i x).deriv

/-- Derivative of a mini-batch average `batchObj (quadObj a xMin) S`. -/
theorem hasDerivAt_batchObj_quadObj {n : ℕ} (a xMin : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :
    HasDerivAt (batchObj (quadObj a xMin) S)
      ((#S : ℝ)⁻¹ * ∑ i ∈ S, a i * (x - xMin i)) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ i ∈ S, quadObj a xMin i y)
      (∑ i ∈ S, a i * (x - xMin i)) x := by
    convert HasDerivAt.sum fun i (_ : i ∈ S) ↦ hasDerivAt_quadObj a xMin i x
    simp
  exact hsum.const_mul (#S : ℝ)⁻¹

/-- Derivative of `batchObj (quadObj a xMin) S` at `x`. -/
theorem deriv_batchObj_quadObj {n : ℕ} (a xMin : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :
    deriv (batchObj (quadObj a xMin) S) x = (#S : ℝ)⁻¹ * ∑ i ∈ S, a i * (x - xMin i) :=
  (hasDerivAt_batchObj_quadObj a xMin S x).deriv

/-- Unweighted empirical average of component minimizers `x̃ = n⁻¹ ∑_{i=1}^n x_i^*`. -/
noncomputable def xTilde {n : ℕ} (xMin : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, xMin i

/-- Defining formula for `Papers.arxiv_2205_04583.xTilde`. -/
theorem xTilde_def {n : ℕ} (xMin : Fin n → ℝ) :
    xTilde xMin = (n : ℝ)⁻¹ * ∑ i : Fin n, xMin i := rfl

/-- Curvature-weighted global minimizer `x^* = (∑_{i=1}^n a_i x_i^*) / (∑_{i=1}^n a_i)`. -/
noncomputable def xStar {n : ℕ} (a xMin : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, a i * xMin i) / ∑ i : Fin n, a i

/-- Defining formula for `Papers.arxiv_2205_04583.xStar`. -/
theorem xStar_def {n : ℕ} (a xMin : Fin n → ℝ) :
    xStar a xMin = (∑ i : Fin n, a i * xMin i) / ∑ i : Fin n, a i := rfl

/-- Exact quadratic expansion of `fullObj (quadObj a xMin)` around `xStar a xMin`. -/
theorem quadObj_fullObj_eq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha_sum : ∑ i : Fin n, a i ≠ 0) (xMin : Fin n → ℝ) (x : ℝ) :
    fullObj (quadObj a xMin) x =
      fullObj (quadObj a xMin) (xStar a xMin) +
        ((∑ i : Fin n, a i) / (2 * (n : ℝ))) * (x - xStar a xMin) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let xs : ℝ := xStar a xMin
  have hcross : ∑ i : Fin n, a i * (xs - xMin i) = 0 := by
    have h1 : ∑ i : Fin n, a i * (xs - xMin i) =
        (∑ i : Fin n, a i) * xs - ∑ i : Fin n, a i * xMin i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [xs] at h1 ⊢
    rw [h1, xStar_def, mul_div_cancel₀ _ ha_sum, sub_self]
  have hsum : ∑ i : Fin n, (a i / 2) * (x - xMin i) ^ 2 =
      ∑ i : Fin n, (a i / 2) * (xs - xMin i) ^ 2 +
        (x - xs) * ∑ i : Fin n, a i * (xs - xMin i) +
        ((∑ i : Fin n, a i) / 2) * (x - xs) ^ 2 := by
    have hterm : ∀ i : Fin n, (a i / 2) * (x - xMin i) ^ 2 =
        (a i / 2) * (xs - xMin i) ^ 2 + (x - xs) * (a i * (xs - xMin i)) +
          (a i / 2) * (x - xs) ^ 2 := by
      intro i
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [fullObj_def, fullObj_def]
  simp only [quadObj_def]
  rw [hsum, hcross, mul_zero, add_zero, mul_add]
  dsimp only [xs]
  congr 1
  field_simp

/-- Characterization of global minimizers of `fullObj (quadObj a xMin)` when `0 < n` and
`∀ i, 0 < a i`. -/
theorem quadObj_isMinOn_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (xMin : Fin n → ℝ) (x : ℝ) :
    IsMinOn (fullObj (quadObj a xMin)) Set.univ x ↔ x = xStar a xMin := by
  have hi0 : Fin n := ⟨0, hn⟩
  have ha_sum_pos : 0 < ∑ i : Fin n, a i :=
    Finset.sum_pos' (fun i _ ↦ (ha i).le) ⟨hi0, Finset.mem_univ hi0, ha hi0⟩
  have hcoef_pos : 0 < (∑ i : Fin n, a i) / (2 * (n : ℝ)) := by positivity
  constructor
  · intro hmin
    have hle : fullObj (quadObj a xMin) x ≤ fullObj (quadObj a xMin) (xStar a xMin) :=
      hmin (Set.mem_univ (xStar a xMin))
    rw [quadObj_fullObj_eq hn ha_sum_pos.ne' xMin x] at hle
    have hsq_nonpos : ((∑ i : Fin n, a i) / (2 * (n : ℝ))) * (x - xStar a xMin) ^ 2 ≤ 0 := by
      linarith
    have hsq_zero : (x - xStar a xMin) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x - xStar a xMin)]
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero)
  · rintro rfl y _
    change fullObj (quadObj a xMin) (xStar a xMin) ≤ fullObj (quadObj a xMin) y
    rw [quadObj_fullObj_eq hn ha_sum_pos.ne' xMin y]
    exact le_add_of_nonneg_right (mul_nonneg hcoef_pos.le (sq_nonneg _))

/-- Existence and uniqueness of the global minimizer `xStar a xMin` of
`fullObj (quadObj a xMin)`. -/
theorem quadObj_existsUnique_isMinOn {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (xMin : Fin n → ℝ) :
    ∃! x : ℝ, IsMinOn (fullObj (quadObj a xMin)) Set.univ x := by
  refine ⟨xStar a xMin, (quadObj_isMinOn_iff hn ha xMin _).2 rfl, fun y hy ↦ ?_⟩
  exact (quadObj_isMinOn_iff hn ha xMin y).1 hy

/-- Uncapped Stochastic Polyak Stepsize update in 1D with zero target lower bound and
inverse stepsize scaling parameter `c`. -/
noncomputable def uncappedSpsStep (g : ℝ → ℝ) (c x : ℝ) : ℝ :=
  x - (g x / (c * (deriv g x) ^ 2)) * deriv g x

/-- Defining formula for `Papers.arxiv_2205_04583.uncappedSpsStep`. -/
theorem uncappedSpsStep_def (g : ℝ → ℝ) (c x : ℝ) :
    uncappedSpsStep g c x = x - (g x / (c * (deriv g x) ^ 2)) * deriv g x := rfl

/-- Curvature cancellation for uncapped SPS on a single 1D quadratic `quadObj a xMin i`:
for `a_i ≠ 0` and `c ≠ 0`, `uncappedSpsStep (quadObj a xMin i) c x = x - (x - x_i^*) / (2 * c)`. -/
theorem uncappedSpsStep_quadObj {n : ℕ} (a xMin : Fin n → ℝ) (i : Fin n) {c : ℝ}
    (hai : a i ≠ 0) (hc : c ≠ 0) (x : ℝ) :
    uncappedSpsStep (quadObj a xMin i) c x = x - (x - xMin i) / (2 * c) := by
  rw [uncappedSpsStep_def, quadObj_def, deriv_quadObj]
  by_cases hx : x = xMin i
  · subst hx
    simp
  · have hsub : x - xMin i ≠ 0 := sub_ne_zero.2 hx
    field_simp

/-- Two-component quadratic counterexample: for `f_0(x) = (a_0 / 2) * (x - 1)^2` and
`f_1(x) = (a_1 / 2) * (x + 1)^2` with `0 < a_0, 0 < a_1`, the full objective has unique
global minimizer `(a_0 - a_1) / (a_0 + a_1)`. -/
theorem counterexample_existsUnique_isMinOn {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃! x : ℝ, IsMinOn
      (fullObj ![fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2, fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2])
      Set.univ x ∧ x = (a₀ - a₁) / (a₀ + a₁) := by
  let a : Fin 2 → ℝ := ![a₀, a₁]
  let xMin : Fin 2 → ℝ := ![1, -1]
  have ha : ∀ i : Fin 2, 0 < a i := Fin.forall_fin_two.2 ⟨ha₀, ha₁⟩
  have hf_eq : fullObj ![fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2,
      fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2] = fullObj (quadObj a xMin) := by
    ext y
    simp only [fullObj_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      quadObj_def, a, xMin]
    ring
  have hxs : xStar a xMin = (a₀ - a₁) / (a₀ + a₁) := by
    simp only [xStar_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, xMin]
    ring
  rw [hf_eq, ← hxs]
  obtain ⟨x, hx, huniq⟩ := quadObj_existsUnique_isMinOn (n := 2) (by decide) ha xMin
  have hx' : x = xStar a xMin := (quadObj_isMinOn_iff (n := 2) (by decide) ha xMin x).1 hx
  exact ⟨x, ⟨hx, hx'⟩, fun y ⟨hy, _⟩ ↦ huniq y hy⟩

/-- Specific numerical minimizer `1 / 3` for the two-component quadratic counterexample when
`a_0 = 2, a_1 = 1`. -/
theorem counterexample_minimizer_eq_one_third :
    ((2 : ℝ) - 1) / ((2 : ℝ) + 1) = 1 / 3 := by
  norm_num

/-- Curvature cancellation on component `0` (`f_0(x) = (a_0 / 2) * (x - 1)^2`):
`uncappedSpsStep f_0 c_k x = x - (x - 1) / (2 * c_k)`. -/
theorem counterexample_spsStep_zero {a₀ c_k : ℝ} (ha₀ : a₀ ≠ 0) (hc : c_k ≠ 0) (x : ℝ) :
    uncappedSpsStep (fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2) c_k x = x - (x - 1) / (2 * c_k) := by
  have h := uncappedSpsStep_quadObj ![a₀, 1] ![1, -1] 0 ha₀ hc x
  have hfun : quadObj ![a₀, 1] ![1, -1] 0 = fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2 := by
    ext y
    simp [quadObj_def]
  simpa [hfun] using h

/-- Curvature cancellation on component `1` (`f_1(x) = (a_1 / 2) * (x + 1)^2`):
`uncappedSpsStep f_1 c_k x = x - (x + 1) / (2 * c_k)`. -/
theorem counterexample_spsStep_one {a₁ c_k : ℝ} (ha₁ : a₁ ≠ 0) (hc : c_k ≠ 0) (x : ℝ) :
    uncappedSpsStep (fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2) c_k x = x - (x + 1) / (2 * c_k) := by
  have h := uncappedSpsStep_quadObj ![1, a₁] ![1, -1] 1 ha₁ hc x
  have hfun : quadObj ![1, a₁] ![1, -1] 1 = fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2 := by
    ext y
    simp [quadObj_def]
  simpa [hfun, sub_neg_eq_add] using h

private lemma capped_spsStep_quad {a c_k γ_b x₀ : ℝ} (ha : 0 < a) (hc : 0 < c_k)
    (hcap : (2 * c_k * a)⁻¹ ≤ γ_b) (x : ℝ) :
    let f : ℝ → ℝ := fun y ↦ (a / 2) * (y - x₀) ^ 2
    TauCeti.spsStep c_k γ_b 0 f (deriv f x) x = x - (x - x₀) / (2 * c_k) := by
  intro f
  have hderiv : deriv f x = a * (x - x₀) := by
    have h := deriv_quadObj ![a] ![x₀] 0 x
    have hfun : quadObj ![a] ![x₀] 0 = f := by ext y; simp [quadObj_def, f]
    simpa [hfun] using h
  rw [TauCeti.spsStep_def, TauCeti.spsStepsize_def, TauCeti.spsUncappedStepsize_def, sub_zero,
    Real.norm_eq_abs, sq_abs]
  by_cases hx : x = x₀
  · subst hx; simp [f, hderiv]
  · have hderiv_ne : deriv f x ≠ 0 := by rw [hderiv]; exact mul_ne_zero ha.ne' (sub_ne_zero.2 hx)
    have hratio : f x / (c_k * deriv f x ^ 2) = (2 * c_k * a)⁻¹ := by
      simp only [f, hderiv]; field_simp
    rw [ite_eq_right hderiv_ne, hratio, min_eq_left hcap, smul_eq_mul, hderiv]
    field_simp

/-- For sufficiently large step cap `γ_b` (`(2 * c_k * a_0)⁻¹ ≤ γ_b`), capped `TauCeti.spsStep`
on component `0` coincides with the uncapped SPS step `x - (x - 1) / (2 * c_k)`. -/
theorem counterexample_capped_spsStep_zero {a₀ c_k γ_b : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c_k)
    (hcap : (2 * c_k * a₀)⁻¹ ≤ γ_b) (x : ℝ) :
    let f₀ : ℝ → ℝ := fun y ↦ (a₀ / 2) * (y - 1) ^ 2
    TauCeti.spsStep c_k γ_b 0 f₀ (deriv f₀ x) x = x - (x - 1) / (2 * c_k) :=
  capped_spsStep_quad ha₀ hc hcap x

/-- For sufficiently large step cap `γ_b` (`(2 * c_k * a_1)⁻¹ ≤ γ_b`), capped `TauCeti.spsStep`
on component `1` coincides with the uncapped SPS step `x - (x + 1) / (2 * c_k)`. -/
theorem counterexample_capped_spsStep_one {a₁ c_k γ_b : ℝ} (ha₁ : 0 < a₁) (hc : 0 < c_k)
    (hcap : (2 * c_k * a₁)⁻¹ ≤ γ_b) (x : ℝ) :
    let f₁ : ℝ → ℝ := fun y ↦ (a₁ / 2) * (y + 1) ^ 2
    TauCeti.spsStep c_k γ_b 0 f₁ (deriv f₁ x) x = x - (x + 1) / (2 * c_k) := by
  simpa [sub_neg_eq_add] using capped_spsStep_quad (x₀ := -1) ha₁ hc hcap x

/-- Expected SPS step on the two-component counterexample equals `x - x / (2 * c_k)` (independent
of `a_0, a_1`). -/
theorem counterexample_expected_spsStep {a₀ a₁ c_k : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hc : c_k ≠ 0) (x : ℝ) :
    (2 : ℝ)⁻¹ * (uncappedSpsStep (fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2) c_k x +
      uncappedSpsStep (fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2) c_k x) = x - x / (2 * c_k) := by
  rw [counterexample_spsStep_zero ha₀ hc x, counterexample_spsStep_one ha₁ hc x]
  ring

private lemma integral_uniformBatchMeasure_two_one (Φ : Finset (Fin 2) → ℝ) :
    ∫ S, Φ S ∂(uniformBatchMeasure 2 1) = (2 : ℝ)⁻¹ * (Φ {0} + Φ {1}) := by
  rw [uniformBatchMeasure_def, Measure.uniformOfFinset,
    integral_finsetSum_measure fun S _ ↦ by
      have : IsFiniteMeasure ((#(batchFinset 2 1) : ℝ≥0∞)⁻¹ • Measure.dirac S) := ⟨by simp⟩
      exact Integrable.of_finite]
  simp [integral_smul_measure, integral_dirac, batchFinset_def, Finset.powersetCard_one,
    Fin.sum_univ_two, mul_add]

/-- Integral against `uniformBatchMeasure 2 1` of the batch-size 1 uncapped SPS update on the
two-component counterexample equals `x - x / (2 * c_k)`. -/
theorem counterexample_integral_spsStep {a₀ a₁ c_k : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hc : c_k ≠ 0) (x : ℝ) :
    let f : Fin 2 → ℝ → ℝ := ![fun y ↦ (a₀ / 2) * (y - 1) ^ 2, fun y ↦ (a₁ / 2) * (y + 1) ^ 2]
    ∫ S, uncappedSpsStep (batchObj f S) c_k x ∂(uniformBatchMeasure 2 1) = x - x / (2 * c_k) := by
  intro f
  rw [integral_uniformBatchMeasure_two_one]
  have h0 : batchObj f {0} = fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2 := by
    ext y; rw [batchObj_singleton]; rfl
  have h1 : batchObj f {1} = fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2 := by
    ext y; rw [batchObj_singleton]; rfl
  rw [h0, h1, counterexample_expected_spsStep ha₀ ha₁ hc x]

/-- Unique fixed point of the expected SPS update `x ↦ x - x / (2 * c_k)` is `0` (which differs
from the true minimizer `1 / 3` when `a_0 = 2, a_1 = 1`). -/
theorem counterexample_expected_spsStep_fixedPoint {c_k : ℝ} (hc : c_k ≠ 0) :
    (∀ x : ℝ, x - x / (2 * c_k) = x ↔ x = 0) ∧
      (∃! x : ℝ, x - x / (2 * c_k) = x) ∧
      (0 : ℝ) ≠ ((2 : ℝ) - 1) / ((2 : ℝ) + 1) := by
  have hiff : ∀ x : ℝ, x - x / (2 * c_k) = x ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have hdiv : x / (2 * c_k) = 0 := by linarith
      exact (div_eq_zero_iff.1 hdiv).resolve_right (mul_ne_zero two_ne_zero hc)
    · rintro rfl
      simp
  refine ⟨hiff, ⟨0, (hiff 0).2 rfl, fun x hx ↦ (hiff x).1 hx⟩, by norm_num⟩

/-- Expected vanilla SGD step on the two-component counterexample preserves the curvature weights
`a_0, a_1` and equals `x - (γ_k / 2) * (a_0 * (x - 1) + a_1 * (x + 1))`. -/
theorem counterexample_expected_sgdStep (a₀ a₁ γ_k x : ℝ) :
    let f₀ : ℝ → ℝ := fun y ↦ (a₀ / 2) * (y - 1) ^ 2
    let f₁ : ℝ → ℝ := fun y ↦ (a₁ / 2) * (y + 1) ^ 2
    (2 : ℝ)⁻¹ * ((x - γ_k * deriv f₀ x) + (x - γ_k * deriv f₁ x)) =
      x - (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) := by
  intro f₀ f₁
  have hd₀ : deriv f₀ x = a₀ * (x - 1) := by
    have h := deriv_quadObj ![a₀, a₁] ![1, -1] 0 x
    have hfun : quadObj ![a₀, a₁] ![1, -1] 0 = f₀ := by
      ext y; simp [quadObj_def, f₀]
    simpa [hfun] using h
  have hd₁ : deriv f₁ x = a₁ * (x + 1) := by
    have h := deriv_quadObj ![a₀, a₁] ![1, -1] 1 x
    have hfun : quadObj ![a₀, a₁] ![1, -1] 1 = f₁ := by
      ext y; simp [quadObj_def, f₁]
    simpa [hfun, sub_neg_eq_add] using h
  rw [hd₀, hd₁]
  ring

/-- Integral against `uniformBatchMeasure 2 1` of the batch-size 1 vanilla SGD update on the
two-component counterexample equals `x - (γ_k / 2) * (a_0 * (x - 1) + a_1 * (x + 1))`. -/
theorem counterexample_integral_sgdStep (a₀ a₁ γ_k x : ℝ) :
    let f : Fin 2 → ℝ → ℝ := ![fun y ↦ (a₀ / 2) * (y - 1) ^ 2, fun y ↦ (a₁ / 2) * (y + 1) ^ 2]
    ∫ S, (x - γ_k * deriv (batchObj f S) x) ∂(uniformBatchMeasure 2 1) =
      x - (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) := by
  intro f
  rw [integral_uniformBatchMeasure_two_one]
  have h0 : batchObj f {0} = fun y : ℝ ↦ (a₀ / 2) * (y - 1) ^ 2 := by
    ext y; rw [batchObj_singleton]; rfl
  have h1 : batchObj f {1} = fun y : ℝ ↦ (a₁ / 2) * (y + 1) ^ 2 := by
    ext y; rw [batchObj_singleton]; rfl
  rw [h0, h1, counterexample_expected_sgdStep a₀ a₁ γ_k x]

/-- For nonzero stepsize `γ_k ≠ 0` and `0 < a_0, 0 < a_1`, the expected vanilla SGD update has
unique fixed point `x^* = (a_0 - a_1) / (a_0 + a_1)`. -/
theorem counterexample_expected_sgdStep_fixedPoint {a₀ a₁ γ_k : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hγ : γ_k ≠ 0) :
    (∀ x : ℝ, x - (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) = x ↔
        x = (a₀ - a₁) / (a₀ + a₁)) ∧
      (∃! x : ℝ, x - (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) = x) := by
  have hsum : a₀ + a₁ ≠ 0 := by positivity
  have hiff : ∀ x : ℝ, x - (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) = x ↔
      x = (a₀ - a₁) / (a₀ + a₁) := by
    intro x
    constructor
    · intro h
      have hmul : (γ_k / 2) * (a₀ * (x - 1) + a₁ * (x + 1)) = 0 := by linarith
      have hlin : a₀ * (x - 1) + a₁ * (x + 1) = 0 :=
        (mul_eq_zero.1 hmul).resolve_left (div_ne_zero hγ two_ne_zero)
      field_simp
      linarith
    · rintro rfl
      have hlin : a₀ * ((a₀ - a₁) / (a₀ + a₁) - 1) + a₁ * ((a₀ - a₁) / (a₀ + a₁) + 1) = 0 := by
        field_simp
        ring
      rw [hlin, mul_zero, sub_zero]
  exact ⟨hiff, ⟨(a₀ - a₁) / (a₀ + a₁), (hiff _).2 rfl, fun x hx ↦ (hiff x).1 hx⟩⟩

end CounterexampleAndQuadSetup

/-! ### 1D quadratic bias convergence rate -/

section QuadBiasConvergence

/-- Empirical average of component minimizers over a mini-batch `S : Finset (Fin n)`. -/
noncomputable def batchMin {n : ℕ} (xMin : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, xMin i

/-- Defining formula for `Papers.arxiv_2205_04583.batchMin`. -/
theorem batchMin_def {n : ℕ} (xMin : Fin n → ℝ) (S : Finset (Fin n)) :
    batchMin xMin S = (#S : ℝ)⁻¹ * ∑ i ∈ S, xMin i := rfl

@[simp, grind =]
theorem batchMin_singleton {n : ℕ} (xMin : Fin n → ℝ) (i : Fin n) :
    batchMin xMin {i} = xMin i := by
  simp [batchMin_def]

/-- Batch-size 1 decreasing-parameter uncapped SPS iterate sequence on 1D quadratics
with schedule `c_k = (k + 1) / 2`. -/
noncomputable def quadBiasIter {n : ℕ} (a xMin : Fin n → ℝ) (x₀ : ℝ)
    (ω : ℕ → Finset (Fin n)) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => uncappedSpsStep (batchObj (quadObj a xMin) (ω k)) (((k : ℝ) + 1) / 2)
      (quadBiasIter a xMin x₀ ω k)

/-- Defining recursion for `Papers.arxiv_2205_04583.quadBiasIter`. -/
theorem quadBiasIter_def {n : ℕ} (a xMin : Fin n → ℝ) (x₀ : ℝ)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    quadBiasIter a xMin x₀ ω k = match k with
      | 0 => x₀
      | j + 1 => uncappedSpsStep (batchObj (quadObj a xMin) (ω j)) (((j : ℝ) + 1) / 2)
          (quadBiasIter a xMin x₀ ω j) := by
  cases k <;> rfl

@[simp, grind =]
theorem quadBiasIter_zero {n : ℕ} (a xMin : Fin n → ℝ) (x₀ : ℝ)
    (ω : ℕ → Finset (Fin n)) :
    quadBiasIter a xMin x₀ ω 0 = x₀ := rfl

@[simp, grind =]
theorem quadBiasIter_succ {n : ℕ} (a xMin : Fin n → ℝ) (x₀ : ℝ)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    quadBiasIter a xMin x₀ ω (k + 1) =
      uncappedSpsStep (batchObj (quadObj a xMin) (ω k)) (((k : ℝ) + 1) / 2)
        (quadBiasIter a xMin x₀ ω k) := rfl

/-- On any singleton batch `S ∈ batchFinset n 1`, the decreasing-parameter SPS step with
`c_k = (k + 1) / 2` simplifies to `(k / (k + 1)) * x + batchMin xMin S / (k + 1)`. -/
theorem uncappedSpsStep_batchObj_quadObj_singleton {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (xMin : Fin n → ℝ) {S : Finset (Fin n)} (hS : S ∈ batchFinset n 1)
    (k : ℕ) (x : ℝ) :
    uncappedSpsStep (batchObj (quadObj a xMin) S) (((k : ℝ) + 1) / 2) x =
      ((k : ℝ) / ((k : ℝ) + 1)) * x + batchMin xMin S / ((k : ℝ) + 1) := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (mem_batchFinset.1 hS)
  have hobj : batchObj (quadObj a xMin) {i} = quadObj a xMin i := by
    ext y; exact batchObj_singleton (quadObj a xMin) i y
  have hc : (((k : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [hobj, uncappedSpsStep_quadObj a xMin i (ha i) hc x, batchMin_singleton]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `quadBiasIter a xMin x₀ · k` depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_quadBiasIter {n : ℕ} (a xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ quadBiasIter a xMin x₀ ω k) := by
  have heq : (fun ω ↦ quadBiasIter a xMin x₀ ω k) =
      Nat.rec (motive := fun _ ↦ (ℕ → Finset (Fin n)) → ℝ) (fun _ ↦ x₀)
        (fun j prev ω ↦ uncappedSpsStep (batchObj (quadObj a xMin) (ω j))
          (((j : ℝ) + 1) / 2) (prev ω)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      ext ω
      rw [quadBiasIter_succ]
      exact congrArg _ (congrFun ih ω)
  rw [heq]
  exact dependsOnlyBefore_iterate x₀
    (fun j x S ↦ uncappedSpsStep (batchObj (quadObj a xMin) S) (((j : ℝ) + 1) / 2) x) k

/-- Pathwise variation-of-constants representation of `quadBiasIter a xMin x₀ ω (k + 1) - x̃`
for singleton batch realizations. -/
theorem quadBiasIter_sub_xTilde_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) {ω : ℕ → Finset (Fin n)} {k : ℕ}
    (hω : ∀ j ≤ k, ω j ∈ batchFinset n 1) :
    quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), (batchMin xMin (ω i) - xTilde xMin) := by
  let z : ℕ → ℝ := fun j ↦ quadBiasIter a xMin x₀ ω j - xTilde xMin
  let A : ℕ → ℝ := fun j ↦ (j : ℝ) / ((j : ℝ) + 1)
  let ε : ℕ → ℝ := fun j ↦ quadBiasIter a xMin x₀ ω (j + 1) - xTilde xMin - A j * z j
  have hz_rec : ∀ j, z (j + 1) = A j * z j + ε j := fun j ↦ by dsimp [z, ε]; ring
  have hvoc := variation_of_constants_scalar z A ε hz_rec (k + 1)
  change z (k + 1) = _
  rw [hvoc, prod_range_div_succ, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [prod_Ico_div_succ (Nat.succ_pos i) (Nat.succ_le_succ hik)]
  have hstep := uncappedSpsStep_batchObj_quadObj_singleton ha xMin (hω i hik) i
    (quadBiasIter a xMin x₀ ω i)
  have hε : ε i = (batchMin xMin (ω i) - xTilde xMin) / ((i : ℝ) + 1) := by
    simp only [ε, z, A, quadBiasIter_succ, hstep]
    have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hε, Nat.cast_succ]
  have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma sum_batchFinset_one_sub_xTilde {n : ℕ} (hn : 0 < n) (xMin : Fin n → ℝ) :
    ∑ S ∈ batchFinset n 1, (batchMin xMin S - xTilde xMin) = 0 := by
  rw [batchFinset_def, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, batchMin_singleton, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, xTilde_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp
  ring

private lemma sum_batchFinset_one_sub_xTilde_sq {n : ℕ} (xMin : Fin n → ℝ) :
    (Nat.choose n 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset n 1, (batchMin xMin S - xTilde xMin) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2 := by
  rw [batchFinset_def, Finset.powersetCard_one, Finset.sum_map, Nat.choose_one_right]
  simp only [Function.Embedding.coeFn_mk, batchMin_singleton]

/-- At every step `k + 1`, the expected error `E[quadBiasIter x₀ ω (k + 1) - x̃]` vanishes
identically. -/
theorem quadBiasIter_sub_xTilde_integral_eq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ∂(iidBatchMeasure n 1) = 0 := by
  have hrec : ∀ j : ℕ,
      ∫ ω, (quadBiasIter a xMin x₀ ω (j + 1) - xTilde xMin) ∂(iidBatchMeasure n 1) =
        ((j : ℝ) / ((j : ℝ) + 1)) *
          ∫ ω, (quadBiasIter a xMin x₀ ω j - xTilde xMin) ∂(iidBatchMeasure n 1) := by
    intro j
    have hX : dependsOnlyBefore j (fun ω ↦ quadBiasIter a xMin x₀ ω j) :=
      dependsOnlyBefore_quadBiasIter a xMin x₀ j
    let Φ : ℝ → Finset (Fin n) → ℝ := fun x S ↦
      uncappedSpsStep (batchObj (quadObj a xMin) S) (((j : ℝ) + 1) / 2) x - xTilde xMin
    have hinner : ∀ x : ℝ, (Nat.choose n 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset n 1, Φ x S =
        ((j : ℝ) / ((j : ℝ) + 1)) * (x - xTilde xMin) := by
      intro x
      have hsum : ∑ S ∈ batchFinset n 1, Φ x S =
          ∑ S ∈ batchFinset n 1,
            (((j : ℝ) / ((j : ℝ) + 1)) * (x - xTilde xMin) +
              (batchMin xMin S - xTilde xMin) / ((j : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [Φ]
        rw [uncappedSpsStep_batchObj_quadObj_singleton ha xMin hS j x]
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_div, sum_batchFinset_one_sub_xTilde hn xMin,
        zero_div, add_zero, Finset.sum_const, card_batchFinset, Nat.choose_one_right, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      field_simp
    have hstep_eq : (fun ω ↦ quadBiasIter a xMin x₀ ω (j + 1) - xTilde xMin) =
        fun ω ↦ Φ (quadBiasIter a xMin x₀ ω j) (ω j) := by
      ext ω; simp [Φ]
    rw [hstep_eq, integral_iidBatchMeasure_step hn hX Φ]
    simp_rw [hinner, integral_const_mul]
  induction k with
  | zero => rw [hrec 0]; simp
  | succ m ih => rw [hrec (m + 1), ih, mul_zero]

private lemma quadBiasIter_mse_step {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 *
          ∫ ω, (quadBiasIter a xMin x₀ ω k - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have _ : IsProbabilityMeasure (iidBatchMeasure n 1) := isProbabilityMeasure_iidBatchMeasure hn
  let v : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2
  let X : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ quadBiasIter a xMin x₀ ω k - xTilde xMin
  have hX : dependsOnlyBefore k X :=
    (dependsOnlyBefore_quadBiasIter a xMin x₀ k).comp (· - xTilde xMin)
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) (iidBatchMeasure n 1) :=
    integrable_of_dependsOnlyBefore hn (hX.comp (· ^ 2))
  let Φ : ℝ → Finset (Fin n) → ℝ := fun z S ↦
    (uncappedSpsStep (batchObj (quadObj a xMin) S) (((k : ℝ) + 1) / 2) (z + xTilde xMin) -
      xTilde xMin) ^ 2
  have hinner : ∀ z : ℝ, (Nat.choose n 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset n 1, Φ z S =
      ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * z ^ 2 + v / ((k : ℝ) + 1) ^ 2 := by
    intro z
    have hterm : ∀ S ∈ batchFinset n 1, Φ z S =
        ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * z ^ 2 +
          (batchMin xMin S - xTilde xMin) * (2 * ((k : ℝ) / ((k : ℝ) + 1) ^ 2) * z) +
          (batchMin xMin S - xTilde xMin) ^ 2 / ((k : ℝ) + 1) ^ 2 := by
      intro S hS
      simp only [Φ]
      rw [uncappedSpsStep_batchObj_quadObj_singleton ha xMin hS k (z + xTilde xMin)]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hcross0 : ∑ S ∈ batchFinset n 1,
        (batchMin xMin S - xTilde xMin) * (2 * ((k : ℝ) / ((k : ℝ) + 1) ^ 2) * z) = 0 := by
      rw [← Finset.sum_mul, sum_batchFinset_one_sub_xTilde hn xMin, zero_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hch : (Nat.choose n 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; exact hn0
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, hcross0,
      add_zero, Finset.sum_const, card_batchFinset, nsmul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hch, one_mul, ← Finset.sum_div, mul_div_assoc',
      sum_batchFinset_one_sub_xTilde_sq xMin]
  have hstep : ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) =
      ∫ ω, Φ (X ω) (ω k) ∂(iidBatchMeasure n 1) := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [Φ, X]
  rw [hstep, integral_iidBatchMeasure_step hn hX Φ]
  simp_rw [hinner]
  rw [integral_add (hX2_int.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp [X, v, measureReal_def]

/-- Exact mean-squared error of batch-size 1 decreasing-parameter SPS relative to `x̃`:
for all `k : ℕ`,
`E[(x^{k+1} - x̃)^2] = (n⁻¹ ∑_{i=1}^n (x_i^* - x̃)^2) / (k + 1)`. -/
theorem quadBiasIter_mse_eq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / ((k : ℝ) + 1) := by
  let v : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2
  let M : ℕ → ℝ := fun j ↦
    ∫ ω, (quadBiasIter a xMin x₀ ω j - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1)
  let A : ℕ → ℝ := fun j ↦ ((j : ℝ) / ((j : ℝ) + 1)) ^ 2
  let ε : ℕ → ℝ := fun j ↦ v / ((j : ℝ) + 1) ^ 2
  have hM_rec : ∀ j, M (j + 1) = A j * M j + ε j :=
    fun j ↦ quadBiasIter_mse_step hn ha xMin x₀ j
  have hvoc := variation_of_constants_scalar M A ε hM_rec (k + 1)
  have hA_range : ∏ j ∈ Finset.range (k + 1), A j = 0 := by
    simp only [A, Finset.prod_pow, prod_range_div_succ, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  rw [hA_range, zero_mul, zero_add] at hvoc
  have hsum : ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Ico (i + 1) (k + 1), A j) * ε i =
      ∑ _i ∈ Finset.range (k + 1), v / ((k : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    simp only [A, ε, Finset.prod_pow, prod_Ico_div_succ (Nat.succ_pos i) hi1, Nat.cast_succ]
    have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  change M (k + 1) = v / ((k : ℝ) + 1)
  rw [hvoc, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Exact `v / k` mean-squared error formula for all `0 < k`. -/
theorem quadBiasIter_mse_eq_of_pos {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ ω, (quadBiasIter a xMin x₀ ω k - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [quadBiasIter_mse_eq hn ha xMin x₀ m, Nat.cast_succ]

/-- Explicit `O(1 / k)` upper bound `E[(x^{k+1} - x̃)^2] ≤ v / k` for `0 < k`. -/
theorem quadBiasIter_mse_le_div {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2 ∂(iidBatchMeasure n 1) ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / (k : ℝ) := by
  rw [quadBiasIter_mse_eq hn ha xMin x₀ k]
  have hv : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  exact div_le_div_of_nonneg_left hv hk_pos (by linarith)

/-- Asymptotic `O(1 / k)` convergence rate of `E[(x^{k+1} - x̃)^2]` as `k → ∞`. -/
theorem quadBiasIter_mse_isBigO {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) :
    (fun k : ℕ ↦ ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2
      ∂(iidBatchMeasure n 1)) =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let v : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2
  refine IsBigO.of_bound v ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hle := quadBiasIter_mse_le_div hn ha xMin x₀ hk
  have hnonneg : 0 ≤ ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin) ^ 2
      ∂(iidBatchMeasure n 1) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le)]
  simpa [v, div_eq_mul_inv] using hle

/-- Exact mean-squared distance to the true minimizer `x^*`:
`E[(x^{k+1} - x^*)^2] = (n⁻¹ ∑_{i=1}^n (x_i^* - x̃)^2) / (k + 1) + (x̃ - x^*)^2`. -/
theorem quadBiasIter_true_mse_eq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xStar a xMin) ^ 2 ∂(iidBatchMeasure n 1) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / ((k : ℝ) + 1) +
        (xTilde xMin - xStar a xMin) ^ 2 := by
  have _ : IsProbabilityMeasure (iidBatchMeasure n 1) := isProbabilityMeasure_iidBatchMeasure hn
  let f1 : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ quadBiasIter a xMin x₀ ω (k + 1) - xTilde xMin
  let f2 : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ f1 ω ^ 2
  let f3 : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ (2 * (xTilde xMin - xStar a xMin)) * f1 ω
  have hdep : dependsOnlyBefore (k + 1) f1 :=
    (dependsOnlyBefore_quadBiasIter a xMin x₀ (k + 1)).comp (· - xTilde xMin)
  have hint1 : Integrable f1 (iidBatchMeasure n 1) := integrable_of_dependsOnlyBefore hn hdep
  have hint2 : Integrable f2 (iidBatchMeasure n 1) :=
    integrable_of_dependsOnlyBefore hn (hdep.comp (· ^ 2))
  have hint3 : Integrable f3 (iidBatchMeasure n 1) := hint1.const_mul _
  have hexp : (fun ω ↦ (quadBiasIter a xMin x₀ ω (k + 1) - xStar a xMin) ^ 2) =
      fun ω ↦ (f2 ω + f3 ω) + (xTilde xMin - xStar a xMin) ^ 2 := by
    ext ω
    simp only [f1, f2, f3]
    ring
  rw [hexp, integral_add (f := fun ω ↦ f2 ω + f3 ω) (hint2.add hint3) (integrable_const _),
    integral_add hint2 hint3]
  have hf3_int : ∫ ω, f3 ω ∂(iidBatchMeasure n 1) = 0 := by
    simp only [f3, integral_const_mul, f1,
      quadBiasIter_sub_xTilde_integral_eq hn ha xMin x₀ k, mul_zero]
  rw [hf3_int, add_zero, quadBiasIter_mse_eq hn ha xMin x₀ k, integral_const]
  simp [measureReal_def]

/-- Persistent bias lower bound: for every `k : ℕ`,
`(x̃ - x^*)^2 ≤ E[(x^{k+1} - x^*)^2]`. -/
theorem quadBiasIter_true_mse_lower_bound {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (xMin : Fin n → ℝ) (x₀ : ℝ) (k : ℕ) :
    (xTilde xMin - xStar a xMin) ^ 2 ≤
      ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xStar a xMin) ^ 2 ∂(iidBatchMeasure n 1) := by
  rw [quadBiasIter_true_mse_eq hn ha xMin x₀ k]
  have hv : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / ((k : ℝ) + 1) :=
    div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  linarith

/-- As `k → ∞`, `E[(x^{k+1} - x^*)^2]` converges to the nonzero bias `(x̃ - x^*)^2`. -/
theorem tendsto_quadBiasIter_true_mse {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (xMin : Fin n → ℝ) (x₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xStar a xMin) ^ 2
      ∂(iidBatchMeasure n 1)) atTop (𝓝 ((xTilde xMin - xStar a xMin) ^ 2)) := by
  simp_rw [quadBiasIter_true_mse_eq hn ha xMin x₀]
  have hzero : Tendsto (fun k : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (xMin i - xTilde xMin) ^ 2) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using hzero.add tendsto_const_nhds

/-- Non-vacuity and bias separation witness on the two-component counterexample
(`a = ![2, 1]`, `xMin = ![1, -1]`): `x̃ = 0 ≠ 1 / 3 = x^*` and
`E[(x^{k+1} - x^*)^2] = 1 / (k + 1) + 1 / 9`. -/
theorem counterexample_true_mse_separation (x₀ : ℝ) (k : ℕ) :
    let a : Fin 2 → ℝ := ![2, 1]
    let xMin : Fin 2 → ℝ := ![1, -1]
    xTilde xMin = 0 ∧ xStar a xMin = 1 / 3 ∧ xTilde xMin ≠ xStar a xMin ∧
      ∫ ω, (quadBiasIter a xMin x₀ ω (k + 1) - xStar a xMin) ^ 2 ∂(iidBatchMeasure 2 1) =
        1 / ((k : ℝ) + 1) + 1 / 9 := by
  intro a xMin
  have ha : ∀ i : Fin 2, a i ≠ 0 := by intro i; fin_cases i <;> norm_num [a]
  have hxt : xTilde xMin = 0 := by simp [xTilde_def, Fin.sum_univ_two, xMin]
  have hxs : xStar a xMin = 1 / 3 := by
    simp only [xStar_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, xMin]
    norm_num
  refine ⟨hxt, hxs, by rw [hxt, hxs]; norm_num, ?_⟩
  rw [quadBiasIter_true_mse_eq (n := 2) (by decide) ha xMin x₀ k, hxt, hxs]
  have hvar : ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (xMin i - 0) ^ 2 = 1 := by
    simp [Fin.sum_univ_two, xMin]; norm_num
  rw [hvar]; ring

end QuadBiasConvergence

/-! ### Asymptotic vanishing of SPS bias in 1D quadratics -/

section AsymptoticBiasVanishing

/-- Curvature-weighted global minimizer estimator `(∑_{i=1}^n a_i x_i^*) / (∑_{i=1}^n a_i)`
on a probability space `Ω`. -/
noncomputable def weightedMinEstimator {Ω : Type*} {n : ℕ} (a xMin : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, a i ω * xMin i ω) / ∑ i : Fin n, a i ω

/-- Defining formula for `Papers.arxiv_2205_04583.weightedMinEstimator`. -/
theorem weightedMinEstimator_def {Ω : Type*} {n : ℕ} (a xMin : Fin n → Ω → ℝ) (ω : Ω) :
    weightedMinEstimator a xMin ω = (∑ i : Fin n, a i ω * xMin i ω) / ∑ i : Fin n, a i ω := rfl

private lemma ae_sum_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {a : Fin n → Ω → ℝ} (ha : ∀ i, ∀ᵐ ω ∂P, 0 < a i ω) :
    ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω := by
  filter_upwards [ae_all_iff.2 ha] with ω hω
  exact Finset.sum_pos (fun i _ ↦ hω i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma norm_div_sum_le_one {n : ℕ} {v : Fin n → ℝ} (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_pos : 0 < ∑ i : Fin n, v i) (i : Fin n) :
    ‖v i / ∑ j : Fin n, v j‖ ≤ 1 := by
  have hnonneg : 0 ≤ v i / ∑ j : Fin n, v j := div_nonneg (hv_nonneg i) hv_pos.le
  have hle : v i / ∑ j : Fin n, v j ≤ 1 :=
    (div_le_one hv_pos).2 (Finset.single_le_sum (fun j _ ↦ hv_nonneg j) (Finset.mem_univ i))
  rw [Real.norm_of_nonneg hnonneg]
  exact hle

private lemma aesm_and_bound_div_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {a : Fin n → Ω → ℝ} (ha_meas : ∀ i, AEMeasurable (a i) P)
    (ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω) (ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω)
    (i : Fin n) :
    AEStronglyMeasurable (fun ω ↦ a i ω / ∑ j : Fin n, a j ω) P ∧
      ∀ᵐ ω ∂P, ‖a i ω / ∑ j : Fin n, a j ω‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ a i ω / ∑ j : Fin n, a j ω) = a i / ∑ j : Fin n, a j from by
      ext ω; simp]
    exact ((ha_meas i).div
      (Finset.aemeasurable_sum Finset.univ fun j _ ↦ ha_meas j)).aestronglyMeasurable
  · filter_upwards [ae_all_iff.2 ha_nonneg, ha_sum_pos] with ω hnonneg hpos
    exact norm_div_sum_le_one hnonneg hpos i

private lemma weightedMinEstimator_eq_sum {Ω : Type*} {n : ℕ} (a xMin : Fin n → Ω → ℝ) :
    (fun ω ↦ weightedMinEstimator a xMin ω) =
      fun ω ↦ ∑ i : Fin n, (a i ω / ∑ j : Fin n, a j ω) * xMin i ω := by
  ext ω
  simp only [weightedMinEstimator_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Law of total expectation for the curvature-weighted minimizer:** when `x_i^*` is
independent of `(a_1, ..., a_n)` with common mean `μ_x`,
`E[(∑_{i=1}^n a_i x_i^*) / (∑_{i=1}^n a_i)] = μ_x`. -/
theorem integral_weightedMinEstimator_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {a xMin : Fin n → Ω → ℝ}
    (ha_meas : ∀ i, AEMeasurable (a i) P)
    (ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω)
    (ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω)
    (hIndep : ∀ i, IndepFun (fun ω j ↦ a j ω) (xMin i) P)
    (hx_int : ∀ i, Integrable (xMin i) P)
    (μ_x : ℝ) (hx_mean : ∀ i, ∫ ω, xMin i ω ∂P = μ_x) :
    ∫ ω, weightedMinEstimator a xMin ω ∂P = μ_x := by
  let w : Fin n → Ω → ℝ := fun i ω ↦ a i ω / ∑ j : Fin n, a j ω
  have hw_meas : ∀ i, AEStronglyMeasurable (w i) P :=
    fun i ↦ (aesm_and_bound_div_sum P ha_meas ha_nonneg ha_sum_pos i).1
  have hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ 1 :=
    fun i ↦ (aesm_and_bound_div_sum P ha_meas ha_nonneg ha_sum_pos i).2
  have hw_int : ∀ i, Integrable (w i) P :=
    fun i ↦ Integrable.of_bound (hw_meas i) 1 (hw_bound i)
  have hwx_int : ∀ i, Integrable (fun ω ↦ w i ω * xMin i ω) P :=
    fun i ↦ (hx_int i).bdd_mul (hw_meas i) (hw_bound i)
  have hprod_int : ∀ i, ∫ ω, w i ω * xMin i ω ∂P = (∫ ω, w i ω ∂P) * μ_x := by
    intro i
    let φ : (Fin n → ℝ) → ℝ := fun v ↦ v i / ∑ j : Fin n, v j
    have hφ : Measurable φ :=
      (measurable_pi_apply i).div
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    have hind : IndepFun (w i) (xMin i) P := (hIndep i).comp hφ measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral (hw_meas i) (hx_int i).aestronglyMeasurable,
      hx_mean i]
  have hsum_w : (fun ω ↦ ∑ i : Fin n, w i ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ha_sum_pos] with ω hpos
    simp [w, ← Finset.sum_div, div_self hpos.ne']
  rw [weightedMinEstimator_eq_sum a xMin, integral_finsetSum Finset.univ fun i _ ↦ hwx_int i]
  simp_rw [hprod_int, ← Finset.sum_mul, ← integral_finsetSum Finset.univ fun i _ ↦ hw_int i,
    integral_congr_ae hsum_w, integral_const]
  simp [measureReal_def]

/-- **Law of total variance for the curvature-weighted minimizer** under uncorrelatedness of
`(x_i^*)` and independence of `(a_i)` from `(x_i^*)`. -/
theorem variance_weightedMinEstimator_eq_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {a xMin : Fin n → Ω → ℝ}
    (ha_meas : ∀ i, AEMeasurable (a i) P)
    (ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω)
    (ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω)
    (hIndepAX : IndepFun (fun ω j ↦ a j ω) (fun ω j ↦ xMin j ω) P)
    (hx_memLp : ∀ i, MemLp (xMin i) 2 P)
    (μ_x : ℝ) (hx_mean : ∀ i, ∫ ω, xMin i ω ∂P = μ_x)
    (hx_uncorr : ∀ i j, i ≠ j → ∫ ω, (xMin i ω - μ_x) * (xMin j ω - μ_x) ∂P = 0)
    (σ_x_sq : ℝ) (hx_var : ∀ i, variance (xMin i) P = σ_x_sq) :
    variance (weightedMinEstimator a xMin) P =
      (∫ ω, (∑ i : Fin n, a i ω ^ 2) / (∑ i : Fin n, a i ω) ^ 2 ∂P) * σ_x_sq := by
  let w : Fin n → Ω → ℝ := fun i ω ↦ a i ω / ∑ j : Fin n, a j ω
  let Y : Fin n → Ω → ℝ := fun i ω ↦ xMin i ω - μ_x
  have hw_meas : ∀ i, AEStronglyMeasurable (w i) P :=
    fun i ↦ (aesm_and_bound_div_sum P ha_meas ha_nonneg ha_sum_pos i).1
  have hw_bound : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ 1 :=
    fun i ↦ (aesm_and_bound_div_sum P ha_meas ha_nonneg ha_sum_pos i).2
  have hx_int : ∀ i, Integrable (xMin i) P :=
    fun i ↦ (hx_memLp i).integrable one_le_two
  have hIndep_each : ∀ i, IndepFun (fun ω j ↦ a j ω) (xMin i) P :=
    fun i ↦ hIndepAX.comp measurable_id (measurable_pi_apply i)
  have hmeanZ : ∫ ω, weightedMinEstimator a xMin ω ∂P = μ_x :=
    integral_weightedMinEstimator_eq P ha_meas ha_nonneg ha_sum_pos hIndep_each hx_int μ_x hx_mean
  have hY_memLp : ∀ i, MemLp (Y i) 2 P :=
    fun i ↦ (hx_memLp i).sub (memLp_const μ_x)
  have hYY_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    fun i j ↦ (hY_memLp i).integrable_mul (hY_memLp j)
  have hww_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ w i ω * w j ω) P :=
    fun i j ↦ (hw_meas i).mul (hw_meas j)
  have hww_bound : ∀ i j, ∀ᵐ ω ∂P, ‖w i ω * w j ω‖ ≤ 1 := by
    intro i j
    filter_upwards [hw_bound i, hw_bound j] with ω hi hj
    rw [norm_mul]
    simpa using mul_le_mul hi hj (norm_nonneg _) zero_le_one
  have hww_int : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P :=
    fun i j ↦ Integrable.of_bound (hww_meas i j) 1 (hww_bound i j)
  have hterm_int : ∀ i j, Integrable (fun ω ↦ (w i ω * w j ω) * (Y i ω * Y j ω)) P :=
    fun i j ↦ (hYY_int i j).bdd_mul (hww_meas i j) (hww_bound i j)
  have hZ_aemeas : AEMeasurable (weightedMinEstimator a xMin) P := by
    rw [show weightedMinEstimator a xMin = (∑ i : Fin n, a i * xMin i) / ∑ i : Fin n, a i from by
      ext ω; simp [weightedMinEstimator_def]]
    exact (Finset.aemeasurable_sum Finset.univ fun i _ ↦
      (ha_meas i).mul (hx_memLp i).aemeasurable).div
      (Finset.aemeasurable_sum Finset.univ fun i _ ↦ ha_meas i)
  have hvar_eq : variance (weightedMinEstimator a xMin) P =
      ∫ ω, (weightedMinEstimator a xMin ω - μ_x) ^ 2 ∂P := by
    rw [variance_eq_integral hZ_aemeas, hmeanZ]
  have hae_sq : (fun ω ↦ (weightedMinEstimator a xMin ω - μ_x) ^ 2) =ᵐ[P]
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (w i ω * w j ω) * (Y i ω * Y j ω) := by
    filter_upwards [ha_sum_pos] with ω hpos
    have hsum1 : ∑ i : Fin n, w i ω = 1 := by
      simp [w, ← Finset.sum_div, div_self hpos.ne']
    have hZ_sub : weightedMinEstimator a xMin ω - μ_x = ∑ i : Fin n, w i ω * Y i ω := by
      rw [congrFun (weightedMinEstimator_eq_sum a xMin) ω, ← one_mul μ_x, ← hsum1, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Y, mul_sub]
    rw [hZ_sub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcross : ∀ i j, ∫ ω, (w i ω * w j ω) * (Y i ω * Y j ω) ∂P =
      if i = j then (∫ ω, w i ω ^ 2 ∂P) * σ_x_sq else 0 := by
    intro i j
    let φ : (Fin n → ℝ) → ℝ := fun v ↦ (v i / ∑ k : Fin n, v k) * (v j / ∑ k : Fin n, v k)
    let ψ : (Fin n → ℝ) → ℝ := fun v ↦ (v i - μ_x) * (v j - μ_x)
    have hφ : Measurable φ := by fun_prop
    have hψ : Measurable ψ := by fun_prop
    have hind : IndepFun (fun ω ↦ w i ω * w j ω) (fun ω ↦ Y i ω * Y j ω) P :=
      hIndepAX.comp hφ hψ
    rw [hind.integral_fun_mul_eq_mul_integral (hww_meas i j) (hYY_int i j).aestronglyMeasurable]
    by_cases hij : i = j
    · subst hij
      have hvar_i : ∫ ω, Y i ω * Y i ω ∂P = σ_x_sq := by
        have hvi := variance_eq_integral (hx_memLp i).aemeasurable
        rw [hx_mean i, hx_var i] at hvi
        simpa [Y, sq] using hvi.symm
      simp [sq, hvar_i]
    · simp [hij, Y, hx_uncorr i j hij]
  rw [hvar_eq, integral_congr_ae hae_sq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j, hcross]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  congr 1
  have hw_sq_int : ∀ i, Integrable (fun ω ↦ w i ω ^ 2) P := by
    intro i
    simpa [sq] using hww_int i i
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hw_sq_int i]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [w, div_pow, ← Finset.sum_div]

/-- **Law of total variance for the curvature-weighted minimizer** under pairwise independence of
`(x_i^*)` and independence of `(a_i)` from `(x_i^*)`. -/
theorem variance_weightedMinEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {a xMin : Fin n → Ω → ℝ}
    (ha_meas : ∀ i, AEMeasurable (a i) P)
    (ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω)
    (ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω)
    (hIndepAX : IndepFun (fun ω j ↦ a j ω) (fun ω j ↦ xMin j ω) P)
    (hPairwise : Pairwise (fun i j ↦ IndepFun (xMin i) (xMin j) P))
    (hx_memLp : ∀ i, MemLp (xMin i) 2 P)
    (μ_x : ℝ) (hx_mean : ∀ i, ∫ ω, xMin i ω ∂P = μ_x)
    (σ_x_sq : ℝ) (hx_var : ∀ i, variance (xMin i) P = σ_x_sq) :
    variance (weightedMinEstimator a xMin) P =
      (∫ ω, (∑ i : Fin n, a i ω ^ 2) / (∑ i : Fin n, a i ω) ^ 2 ∂P) * σ_x_sq := by
  have hx_int : ∀ i, Integrable (xMin i) P := fun i ↦ (hx_memLp i).integrable one_le_two
  refine variance_weightedMinEstimator_eq_of_uncorrelated P ha_meas ha_nonneg ha_sum_pos
    hIndepAX hx_memLp μ_x hx_mean (fun i j hij ↦ ?_) σ_x_sq hx_var
  have hind : IndepFun (fun ω ↦ xMin i ω - μ_x) (fun ω ↦ xMin j ω - μ_x) P :=
    (hPairwise hij).comp (measurable_id.sub_const μ_x) (measurable_id.sub_const μ_x)
  have hi_int : Integrable (fun ω ↦ xMin i ω - μ_x) P := (hx_int i).sub (integrable_const μ_x)
  have hj_int : Integrable (fun ω ↦ xMin j ω - μ_x) P := (hx_int j).sub (integrable_const μ_x)
  rw [hind.integral_fun_mul_eq_mul_integral hi_int.aestronglyMeasurable
    hj_int.aestronglyMeasurable, integral_sub (hx_int i) (integrable_const μ_x), hx_mean i,
    integral_const]
  simp [measureReal_def]

/-- Exact two-Gamma expectation `E[X^2 / (X + Y)^2] = a * (a + 1) / ((a + b) * (a + b + 1))`
for independent `X ~ Gamma(a, r)` and `Y ~ Gamma(b, r)`. -/
theorem integral_gamma_pair_sq_div_add_sq {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 / (p.1 + p.2) ^ 2 ∂((gammaMeasure a r).prod (gammaMeasure b r)) =
      a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have _ : IsProbabilityMeasure (gammaMeasure b r) := isProbabilityMeasure_gammaMeasure hb hr
  have ha2 : 0 < a + 2 := by linarith
  have hab : 0 < a + b := add_pos ha hb
  have hab2 : 0 < a + b + 2 := by linarith
  have _ : IsProbabilityMeasure (gammaMeasure (a + 2) r) :=
    isProbabilityMeasure_gammaMeasure ha2 hr
  have _ : IsProbabilityMeasure (gammaMeasure (a + b + 2) r) :=
    isProbabilityMeasure_gammaMeasure hab2 hr
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / (p.1 + p.2) ^ 2
  have hf_meas : AEStronglyMeasurable f ((gammaMeasure a r).prod (gammaMeasure b r)) :=
    (by fun_prop : Measurable f).aestronglyMeasurable
  have hf_bound : ∀ᵐ p ∂((gammaMeasure a r).prod (gammaMeasure b r)), ‖f p‖ ≤ 1 := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hnonneg : 0 ≤ f p := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle : f p ≤ 1 := (div_le_one (sq_pos_of_pos (add_pos hp1 hp2))).2
      (sq_le_sq' (by linarith) (by linarith))
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hf_int : Integrable f ((gammaMeasure a r).prod (gammaMeasure b r)) :=
    Integrable.of_bound hf_meas 1 hf_bound
  have hinner : ∀ y : ℝ, ∫ x, x ^ 2 / (x + y) ^ 2 ∂(gammaMeasure a r) =
      (a * (a + 1) / r ^ 2) * ∫ x, ((x + y) ^ 2)⁻¹ ∂(gammaMeasure (a + 2) r) := by
    intro y
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha2 hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGa2 : Real.Gamma (a + 2) = (a + 1) * a * Real.Gamma a := by
      rw [show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one ha.ne']
      ring
    have hr2 : r ^ (a + 2) = r ^ a * r ^ 2 := by
      rw [Real.rpow_add hr, Real.rpow_two]
    have hx2 : x ^ (a + 2 - 1) = x ^ (a - 1) * x ^ 2 := by
      rw [show a + 2 - 1 = (a - 1) + 2 by ring, Real.rpow_add hx_pos, Real.rpow_two]
    simp only [smul_eq_mul, hGa2, hr2, hx2]
    field_simp
  have htwo_lt : ((2 : ℕ) : ℝ) < a + b + 2 := by norm_num; linarith
  have hg_int : Integrable (fun z : ℝ ↦ (z ^ 2)⁻¹) (gammaMeasure (a + b + 2) r) :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hab2 hr 2).2 htwo_lt
  let addPair : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hadd_meas : Measurable addPair := measurable_fst.add measurable_snd
  have hconv : ((gammaMeasure (a + 2) r).prod (gammaMeasure b r)).map addPair =
      gammaMeasure (a + b + 2) r := by
    change gammaMeasure (a + 2) r ∗ gammaMeasure b r = gammaMeasure (a + b + 2) r
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure ha2 hb hr]
    ring_nf
  have hg_int_map : Integrable (fun z : ℝ ↦ (z ^ 2)⁻¹)
      (((gammaMeasure (a + 2) r).prod (gammaMeasure b r)).map addPair) :=
    hconv.symm ▸ hg_int
  let h : ℝ × ℝ → ℝ := fun p ↦ (addPair p ^ 2)⁻¹
  have hh_int : Integrable h ((gammaMeasure (a + 2) r).prod (gammaMeasure b r)) :=
    (integrable_map_measure hg_int_map.aestronglyMeasurable hadd_meas.aemeasurable).1 hg_int_map
  have hdouble : ∫ y, (∫ x, ((x + y) ^ 2)⁻¹ ∂(gammaMeasure (a + 2) r)) ∂(gammaMeasure b r) =
      r ^ 2 / ((a + b) * (a + b + 1)) := by
    rw [← integral_prod_symm h hh_int]
    change ∫ p : ℝ × ℝ, (fun z : ℝ ↦ (z ^ 2)⁻¹) (addPair p)
        ∂((gammaMeasure (a + 2) r).prod (gammaMeasure b r)) = _
    rw [← integral_map hadd_meas.aemeasurable hg_int_map.aestronglyMeasurable, hconv,
      TauCeti.Probability.integral_inv_pow_gammaMeasure hr 2 htwo_lt]
    have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
    have hGab2 : Real.Gamma (a + b + 2) = (a + b + 1) * (a + b) * Real.Gamma (a + b) := by
      rw [show a + b + 2 = (a + b + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one hab.ne']
      ring
    have hsub2 : a + b + 2 - ((2 : ℕ) : ℝ) = a + b := by norm_num
    rw [hsub2, hGab2]
    field_simp
  rw [integral_prod_symm f hf_int]
  dsimp only [f]
  simp_rw [hinner]
  rw [integral_const_mul, hdouble]
  field_simp

private lemma law_sum_gammaMeasure_pi {m : ℕ} (hm : 0 < m) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasLaw (fun u : Fin m → ℝ ↦ ∑ i : Fin m, u i) (gammaMeasure ((m : ℝ) * k) r)
      (Measure.pi (fun _ : Fin m ↦ gammaMeasure k r)) := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction m' with
  | zero =>
    refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable, ?_⟩
    have hsum : (fun u : Fin 1 → ℝ ↦ ∑ i : Fin 1, u i) = fun u ↦ u 0 := by
      ext u; simp
    rw [hsum, (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gammaMeasure k r) 0).map_eq]
    simp
  | succ m' ih =>
    have hm1 : 0 < m' + 1 := Nat.succ_pos m'
    have ih' := ih hm1
    refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable, ?_⟩
    let μ0 := gammaMeasure k r
    let μRest := Measure.pi (fun _ : Fin (m' + 1) ↦ gammaMeasure k r)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (m' + 2) ↦ gammaMeasure k r))
        (μ0.prod μRest) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ gammaMeasure k r) 0
    let S : (Fin (m' + 1) → ℝ) → ℝ := fun v ↦ ∑ i : Fin (m' + 1), v i
    let addFn : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    have hadd_meas : Measurable addFn := measurable_fst.add measurable_snd
    have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hprod_meas : Measurable (Prod.map (id : ℝ → ℝ) S) := measurable_id.prodMap hS_meas
    have hcomp : (fun u : Fin (m' + 2) → ℝ ↦ ∑ i : Fin (m' + 2), u i) =
        addFn ∘ (Prod.map (id : ℝ → ℝ) S ∘ e) := by
      ext u
      change ∑ i : Fin (m' + 2), u i = u 0 + ∑ i : Fin (m' + 1), u i.succ
      exact Fin.sum_univ_succ u
    have hprod_map : (μ0.prod μRest).map (Prod.map (id : ℝ → ℝ) S) =
        μ0.prod (gammaMeasure (((m' + 1 : ℕ) : ℝ) * k) r) := by
      rw [← Measure.map_prod_map μ0 μRest measurable_id hS_meas, Measure.map_id, ih'.map_eq]
    rw [hcomp, ← Measure.map_map hadd_meas (hprod_meas.comp e.measurable),
      ← Measure.map_map hprod_meas e.measurable, he.map_eq, hprod_map]
    change gammaMeasure k r ∗ gammaMeasure (((m' + 1 : ℕ) : ℝ) * k) r =
      gammaMeasure (((m' + 2 : ℕ) : ℝ) * k) r
    have hpos_m : 0 < ((m' + 1 : ℕ) : ℝ) * k := by positivity
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure hk hpos_m hr]
    congr 1
    push_cast
    ring

private lemma ae_pos_pi_gammaMeasure (d : ℕ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin d ↦ gammaMeasure k r), ∀ i : Fin d, 0 < x i := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  rw [ae_all_iff]
  intro i
  have hmap :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gammaMeasure k r) i).map_eq
  have haei : ∀ᵐ y ∂((Measure.pi fun _ : Fin d ↦ gammaMeasure k r).map
      (fun x : Fin d → ℝ ↦ x i)), 0 < y := by
    rw [hmap]
    exact TauCeti.Probability.ae_pos_gammaMeasure k r
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable haei

/-- Exact Gamma expectation identity on the canonical product space:
for `0 < n`, `0 < k`, `0 < r`,
`E[(∑_{i=1}^n a_i^2) / (∑_{i=1}^n a_i)^2] = (k + 1) / (k * n + 1)`. -/
theorem integral_gamma_sum_sq_div_sq_pi {n : ℕ} (hn : 0 < n) {k r : ℝ} (hk : 0 < k)
    (hr : 0 < r) :
    ∫ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) / (∑ i : Fin n, x i) ^ 2
        ∂(Measure.pi (fun _ : Fin n ↦ gammaMeasure k r)) =
      (k + 1) / (k * (n : ℝ) + 1) := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gammaMeasure k r)
  have _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · obtain rfl : n = 1 := hn1.symm
    have hae : (fun x : Fin 1 → ℝ ↦ (∑ i : Fin 1, x i ^ 2) / (∑ i : Fin 1, x i) ^ 2) =ᵐ[μ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_pos_pi_gammaMeasure 1 hk hr] with x hx
      simp [div_self (pow_ne_zero 2 (hx 0).ne')]
    rw [integral_congr_ae hae, integral_const]
    have hk1 : k + 1 ≠ 0 := by positivity
    simp [hk1, measureReal_def]
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hn_eq : n = (m + 1) + 1 := by omega
    subst hn_eq
    have hterm_int : ∀ j : Fin ((m + 1) + 1),
        Integrable (fun x : Fin ((m + 1) + 1) → ℝ ↦ x j ^ 2 / (∑ i, x i) ^ 2) μ := by
      intro j
      refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
      filter_upwards [ae_pos_pi_gammaMeasure ((m + 1) + 1) hk hr] with x hx
      have hnonneg : 0 ≤ x j ^ 2 / (∑ i, x i) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) ⟨j, Finset.mem_univ j⟩
      have hxj_le : x j ≤ ∑ i, x i :=
        Finset.single_le_sum (fun i _ ↦ (hx i).le) (Finset.mem_univ j)
      have hle : x j ^ 2 / (∑ i, x i) ^ 2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos hsum_pos)).2 (sq_le_sq' (by linarith [hx j]) hxj_le)
      rw [Real.norm_of_nonneg hnonneg]
      exact hle
    have hsymm : ∀ j : Fin ((m + 1) + 1),
        ∫ x, x j ^ 2 / (∑ i, x i) ^ 2 ∂μ = ∫ x, x 0 ^ 2 / (∑ i, x i) ^ 2 ∂μ := by
      intro j
      let σ : Fin ((m + 1) + 1) ≃ Fin ((m + 1) + 1) := Equiv.swap 0 j
      let eσ := (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m + 1) + 1) ↦ ℝ) σ).symm
      have heσ : MeasurePreserving eσ μ μ :=
        (MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin ((m + 1) + 1) ↦ gammaMeasure k r) σ).symm
      rw [← heσ.integral_comp' (fun y : Fin ((m + 1) + 1) → ℝ ↦ y j ^ 2 / (∑ i, y i) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have heval : ∀ i, eσ x i = x (σ i) := fun i ↦
        Equiv.piCongrLeft_symm_apply (fun _ : Fin ((m + 1) + 1) ↦ ℝ) σ x i
      simp_rw [heval]
      rw [Equiv.swap_apply_right 0 j, σ.sum_comp x]
    have hsum_eq : (fun x : Fin ((m + 1) + 1) → ℝ ↦ (∑ i, x i ^ 2) / (∑ i, x i) ^ 2) =
        fun x ↦ ∑ j : Fin ((m + 1) + 1), x j ^ 2 / (∑ i, x i) ^ 2 := by
      ext x; rw [Finset.sum_div]
    rw [hsum_eq, integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    simp_rw [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let μ0 := gammaMeasure k r
    let μRest := Measure.pi (fun _ : Fin (m + 1) ↦ gammaMeasure k r)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m + 1) + 1) ↦ ℝ) 0
    have he : MeasurePreserving e μ (μ0.prod μRest) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin ((m + 1) + 1) ↦ gammaMeasure k r) 0
    let S : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ ∑ i : Fin (m + 1), v i
    have hS_law := law_sum_gammaMeasure_pi (Nat.succ_pos m) hk hr
    have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hprod_meas : Measurable (Prod.map (id : ℝ → ℝ) S) := measurable_id.prodMap hS_meas
    have hprod_map : (μ0.prod μRest).map (Prod.map (id : ℝ → ℝ) S) =
        μ0.prod (gammaMeasure (((m + 1 : ℕ) : ℝ) * k) r) := by
      rw [← Measure.map_prod_map μ0 μRest measurable_id hS_meas, Measure.map_id, hS_law.map_eq]
    let gPair : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / (p.1 + p.2) ^ 2
    have hgPair_meas : Measurable gPair := by fun_prop
    have hcomp2 : ∀ x : Fin ((m + 1) + 1) → ℝ,
        x 0 ^ 2 / (∑ i, x i) ^ 2 = gPair (Prod.map (id : ℝ → ℝ) S (e x)) := by
      intro x
      change x 0 ^ 2 / (∑ i : Fin ((m + 1) + 1), x i) ^ 2 =
        x 0 ^ 2 / (x 0 + ∑ i : Fin (m + 1), x i.succ) ^ 2
      rw [Fin.sum_univ_succ]
    have hint0 : ∫ x, x 0 ^ 2 / (∑ i, x i) ^ 2 ∂μ =
        ∫ p : ℝ × ℝ, gPair p
          ∂(μ0.prod (gammaMeasure (((m + 1 : ℕ) : ℝ) * k) r)) := by
      simp_rw [hcomp2]
      rw [he.integral_comp' (fun q ↦ gPair (Prod.map (id : ℝ → ℝ) S q)),
        ← integral_map hprod_meas.aemeasurable
          (by rw [hprod_map]; exact hgPair_meas.aestronglyMeasurable),
        hprod_map]
    rw [hint0]
    dsimp only [gPair]
    rw [integral_gamma_pair_sq_div_add_sq hk (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * k) hr]
    have hk_ne : k ≠ 0 := hk.ne'
    have hm1_ne : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hkn_ne : k * (((m + 1 : ℕ) : ℝ) + 1) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Exact Gamma expectation identity on any probability space:** if `a_0, ..., a_{n-1}` are
mutually independent `Gamma(k, r)` random variables (`0 < n, 0 < k, 0 < r`), then
`E[(∑_{i=1}^n a_i^2) / (∑_{i=1}^n a_i)^2] = (k + 1) / (k * n + 1)`. -/
theorem integral_gamma_sum_sq_div_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {a : Fin n → Ω → ℝ}
    (ha_indep : iIndepFun a P) (ha_law : ∀ i, HasLaw (a i) (gammaMeasure k r) P) :
    ∫ ω, (∑ i : Fin n, a i ω ^ 2) / (∑ i : Fin n, a i ω) ^ 2 ∂P =
      (k + 1) / (k * (n : ℝ) + 1) := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  have _ : IsProbabilityMeasure P := (ha_law ⟨0, hn⟩).isProbabilityMeasure
  let F : (Fin n → ℝ) → ℝ := fun x ↦ (∑ i : Fin n, x i ^ 2) / (∑ i : Fin n, x i) ^ 2
  have hF_meas : Measurable F := by fun_prop
  have hpi := ha_indep.hasLaw_pi ha_law
  have hF_eq : (fun ω ↦ (∑ i : Fin n, a i ω ^ 2) / (∑ i : Fin n, a i ω) ^ 2) =
      F ∘ (fun ω i ↦ a i ω) := rfl
  rw [hF_eq, hpi.integral_comp hF_meas.aestronglyMeasurable]
  exact integral_gamma_sum_sq_div_sq_pi hn hk hr

/-- **Asymptotic vanishing of SPS bias in 1D quadratics:**
for independent `a_i ~ Gamma(k, r)` and independent `x_i^*` with common mean `μ_x` and variance
`σ_x^2` (with `(a_i)` independent of `(x_i^*)`), the variance of the curvature-weighted
minimizer `(∑_{i=1}^n a_i x_i^*) / (∑_{i=1}^n a_i)` equals `((k + 1) / (k * n + 1)) * σ_x^2`. -/
theorem gamma_weighted_estimator_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {a xMin : Fin n → Ω → ℝ}
    (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (gammaMeasure k r) P)
    (hIndepAX : IndepFun (fun ω j ↦ a j ω) (fun ω j ↦ xMin j ω) P)
    (hPairwise : Pairwise (fun i j ↦ IndepFun (xMin i) (xMin j) P))
    (hx_memLp : ∀ i, MemLp (xMin i) 2 P)
    (μ_x : ℝ) (hx_mean : ∀ i, ∫ ω, xMin i ω ∂P = μ_x)
    (σ_x_sq : ℝ) (hx_var : ∀ i, variance (xMin i) P = σ_x_sq) :
    variance (weightedMinEstimator a xMin) P =
      ((k + 1) / (k * (n : ℝ) + 1)) * σ_x_sq := by
  have ha_meas : ∀ i, AEMeasurable (a i) P := fun i ↦ (ha_law i).aemeasurable
  have ha_pos : ∀ i, ∀ᵐ ω ∂P, 0 < a i ω := fun i ↦
    ((ha_law i).ae_iff (measurable_const.lt measurable_id)).2
      (TauCeti.Probability.ae_pos_gammaMeasure k r)
  have ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω := fun i ↦ (ha_pos i).mono fun _ h ↦ h.le
  have ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω := ae_sum_pos_of_ae_pos P hn ha_pos
  rw [variance_weightedMinEstimator_eq P ha_meas ha_nonneg ha_sum_pos hIndepAX hPairwise
    hx_memLp μ_x hx_mean σ_x_sq hx_var, integral_gamma_sum_sq_div_sq P hn hk hr ha_indep ha_law]

/-- Explicit `O(1 / n)` upper bound on the variance of the Gamma-weighted minimizer:
`Var[(∑_{i=1}^n a_i x_i^*) / (∑_{i=1}^n a_i)] ≤ ((k + 1) / (k * n)) * σ_x^2`. -/
theorem gamma_weighted_estimator_variance_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {a xMin : Fin n → Ω → ℝ}
    (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (gammaMeasure k r) P)
    (hIndepAX : IndepFun (fun ω j ↦ a j ω) (fun ω j ↦ xMin j ω) P)
    (hPairwise : Pairwise (fun i j ↦ IndepFun (xMin i) (xMin j) P))
    (hx_memLp : ∀ i, MemLp (xMin i) 2 P)
    (μ_x : ℝ) (hx_mean : ∀ i, ∫ ω, xMin i ω ∂P = μ_x)
    (σ_x_sq : ℝ) (hx_var : ∀ i, variance (xMin i) P = σ_x_sq) :
    variance (weightedMinEstimator a xMin) P ≤
      ((k + 1) / (k * (n : ℝ))) * σ_x_sq := by
  rw [gamma_weighted_estimator_variance P hn hk hr ha_indep ha_law hIndepAX hPairwise
    hx_memLp μ_x hx_mean σ_x_sq hx_var]
  have hσ_nonneg : 0 ≤ σ_x_sq := by
    rw [← hx_var ⟨0, hn⟩]
    exact variance_nonneg _ _
  have hkn_pos : 0 < k * (n : ℝ) := mul_pos hk (Nat.cast_pos.2 hn)
  have hdiv_le : (k + 1) / (k * (n : ℝ) + 1) ≤ (k + 1) / (k * (n : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hkn_pos (by linarith)
  exact mul_le_mul_of_nonneg_right hdiv_le hσ_nonneg

/-- As `n → ∞`, the variance factor `(k + 1) / (k * n + 1)` is `O(1 / n)` and the estimator
variance `((k + 1) / (k * n + 1)) * σ_x^2` vanishes. -/
theorem tendsto_gamma_weighted_estimator_variance {k : ℝ} (hk : 0 < k) (σ_x_sq : ℝ) :
    ((fun n : ℕ ↦ (k + 1) / (k * (n : ℝ) + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) ∧
      Tendsto (fun n : ℕ ↦ ((k + 1) / (k * (n : ℝ) + 1)) * σ_x_sq) atTop (𝓝 0) := by
  constructor
  · refine IsBigO.of_bound ((k + 1) / k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hkn_pos : 0 < k * (n : ℝ) := mul_pos hk hn_pos
    have hle : (k + 1) / (k * (n : ℝ) + 1) ≤ (k + 1) / (k * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hkn_pos (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle
  · have hzero : Tendsto (fun n : ℕ ↦ (k + 1) / (k * (n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hk).atTop_add tendsto_const_nhds)
    simpa using hzero.mul_const σ_x_sq

private lemma memLp_weightedMinEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {a xMin : Fin n → Ω → ℝ} (ha_meas : ∀ i, AEMeasurable (a i) P)
    (ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a i ω) (ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i ω)
    (hx_memLp : ∀ i, MemLp (xMin i) 2 P) :
    MemLp (weightedMinEstimator a xMin) 2 P := by
  change MemLp (fun ω ↦ weightedMinEstimator a xMin ω) 2 P
  rw [weightedMinEstimator_eq_sum]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  obtain ⟨hw_meas, hw_bound⟩ := aesm_and_bound_div_sum P ha_meas ha_nonneg ha_sum_pos i
  refine (hx_memLp i).of_le_mul (c := 1) (hw_meas.mul (hx_memLp i).aestronglyMeasurable) ?_
  filter_upwards [hw_bound] with ω hω
  rw [norm_mul, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hω

/-- Convergence in probability (`TendstoInMeasure`) of the Gamma-weighted minimizer to `μ_x`
as `n → ∞`. -/
theorem tendstoInMeasure_weightedMinEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (a xMin : (n : ℕ) → Fin n → Ω → ℝ)
    (ha_indep : ∀ n, 0 < n → iIndepFun (a n) P)
    (ha_law : ∀ n, 0 < n → ∀ i, HasLaw (a n i) (gammaMeasure k r) P)
    (hIndepAX : ∀ n, 0 < n → IndepFun (fun ω j ↦ a n j ω) (fun ω j ↦ xMin n j ω) P)
    (hPairwise : ∀ n, 0 < n → Pairwise (fun i j ↦ IndepFun (xMin n i) (xMin n j) P))
    (hx_memLp : ∀ n, 0 < n → ∀ i, MemLp (xMin n i) 2 P)
    (μ_x : ℝ) (hx_mean : ∀ n, 0 < n → ∀ i, ∫ ω, xMin n i ω ∂P = μ_x)
    (σ_x_sq : ℝ) (hx_var : ∀ n, 0 < n → ∀ i, variance (xMin n i) P = σ_x_sq) :
    TendstoInMeasure P (fun n ↦ weightedMinEstimator (a n) (xMin n)) atTop
      (fun _ ↦ μ_x) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hdiv : Tendsto
      (fun n : ℕ ↦ (((k + 1) / (k * (n : ℝ) + 1)) * σ_x_sq) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_gamma_weighted_estimator_variance hk σ_x_sq).2.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hdiv) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ha_meas : ∀ i, AEMeasurable (a n i) P := fun i ↦ (ha_law n hn i).aemeasurable
  have ha_pos : ∀ i, ∀ᵐ ω ∂P, 0 < a n i ω := fun i ↦
    ((ha_law n hn i).ae_iff (measurable_const.lt measurable_id)).2
      (TauCeti.Probability.ae_pos_gammaMeasure k r)
  have ha_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ a n i ω := fun i ↦ (ha_pos i).mono fun _ h ↦ h.le
  have ha_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a n i ω := ae_sum_pos_of_ae_pos P hn ha_pos
  have hZ_memLp := memLp_weightedMinEstimator P ha_meas ha_nonneg ha_sum_pos (hx_memLp n hn)
  have hind : ∀ i, IndepFun (fun ω j ↦ a n j ω) (xMin n i) P :=
    fun i ↦ (hIndepAX n hn).comp measurable_id (measurable_pi_apply i)
  have hmean : ∫ ω, weightedMinEstimator (a n) (xMin n) ω ∂P = μ_x :=
    integral_weightedMinEstimator_eq P ha_meas ha_nonneg ha_sum_pos hind
      (fun i ↦ (hx_memLp n hn i).integrable one_le_two) μ_x (hx_mean n hn)
  have hvar := gamma_weighted_estimator_variance P hn hk hr (ha_indep n hn) (ha_law n hn)
    (hIndepAX n hn) (hPairwise n hn) (hx_memLp n hn) μ_x (hx_mean n hn) σ_x_sq (hx_var n hn)
  have hcheb := meas_ge_le_variance_div_sq hZ_memLp hε
  rw [hmean, hvar] at hcheb
  simpa [Real.norm_eq_abs] using hcheb

end AsymptoticBiasVanishing

end Papers.arxiv_2205_04583

end
