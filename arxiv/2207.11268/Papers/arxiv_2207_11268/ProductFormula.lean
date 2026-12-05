module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Lie–Trotter and Lie–Trotter–Suzuki Product Formulas

This module formalizes Section 2 and the convergent $1/k$-power series foundation of
Appendix A and Appendix F
of `arXiv:2207.11268`.

The analytic order proofs and logarithmic effective-generator expansion are established in full
generality over any complete complex normed algebra `A` (avoiding matrix-norm instance diamonds),
then specialized directly to Hermitian matrix decompositions in `Matrix n n ℂ` under the spectral
(`L²` operator) norm.

## Main definitions

- `Papers.arxiv_2207_11268.lieTrotter`: first-order Lie–Trotter formula
  $S_1(t) = \prod_{j=1}^J e^{-i H_j t}$.
- `Papers.arxiv_2207_11268.suzukiCoeff`: Suzuki recursive splitting factor
  $s_p = (4 - 4^{1/(2p-1)})^{-1}$.
- `Papers.arxiv_2207_11268.suzukiSecondOrder` and `Papers.arxiv_2207_11268.suzukiFormula`:
  $2\chi$-order symmetric Lie–Trotter–Suzuki formula $S_{2\chi}(t)$ defined recursively from
  $S_2(t)$.
- `Papers.arxiv_2207_11268.effectiveGenerator`: logarithmic generator
  $h(v) = \mathrm{dslope}(\log \circ F, 0)(v)$ realizing $F(t/k)^k = \exp(t \cdot h(t/k))$.

## Main results

- `Papers.arxiv_2207_11268.suzukiFormula_mul_neg`: time-reversal symmetry
  $S_{2\chi}(t) S_{2\chi}(-t) = 1$.
- `Papers.arxiv_2207_11268.suzukiCoeff_moment_eq_zero`: algebraic cancellation identity
  $4 s_p^{2p-1} + (1 - 4 s_p)^{2p-1} = 0$ for $p \ge 2$.
- `Papers.arxiv_2207_11268.lieTrotter_sub_exp_isBigO` and
  `Papers.arxiv_2207_11268.suzukiFormula_sub_exp_isBigO`: local order bounds
  $S_1(t) = e^{-iHt} + O(t^2)$ and $S_{2\chi}(t) = e^{-iHt} + O(t^{2\chi+1})$ for all $\chi \ge 1$.
- `Papers.arxiv_2207_11268.lieTrotter_pow_hasSum_series` and
  `Papers.arxiv_2207_11268.suzukiFormula_pow_hasSum_series`: convergent $1/k$-power series
  expansions of $S_1(t/k)^k$ and $S_{2\chi}(t/k)^k$ with $k$-independent coefficients (and only
  even powers $\ge 2\chi$ for symmetric formulas).
- `Papers.arxiv_2207_11268.lieTrotter_mem_unitaryGroup`,
  `Papers.arxiv_2207_11268.suzukiFormula_mem_unitaryGroup`,
  `Papers.arxiv_2207_11268.lieTrotter_pow_sub_exp_bound`, and
  `Papers.arxiv_2207_11268.suzukiFormula_pow_sub_exp_bound`: unitarity and $k$-step
  Trotter error bounds (`\label{eqn:product_formula_approx}`, `main.tex:250`) for Hermitian matrix
  decompositions.
-/

public section

namespace Papers.arxiv_2207_11268

open Asymptotics Filter
open scoped Topology

section Definitions

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]

/-- First-order Lie–Trotter product formula `S₁(t) = ∏_{j=1}^J exp(-i H_j t)`
(`main.tex:229-231`). -/
noncomputable def lieTrotter (H : List A) (t : ℂ) : A :=
  (H.map fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod

/-- Suzuki fractal-decomposition coefficient `s_p = (4 - 4^(1 / (2p - 1)))⁻¹`
(`main.tex:244`). Mathematically active for `p ≥ 2`. -/
noncomputable def suzukiCoeff (p : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ (1 / (2 * (p : ℝ) - 1)))⁻¹

/-- Second-order symmetric Lie–Trotter–Suzuki product formula
`S₂(t) = (∏_{j=1}^J exp(-i H_j t / 2)) (∏_{j=J}^1 exp(-i H_j t / 2))`
(`main.tex:238`). -/
@[expose]
noncomputable def suzukiSecondOrder (H : List A) (t : ℂ) : A :=
  (H.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
    (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod

/-- Recursive `2χ`-order symmetric Lie–Trotter–Suzuki product formula `S_{2χ}(t)` for `χ ≥ 1`
(`main.tex:234-245`). -/
noncomputable def suzukiFormula (H : List A) : ℕ → ℂ → A
  | 0, _ => 1
  | 1, t => suzukiSecondOrder H t
  | p + 2, t =>
      let s : ℂ := (suzukiCoeff (p + 2) : ℂ)
      suzukiFormula H (p + 1) (s * t) ^ 2 *
        suzukiFormula H (p + 1) ((1 - 4 * s) * t) *
        suzukiFormula H (p + 1) (s * t) ^ 2

/-- Empty-list value of `lieTrotter`. -/
@[simp]
theorem lieTrotter_nil (t : ℂ) : lieTrotter ([] : List A) t = 1 := by simp [lieTrotter]

/-- Cons recursion for `lieTrotter`. -/
@[simp]
theorem lieTrotter_cons (X : A) (H : List A) (t : ℂ) :
    lieTrotter (X :: H) t = NormedSpace.exp ((-Complex.I * t) • X) * lieTrotter H t := by
  simp [lieTrotter]

/-- Explicit expansion of `suzukiSecondOrder` on a two-term splitting `[X, Y]`. -/
theorem suzukiSecondOrder_pair (X Y : A) (t : ℂ) :
    suzukiSecondOrder [X, Y] t =
      (NormedSpace.exp ((-Complex.I * (t / 2)) • X) *
        NormedSpace.exp ((-Complex.I * (t / 2)) • Y)) *
      (NormedSpace.exp ((-Complex.I * (t / 2)) • Y) *
        NormedSpace.exp ((-Complex.I * (t / 2)) • X)) := by
  simp [suzukiSecondOrder]

/-- Zeroth-index value of `suzukiFormula`. -/
@[simp]
theorem suzukiFormula_zero_index (H : List A) (t : ℂ) : suzukiFormula H 0 t = 1 := by rfl

/-- First-index value of `suzukiFormula` (`S₂`). -/
@[simp]
theorem suzukiFormula_one (H : List A) (t : ℂ) :
    suzukiFormula H 1 t = suzukiSecondOrder H t := by rfl

/-- Recursive unfolding of `suzukiFormula` for order `2(p + 2)`. -/
theorem suzukiFormula_succ_succ (H : List A) (p : ℕ) (t : ℂ) :
    suzukiFormula H (p + 2) t =
      suzukiFormula H (p + 1) ((suzukiCoeff (p + 2) : ℂ) * t) ^ 2 *
        suzukiFormula H (p + 1) ((1 - 4 * (suzukiCoeff (p + 2) : ℂ)) * t) *
        suzukiFormula H (p + 1) ((suzukiCoeff (p + 2) : ℂ) * t) ^ 2 := by rfl

/-- For every `p ≥ 2`, the Suzuki coefficient `s_p = (4 - 4^(1 / (2p - 1)))⁻¹` satisfies the
odd-order cancellation identity `4 s_p^(2p - 1) + (1 - 4 s_p)^(2p - 1) = 0`. -/
theorem suzukiCoeff_moment_eq_zero {p : ℕ} (hp : 2 ≤ p) :
    4 * (suzukiCoeff p) ^ (2 * p - 1) + (1 - 4 * suzukiCoeff p) ^ (2 * p - 1) = 0 := by
  have hpos_exp : (0 : ℝ) < (2 * (p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlt1 : (1 : ℝ) / (2 * (p : ℝ) - 1) < 1 := by
    rw [div_lt_one hpos_exp]
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  set r : ℝ := (4 : ℝ) ^ (1 / (2 * (p : ℝ) - 1))
  have hr_lt : r < 4 := by
    have h4 : (4 : ℝ) ^ (1 : ℝ) = 4 := Real.rpow_one 4
    rw [← h4]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt1
  have hdenom : 4 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr_lt)
  have hs : suzukiCoeff p = (4 - r)⁻¹ := rfl
  have h1m4s : 1 - 4 * suzukiCoeff p = -r * suzukiCoeff p := by
    rw [hs]
    field_simp [hdenom]
    ring
  have hr_pow : r ^ (2 * p - 1) = 4 := by
    rw [← Real.rpow_natCast r (2 * p - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hcast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
      have : 1 ≤ 2 * p := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcast, one_div_mul_cancel (ne_of_gt hpos_exp), Real.rpow_one]
  have hneg1 : (-1 : ℝ) ^ (2 * p - 1) = -1 := by
    have hodd_nat : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
    exact hodd_nat.neg_one_pow
  rw [h1m4s, mul_pow, show (-r) ^ (2 * p - 1) = (-1 : ℝ) ^ (2 * p - 1) * r ^ (2 * p - 1) by
    rw [← mul_pow]; ring_nf]
  rw [hneg1, hr_pow]
  ring

end Definitions

section BanachAlgebraTheory

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private noncomputable local instance instNormedAlgebraRatOfComplex : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℂ A

private local instance instContinuousSMulRatComplex : ContinuousSMul ℚ ℂ :=
  IsScalarTower.continuousSMul ℝ

omit [CompleteSpace A] in
/-- Value of `S₁` at `t = 0`. -/
@[simp]
theorem lieTrotter_zero (H : List A) : lieTrotter H 0 = 1 := by
  induction H with | nil => simp | cons X L ih => simp [ih]

omit [CompleteSpace A] in
/-- Value of `S₂` at `t = 0`. -/
@[simp]
theorem suzukiSecondOrder_zero (H : List A) : suzukiSecondOrder H 0 = 1 := by
  simp only [suzukiSecondOrder, zero_div, mul_zero, zero_smul, NormedSpace.exp_zero]
  have h1 : ∀ L : List A, (L.map fun _ ↦ (1 : A)).prod = 1 := fun L ↦ by
    induction L with | nil => simp | cons _ _ _ => simp
  rw [h1, h1, mul_one]

omit [CompleteSpace A] in
/-- Value of `S_{2χ}` at `t = 0`. -/
@[simp]
theorem suzukiFormula_zero (H : List A) (χ : ℕ) : suzukiFormula H χ 0 = 1 := by
  induction χ with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact suzukiSecondOrder_zero H
    | succ p => rw [suzukiFormula_succ_succ]; simp [ih]

private lemma list_exp_prod_mul_reverse_neg (H : List A) (t : ℂ) :
    (H.map fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod *
      (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (-t)) • X)).prod = 1 := by
  induction H with
  | nil => simp
  | cons X L ih =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.reverse_cons,
      List.map_append, List.prod_append, mul_one]
    have hinv : NormedSpace.exp ((-Complex.I * t) • X) *
        NormedSpace.exp ((-Complex.I * (-t)) • X) = 1 := by
      have hneg : (-Complex.I * (-t)) • X = -((-Complex.I * t) • X) := by
        rw [← neg_smul]; congr 1; ring
      rw [hneg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _))]
      simp
    calc
      NormedSpace.exp ((-Complex.I * t) • X) *
          (L.map fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod *
          ((L.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (-t)) • X)).prod *
            NormedSpace.exp ((-Complex.I * (-t)) • X))
          = NormedSpace.exp ((-Complex.I * t) • X) *
              (((L.map fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod *
                (L.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (-t)) • X)).prod) *
                NormedSpace.exp ((-Complex.I * (-t)) • X)) := by
            simp only [mul_assoc]
      _ = NormedSpace.exp ((-Complex.I * t) • X) * NormedSpace.exp ((-Complex.I * (-t)) • X) := by
            rw [ih, one_mul]
      _ = 1 := hinv

/-- Time-reversal symmetry of `S₂`: `S₂(t) * S₂(-t) = 1`. -/
theorem suzukiSecondOrder_mul_neg (H : List A) (t : ℂ) :
    suzukiSecondOrder H t * suzukiSecondOrder H (-t) = 1 := by
  unfold suzukiSecondOrder
  have hneg : (-t) / 2 = -(t / 2) := neg_div 2 t
  rw [hneg]
  have hmid :
      (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
        (H.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod = 1 := by
    have h := list_exp_prod_mul_reverse_neg H.reverse (t / 2)
    simpa [List.reverse_reverse] using h
  have hout := list_exp_prod_mul_reverse_neg H (t / 2)
  calc
    (H.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
        (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
        ((H.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod *
          (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod)
        = (H.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
            (((H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
              (H.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod) *
              (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod) := by
          simp only [mul_assoc]
    _ = (H.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod *
          (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * -(t / 2)) • X)).prod := by
          rw [hmid, one_mul]
    _ = 1 := hout

/-- Time-reversal symmetry of every `2χ`-order symmetric Suzuki formula:
`S_{2χ}(t) * S_{2χ}(-t) = 1`. -/
theorem suzukiFormula_mul_neg (H : List A) (χ : ℕ) (t : ℂ) :
    suzukiFormula H χ t * suzukiFormula H χ (-t) = 1 := by
  induction χ generalizing t with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => exact suzukiSecondOrder_mul_neg H t
    | succ p =>
      rw [suzukiFormula_succ_succ, suzukiFormula_succ_succ]
      set s : ℂ := (suzukiCoeff (p + 2) : ℂ)
      set U := suzukiFormula H (p + 1) (s * t)
      set U' := suzukiFormula H (p + 1) (s * (-t))
      set V := suzukiFormula H (p + 1) ((1 - 4 * s) * t)
      set V' := suzukiFormula H (p + 1) ((1 - 4 * s) * (-t))
      have hUU' : U * U' = 1 := by
        have harg : s * (-t) = -(s * t) := by ring
        change suzukiFormula H (p + 1) (s * t) * suzukiFormula H (p + 1) (s * (-t)) = 1
        rw [harg]
        exact ih (s * t)
      have hVV' : V * V' = 1 := by
        have harg : (1 - 4 * s) * (-t) = -((1 - 4 * s) * t) := by ring
        change suzukiFormula H (p + 1) ((1 - 4 * s) * t) *
          suzukiFormula H (p + 1) ((1 - 4 * s) * (-t)) = 1
        rw [harg]
        exact ih ((1 - 4 * s) * t)
      have hU2 : U ^ 2 * U' ^ 2 = 1 := by
        calc
          U ^ 2 * U' ^ 2 = U * (U * U') * U' := by noncomm_ring
          _ = 1 := by rw [hUU', mul_one, hUU']
      calc
        (U ^ 2 * V * U ^ 2) * (U' ^ 2 * V' * U' ^ 2)
            = U ^ 2 * (V * ((U ^ 2 * U' ^ 2) * V')) * U' ^ 2 := by
              simp only [mul_assoc]
        _ = U ^ 2 * (V * V') * U' ^ 2 := by rw [hU2, one_mul]
        _ = U ^ 2 * U' ^ 2 := by rw [hVV', mul_one]
        _ = 1 := hU2

/-- `t ↦ exp((-i t) • X)` is entire on `ℂ`. -/
theorem analyticAt_exp_neg_I_mul (X : A) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * t) • X)) z := by
  have hexp : AnalyticAt ℂ (NormedSpace.exp : A → A) ((-Complex.I * z) • X) :=
    NormedSpace.exp_analytic ((-Complex.I * z) • X)
  have hlin : AnalyticAt ℂ (fun t : ℂ ↦ (-Complex.I * t) • X) z :=
    (analyticAt_const.mul analyticAt_id).smul analyticAt_const
  exact hexp.comp (f := fun t : ℂ ↦ (-Complex.I * t) • X) hlin

/-- The first-order Lie–Trotter formula `S₁(t)` is entire. -/
theorem lieTrotter_analyticAt (H : List A) (z : ℂ) : AnalyticAt ℂ (lieTrotter H) z := by
  induction H with
  | nil =>
    have heq : lieTrotter ([] : List A) = fun _ : ℂ ↦ (1 : A) := funext lieTrotter_nil
    rw [heq]; exact analyticAt_const
  | cons X L ih =>
    have heq : lieTrotter (X :: L) =
        fun t ↦ NormedSpace.exp ((-Complex.I * t) • X) * lieTrotter L t :=
      funext (lieTrotter_cons X L)
    rw [heq]; exact (analyticAt_exp_neg_I_mul X z).mul ih

/-- The second-order Suzuki formula `S₂(t)` is entire. -/
theorem suzukiSecondOrder_analyticAt (H : List A) (z : ℂ) :
    AnalyticAt ℂ (suzukiSecondOrder H) z := by
  have hlist : ∀ L : List A,
      AnalyticAt ℂ (fun t : ℂ ↦ (L.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod)
        z := fun L ↦ by
    induction L with
    | nil => exact analyticAt_const (v := (1 : A))
    | cons X L ih =>
      have hfactor : AnalyticAt ℂ (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)) z :=
        (analyticAt_exp_neg_I_mul X (z / 2)).comp
          (f := fun t : ℂ ↦ t / 2) (analyticAt_id.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))
      exact hfactor.mul ih
  unfold suzukiSecondOrder
  exact (hlist H).mul (hlist H.reverse)

/-- Every `2χ`-order symmetric Suzuki formula `S_{2χ}(t)` is entire. -/
theorem suzukiFormula_analyticAt (H : List A) (χ : ℕ) (z : ℂ) :
    AnalyticAt ℂ (suzukiFormula H χ) z := by
  induction χ generalizing z with
  | zero =>
    have heq : suzukiFormula H 0 = fun _ : ℂ ↦ (1 : A) := funext (suzukiFormula_zero_index H)
    rw [heq]
    exact analyticAt_const
  | succ k ih =>
    cases k with
    | zero => exact suzukiSecondOrder_analyticAt H z
    | succ p =>
      have heq : suzukiFormula H (p + 2) = fun t ↦
          suzukiFormula H (p + 1) ((suzukiCoeff (p + 2) : ℂ) * t) ^ 2 *
            suzukiFormula H (p + 1) ((1 - 4 * (suzukiCoeff (p + 2) : ℂ)) * t) *
            suzukiFormula H (p + 1) ((suzukiCoeff (p + 2) : ℂ) * t) ^ 2 :=
        funext (suzukiFormula_succ_succ H p)
      rw [heq]
      have h1 : AnalyticAt ℂ (fun t : ℂ ↦ suzukiFormula H (p + 1)
          ((suzukiCoeff (p + 2) : ℂ) * t)) z :=
        (ih _).comp (analyticAt_const.mul analyticAt_id)
      have h2 : AnalyticAt ℂ (fun t : ℂ ↦ suzukiFormula H (p + 1)
          ((1 - 4 * (suzukiCoeff (p + 2) : ℂ)) * t)) z :=
        (ih _).comp (analyticAt_const.mul analyticAt_id)
      exact ((h1.pow 2).mul h2).mul (h1.pow 2)

private lemma smul_pow_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : E} {m : ℕ}
    (hO : (fun t : ℂ ↦ t ^ m • D) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (m + 1)) : D = 0 := by
  rw [isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  by_contra hne
  have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hne
  have hnhds : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖((r : ℂ) ^ m • D)‖ ≤ C * ‖‖(r : ℂ)‖ ^ (m + 1)‖ := by
    have htend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    exact htend.eventually hC
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ C * r < ‖D‖ := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    have hlim : Tendsto (fun r : ℝ ↦ C * r) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ C * r) := continuous_const.mul continuous_id
      have ht := hc.tendsto 0
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds hpos)
  rcases (hnhds.and hsmall).exists with ⟨r, hr_le, hr_pos, hr_lt⟩
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
    Real.norm_of_nonneg (pow_nonneg (le_of_lt hr_pos) _), pow_succ] at hr_le
  have hpow_pos : 0 < r ^ m := pow_pos hr_pos m
  have : r ^ m * ‖D‖ ≤ r ^ m * (C * r) := by linarith
  have : ‖D‖ ≤ C * r := le_of_mul_le_mul_left this hpow_pos
  linarith

private lemma hasFPowerSeriesAt_coeff_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E}
    (hf : HasFPowerSeriesAt f p 0) {m : ℕ}
    (hO : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m) :
    ∀ k < m, p k (fun _ ↦ 1) = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hrem : (fun t : ℂ ↦ f t - p.partialSum (k + 1) t) =O[𝓝 0] fun t : ℂ ↦ ‖t‖ ^ (k + 1) := by
      simpa using hf.isBigO_sub_partialSum_pow (k + 1)
    have hps : ∀ t : ℂ, p.partialSum (k + 1) t = t ^ k • p k (fun _ ↦ 1) := by
      intro t
      change ∑ i ∈ Finset.range (k + 1), p i (fun _ ↦ t) = t ^ k • p k (fun _ ↦ 1)
      rw [Finset.sum_range_succ]
      have hprev : ∑ i ∈ Finset.range k, p i (fun _ ↦ t) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hzero := ih i hik (lt_trans hik hk)
        have hsmul : p i (fun _ ↦ t) = t ^ i • p i (fun _ ↦ 1) := by simp [Finset.prod_const]
        rw [hsmul, hzero, smul_zero]
      rw [hprev, zero_add]
      simp [Finset.prod_const]
    have hfm : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (k + 1) := by
      refine hO.trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hpow : ‖t‖ ^ m ≤ ‖t‖ ^ (k + 1) :=
        pow_le_pow_of_le_one (norm_nonneg t) (le_of_lt ht) hk
      simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg t) _)] using hpow
    have hlead : (fun t : ℂ ↦ t ^ k • p k (fun _ ↦ 1)) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ (k + 1) := by
      refine (hfm.sub hrem).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [← hps t]
      abel
    exact smul_pow_eq_zero_of_isBigO hlead

private lemma analyticAt_leading_term_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : AnalyticAt ℂ f 0) {m : ℕ}
    (hO : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m) :
    ∃ D : E, (fun t : ℂ ↦ f t - t ^ m • D) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
  rcases hf with ⟨p, hp⟩
  refine ⟨p m (fun _ ↦ 1), ?_⟩
  have hzero := hasFPowerSeriesAt_coeff_eq_zero_of_isBigO hp hO
  have hrem : (fun t : ℂ ↦ f t - p.partialSum (m + 1) t) =O[𝓝 0] fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
    simpa using hp.isBigO_sub_partialSum_pow (m + 1)
  refine hrem.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  change ∑ i ∈ Finset.range (m + 1), p i (fun _ ↦ t) = t ^ m • p m (fun _ ↦ 1)
  rw [Finset.sum_range_succ]
  have hprev : ∑ i ∈ Finset.range m, p i (fun _ ↦ t) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hsmul : p i (fun _ ↦ t) = t ^ i • p i (fun _ ↦ 1) := by simp [Finset.prod_const]
    rw [hsmul, hzero i him, smul_zero]
  rw [hprev, zero_add]
  simp [Finset.prod_const]

private lemma isBigO_exp_neg_I_sub_one (X : A) :
    (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * t) • X) - 1) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 1 := by
  rcases (analyticAt_exp_neg_I_mul X 0) with ⟨p, hp⟩
  have hp0 : ∀ t : ℂ, p.partialSum 1 t = 1 := by
    intro t
    change ∑ i ∈ Finset.range 1, p i (fun _ ↦ t) = 1
    rw [Finset.sum_range_one]
    have h0 := hp.coeff_zero fun _ ↦ t
    simpa using h0
  have hrem := hp.isBigO_sub_partialSum_pow 1
  refine hrem.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [zero_add, hp0 t]

private lemma isBigO_exp_neg_I_sub_linear (X : A) :
    (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * t) • X) - (1 + (-Complex.I * t) • X)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 2 := by
  have hexp : HasFPowerSeriesAt (NormedSpace.exp : A → A) (NormedSpace.expSeries ℂ A) 0 :=
    NormedSpace.exp_hasFPowerSeriesAt_zero
  have hO := hexp.isBigO_sub_partialSum_pow 2
  have hlin : Tendsto (fun t : ℂ ↦ (-Complex.I * t) • X) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ ↦ (-Complex.I * t) • X) := by fun_prop
    have ht := hc.tendsto 0
    simpa using ht
  have hcomp := hO.comp_tendsto hlin
  have hps : ∀ x : A, (NormedSpace.expSeries ℂ A).partialSum 2 x = 1 + x := by
    intro x
    change ∑ i ∈ Finset.range 2, NormedSpace.expSeries ℂ A i (fun _ ↦ x) = 1 + x
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [NormedSpace.expSeries_apply_eq]
  have hbound : (fun t : ℂ ↦ ‖(-Complex.I * t) • X‖ ^ 2) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := by
    refine IsBigO.of_bound (‖X‖ ^ 2) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg (norm_nonneg t) (norm_nonneg X)) 2),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) 2)]
    nlinarith [sq_nonneg ‖t‖, sq_nonneg ‖X‖]
  refine (hcomp.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl).trans hbound
  dsimp only [Function.comp_def]
  rw [zero_add, hps]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma isBigO_mul_right_of_isBigO {f g : ℂ → A} {m k : ℕ}
    (hf : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m)
    (hg : g =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ k) :
    (fun t : ℂ ↦ f t * g t) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (m + k) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [pow_add]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma isBigO_of_isBigO_pow_ge {f : ℂ → A} {m k : ℕ} (hmk : k ≤ m)
    (hf : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m) :
    f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ k := by
  refine hf.trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hpow : ‖t‖ ^ m ≤ ‖t‖ ^ k := pow_le_pow_of_le_one (norm_nonneg t) (le_of_lt ht) hmk
  simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) _)] using hpow

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma isBigO_comp_mul_const {f : ℂ → A} {m : ℕ}
    (hf : f =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m) (c : ℂ) :
    (fun t : ℂ ↦ f (c * t)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m := by
  have htend : Tendsto (fun t : ℂ ↦ c * t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ ↦ c * t) := continuous_const.mul continuous_id
    have ht := hc.tendsto 0
    rwa [mul_zero] at ht
  refine (hf.comp_tendsto htend).trans ?_
  refine IsBigO.of_bound (‖c‖ ^ m) (Eventually.of_forall fun t ↦ ?_)
  simp [norm_mul, mul_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]

private lemma isBigO_list_exp_prod_sub_linear (L : List A) :
    (fun t : ℂ ↦ (L.map fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod -
      (1 + (-Complex.I * t) • L.sum)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := by
  induction L with
  | nil =>
    have : (fun t : ℂ ↦ (([] : List A).map
        fun X ↦ NormedSpace.exp ((-Complex.I * t) • X)).prod -
        (1 + (-Complex.I * t) • ([] : List A).sum)) = fun _ ↦ 0 := by
      ext t; simp
    rw [this]
    exact isBigO_zero _ _
  | cons X L ih =>
    set f : ℂ → A := fun t ↦ NormedSpace.exp ((-Complex.I * t) • X)
    set g : ℂ → A := fun t ↦ (L.map fun Y ↦ NormedSpace.exp ((-Complex.I * t) • Y)).prod
    set rX : ℂ → A := fun t ↦ f t - (1 + (-Complex.I * t) • X)
    have hrX : rX =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := isBigO_exp_neg_I_sub_linear X
    have hlinX : (fun t : ℂ ↦ (-Complex.I * t) • X) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 := by
      refine IsBigO.of_bound ‖X‖ (Eventually.of_forall fun t ↦ ?_)
      simp [norm_smul, mul_comm]
    have hlinL : (fun t : ℂ ↦ (-Complex.I * t) • L.sum) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 := by
      refine IsBigO.of_bound ‖L.sum‖ (Eventually.of_forall fun t ↦ ?_)
      simp [norm_smul, mul_comm]
    have hg1 : (fun t : ℂ ↦ g t - 1) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 := by
      have h2 := isBigO_of_isBigO_pow_ge (by omega : 1 ≤ 2) ih
      refine (h2.add hlinL).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only [g]
      abel
    have hterm1 : (fun t : ℂ ↦ rX t * g t) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := by
      have hg_bdd : g =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 := by
        have hconst : (fun _ : ℂ ↦ (1 : A)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 :=
          IsBigO.of_bound ‖(1 : A)‖ (Eventually.of_forall fun t ↦ by simp)
        have h0 := isBigO_of_isBigO_pow_ge (by omega : 0 ≤ 1) hg1
        refine (h0.add hconst).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
        dsimp only
        abel
      simpa using isBigO_mul_right_of_isBigO hrX hg_bdd
    have hterm2 : (fun t : ℂ ↦ ((-Complex.I * t) • X) * (g t - 1)) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 2 := by
      simpa using isBigO_mul_right_of_isBigO hlinX hg1
    refine ((hterm1.add ih).add hterm2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [f, g, rX]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, smul_add]
    noncomm_ring

/-- First-order Lie–Trotter local error bound: `S₁(t) = exp(-i H t) + O(t²)` as `t → 0`
(`main.tex:232`). -/
theorem lieTrotter_sub_exp_isBigO (H : List A) :
    (fun t : ℂ ↦ lieTrotter H t - NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 2 := by
  have h1 := isBigO_list_exp_prod_sub_linear H
  have h2 := isBigO_exp_neg_I_sub_linear H.sum
  refine (h1.sub h2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only [lieTrotter]
  abel

private lemma symmetric_order_boost {g : ℂ → A} {X : A} {m : ℕ}
    (hm : 1 ≤ m) (hg : AnalyticAt ℂ g 0) (hsym : ∀ t : ℂ, g t * g (-t) = 1)
    (hO : (fun t : ℂ ↦ g t - NormedSpace.exp ((-Complex.I * t) • X)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m)) :
    (fun t : ℂ ↦ g t - NormedSpace.exp ((-Complex.I * t) • X)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) := by
  set r : ℂ → A := fun t ↦ g t - NormedSpace.exp ((-Complex.I * t) • X)
  have hr_an : AnalyticAt ℂ r 0 := hg.sub (analyticAt_exp_neg_I_mul X 0)
  rcases analyticAt_leading_term_of_isBigO hr_an hO with ⟨D, hD⟩
  have hD_neg : (fun t : ℂ ↦ r (-t) - t ^ (2 * m) • D) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) := by
    have hcomp := isBigO_comp_mul_const hD (-1 : ℂ)
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    have heven : (-t) ^ (2 * m) = t ^ (2 * m) := by
      rw [pow_mul, pow_mul, neg_sq]
    dsimp only
    simp [heven]
  have hr_neg : (fun t : ℂ ↦ r (-t)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (2 * m) := by
    have hcomp := isBigO_comp_mul_const hO (-1 : ℂ)
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [r]
    simp
  have hexp1 : (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * t) • X) - 1) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 1 := isBigO_exp_neg_I_sub_one X
  have hexp1_neg : (fun t : ℂ ↦ NormedSpace.exp ((-Complex.I * (-t)) • X) - 1) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 1 := by
    have hcomp := isBigO_comp_mul_const hexp1 (-1 : ℂ)
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    simp
  have hrr : (fun t : ℂ ↦ r t * r (-t)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) :=
    isBigO_of_isBigO_pow_ge (by omega : 2 * m + 1 ≤ 2 * m + 2 * m)
      (isBigO_mul_right_of_isBigO hO hr_neg)
  have he1r : (fun t : ℂ ↦ (NormedSpace.exp ((-Complex.I * t) • X) - 1) * r (-t)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) := by
    simpa [add_comm] using isBigO_mul_right_of_isBigO hexp1 hr_neg
  have hre2 : (fun t : ℂ ↦ r t * (NormedSpace.exp ((-Complex.I * (-t)) • X) - 1)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) := by
    simpa using isBigO_mul_right_of_isBigO hO hexp1_neg
  have hcomb : (fun t : ℂ ↦ t ^ (2 * m) • ((2 : ℂ) • D)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * m + 1) := by
    have hzero_id : ∀ t : ℂ,
        NormedSpace.exp ((-Complex.I * t) • X) * r (-t) +
          r t * NormedSpace.exp ((-Complex.I * (-t)) • X) + r t * r (-t) = 0 := by
      intro t
      have hmul : g t * g (-t) = 1 := hsym t
      have hexp_inv : NormedSpace.exp ((-Complex.I * t) • X) *
          NormedSpace.exp ((-Complex.I * (-t)) • X) = 1 := by
        have hneg : (-Complex.I * (-t)) • X = -((-Complex.I * t) • X) := by
          rw [← neg_smul]; congr 1; ring
        rw [hneg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _))]
        simp
      have hgt : g t = NormedSpace.exp ((-Complex.I * t) • X) + r t := by dsimp [r]; abel
      have hgn : g (-t) = NormedSpace.exp ((-Complex.I * (-t)) • X) + r (-t) := by dsimp [r]; abel
      rw [hgt, hgn] at hmul
      have hexpand :
          NormedSpace.exp ((-Complex.I * t) • X) * NormedSpace.exp ((-Complex.I * (-t)) • X) +
            (NormedSpace.exp ((-Complex.I * t) • X) * r (-t) +
              r t * NormedSpace.exp ((-Complex.I * (-t)) • X) + r t * r (-t)) = 1 := by
        calc
          NormedSpace.exp ((-Complex.I * t) • X) * NormedSpace.exp ((-Complex.I * (-t)) • X) +
              (NormedSpace.exp ((-Complex.I * t) • X) * r (-t) +
                r t * NormedSpace.exp ((-Complex.I * (-t)) • X) + r t * r (-t))
              = (NormedSpace.exp ((-Complex.I * t) • X) + r t) *
                  (NormedSpace.exp ((-Complex.I * (-t)) • X) + r (-t)) := by noncomm_ring
          _ = 1 := hmul
      rw [hexp_inv] at hexpand
      exact add_left_cancel (a := 1) (by simpa [add_zero] using hexpand)
    have hsum := (((hD.add hD_neg).add he1r).add hre2).add hrr
    refine hsum.neg_left.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    have h2 : t ^ (2 * m) • ((2 : ℂ) • D) = t ^ (2 * m) • D + t ^ (2 * m) • D := by
      rw [smul_comm, two_smul]
    rw [h2]
    have hcancel :
        -((r t - t ^ (2 * m) • D) + (r (-t) - t ^ (2 * m) • D) +
            (NormedSpace.exp ((-Complex.I * t) • X) - 1) * r (-t) +
            r t * (NormedSpace.exp ((-Complex.I * (-t)) • X) - 1) + r t * r (-t)) =
          t ^ (2 * m) • D + t ^ (2 * m) • D -
            (NormedSpace.exp ((-Complex.I * t) • X) * r (-t) +
              r t * NormedSpace.exp ((-Complex.I * (-t)) • X) + r t * r (-t)) := by
      noncomm_ring
    rw [hcancel, hzero_id t, sub_zero]
  have h2D : (2 : ℂ) • D = 0 := smul_pow_eq_zero_of_isBigO hcomb
  have hD0 : D = 0 := by
    have := congrArg ((2 : ℂ)⁻¹ • ·) h2D
    simpa [smul_smul] using this
  simpa [hD0] using hD

/-- Second-order symmetric Suzuki local error bound: `S₂(t) = exp(-i H t) + O(t³)` as `t → 0`. -/
theorem suzukiSecondOrder_sub_exp_isBigO (H : List A) :
    (fun t : ℂ ↦ suzukiSecondOrder H t - NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ 3 := by
  have hO2 : (fun t : ℂ ↦ suzukiSecondOrder H t - NormedSpace.exp ((-Complex.I * t) • H.sum))
      =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := by
    have h1 := isBigO_comp_mul_const (isBigO_list_exp_prod_sub_linear H) (2⁻¹ : ℂ)
    have h2 := isBigO_comp_mul_const (isBigO_list_exp_prod_sub_linear H.reverse) (2⁻¹ : ℂ)
    have hsum_rev : H.reverse.sum = H.sum := by simp
    set f1 : ℂ → A := fun t ↦ (H.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod
    set f2 : ℂ → A :=
      fun t ↦ (H.reverse.map fun X ↦ NormedSpace.exp ((-Complex.I * (t / 2)) • X)).prod
    have h1' : (fun t : ℂ ↦ f1 t - (1 + (-Complex.I * (t / 2)) • H.sum)) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 2 := by
      refine h1.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only [f1]
      have hdiv : (2 : ℂ)⁻¹ * t = t / 2 := by ring
      rw [hdiv]
    have h2' : (fun t : ℂ ↦ f2 t - (1 + (-Complex.I * (t / 2)) • H.sum)) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 2 := by
      refine h2.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only [f2]
      have hdiv : (2 : ℂ)⁻¹ * t = t / 2 := by ring
      rw [hdiv, hsum_rev]
    have hlin : (fun t : ℂ ↦ (-Complex.I * (t / 2)) • H.sum) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 1 := by
      refine IsBigO.of_bound (‖H.sum‖ / 2) (Eventually.of_forall fun t ↦ ?_)
      simp only [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
        Complex.norm_ofNat, pow_one, Real.norm_of_nonneg (norm_nonneg t)]
      ring_nf; exact le_rfl
    have hf2_sub1 : (fun t : ℂ ↦ f2 t - 1) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 := by
      have h2_1 := isBigO_of_isBigO_pow_ge (by omega : 1 ≤ 2) h2'
      refine (h2_1.add hlin).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only; abel
    have hf2_bdd : f2 =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 := by
      have hconst : (fun _ : ℂ ↦ (1 : A)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 :=
        IsBigO.of_bound ‖(1 : A)‖ (Eventually.of_forall fun t ↦ by simp)
      refine ((isBigO_of_isBigO_pow_ge (by omega : 0 ≤ 1) hf2_sub1).add hconst).congr'
        (Eventually.of_forall fun t ↦ by dsimp only; abel) EventuallyEq.rfl
    have hm1 : (fun t : ℂ ↦ (f1 t - (1 + (-Complex.I * (t / 2)) • H.sum)) * f2 t) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 2 := by simpa using isBigO_mul_right_of_isBigO h1' hf2_bdd
    have hm2 : (fun t : ℂ ↦ ((-Complex.I * (t / 2)) • H.sum) * (f2 t - 1)) =O[𝓝 (0 : ℂ)]
        fun t : ℂ ↦ ‖t‖ ^ 2 := by simpa using isBigO_mul_right_of_isBigO hlin hf2_sub1
    have hlin_prod : (fun t : ℂ ↦ suzukiSecondOrder H t - (1 + (-Complex.I * t) • H.sum))
        =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 2 := by
      refine ((hm1.add h2').add hm2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only
      have hhalf : (-Complex.I * (t / 2)) • H.sum + (-Complex.I * (t / 2)) • H.sum =
          (-Complex.I * t) • H.sum := by
        rw [← add_smul]; congr 1; ring
      unfold suzukiSecondOrder
      change (f1 t - (1 + (-Complex.I * (t / 2)) • H.sum)) * f2 t +
          (f2 t - (1 + (-Complex.I * (t / 2)) • H.sum)) +
          ((-Complex.I * (t / 2)) • H.sum) * (f2 t - 1) =
          f1 t * f2 t - (1 + (-Complex.I * t) • H.sum)
      rw [← hhalf]
      noncomm_ring
    refine (hlin_prod.sub (isBigO_exp_neg_I_sub_linear H.sum)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; abel) EventuallyEq.rfl
  exact symmetric_order_boost (m := 1) le_rfl (suzukiSecondOrder_analyticAt H 0)
    (suzukiSecondOrder_mul_neg H) hO2

private lemma suzuki_composition_order_step {S : ℂ → A} {X : A} {m : ℕ}
    (hm : 2 ≤ m) (hS : AnalyticAt ℂ S 0)
    (hO : (fun t : ℂ ↦ S t - NormedSpace.exp ((-Complex.I * t) • X)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ m)
    (cs : List ℂ) (hsum1 : cs.sum = 1) (hsum0 : (cs.map (· ^ m)).sum = 0) :
    (fun t : ℂ ↦ (cs.map fun c ↦ S (c * t)).prod - NormedSpace.exp ((-Complex.I * t) • X))
      =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
  set R : ℂ → A := fun t ↦ S t - NormedSpace.exp ((-Complex.I * t) • X)
  have hR_an : AnalyticAt ℂ R 0 := hS.sub (analyticAt_exp_neg_I_mul X 0)
  rcases analyticAt_leading_term_of_isBigO hR_an hO with ⟨B, hB⟩
  have hgen : ∀ L : List ℂ,
      (fun t : ℂ ↦ (L.map fun c ↦ S (c * t)).prod -
        (NormedSpace.exp ((-Complex.I * (L.sum * t)) • X) +
          (L.map (· ^ m)).sum • (t ^ m • B)))
        =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
    intro L
    induction L with
    | nil =>
      have : (fun t : ℂ ↦ (([] : List ℂ).map fun c ↦ S (c * t)).prod -
          (NormedSpace.exp ((-Complex.I * (([] : List ℂ).sum * t)) • X) +
            (([] : List ℂ).map (· ^ m)).sum • (t ^ m • B))) = fun _ ↦ 0 := by
        ext t; simp
      rw [this]
      exact isBigO_zero _ _
    | cons c L ih =>
      set E_c : ℂ → A := fun t ↦ NormedSpace.exp ((-Complex.I * (c * t)) • X)
      set E_L : ℂ → A := fun t ↦ NormedSpace.exp ((-Complex.I * (L.sum * t)) • X)
      set P_L : ℂ → A := fun t ↦ (L.map fun a ↦ S (a * t)).prod
      set σ : ℂ := (L.map (· ^ m)).sum
      have hEc_mul_EL : ∀ t : ℂ, E_c t * E_L t =
          NormedSpace.exp ((-Complex.I * ((c + L.sum) * t)) • X) := by
        intro t
        have hcomm : Commute ((-Complex.I * (c * t)) • X) ((-Complex.I * (L.sum * t)) • X) :=
          ((Commute.refl X).smul_left _).smul_right _
        rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
        congr 2; ring
      have hRc : (fun t : ℂ ↦ R (c * t) - (c ^ m) • (t ^ m • B)) =O[𝓝 (0 : ℂ)]
          fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
        have h := isBigO_comp_mul_const hB c
        refine h.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
        dsimp only
        rw [mul_pow, mul_smul]
      have hRc_m : (fun t : ℂ ↦ R (c * t)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m :=
        isBigO_comp_mul_const hO c
      have hEc1 : (fun t : ℂ ↦ E_c t - 1) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 :=
        isBigO_comp_mul_const (isBigO_exp_neg_I_sub_one X) c
      have hEL1 : (fun t : ℂ ↦ E_L t - 1) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 :=
        isBigO_comp_mul_const (isBigO_exp_neg_I_sub_one X) L.sum
      have hEc_bdd : E_c =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 := by
        have hconst : (fun _ : ℂ ↦ (1 : A)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 0 :=
          IsBigO.of_bound ‖(1 : A)‖ (Eventually.of_forall fun t ↦ by simp)
        refine ((isBigO_of_isBigO_pow_ge (by omega : 0 ≤ 1) hEc1).add hconst).congr'
          (Eventually.of_forall fun t ↦ by dsimp only; abel) EventuallyEq.rfl
      have hσB : (fun t : ℂ ↦ σ • (t ^ m • B)) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m := by
        refine IsBigO.of_bound (‖σ‖ * ‖B‖) (Eventually.of_forall fun t ↦ ?_)
        simp only [norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) m)]
        ring_nf; exact le_rfl
      have hPL_sub_EL : (fun t : ℂ ↦ P_L t - E_L t) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ m := by
        have ih_m := isBigO_of_isBigO_pow_ge (by omega : m ≤ m + 1) ih
        refine (ih_m.add hσB).congr'
          (Eventually.of_forall fun t ↦ by dsimp only [P_L, E_L, σ]; abel) EventuallyEq.rfl
      have hPL_sub_1 : (fun t : ℂ ↦ P_L t - 1) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ ‖t‖ ^ 1 := by
        have h1 := isBigO_of_isBigO_pow_ge (by omega : 1 ≤ m) hPL_sub_EL
        refine (h1.add hEL1).congr' (Eventually.of_forall fun t ↦ by dsimp only; abel)
          EventuallyEq.rfl
      have ht1 : (fun t : ℂ ↦ E_c t * (P_L t - (E_L t + σ • (t ^ m • B)))) =O[𝓝 (0 : ℂ)]
          fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
        have hm := isBigO_mul_right_of_isBigO hEc_bdd ih
        simpa [P_L, E_L, σ] using hm
      have ht2 : (fun t : ℂ ↦ (E_c t - 1) * (σ • (t ^ m • B))) =O[𝓝 (0 : ℂ)]
          fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
        simpa [add_comm] using isBigO_mul_right_of_isBigO hEc1 hσB
      have ht3 : (fun t : ℂ ↦ R (c * t) * (P_L t - 1)) =O[𝓝 (0 : ℂ)]
          fun t : ℂ ↦ ‖t‖ ^ (m + 1) := by
        simpa using isBigO_mul_right_of_isBigO hRc_m hPL_sub_1
      refine (((ht1.add ht2).add hRc).add ht3).congr'
        (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only
      simp only [List.map_cons, List.prod_cons, List.sum_cons, add_smul]
      rw [← hEc_mul_EL t]
      have hSc : S (c * t) = E_c t + R (c * t) := by dsimp [E_c, R]; abel
      rw [hSc]
      dsimp only [P_L, E_L, E_c, σ]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_sub]
      abel
  refine (hgen cs).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hsum1, hsum0, one_mul, zero_smul, add_zero]

/-- Full recursive Suzuki order theorem: for every `χ ≥ 1`, the `2χ`-order symmetric
Lie–Trotter–Suzuki formula satisfies `S_{2χ}(t) = exp(-i H t) + O(t^(2χ + 1))` as `t → 0`
(`main.tex:234-245`). -/
theorem suzukiFormula_sub_exp_isBigO (H : List A) {χ : ℕ} (hχ : 1 ≤ χ) :
    (fun t : ℂ ↦ suzukiFormula H χ t - NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ‖t‖ ^ (2 * χ + 1) := by
  induction χ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact suzukiSecondOrder_sub_exp_isBigO H
    | succ p =>
      have hprev := ih (by omega : 1 ≤ p + 1)
      set s : ℂ := (suzukiCoeff (p + 2) : ℂ)
      set cs : List ℂ := [s, s, 1 - 4 * s, s, s]
      have hsum1 : cs.sum = 1 := by simp [cs]; ring
      have hsum0 : (cs.map (· ^ (2 * (p + 1) + 1))).sum = 0 := by
        have hr := suzukiCoeff_moment_eq_zero (p := p + 2) (by omega)
        have hcast : ((4 * (suzukiCoeff (p + 2)) ^ (2 * (p + 2) - 1) +
            (1 - 4 * suzukiCoeff (p + 2)) ^ (2 * (p + 2) - 1) : ℝ) : ℂ) = 0 := by
          rw [hr, Complex.ofReal_zero]
        have hexp : 2 * (p + 2) - 1 = 2 * (p + 1) + 1 := by omega
        rw [hexp] at hcast
        push_cast at hcast
        simp only [cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linear_combination hcast
      have hstep := suzuki_composition_order_step (m := 2 * (p + 1) + 1) (by omega)
        (suzukiFormula_analyticAt H (p + 1) 0) hprev cs hsum1 hsum0
      have hOeven : (fun t : ℂ ↦ suzukiFormula H (p + 2) t -
          NormedSpace.exp ((-Complex.I * t) • H.sum)) =O[𝓝 (0 : ℂ)]
          fun t : ℂ ↦ ‖t‖ ^ (2 * (p + 2)) := by
        have hEq : ∀ t : ℂ, (cs.map fun c ↦ suzukiFormula H (p + 1) (c * t)).prod =
            suzukiFormula H (p + 2) t := by
          intro t
          rw [suzukiFormula_succ_succ]
          simp [cs, s, sq, mul_assoc]
        have heq_exp : 2 * (p + 1) + 1 + 1 = 2 * (p + 2) := by omega
        rw [heq_exp] at hstep
        exact hstep.congr' (Eventually.of_forall fun t ↦ by dsimp only; rw [hEq t]) EventuallyEq.rfl
      exact symmetric_order_boost (m := p + 2) (by omega)
        (suzukiFormula_analyticAt H (p + 2) 0) (suzukiFormula_mul_neg H (p + 2)) hOeven

/-- Effective logarithmic generator `h(v) = dslope (log ∘ F) 0 v` of a product formula `F`,
satisfying `exp(t • h(t / k)) = F(t / k)^k` for small `t / k`. -/
noncomputable def effectiveGenerator (F : ℂ → A) : ℂ → A :=
  dslope (fun τ ↦ NormedSpace.log (F τ)) 0

/-- Analytic generator representation of `F(t / k)^k`: for any product formula `F` analytic at `0`
with `F(0) = 1` and `F(τ) = exp(-i H τ) + O(τ^(q+1))` (`q ≥ 1`), `effectiveGenerator F` is
analytic at `0`, satisfies `h(v) = -i H + O(v^q)`, and realizes
`F(t / k)^k = exp(t • effectiveGenerator F (t / k))` for small `t / k`. -/
theorem effectiveGenerator_spec {F : ℂ → A} {X : A} {q : ℕ} (hq : 1 ≤ q)
    (hF_an : AnalyticAt ℂ F 0) (hF0 : F 0 = 1)
    (hFO : (fun τ : ℂ ↦ F τ - NormedSpace.exp ((-Complex.I * τ) • X)) =O[𝓝 (0 : ℂ)]
      fun τ : ℂ ↦ ‖τ‖ ^ (q + 1)) :
    AnalyticAt ℂ (effectiveGenerator F) 0 ∧
      effectiveGenerator F 0 = (-Complex.I) • X ∧
      ((fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X) =O[𝓝 (0 : ℂ)]
        fun v : ℂ ↦ ‖v‖ ^ q) ∧
      ∃ δ > 0, ∀ (t : ℂ) (k : ℕ), 1 ≤ k → ‖t‖ / (k : ℝ) < δ →
        F (t / k) ^ k = NormedSpace.exp (t • effectiveGenerator F (t / k)) := by
  set Ω : ℂ → A := fun τ ↦ NormedSpace.log (F τ)
  have hΩ_an : AnalyticAt ℂ Ω 0 := by
    have hlog : AnalyticAt ℂ (NormedSpace.log : A → A) (F 0) := by
      rw [hF0]
      exact NormedSpace.analyticAt_log_one ℂ A
    exact hlog.comp hF_an
  have hΩ0 : Ω 0 = 0 := by simp [Ω, hF0, NormedSpace.log_one]
  have hh_an : AnalyticAt ℂ (effectiveGenerator F) 0 := hΩ_an.dslope 0
  have hF_tend : Tendsto F (𝓝 0) (𝓝 1) := by
    simpa [hF0] using hF_an.continuousAt.tendsto
  have hexp_tend : Tendsto (fun τ : ℂ ↦ NormedSpace.exp ((-Complex.I * τ) • X)) (𝓝 0) (𝓝 1) := by
    simpa using (analyticAt_exp_neg_I_mul X 0).continuousAt.tendsto
  have hlin_tend : Tendsto (fun τ : ℂ ↦ (-Complex.I * τ) • X) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℂ ↦ (-Complex.I * τ) • X) := by fun_prop
    simpa using hc.tendsto 0
  have hΩ_diff : (fun τ : ℂ ↦ Ω τ - (-Complex.I * τ) • X) =O[𝓝 (0 : ℂ)]
      fun τ : ℂ ↦ ‖τ‖ ^ (q + 1) := by
    have hlog_lip : ∃ L : ℝ, ∀ᶠ τ in 𝓝 (0 : ℂ),
        ‖NormedSpace.log (F τ) - NormedSpace.log (NormedSpace.exp ((-Complex.I * τ) • X))‖ ≤
          L * ‖F τ - NormedSpace.exp ((-Complex.I * τ) • X)‖ := by
      have hcd : ContDiffAt ℂ 1 (NormedSpace.log : A → A) 1 :=
        (NormedSpace.analyticAt_log_one ℂ A).contDiffAt
      rcases hcd.exists_lipschitzOnWith with ⟨K, s, hs, hK⟩
      refine ⟨(K : ℝ), ?_⟩
      filter_upwards [hF_tend.eventually hs, hexp_tend.eventually hs] with τ h1 h2
      have hdist := hK.dist_le_mul (F τ) h1 (NormedSpace.exp ((-Complex.I * τ) • X)) h2
      simpa only [dist_eq_norm] using hdist
    rcases hlog_lip with ⟨L, hL⟩
    have hlog_exp : ∀ᶠ τ in 𝓝 (0 : ℂ),
        NormedSpace.log (NormedSpace.exp ((-Complex.I * τ) • X)) = (-Complex.I * τ) • X :=
      hlin_tend.eventually (NormedSpace.eventually_log_exp A)
    have h1 : (fun τ : ℂ ↦ Ω τ - (-Complex.I * τ) • X) =O[𝓝 (0 : ℂ)]
        fun τ : ℂ ↦ F τ - NormedSpace.exp ((-Complex.I * τ) • X) := by
      refine IsBigO.of_bound L ?_
      filter_upwards [hL, hlog_exp] with τ hτ hle
      dsimp only [Ω]
      rwa [hle] at hτ
    exact h1.trans hFO
  have hhO : (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X) =O[𝓝 (0 : ℂ)]
      fun v : ℂ ↦ ‖v‖ ^ q := by
    have hne : (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X) =O[𝓝[≠] (0 : ℂ)]
        fun v : ℂ ↦ ‖v‖ ^ q := by
      rw [isBigO_iff] at hΩ_diff ⊢
      rcases hΩ_diff with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with v hv hv0
      have hv0' : v ≠ 0 := hv0
      rw [effectiveGenerator, dslope_of_ne _ hv0', slope_def_module, sub_zero]
      have hF0_log : NormedSpace.log (F 0) = 0 := hΩ0
      rw [hF0_log, sub_zero]
      have hrewrite : v⁻¹ • Ω v - (-Complex.I) • X = v⁻¹ • (Ω v - (-Complex.I * v) • X) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp [hv0']
      change ‖v⁻¹ • Ω v - (-Complex.I) • X‖ ≤ C * ‖‖v‖ ^ q‖
      rw [hrewrite, norm_smul, norm_inv]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      rw [Real.norm_of_nonneg (pow_nonneg (le_of_lt hv_pos) _)] at hv ⊢
      rw [pow_succ'] at hv
      have hmul := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (le_of_lt hv_pos))
      have hcancel : ‖v‖⁻¹ * (C * (‖v‖ * ‖v‖ ^ q)) = C * ‖v‖ ^ q := by
        field_simp [ne_of_gt hv_pos]
      linarith
    have hcont : ContinuousAt (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X) 0 :=
      hh_an.continuousAt.sub continuousAt_const
    have hpow0 : Tendsto (fun v : ℂ ↦ ‖v‖ ^ q) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have hc : Continuous (fun v : ℂ ↦ ‖v‖ ^ q) := by fun_prop
      have ht := hc.tendsto 0
      simpa [zero_pow (by omega : q ≠ 0)] using ht
    have h0_eq : effectiveGenerator F 0 - (-Complex.I) • X = 0 := by
      have htend0 : Tendsto (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X)
          (𝓝[≠] 0) (𝓝 0) :=
        hne.trans_tendsto (hpow0.mono_left nhdsWithin_le_nhds)
      have htend_val : Tendsto (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X)
          (𝓝[≠] 0) (𝓝 (effectiveGenerator F 0 - (-Complex.I) • X)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique htend_val htend0
    rw [isBigO_iff] at hne ⊢
    rcases hne with ⟨C, hC⟩
    refine ⟨max C 0, ?_⟩
    rw [eventually_nhdsWithin_iff] at hC
    filter_upwards [hC] with v hv
    by_cases hv0 : v = 0
    · subst hv0
      rw [h0_eq, norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    · exact le_trans (hv hv0) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hh0 : effectiveGenerator F 0 = (-Complex.I) • X := by
    have hcont : ContinuousAt (fun v : ℂ ↦ effectiveGenerator F v - (-Complex.I) • X) 0 :=
      hh_an.continuousAt.sub continuousAt_const
    have hpow0 : Tendsto (fun v : ℂ ↦ ‖v‖ ^ q) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have hc : Continuous (fun v : ℂ ↦ ‖v‖ ^ q) := by fun_prop
      have ht := hc.tendsto 0
      simpa [zero_pow (by omega : q ≠ 0)] using ht
    exact sub_eq_zero.mp (tendsto_nhds_unique hcont.tendsto (hhO.trans_tendsto hpow0))
  have hexp_log : ∀ᶠ τ in 𝓝 (0 : ℂ), NormedSpace.exp (Ω τ) = F τ :=
    hF_tend.eventually (NormedSpace.eventually_exp_log A)
  rw [Metric.eventually_nhds_iff] at hexp_log
  rcases hexp_log with ⟨δ, hδ, hball⟩
  refine ⟨hh_an, hh0, hhO, δ, hδ, fun t k hk htk ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp [hF0]
  · have htk_ne : t / (k : ℂ) ≠ 0 := div_ne_zero ht0 (Nat.cast_ne_zero.mpr (by omega))
    have hdist : dist (t / (k : ℂ)) 0 < δ := by
      rw [dist_zero_right, norm_div, Complex.norm_natCast]
      exact htk
    have hinv : NormedSpace.exp (Ω (t / k)) = F (t / k) := hball hdist
    have hsmul : t • effectiveGenerator F (t / k) = k • Ω (t / k) := by
      rw [effectiveGenerator, dslope_of_ne _ htk_ne, slope_def_module, sub_zero]
      have hF0_log : NormedSpace.log (F 0) = 0 := hΩ0
      rw [hF0_log, sub_zero]
      change t • ((t / (k : ℂ))⁻¹ • Ω (t / k)) = k • Ω (t / k)
      rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
      congr 1
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht0, hk0]
    rw [hsmul, NormedSpace.exp_nsmul, hinv]

/-- Time-reversal symmetry `F(τ) * F(-τ) = 1` makes `effectiveGenerator F` even near `0`. -/
theorem effectiveGenerator_even_eventually {F : ℂ → A}
    (hF_an : AnalyticAt ℂ F 0) (hF0 : F 0 = 1) (hsym : ∀ τ : ℂ, F τ * F (-τ) = 1) :
    ∀ᶠ v in 𝓝 (0 : ℂ), effectiveGenerator F (-v) = effectiveGenerator F v := by
  set Ω : ℂ → A := fun τ ↦ NormedSpace.log (F τ)
  have hF_tend : Tendsto F (𝓝 0) (𝓝 1) := by simpa [hF0] using hF_an.continuousAt.tendsto
  have hΩ_an : AnalyticAt ℂ Ω 0 := by
    have hlog : AnalyticAt ℂ (NormedSpace.log : A → A) (F 0) := by
      rw [hF0]; exact NormedSpace.analyticAt_log_one ℂ A
    exact hlog.comp hF_an
  have hΩ0 : Ω 0 = 0 := by simp [Ω, hF0, NormedSpace.log_one]
  have hΩ_tend : Tendsto (fun τ : ℂ ↦ -Ω τ) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℂ ↦ -Ω τ) 0 := hΩ_an.continuousAt.neg
    have ht := hc.tendsto
    rwa [hΩ0, neg_zero] at ht
  have h1 : ∀ᶠ τ in 𝓝 (0 : ℂ), NormedSpace.exp (Ω τ) = F τ :=
    hF_tend.eventually (NormedSpace.eventually_exp_log A)
  have h2 : ∀ᶠ τ in 𝓝 (0 : ℂ), NormedSpace.log (NormedSpace.exp (-Ω τ)) = -Ω τ :=
    hΩ_tend.eventually (NormedSpace.eventually_log_exp A)
  filter_upwards [h1, h2] with v hv1 hv2
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hFn : F (-v) = NormedSpace.exp (-Ω v) := by
      have hmul := hsym v
      rw [← hv1] at hmul
      have hleft : NormedSpace.exp (-Ω v) * NormedSpace.exp (Ω v) = 1 := by
        rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _))]
        simp
      calc
        F (-v) = 1 * F (-v) := (one_mul _).symm
        _ = (NormedSpace.exp (-Ω v) * NormedSpace.exp (Ω v)) * F (-v) := by rw [hleft]
        _ = NormedSpace.exp (-Ω v) * (NormedSpace.exp (Ω v) * F (-v)) := by rw [mul_assoc]
        _ = NormedSpace.exp (-Ω v) := by rw [hmul, mul_one]
    have hΩn : Ω (-v) = -Ω v := by
      change NormedSpace.log (F (-v)) = -Ω v
      rw [hFn, hv2]
    rw [effectiveGenerator, dslope_of_ne _ (neg_ne_zero.mpr hv0), dslope_of_ne _ hv0,
      slope_def_module, slope_def_module, sub_zero, sub_zero]
    have hF0_log : NormedSpace.log (F 0) = 0 := hΩ0
    rw [hF0_log, sub_zero, sub_zero]
    change (-v)⁻¹ • Ω (-v) = v⁻¹ • Ω v
    rw [hΩn, inv_neg, neg_smul_neg]

/-- Convergent `1/k`-power series expansion of a product formula `F(t/k)^k` for fixed `t ∈ ℂ`,
with `k`-independent coefficients vanishing below order `q` (and at all odd indices if `F` is
time-reversal symmetric). -/
theorem productFormula_pow_hasSum_series {F : ℂ → A} {X : A} {q : ℕ}
    (hq : 1 ≤ q) (hF_an : AnalyticAt ℂ F 0) (hF0 : F 0 = 1)
    (hFO : (fun τ : ℂ ↦ F τ - NormedSpace.exp ((-Complex.I * τ) • X)) =O[𝓝 (0 : ℂ)]
      fun τ : ℂ ↦ ‖τ‖ ^ (q + 1))
    (isSym : Bool) (hsym : isSym = true → ∀ τ : ℂ, F τ * F (-τ) = 1) (t : ℂ) :
    ∃ (E : ℕ → A) (r : ℝ), 0 < r ∧
      (∀ m < q, m ≠ 0 → E m = 0) ∧
      (isSym = true → ∀ m, Odd m → E m = 0) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • E m) (F (t / k) ^ k)) ∧
      E 0 = NormedSpace.exp ((-Complex.I * t) • X) := by
  rcases effectiveGenerator_spec hq hF_an hF0 hFO with
    ⟨hh_an, hh0, hhO, δ, hδ, hpow⟩
  set h := effectiveGenerator F
  set Ψ : ℂ → A := fun u ↦ NormedSpace.exp (t • h (t * u))
  have hΨ_an : AnalyticAt ℂ Ψ 0 := by
    have hexp : AnalyticAt ℂ (NormedSpace.exp : A → A) (t • h (t * 0)) :=
      NormedSpace.exp_analytic (t • h (t * 0))
    have hh_zero : AnalyticAt ℂ h (t * 0) := by simpa using hh_an
    have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ t • h (t * u)) 0 :=
      (analyticAt_const (v := t)).smul
        (hh_zero.comp (f := fun u : ℂ ↦ t * u) (analyticAt_const.mul analyticAt_id))
    exact hexp.comp (f := fun u : ℂ ↦ t • h (t * u)) hcomp
  rcases hΨ_an with ⟨p, r0, hr0⟩
  set E : ℕ → A := fun m ↦ p m (fun _ ↦ 1)
  have hE0 : E 0 = NormedSpace.exp ((-Complex.I * t) • X) := by
    have h0 := hr0.coeff_zero (fun _ ↦ (1 : ℂ))
    dsimp only [E, Ψ] at h0 ⊢
    rw [mul_zero, hh0, smul_smul, mul_comm] at h0; exact h0
  have hΨO : (fun u : ℂ ↦ Ψ u - NormedSpace.exp ((-Complex.I * t) • X)) =O[𝓝 (0 : ℂ)]
      fun u : ℂ ↦ ‖u‖ ^ q := by
    have hht : (fun u : ℂ ↦ t • h (t * u) - (-Complex.I * t) • X) =O[𝓝 (0 : ℂ)]
        fun u : ℂ ↦ ‖u‖ ^ q := by
      have h1 := isBigO_comp_mul_const hhO t
      refine (h1.const_smul_left t).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
      dsimp only [Pi.smul_apply]; rw [smul_sub, smul_smul]; congr 2; ring
    have hexp_lip : ∃ L : ℝ, ∀ᶠ u in 𝓝 (0 : ℂ),
        ‖NormedSpace.exp (t • h (t * u)) - NormedSpace.exp ((-Complex.I * t) • X)‖ ≤
          L * ‖t • h (t * u) - (-Complex.I * t) • X‖ := by
      have hcd : ContDiffAt ℂ 1 (NormedSpace.exp : A → A) ((-Complex.I * t) • X) :=
        (NormedSpace.exp_analytic ((-Complex.I * t) • X)).contDiffAt
      rcases hcd.exists_lipschitzOnWith with ⟨K, s, hs, hK⟩
      have htend : Tendsto (fun u : ℂ ↦ t • h (t * u)) (𝓝 0) (𝓝 ((-Complex.I * t) • X)) := by
        have hh_cont : ContinuousAt h (t * 0) := by simpa using hh_an.continuousAt
        have hc : ContinuousAt (fun u : ℂ ↦ t • h (t * u)) 0 :=
          continuousAt_const.smul (hh_cont.comp (continuous_const.mul continuous_id).continuousAt)
        simpa [hh0, smul_smul, mul_comm] using hc.tendsto
      refine ⟨(K : ℝ), ?_⟩
      filter_upwards [htend.eventually hs] with u hu
      have hdist := hK.dist_le_mul (t • h (t * u)) hu ((-Complex.I * t) • X) (mem_of_mem_nhds hs)
      simpa only [dist_eq_norm] using hdist
    rcases hexp_lip with ⟨L, hL⟩
    exact (IsBigO.of_bound L hL).trans hht
  have hvanish : ∀ m < q, m ≠ 0 → E m = 0 := by
    intro m hmq hm0
    set p' := p - constFormalMultilinearSeries ℂ ℂ (NormedSpace.exp ((-Complex.I * t) • X))
    have hp' : HasFPowerSeriesAt (fun u : ℂ ↦ Ψ u - NormedSpace.exp ((-Complex.I * t) • X)) p' 0 :=
      hr0.hasFPowerSeriesAt.sub
        (hasFPowerSeriesAt_const (c := NormedSpace.exp ((-Complex.I * t) • X)))
    have hz := hasFPowerSeriesAt_coeff_eq_zero_of_isBigO hp' hΨO m hmq
    have hconst0 : constFormalMultilinearSeries ℂ ℂ (NormedSpace.exp ((-Complex.I * t) • X)) m
        (fun _ ↦ 1) = 0 := by
      cases m with | zero => exact absurd rfl hm0 | succ m => simp [constFormalMultilinearSeries]
    change p m (fun _ ↦ 1) -
      constFormalMultilinearSeries ℂ ℂ (NormedSpace.exp ((-Complex.I * t) • X)) m (fun _ ↦ 1) = 0
      at hz
    rw [hconst0, sub_zero] at hz; exact hz
  have hodd : isSym = true → ∀ m, Odd m → E m = 0 := by
    intro hsome m hm_odd
    have heven_h := effectiveGenerator_even_eventually hF_an hF0 (hsym hsome)
    have heven_Ψ : ∀ᶠ u in 𝓝 (0 : ℂ), Ψ (-u) = Ψ u := by
      have htend : Tendsto (fun u : ℂ ↦ t * u) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun u : ℂ ↦ t * u) := continuous_const.mul continuous_id
        have ht := hc.tendsto 0; rwa [mul_zero] at ht
      filter_upwards [htend.eventually heven_h] with u hu
      dsimp only [Ψ, h]; rw [mul_neg, hu]
    have hp_neg : HasFPowerSeriesAt (fun u : ℂ ↦ Ψ (-u))
        (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0 := by
      have hr0' : HasFPowerSeriesAt Ψ p ((-ContinuousLinearMap.id ℂ ℂ) 0) := by
        simpa using hr0.hasFPowerSeriesAt
      exact hr0'.compContinuousLinearMap
    have hp_eq : HasFPowerSeriesAt Ψ
        (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0 :=
      hp_neg.congr heven_Ψ
    have huniq : p = p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ) :=
      hr0.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_eq
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ A ↦ q m (fun _ ↦ 1)) huniq
    have hneg_pow : (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) m (fun _ ↦ 1) =
        (-1 : ℂ) ^ m • E m := by
      simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, E]
      simp [Finset.prod_const]
    rw [hneg_pow, hm_odd.neg_one_pow, neg_one_smul] at hcoeff
    have h2 : (2 : ℂ) • E m = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hcoeff
    have := congrArg ((2 : ℂ)⁻¹ • ·) h2; simpa [smul_smul] using this
  have hr0_pos : (0 : ENNReal) < r0 := hr0.r_pos
  obtain ⟨r1, hr1_pos, hr1_lt⟩ : ∃ r1 : ℝ, 0 < r1 ∧ ENNReal.ofReal r1 < r0 := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr0_pos with ⟨r1, _, hr1_pos_e, hr1_lt⟩
    exact ⟨r1, ENNReal.ofReal_pos.mp hr1_pos_e, hr1_lt⟩
  set r : ℝ := min (r1 / 2) (δ / (‖t‖ + 1))
  have hr_pos : 0 < r := lt_min (half_pos hr1_pos) (div_pos hδ (by positivity))
  refine ⟨E, r, hr_pos, hvanish, hodd, ?_, ?_, hE0⟩
  · intro u hu
    have hu_lt : ENNReal.ofReal ‖u‖ < r0 :=
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr1_pos).mpr
        (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (by linarith)))) hr1_lt
    have hu_rad : ENNReal.ofReal ‖u‖ < p.radius := lt_of_lt_of_le hu_lt hr0.r_le
    have hsumm : Summable fun m : ℕ ↦ ‖p m (fun _ ↦ u)‖ :=
      p.summable_norm_apply (x := u) (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]; exact hu_rad)
    refine hsumm.congr fun m ↦ ?_
    have hsmul : p m (fun _ ↦ u) = u ^ m • E m := by simp [E, Finset.prod_const]
    rw [hsmul]
  · intro k hk hkr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have htk_lt : ‖t‖ / (k : ℝ) < δ := by
      have h1 : (k : ℝ)⁻¹ < δ / (‖t‖ + 1) := lt_of_lt_of_le hkr (min_le_right _ _)
      rw [div_eq_mul_inv]
      calc
        ‖t‖ * (k : ℝ)⁻¹ ≤ (‖t‖ + 1) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt hk_pos))
        _ < (‖t‖ + 1) * (δ / (‖t‖ + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hmem : ((k : ℂ)⁻¹) ∈ Metric.eball (0 : ℂ) r0 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_inv, Complex.norm_natCast]
      exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr1_pos).mpr
        (lt_of_lt_of_le hkr (le_trans (min_le_left _ _) (by linarith)))) hr1_lt
    have hsum := hr0.hasSum hmem
    have hval : Ψ ((k : ℂ)⁻¹) = F (t / k) ^ k := by
      dsimp [Ψ]; rw [← div_eq_mul_inv]; exact (hpow t k hk htk_lt).symm
    rw [zero_add, hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    have hsmul : p m (fun _ ↦ (k : ℂ)⁻¹) = ((k : ℂ) ^ m)⁻¹ • E m := by
      simp [E, Finset.prod_const]
    exact hsmul.symm

/-- Appendix A (`\label{Appendix:mpf_errors}`, `main.tex:590`) convergent `1/k` expansion for
`S₁(t/k)^k` with `k`-independent coefficients. -/
theorem lieTrotter_pow_hasSum_series (H : List A) (t : ℂ) :
    ∃ (E : ℕ → A) (r : ℝ), 0 < r ∧
      E 0 = NormedSpace.exp ((-Complex.I * t) • H.sum) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • E m) (lieTrotter H (t / k) ^ k)) := by
  rcases productFormula_pow_hasSum_series (q := 1) le_rfl (lieTrotter_analyticAt H 0)
      (lieTrotter_zero H) (lieTrotter_sub_exp_isBigO H) false (by simp) t with
    ⟨E, r, hr, _, _, hsumm, hhas, hE0⟩
  exact ⟨E, r, hr, hE0, hsumm, hhas⟩

/-- Appendix F (`\label{eqn:symmetric_pf_error}`, `main.tex:886`) convergent even-power `1/k^(2m)`
expansion for symmetric `S_{2χ}(t/k)^k` (`χ ≥ 1`) with `k`-independent coefficients vanishing
below order `2χ` and at all odd orders. -/
theorem suzukiFormula_pow_hasSum_series (H : List A) {χ : ℕ} (hχ : 1 ≤ χ) (t : ℂ) :
    ∃ (E : ℕ → A) (r : ℝ), 0 < r ∧
      E 0 = NormedSpace.exp ((-Complex.I * t) • H.sum) ∧
      (∀ m < 2 * χ, m ≠ 0 → E m = 0) ∧
      (∀ m, Odd m → E m = 0) ∧
      (∀ u : ℂ, ‖u‖ < r → Summable fun m ↦ ‖u ^ m • E m‖) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ)⁻¹ < r →
        HasSum (fun m : ℕ ↦ ((k : ℂ) ^ m)⁻¹ • E m) (suzukiFormula H χ (t / k) ^ k)) := by
  rcases productFormula_pow_hasSum_series (q := 2 * χ) (by omega)
      (suzukiFormula_analyticAt H χ 0) (suzukiFormula_zero H χ)
      (suzukiFormula_sub_exp_isBigO H hχ) true (fun _ ↦ suzukiFormula_mul_neg H χ) t with
    ⟨E, r, hr, hvan, hodd, hsumm, hhas, hE0⟩
  exact ⟨E, r, hr, hE0, hvan, hodd rfl, hsumm, hhas⟩

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- Telescoping power difference bound in a normed ring when both factors have norm `≤ 1`:
`‖U^k - V^k‖ ≤ k * ‖U - V‖` (`main.tex:252`). -/
theorem norm_pow_sub_pow_le_of_norm_le_one {U V : A}
    (h1 : ‖(1 : A)‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (k : ℕ) :
    ‖U ^ k - V ^ k‖ ≤ (k : ℝ) * ‖U - V‖ := by
  have hVk : ∀ m : ℕ, ‖V ^ m‖ ≤ 1 := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ j ihj =>
      rw [pow_succ]
      calc
        ‖V ^ j * V‖ ≤ ‖V ^ j‖ * ‖V‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ihj hV (norm_nonneg V) zero_le_one
        _ = 1 := one_mul 1
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : U ^ (k + 1) - V ^ (k + 1) = U * (U ^ k - V ^ k) + (U - V) * V ^ k := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    calc
      ‖U ^ (k + 1) - V ^ (k + 1)‖
          ≤ ‖U * (U ^ k - V ^ k)‖ + ‖(U - V) * V ^ k‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖U‖ * ‖U ^ k - V ^ k‖ + ‖U - V‖ * ‖V ^ k‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ((k : ℝ) * ‖U - V‖) + ‖U - V‖ * 1 :=
            add_le_add
              (mul_le_mul hU ih (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (hVk k) (norm_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

end BanachAlgebraTheory

section MatrixUnitarityAndBounds

open scoped Matrix.Norms.L2Operator
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable local instance instMatrixNormedAlgebraRat : NormedAlgebra ℚ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)

/-- If `A` is Hermitian and `t ∈ ℝ`, then `exp(-i t A)` is unitary. -/
theorem exp_neg_I_mul_mem_unitaryGroup {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) ∈ Matrix.unitaryGroup n ℂ := by
  have hstar : ((-Complex.I * (t : ℂ)) • A)ᴴ = -((-Complex.I * (t : ℂ)) • A) := by
    rw [Matrix.conjTranspose_smul, hA.eq, ← neg_smul]
    congr 1
    simp [Complex.conj_I]
  rw [Matrix.mem_unitaryGroup_iff]
  calc
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))ᴴ
        = NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
            NormedSpace.exp (((-Complex.I * (t : ℂ)) • A)ᴴ) := by
          rw [Matrix.exp_conjTranspose]
    _ = NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
          NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) := by
          rw [hstar]
    _ = NormedSpace.exp (((-Complex.I * (t : ℂ)) • A) + -((-Complex.I * (t : ℂ)) • A)) := by
          rw [NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _))]
    _ = 1 := by simp

private lemma list_prod_mem_unitaryGroup {L : List (Matrix n n ℂ)}
    (hL : ∀ U ∈ L, U ∈ Matrix.unitaryGroup n ℂ) : L.prod ∈ Matrix.unitaryGroup n ℂ := by
  induction L with
  | nil => exact (Matrix.unitaryGroup n ℂ).one_mem
  | cons U L ih =>
    rw [List.prod_cons]
    exact (Matrix.unitaryGroup n ℂ).mul_mem (hL U List.mem_cons_self)
      (ih fun V hV ↦ hL V (List.mem_cons_of_mem U hV))

/-- Every first-order Lie–Trotter operator `S₁(t)` for Hermitian `H_j` and real `t` is unitary. -/
theorem lieTrotter_mem_unitaryGroup {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) (t : ℝ) :
    lieTrotter H (t : ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  apply list_prod_mem_unitaryGroup
  intro U hU
  rcases List.mem_map.mp hU with ⟨A, hA, rfl⟩
  exact exp_neg_I_mul_mem_unitaryGroup (hH A hA) t

/-- Every second-order Suzuki operator `S₂(t)` for Hermitian `H_j` and real `t` is unitary. -/
theorem suzukiSecondOrder_mem_unitaryGroup {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) (t : ℝ) :
    suzukiSecondOrder H (t : ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  unfold suzukiSecondOrder
  have hcast : ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  refine (Matrix.unitaryGroup n ℂ).mul_mem ?_ ?_
  · apply list_prod_mem_unitaryGroup
    intro U hU
    rcases List.mem_map.mp hU with ⟨A, hA, rfl⟩
    exact exp_neg_I_mul_mem_unitaryGroup (hH A hA) (t / 2)
  · apply list_prod_mem_unitaryGroup
    intro U hU
    rcases List.mem_map.mp hU with ⟨A, hA, rfl⟩
    exact exp_neg_I_mul_mem_unitaryGroup (hH A (List.mem_reverse.mp hA)) (t / 2)

/-- Every `2χ`-order symmetric Suzuki operator `S_{2χ}(t)` for Hermitian `H_j` and real `t` is
unitary. -/
theorem suzukiFormula_mem_unitaryGroup {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) (χ : ℕ) (t : ℝ) :
    suzukiFormula H χ (t : ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  induction χ generalizing t with
  | zero => exact (Matrix.unitaryGroup n ℂ).one_mem
  | succ k ih =>
    cases k with
    | zero => exact suzukiSecondOrder_mem_unitaryGroup hH t
    | succ p =>
      rw [suzukiFormula_succ_succ]
      have hs1 : (suzukiCoeff (p + 2) : ℂ) * (t : ℂ) = ((suzukiCoeff (p + 2) * t : ℝ) : ℂ) := by
        push_cast; rfl
      have hs2 : (1 - 4 * (suzukiCoeff (p + 2) : ℂ)) * (t : ℂ) =
          (((1 - 4 * suzukiCoeff (p + 2)) * t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hs1, hs2]
      exact (Matrix.unitaryGroup n ℂ).mul_mem
        ((Matrix.unitaryGroup n ℂ).mul_mem
          ((Matrix.unitaryGroup n ℂ).pow_mem (ih (suzukiCoeff (p + 2) * t)) 2)
          (ih ((1 - 4 * suzukiCoeff (p + 2)) * t)))
        ((Matrix.unitaryGroup n ℂ).pow_mem (ih (suzukiCoeff (p + 2) * t)) 2)

/-- Any unitary matrix has spectral (`L²` operator) norm at most `1`. -/
theorem l2OpNorm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hU]
    exact h1
  nlinarith [norm_nonneg U]

/-- Triangle-inequality `k`-step Trotter error bound (`main.tex:250-252`): for any Hermitian
decomposition `H` and unitary
product formula `S`, `‖S(t/k)^k - exp(-i H t)‖ ≤ k * ‖S(t/k) - exp(-i H t / k)‖`. -/
theorem trotter_pow_sub_exp_norm_le {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) {S : ℂ → Matrix n n ℂ}
    (hS_unit : ∀ t : ℝ, S (t : ℂ) ∈ Matrix.unitaryGroup n ℂ) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ‖S ((t : ℂ) / k) ^ k - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum)‖ ≤
      (k : ℝ) * ‖S ((t : ℂ) / k) - NormedSpace.exp ((-Complex.I * ((t : ℂ) / k)) • H.sum)‖ := by
  have hsumH : H.sum.IsHermitian := by
    induction H with
    | nil => exact Matrix.isHermitian_zero
    | cons A L ih =>
      rw [List.sum_cons]
      exact (hH A List.mem_cons_self).add (ih fun B hB ↦ hH B (List.mem_cons_of_mem A hB))
  have hcast : (t : ℂ) / (k : ℂ) = ((t / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have hA : ‖S ((t : ℂ) / k)‖ ≤ 1 := by
    rw [hcast]
    exact l2OpNorm_le_one_of_mem_unitaryGroup (hS_unit (t / k))
  have hB : ‖NormedSpace.exp ((-Complex.I * ((t : ℂ) / k)) • H.sum)‖ ≤ 1 := by
    rw [hcast]
    exact l2OpNorm_le_one_of_mem_unitaryGroup (exp_neg_I_mul_mem_unitaryGroup hsumH (t / k))
  have hpowB : NormedSpace.exp ((-Complex.I * ((t : ℂ) / k)) • H.sum) ^ k =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum) := by
    rw [← NormedSpace.exp_nsmul]
    congr 1
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    field_simp [hk0]
  rw [← hpowB]
  exact norm_pow_sub_pow_le_of_norm_le_one h1 hA hB k

/-- Multi-step Trotter error bound (`\label{eqn:product_formula_approx}`, `main.tex:250`) for `S₁`:
`‖S₁(t/k)^k - exp(-i H t)‖ ≤ C * |t| * (|t| / k)` whenever `|t| / k < δ`. -/
theorem lieTrotter_pow_sub_exp_bound {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ (t : ℝ) (k : ℕ), 1 ≤ k → |t| / (k : ℝ) < δ →
      ‖lieTrotter H ((t : ℂ) / k) ^ k - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum)‖ ≤
        C * |t| * (|t| / (k : ℝ)) := by
  have hO := lieTrotter_sub_exp_isBigO H
  rw [isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  refine ⟨max C 0, le_max_right _ _, δ, hδ, fun t k hk htk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdist : dist ((t : ℂ) / k) 0 < δ := by
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact htk
  have hlocal := hball hdist
  have hnorm_tk : ‖(t : ℂ) / k‖ = |t| / (k : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [hnorm_tk, Real.norm_of_nonneg (sq_nonneg _)] at hlocal
  have hstep := trotter_pow_sub_exp_norm_le hH (lieTrotter_mem_unitaryGroup hH) t hk
  calc
    ‖lieTrotter H ((t : ℂ) / k) ^ k - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum)‖
        ≤ (k : ℝ) * ‖lieTrotter H ((t : ℂ) / k) -
            NormedSpace.exp ((-Complex.I * ((t : ℂ) / k)) • H.sum)‖ := hstep
    _ ≤ (k : ℝ) * (max C 0 * (|t| / (k : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hk_pos)
          exact le_trans hlocal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    _ = max C 0 * |t| * (|t| / (k : ℝ)) := by
          have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          field_simp [hk0]

/-- Multi-step Trotter error bound (`\label{eqn:product_formula_approx}`, `main.tex:250`) for
`S_{2χ}` (`χ ≥ 1`): `‖S_{2χ}(t/k)^k - exp(-i H t)‖ ≤ C * |t| * (|t| / k)^(2χ)` if `|t| / k < δ`. -/
theorem suzukiFormula_pow_sub_exp_bound {H : List (Matrix n n ℂ)}
    (hH : ∀ A ∈ H, A.IsHermitian) {χ : ℕ} (hχ : 1 ≤ χ) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ (t : ℝ) (k : ℕ), 1 ≤ k → |t| / (k : ℝ) < δ →
      ‖suzukiFormula H χ ((t : ℂ) / k) ^ k - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum)‖ ≤
        C * |t| * (|t| / (k : ℝ)) ^ (2 * χ) := by
  have hO := suzukiFormula_sub_exp_isBigO H hχ
  rw [isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  refine ⟨max C 0, le_max_right _ _, δ, hδ, fun t k hk htk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdist : dist ((t : ℂ) / k) 0 < δ := by
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact htk
  have hlocal := hball hdist
  have hnorm_tk : ‖(t : ℂ) / k‖ = |t| / (k : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [hnorm_tk, Real.norm_of_nonneg (pow_nonneg (div_nonneg (abs_nonneg t) (le_of_lt hk_pos)) _)]
    at hlocal
  have hstep := trotter_pow_sub_exp_norm_le hH (suzukiFormula_mem_unitaryGroup hH χ) t hk
  calc
    ‖suzukiFormula H χ ((t : ℂ) / k) ^ k - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.sum)‖
        ≤ (k : ℝ) * ‖suzukiFormula H χ ((t : ℂ) / k) -
            NormedSpace.exp ((-Complex.I * ((t : ℂ) / k)) • H.sum)‖ := hstep
    _ ≤ (k : ℝ) * (max C 0 * (|t| / (k : ℝ)) ^ (2 * χ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hk_pos)
          exact le_trans hlocal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg (div_nonneg (abs_nonneg t) (le_of_lt hk_pos)) _))
    _ = max C 0 * |t| * (|t| / (k : ℝ)) ^ (2 * χ) := by
          have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          rw [pow_succ']
          field_simp [hk0]

end MatrixUnitarityAndBounds

end Papers.arxiv_2207_11268
