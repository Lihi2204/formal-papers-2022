module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v2,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Real Trigonometric Harmonic Basis, Differentiation Matrix, and Harmonic Balance Equivalence

Formalizes the finite-dimensional real Fourier truncation framework and classical harmonic balance
algebraic system (Eqs. (1)–(4) of `arXiv:2203.02990v2`):

1. **Real trigonometric modes (`trigMode`)**: the `(2N + 1)`-element basis
   `{1, cos(ωt), sin(ωt), ..., cos(Nωt), sin(Nωt)}`, with periodicity, continuity, and analytic
   differentiation formulas.
2. **Truncated Fourier evaluation (`fourierSeriesEval`)**: `E`-valued finite
   trigonometric expansions `x̂₀ + ∑_{n=1}^N (cos(nωt) • x̂_{2n-1} + sin(nωt) • x̂_{2n})`,
   matching Eq. (2), together with linearity, periodicity, and continuity.
3. **Harmonic differentiation matrix (`harmonicDerivMatrix`, `harmonicBlockJ`, `matrixVecAct`)**:
   block-diagonal skew-symmetric matrix `A = diag(0, J₁, ..., J_N)` with `J_n = [[0, n], [-n, 0]]`,
   its action on `E`-valued coefficient vectors, and exact term-by-term analytic differentiation
   (`hasDerivAt_fourierSeriesEval`, `hasDerivAt_fourierSeriesEval_sum_Icc`), matching Eq. (3).
4. **Continuous Euler--Fourier orthogonality and uniqueness**: exact evaluation of
   `FourierSeries.realFourierCosCoeff` and `FourierSeries.realFourierSinCoeff` on `trigMode` and
   `fourierSeriesEval` over one period `2π / ω`, exact agreement with
   `FourierSeries.realFourierPartialSum` (`fourierSeriesEval_eq_realFourierPartialSum`), and
   coefficient uniqueness (`fourierSeriesEval_eq_zero_iff`).
5. **Harmonic balance equivalence (`IsHBAlgebraicSol`)**: equivalence between the
   algebraic system `ω • A x̂ = f̂(x̂)` (Eq. (4)) and
   `HarmonicBalance.IsNonautPeriodicODESol (2π / ω) f (fourierSeriesEval ω xHat)` whenever the
   vector field `f` closes inside the truncation order `N`
   (`isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed`).

## Main declarations

* `HarmonicBalance.trigMode`, `HarmonicBalance.trigMode_def`, `HarmonicBalance.trigMode_apply`,
  `HarmonicBalance.trigMode_zero`, `HarmonicBalance.trigMode_two_mul_sub_one`,
  `HarmonicBalance.trigMode_two_mul`, `HarmonicBalance.trigMode_periodic`,
  `HarmonicBalance.continuous_trigMode`, `HarmonicBalance.hasDerivAt_trigMode`.
* `HarmonicBalance.fourierSeriesEval`, `HarmonicBalance.fourierSeriesEval_def`,
  `HarmonicBalance.fourierSeriesEval_apply`, `HarmonicBalance.fourierSeriesEval_eq_sum_Icc`,
  `HarmonicBalance.fourierSeriesEval_periodic`, `HarmonicBalance.fourierSeriesEval_add`,
  `HarmonicBalance.fourierSeriesEval_smul`, `HarmonicBalance.continuous_fourierSeriesEval`.
* `HarmonicBalance.matrixVecAct`, `HarmonicBalance.harmonicBlockJ`,
  `HarmonicBalance.harmonicDerivMatrix`, `HarmonicBalance.harmonicDerivMatrix_block_apply`,
  `HarmonicBalance.harmonicDerivMatrix_transpose`, `HarmonicBalance.hasDerivAt_fourierSeriesEval`,
  `HarmonicBalance.hasDerivAt_fourierSeriesEval_sum_Icc`.
* `HarmonicBalance.realFourierCosCoeff_trigMode`, `HarmonicBalance.realFourierSinCoeff_trigMode`,
  `HarmonicBalance.realFourierCosCoeff_fourierSeriesEval_zero`,
  `HarmonicBalance.realFourierCosCoeff_fourierSeriesEval_pos`,
  `HarmonicBalance.realFourierSinCoeff_fourierSeriesEval_pos`,
  `HarmonicBalance.realFourierPartialSum_fourierSeriesEval_of_le`,
  `HarmonicBalance.fourierSeriesEval_eq_realFourierPartialSum`,
  `HarmonicBalance.fourierSeriesEval_eq_zero_iff`.
* `HarmonicBalance.IsNonautPeriodicODESol`, `HarmonicBalance.isNonautPeriodicODESol_def`,
  `HarmonicBalance.isNonautPeriodicODESol_iff`,
  `HarmonicBalance.IsNonautPeriodicODESol.continuous`,
  `HarmonicBalance.IsHBAlgebraicSol`, `HarmonicBalance.isHBAlgebraicSol_def`,
  `HarmonicBalance.isHBAlgebraicSol_iff`,
  `HarmonicBalance.isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed`.

## Source correspondence

In `arXiv:2203.02990v2`, Section 2.2:
* Eq. (1): nonautonomous ODE carrier via `HarmonicBalance.IsNonautPeriodicODESol`.
* Eq. (2): `trigMode`, `fourierSeriesEval`, `fourierSeriesEval_eq_sum_Icc`.
* Eq. (3): `hasDerivAt_fourierSeriesEval_sum_Icc`.
* Eq. (4): `harmonicBlockJ`, `harmonicDerivMatrix`, `IsHBAlgebraicSol`,
  `isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_02990.HarmonicBalance

private lemma hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun s ↦ c * s) c t :=
  ((hasDerivAt_const t c).mul (hasDerivAt_id' t)).congr_deriv (by ring)

/-! ### 1. Real Trigonometric Modes -/

section TrigMode

/-- The `j`-th real trigonometric mode at angular frequency `ω` and truncation order `N`:
index `0` is `1`, odd index `2n - 1` (`1 ≤ n ≤ N`) is `cos (n * ω * t)`, and even index `2n`
(`1 ≤ n ≤ N`) is `sin (n * ω * t)`. -/
noncomputable def trigMode (ω : ℝ) (N : ℕ) (t : ℝ) (j : Fin (2 * N + 1)) : ℝ :=
  if j.val = 0 then 1
  else if j.val % 2 = 1 then Real.cos (((j.val + 1) / 2 : ℕ) * ω * t)
  else Real.sin ((j.val / 2 : ℕ) * ω * t)

/-- Defining formula for `HarmonicBalance.trigMode`. -/
theorem trigMode_def (ω : ℝ) (N : ℕ) (t : ℝ) :
    trigMode ω N t = fun j ↦
      if j.val = 0 then 1
      else if j.val % 2 = 1 then Real.cos (((j.val + 1) / 2 : ℕ) * ω * t)
      else Real.sin ((j.val / 2 : ℕ) * ω * t) := rfl

/-- Evaluation formula for `HarmonicBalance.trigMode`. -/
@[simp, grind =]
theorem trigMode_apply (ω : ℝ) (N : ℕ) (t : ℝ) (j : Fin (2 * N + 1)) :
    trigMode ω N t j =
      if j.val = 0 then 1
      else if j.val % 2 = 1 then Real.cos (((j.val + 1) / 2 : ℕ) * ω * t)
      else Real.sin ((j.val / 2 : ℕ) * ω * t) := rfl

/-- The `0`-th trigonometric mode is identically `1`. -/
@[simp 1100, grind =]
theorem trigMode_zero (ω : ℝ) (N : ℕ) (t : ℝ) : trigMode ω N t 0 = 1 := by
  simp

/-- Odd trigonometric mode `2n - 1` (`1 ≤ n ≤ N`) evaluates to `cos (n * ω * t)`. -/
theorem trigMode_two_mul_sub_one (ω : ℝ) {N : ℕ} (t : ℝ) {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) :
    trigMode ω N t ⟨2 * n - 1, by omega⟩ = Real.cos (n * ω * t) := by
  have h : 2 * n - 1 ≠ 0 ∧ (2 * n - 1) % 2 = 1 ∧ (2 * n - 1 + 1) / 2 = n := by omega
  simp only [trigMode_apply, h.1, h.2.1, h.2.2, ↓reduceIte]

/-- Even positive trigonometric mode `2n` (`1 ≤ n ≤ N`) evaluates to `sin (n * ω * t)`. -/
theorem trigMode_two_mul (ω : ℝ) {N : ℕ} (t : ℝ) {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) :
    trigMode ω N t ⟨2 * n, by omega⟩ = Real.sin (n * ω * t) := by
  have h : 2 * n ≠ 0 ∧ (2 * n) % 2 ≠ 1 ∧ (2 * n) / 2 = n := by omega
  simp only [trigMode_apply, h.1, h.2.1, h.2.2, ↓reduceIte]

/-- Every trigonometric mode is periodic with period `2 * π / ω` whenever `ω ≠ 0`. -/
theorem trigMode_periodic {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (j : Fin (2 * N + 1)) :
    Function.Periodic (fun t ↦ trigMode ω N t j) (2 * Real.pi / ω) := fun t ↦ by
  simp only [trigMode_apply]
  split_ifs with h0 hmod
  · rfl
  · have harg : (((j.val + 1) / 2 : ℕ) : ℝ) * ω * (t + 2 * Real.pi / ω) =
        (((j.val + 1) / 2 : ℕ) : ℝ) * ω * t + ((j.val + 1) / 2 : ℕ) * (2 * Real.pi) := by
      field_simp [hω]
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · have harg : ((j.val / 2 : ℕ) : ℝ) * ω * (t + 2 * Real.pi / ω) =
        ((j.val / 2 : ℕ) : ℝ) * ω * t + (j.val / 2 : ℕ) * (2 * Real.pi) := by
      field_simp [hω]
    rw [harg, Real.sin_add_nat_mul_two_pi]

/-- Every trigonometric mode `t ↦ trigMode ω N t j` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_trigMode (ω : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    Continuous (fun t ↦ trigMode ω N t j) := by
  simp only [trigMode_apply]
  split_ifs
  · exact continuous_const
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)

/-- Exact pointwise derivative of `t ↦ trigMode ω N t j`. -/
theorem hasDerivAt_trigMode (ω : ℝ) (N : ℕ) (t : ℝ) (j : Fin (2 * N + 1)) :
    HasDerivAt (fun s ↦ trigMode ω N s j)
      (if j.val = 0 then 0
       else if j.val % 2 = 1 then
         -(((j.val + 1) / 2 : ℕ) : ℝ) * ω * Real.sin (((j.val + 1) / 2 : ℕ) * ω * t)
       else ((j.val / 2 : ℕ) : ℝ) * ω * Real.cos ((j.val / 2 : ℕ) * ω * t)) t := by
  have hfn : (fun s ↦ trigMode ω N s j) = fun s ↦
      if j.val = 0 then 1
      else if j.val % 2 = 1 then Real.cos (((j.val + 1) / 2 : ℕ) * ω * s)
      else Real.sin ((j.val / 2 : ℕ) * ω * s) := funext fun s ↦ trigMode_apply ω N s j
  rw [hfn]
  split_ifs with h0 hmod
  · exact hasDerivAt_const t 1
  · exact ((Real.hasDerivAt_cos _).comp t
      (hasDerivAt_const_mul_id ((((j.val + 1) / 2 : ℕ) : ℝ) * ω) t)).congr_deriv (by ring)
  · exact ((Real.hasDerivAt_sin _).comp t
      (hasDerivAt_const_mul_id (((j.val / 2 : ℕ) : ℝ) * ω) t)).congr_deriv (by ring)

end TrigMode

/-! ### 2. Truncated Fourier Series Evaluation -/

section FourierSeriesEval

private lemma sum_fin_two_mul_add_one {E : Type*} [AddCommMonoid E] (N : ℕ) (g : ℕ → E) :
    ∑ j : Fin (2 * N + 1), g j.val =
      g 0 + ∑ n ∈ Finset.Icc 1 N, (g (2 * n - 1) + g (2 * n)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ j : Fin (2 * (N + 1) + 1), g j.val =
        (∑ j : Fin (2 * N + 1), g j.val) + g (2 * N + 1) + g (2 * N + 2) := by
      rw [show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by ring, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsplit, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hodd : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    have heven : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [hodd, heven, add_assoc, add_assoc]

private lemma ofNat_fin_eq_mk {N k : ℕ} (hk : k < 2 * N + 1) :
    Fin.ofNat (2 * N + 1) k = ⟨k, hk⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt hk])

private lemma sum_fin_two_mul_add_one_eq_Icc {E : Type*} [AddCommMonoid E] (N : ℕ)
    (f : Fin (2 * N + 1) → E) :
    ∑ j : Fin (2 * N + 1), f j =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (f (Fin.ofNat (2 * N + 1) (2 * n - 1)) + f (Fin.ofNat (2 * N + 1) (2 * n))) := by
  let g : ℕ → E := fun k ↦ if hk : k < 2 * N + 1 then f ⟨k, hk⟩ else 0
  have hsum : ∑ j : Fin (2 * N + 1), f j = ∑ j : Fin (2 * N + 1), g j.val :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [g, dite_eq_left_of_eq_true (eq_true j.isLt), Fin.eta]
  have hg0 : g 0 = f 0 := by
    simp only [g, dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ (2 * N)))]
    rfl
  rw [hsum, sum_fin_two_mul_add_one, hg0]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hlt1 : 2 * n - 1 < 2 * N + 1 := by omega
  have hlt2 : 2 * n < 2 * N + 1 := by omega
  simp only [g, dite_eq_left_of_eq_true (eq_true hlt1), dite_eq_left_of_eq_true (eq_true hlt2)]
  rw [← ofNat_fin_eq_mk hlt1, ← ofNat_fin_eq_mk hlt2]

/-- Evaluation of a truncated real Fourier series with coefficient vector
`xHat : Fin (2 * N + 1) → E` at time `t` and angular frequency `ω`. -/
noncomputable def fourierSeriesEval (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) (t : ℝ) : E :=
  ∑ j : Fin (2 * N + 1), trigMode ω N t j • xHat j

/-- Defining formula for `HarmonicBalance.fourierSeriesEval`. -/
theorem fourierSeriesEval_def (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) :
    fourierSeriesEval ω xHat = fun t ↦ ∑ j : Fin (2 * N + 1), trigMode ω N t j • xHat j := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.fourierSeriesEval`. -/
@[simp, grind =]
theorem fourierSeriesEval_apply (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    fourierSeriesEval ω xHat t = ∑ j : Fin (2 * N + 1), trigMode ω N t j • xHat j := rfl

/-- Explicit cosine/sine harmonic expansion
`x̂₀ + ∑ n ∈ Icc 1 N, (cos(nωt) • x̂_{2n-1} + sin(nωt) • x̂_{2n})`. -/
theorem fourierSeriesEval_eq_sum_Icc (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    fourierSeriesEval ω xHat t =
      xHat 0 + ∑ n ∈ Finset.Icc 1 N,
        (Real.cos (n * ω * t) • xHat (Fin.ofNat (2 * N + 1) (2 * n - 1)) +
          Real.sin (n * ω * t) • xHat (Fin.ofNat (2 * N + 1) (2 * n))) := by
  rw [fourierSeriesEval_apply, sum_fin_two_mul_add_one_eq_Icc, trigMode_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  rw [ofNat_fin_eq_mk (by omega), ofNat_fin_eq_mk (by omega),
    trigMode_two_mul_sub_one ω t hn₁ hn₂, trigMode_two_mul ω t hn₁ hn₂]

/-- Periodicity of `HarmonicBalance.fourierSeriesEval` with period `2 * π / ω` for `ω ≠ 0`. -/
theorem fourierSeriesEval_periodic {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (xHat : Fin (2 * N + 1) → E) :
    Function.Periodic (fourierSeriesEval ω xHat) (2 * Real.pi / ω) := fun t ↦ by
  simp only [fourierSeriesEval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hper := trigMode_periodic hω N j t
  dsimp only at hper
  rw [hper]

/-- Additivity of `HarmonicBalance.fourierSeriesEval` in the coefficient vector. -/
theorem fourierSeriesEval_add (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat yHat : Fin (2 * N + 1) → E) (t : ℝ) :
    fourierSeriesEval ω (xHat + yHat) t =
      fourierSeriesEval ω xHat t + fourierSeriesEval ω yHat t := by
  simp only [fourierSeriesEval_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `HarmonicBalance.fourierSeriesEval` in the coefficient vector. -/
theorem fourierSeriesEval_smul (ω c : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    fourierSeriesEval ω (c • xHat) t = c • fourierSeriesEval ω xHat t := by
  simp only [fourierSeriesEval_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

/-- Continuity of `HarmonicBalance.fourierSeriesEval` on any real normed vector space. -/
@[fun_prop]
theorem continuous_fourierSeriesEval (ω : ℝ) {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (xHat : Fin (2 * N + 1) → E) :
    Continuous (fourierSeriesEval ω xHat) := by
  rw [fourierSeriesEval_def]
  fun_prop

end FourierSeriesEval

/-! ### 3. Matrix Action and Harmonic Differentiation Matrix -/

section MatrixAndDeriv

/-- Action of a real matrix `A : Matrix m n ℝ` on an `E`-valued vector `v : n → E`,
defined entrywise by `(A * v)_i = ∑ j, A i j • v j`. -/
def matrixVecAct {m n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix m n ℝ) (v : n → E) (i : m) : E :=
  ∑ j : n, A i j • v j

/-- Defining formula for `HarmonicBalance.matrixVecAct`. -/
theorem matrixVecAct_def {m n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix m n ℝ) (v : n → E) :
    matrixVecAct A v = fun i ↦ ∑ j : n, A i j • v j := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.matrixVecAct`. -/
@[simp, grind =]
theorem matrixVecAct_apply {m n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix m n ℝ) (v : n → E) (i : m) :
    matrixVecAct A v i = ∑ j : n, A i j • v j := rfl

/-- Associativity of matrix multiplication with `HarmonicBalance.matrixVecAct`. -/
theorem matrixVecAct_mul {l m n E : Type*} [Fintype m] [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (v : n → E) :
    matrixVecAct (A * B) v = matrixVecAct A (matrixVecAct B v) := by
  ext i
  simp only [matrixVecAct_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Identity matrix acts trivially via `HarmonicBalance.matrixVecAct`. -/
theorem matrixVecAct_one {n E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup E] [Module ℝ E]
    (v : n → E) :
    matrixVecAct (1 : Matrix n n ℝ) v = v := by
  ext i
  simp only [matrixVecAct_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Scalar homogeneity of `HarmonicBalance.matrixVecAct` in the vector argument. -/
theorem matrixVecAct_smul {m n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix m n ℝ) (c : ℝ) (v : n → E) :
    matrixVecAct A (c • v) = c • matrixVecAct A v := by
  ext i
  simp only [matrixVecAct_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

/-- Additivity of `HarmonicBalance.matrixVecAct` in the vector argument. -/
theorem matrixVecAct_add {m n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (A : Matrix m n ℝ) (v w : n → E) :
    matrixVecAct A (v + w) = matrixVecAct A v + matrixVecAct A w := by
  ext i
  simp only [matrixVecAct_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- For scalar vectors `v : n → ℝ`, `HarmonicBalance.matrixVecAct` coincides with
`Matrix.mulVec`. -/
theorem matrixVecAct_eq_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    matrixVecAct A v = A *ᵥ v := by
  ext i
  simp only [matrixVecAct_apply, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- The `2 × 2` skew-symmetric harmonic differentiation block `J_n = n [[0, 1], [-1, 0]]`. -/
def harmonicBlockJ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (n : ℝ)
    else if i = 1 ∧ j = 0 then -(n : ℝ)
    else 0

/-- Defining formula for `HarmonicBalance.harmonicBlockJ`. -/
theorem harmonicBlockJ_def (n : ℕ) :
    harmonicBlockJ n = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (n : ℝ)
      else if i = 1 ∧ j = 0 then -(n : ℝ)
      else 0 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.harmonicBlockJ`. -/
@[simp, grind =]
theorem harmonicBlockJ_apply (n : ℕ) (i j : Fin 2) :
    harmonicBlockJ n i j =
      if i = 0 ∧ j = 1 then (n : ℝ)
      else if i = 1 ∧ j = 0 then -(n : ℝ)
      else 0 := rfl

/-- The `(2N + 1) × (2N + 1)` block-diagonal skew-symmetric harmonic differentiation matrix
`A = diag(0, J₁, ..., J_N)`. -/
def harmonicDerivMatrix (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∨ j.val = 0 then 0
    else if i.val + 1 = j.val ∧ i.val % 2 = 1 then (((i.val + 1) / 2 : ℕ) : ℝ)
    else if i.val = j.val + 1 ∧ j.val % 2 = 1 then -(((j.val + 1) / 2 : ℕ) : ℝ)
    else 0

/-- Defining formula for `HarmonicBalance.harmonicDerivMatrix`. -/
theorem harmonicDerivMatrix_def (N : ℕ) :
    harmonicDerivMatrix N = Matrix.of fun i j ↦
      if i.val = 0 ∨ j.val = 0 then 0
      else if i.val + 1 = j.val ∧ i.val % 2 = 1 then (((i.val + 1) / 2 : ℕ) : ℝ)
      else if i.val = j.val + 1 ∧ j.val % 2 = 1 then -(((j.val + 1) / 2 : ℕ) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.harmonicDerivMatrix`. -/
@[simp, grind =]
theorem harmonicDerivMatrix_apply (N : ℕ) (i j : Fin (2 * N + 1)) :
    harmonicDerivMatrix N i j =
      if i.val = 0 ∨ j.val = 0 then 0
      else if i.val + 1 = j.val ∧ i.val % 2 = 1 then (((i.val + 1) / 2 : ℕ) : ℝ)
      else if i.val = j.val + 1 ∧ j.val % 2 = 1 then -(((j.val + 1) / 2 : ℕ) : ℝ)
      else 0 := rfl

/-- Row `0` of `HarmonicBalance.harmonicDerivMatrix` is identically zero. -/
theorem harmonicDerivMatrix_zero_left (N : ℕ) (j : Fin (2 * N + 1)) :
    harmonicDerivMatrix N 0 j = 0 := by
  simp [harmonicDerivMatrix_apply]

/-- Column `0` of `HarmonicBalance.harmonicDerivMatrix` is identically zero. -/
theorem harmonicDerivMatrix_zero_right (N : ℕ) (i : Fin (2 * N + 1)) :
    harmonicDerivMatrix N i 0 = 0 := by
  simp [harmonicDerivMatrix_apply]

/-- On the `(2n - 1, 2n)` index pair (`1 ≤ n ≤ N`), `HarmonicBalance.harmonicDerivMatrix` equals
the `2 × 2` block `HarmonicBalance.harmonicBlockJ n`. -/
theorem harmonicDerivMatrix_block_apply {N n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ N)
    (a b : Fin 2) :
    harmonicDerivMatrix N
        (if a = 0 then ⟨2 * n - 1, by omega⟩ else ⟨2 * n, by omega⟩)
        (if b = 0 then ⟨2 * n - 1, by omega⟩ else ⟨2 * n, by omega⟩) =
      harmonicBlockJ n a b := by
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [↓reduceIte, harmonicDerivMatrix_apply, harmonicBlockJ_apply, Fin.reduceEq,
      and_false, and_true]
    split_ifs <;> first | rfl | omega
  · simp only [↓reduceIte, Fin.reduceEq, harmonicDerivMatrix_apply, harmonicBlockJ_apply,
      and_self]
    split_ifs <;> (congr 1; omega)
  · simp only [Fin.reduceEq, ↓reduceIte, harmonicDerivMatrix_apply, harmonicBlockJ_apply,
      and_self]
    split_ifs <;> (congr 2; omega)
  · simp only [↓reduceIte, harmonicDerivMatrix_apply, harmonicBlockJ_apply,
      one_ne_zero, and_false, and_true]
    split_ifs <;> first | rfl | omega

/-- Skew-symmetry of the harmonic differentiation matrix: `Aᵀ = -A`. -/
theorem harmonicDerivMatrix_transpose (N : ℕ) :
    (harmonicDerivMatrix N)ᵀ = -harmonicDerivMatrix N := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, harmonicDerivMatrix_apply,
    harmonicDerivMatrix_apply]
  split_ifs with h0 h1 h2 h0' h1' h2' <;> try simp only [neg_zero, neg_neg]
  all_goals omega

/-- Row `0` of `A x̂` vanishes. -/
theorem matrixVecAct_harmonicDerivMatrix_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (xHat : Fin (2 * N + 1) → E) :
    matrixVecAct (harmonicDerivMatrix N) xHat 0 = 0 := by
  simp [matrixVecAct_apply]

/-- Row `2n - 1` (`1 ≤ n ≤ N`) of `A x̂` equals `n • x̂_{2n}`. -/
theorem matrixVecAct_harmonicDerivMatrix_two_mul_sub_one {E : Type*} [AddCommGroup E]
    [Module ℝ E] {N n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) (xHat : Fin (2 * N + 1) → E) :
    matrixVecAct (harmonicDerivMatrix N) xHat ⟨2 * n - 1, by omega⟩ =
      (n : ℝ) • xHat ⟨2 * n, by omega⟩ := by
  rw [matrixVecAct_apply, Finset.sum_eq_single ⟨2 * n, by omega⟩]
  · have hblk := harmonicDerivMatrix_block_apply hn₁ hn₂ 0 1
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hblk
    rw [hblk, harmonicBlockJ_apply]
    simp
  · intro j _ hjne
    have hjv : j.val ≠ 2 * n := fun h ↦ hjne (Fin.ext h)
    have hzero : harmonicDerivMatrix N ⟨2 * n - 1, by omega⟩ j = 0 := by
      simp only [harmonicDerivMatrix_apply]
      split_ifs <;> first | rfl | exact absurd (by omega : j.val = 2 * n) hjv
    rw [hzero, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Row `2n` (`1 ≤ n ≤ N`) of `A x̂` equals `-n • x̂_{2n - 1}`. -/
theorem matrixVecAct_harmonicDerivMatrix_two_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) (xHat : Fin (2 * N + 1) → E) :
    matrixVecAct (harmonicDerivMatrix N) xHat ⟨2 * n, by omega⟩ =
      -(n : ℝ) • xHat ⟨2 * n - 1, by omega⟩ := by
  rw [matrixVecAct_apply, Finset.sum_eq_single ⟨2 * n - 1, by omega⟩]
  · have hblk := harmonicDerivMatrix_block_apply hn₁ hn₂ 1 0
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hblk
    rw [hblk, harmonicBlockJ_apply]
    simp
  · intro j _ hjne
    have hjv : j.val ≠ 2 * n - 1 := fun h ↦ hjne (Fin.ext h)
    have hzero : harmonicDerivMatrix N ⟨2 * n, by omega⟩ j = 0 := by
      simp only [harmonicDerivMatrix_apply]
      split_ifs <;> first | rfl | exact absurd (by omega : j.val = 2 * n - 1) hjv
    rw [hzero, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma fourierSeriesEval_deriv_eq_sum_Icc (ω : ℝ) {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    fourierSeriesEval ω (ω • matrixVecAct (harmonicDerivMatrix N) xHat) t =
      ∑ n ∈ Finset.Icc 1 N,
        ((-(n : ℝ) * ω * Real.sin (n * ω * t)) • xHat (Fin.ofNat (2 * N + 1) (2 * n - 1)) +
          ((n : ℝ) * ω * Real.cos (n * ω * t)) • xHat (Fin.ofNat (2 * N + 1) (2 * n))) := by
  rw [fourierSeriesEval_eq_sum_Icc]
  simp only [Pi.smul_apply, matrixVecAct_harmonicDerivMatrix_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  rw [ofNat_fin_eq_mk (by omega), ofNat_fin_eq_mk (by omega),
    matrixVecAct_harmonicDerivMatrix_two_mul_sub_one hn₁ hn₂,
    matrixVecAct_harmonicDerivMatrix_two_mul hn₁ hn₂,
    smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

/-- Term-by-term derivative of `fourierSeriesEval ω xHat`, equal to the harmonic series
`∑ n ∈ Icc 1 N, (-nω sin(nωt) • x̂_{2n-1} + nω cos(nωt) • x̂_{2n})`. -/
theorem hasDerivAt_fourierSeriesEval_sum_Icc (ω : ℝ) {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    HasDerivAt (fourierSeriesEval ω xHat)
      (∑ n ∈ Finset.Icc 1 N,
        ((-(n : ℝ) * ω * Real.sin (n * ω * t)) • xHat (Fin.ofNat (2 * N + 1) (2 * n - 1)) +
          ((n : ℝ) * ω * Real.cos (n * ω * t)) • xHat (Fin.ofNat (2 * N + 1) (2 * n)))) t := by
  have hderiv : HasDerivAt (fun s ↦ ∑ j : Fin (2 * N + 1), trigMode ω N s j • xHat j)
      (∑ j : Fin (2 * N + 1),
        (if j.val = 0 then 0
         else if j.val % 2 = 1 then
           -(((j.val + 1) / 2 : ℕ) : ℝ) * ω * Real.sin (((j.val + 1) / 2 : ℕ) * ω * t)
         else ((j.val / 2 : ℕ) : ℝ) * ω * Real.cos ((j.val / 2 : ℕ) * ω * t)) • xHat j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_trigMode ω N t j).smul_const (xHat j)
  rw [← fourierSeriesEval_def] at hderiv
  refine hderiv.congr_deriv ?_
  rw [sum_fin_two_mul_add_one_eq_Icc]
  simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  rw [ofNat_fin_eq_mk (by omega), ofNat_fin_eq_mk (by omega)]
  have ho : 2 * n - 1 ≠ 0 ∧ (2 * n - 1) % 2 = 1 ∧ (2 * n - 1 + 1) / 2 = n := by omega
  have he : 2 * n ≠ 0 ∧ (2 * n) % 2 ≠ 1 ∧ (2 * n) / 2 = n := by omega
  simp only [ho.1, ho.2.1, ho.2.2, he.1, he.2.1, he.2.2, ↓reduceIte]

/-- **Analytic differentiation via `harmonicDerivMatrix`**:
`d/dt (fourierSeriesEval ω xHat) t =
  fourierSeriesEval ω (ω • matrixVecAct (harmonicDerivMatrix N) xHat) t`. -/
theorem hasDerivAt_fourierSeriesEval (ω : ℝ) {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (xHat : Fin (2 * N + 1) → E) (t : ℝ) :
    HasDerivAt (fourierSeriesEval ω xHat)
      (fourierSeriesEval ω (ω • matrixVecAct (harmonicDerivMatrix N) xHat) t) t :=
  (hasDerivAt_fourierSeriesEval_sum_Icc ω xHat t).congr_deriv
    (fourierSeriesEval_deriv_eq_sum_Icc ω xHat t).symm

end MatrixAndDeriv

/-! ### 4. Continuous Euler--Fourier Coefficient Orthogonality -/

section EulerFourierOrthogonality

private lemma fourierFreq_two_mul_pi_div (ω : ℝ) (k : ℕ) :
    FourierSeries.fourierFreq (2 * Real.pi / ω) k = (k : ℝ) * ω := by
  rw [FourierSeries.fourierFreq_def]
  by_cases hω : ω = 0
  · simp [hω]
  · field_simp [Real.pi_ne_zero, hω]

private lemma integral_cos_int_mul_period {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos ((k : ℝ) * ω * t) =
      if k = 0 then 2 * Real.pi / ω else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : (k : ℝ) * ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) hω
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun u ↦ Real.sin ((k : ℝ) * ω * u) / ((k : ℝ) * ω))
          (Real.cos ((k : ℝ) * ω * t)) t := fun t _ ↦
      (((Real.hasDerivAt_sin _).comp t
        (hasDerivAt_const_mul_id ((k : ℝ) * ω) t)).div_const ((k : ℝ) * ω)).congr_deriv
        (mul_div_cancel_right₀ _ hc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / ω)),
      show (k : ℝ) * ω * (2 * Real.pi / ω) = 0 + k * (2 * Real.pi) by
        field_simp [hω]; ring,
      Real.sin_add_int_mul_two_pi, mul_zero, Real.sin_zero, sub_self,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

private lemma integral_sin_int_mul_period {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin ((k : ℝ) * ω * t) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : (k : ℝ) * ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) hω
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun u ↦ -Real.cos ((k : ℝ) * ω * u) / ((k : ℝ) * ω))
          (Real.sin ((k : ℝ) * ω * t)) t := fun t _ ↦
      ((((Real.hasDerivAt_cos _).comp t
        (hasDerivAt_const_mul_id ((k : ℝ) * ω) t)).neg).div_const ((k : ℝ) * ω)).congr_deriv
        (by field_simp [hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / ω)),
      show (k : ℝ) * ω * (2 * Real.pi / ω) = k * (2 * Real.pi) by field_simp [hω],
      Real.cos_int_mul_two_pi, mul_zero, Real.cos_zero, sub_self]

private lemma integral_cos_mul_cos_period {ω : ℝ} (hω : ω ≠ 0) (m n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        Real.cos ((m : ℝ) * ω * t) * Real.cos ((n : ℝ) * ω * t) =
      if m = n then (if m = 0 then 2 * Real.pi / ω else Real.pi / ω) else 0 := by
  have hprod (t : ℝ) : Real.cos ((m : ℝ) * ω * t) * Real.cos ((n : ℝ) * ω * t) =
      (Real.cos (((m - n : ℤ) : ℝ) * ω * t) + Real.cos (((m + n : ℤ) : ℝ) * ω * t)) / 2 := by
    push_cast
    rw [sub_mul, sub_mul, add_mul, add_mul, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul_period hω, integral_cos_int_mul_period hω]
  have hsub : (m : ℤ) - n = 0 ↔ m = n := by omega
  have hadd : (m : ℤ) + n = 0 ↔ m = 0 ∧ n = 0 := by omega
  simp only [hsub, hadd]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0 <;> simp [hm]; ring
  · have hnot : ¬ (m = 0 ∧ n = 0) := fun h ↦ hmn (h.1.trans h.2.symm)
    simp [hmn, hnot]

private lemma integral_sin_mul_sin_period {ω : ℝ} (hω : ω ≠ 0) (m n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        Real.sin ((m : ℝ) * ω * t) * Real.sin ((n : ℝ) * ω * t) =
      if m = n ∧ m ≠ 0 then Real.pi / ω else 0 := by
  have hprod (t : ℝ) : Real.sin ((m : ℝ) * ω * t) * Real.sin ((n : ℝ) * ω * t) =
      (Real.cos (((m - n : ℤ) : ℝ) * ω * t) - Real.cos (((m + n : ℤ) : ℝ) * ω * t)) / 2 := by
    push_cast
    rw [sub_mul, sub_mul, add_mul, add_mul, ← Real.two_mul_sin_mul_sin]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul_period hω, integral_cos_int_mul_period hω]
  have hsub : (m : ℤ) - n = 0 ↔ m = n := by omega
  have hadd : (m : ℤ) + n = 0 ↔ m = 0 ∧ n = 0 := by omega
  simp only [hsub, hadd]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0 <;> simp [hm]; ring
  · have hnot : ¬ (m = 0 ∧ n = 0) := fun h ↦ hmn (h.1.trans h.2.symm)
    simp [hmn, hnot]

private lemma integral_sin_mul_cos_period {ω : ℝ} (hω : ω ≠ 0) (m n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
        Real.sin ((m : ℝ) * ω * t) * Real.cos ((n : ℝ) * ω * t) = 0 := by
  have hprod (t : ℝ) : Real.sin ((m : ℝ) * ω * t) * Real.cos ((n : ℝ) * ω * t) =
      (Real.sin (((m - n : ℤ) : ℝ) * ω * t) + Real.sin (((m + n : ℤ) : ℝ) * ω * t)) / 2 := by
    push_cast
    rw [sub_mul, sub_mul, add_mul, add_mul, ← Real.two_mul_sin_mul_cos]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int_mul_period hω, integral_sin_int_mul_period hω]
  ring

/-- Exact continuous Euler--Fourier cosine coefficients of the trigonometric basis modes
`HarmonicBalance.trigMode` on one period `[0, 2π / ω]` (`ω ≠ 0`). -/
theorem realFourierCosCoeff_trigMode {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (j : Fin (2 * N + 1)) (k : ℕ) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fun t ↦ trigMode ω N t j) k =
      if j.val = 0 then (if k = 0 then 2 else 0)
      else if j.val % 2 = 1 then (if k = (j.val + 1) / 2 then 1 else 0)
      else 0 := by
  rw [FourierSeries.realFourierCosCoeff_def, fourierFreq_two_mul_pi_div]
  simp only [trigMode_apply]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, one_mul]
    rw [show (fun t ↦ Real.cos ((k : ℝ) * ω * t)) = fun t ↦ Real.cos (((k : ℤ) : ℝ) * ω * t)
        from rfl,
      integral_cos_int_mul_period hω k]
    by_cases hk : k = 0
    · simp only [hk, Nat.cast_zero, ↓reduceIte]
      field_simp [hω, Real.pi_ne_zero]
    · have hk' : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
      simp only [hk, hk', ↓reduceIte, mul_zero]
  · by_cases hmod : j.val % 2 = 1
    · simp only [h0, hmod, ↓reduceIte]
      rw [integral_cos_mul_cos_period hω ((j.val + 1) / 2) k]
      have hpos : (j.val + 1) / 2 ≠ 0 := by omega
      by_cases hk : k = (j.val + 1) / 2
      · rw [hk]
        simp only [hpos, ↓reduceIte]
        field_simp [hω, Real.pi_ne_zero]
      · have hswap : (j.val + 1) / 2 ≠ k := fun h ↦ hk h.symm
        simp only [hk, hswap, ↓reduceIte, mul_zero]
    · simp only [h0, hmod, ↓reduceIte]
      rw [integral_sin_mul_cos_period hω (j.val / 2) k, mul_zero]

/-- Exact continuous Euler--Fourier sine coefficients of the trigonometric basis modes
`HarmonicBalance.trigMode` on one period `[0, 2π / ω]` (`ω ≠ 0`). -/
theorem realFourierSinCoeff_trigMode {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (j : Fin (2 * N + 1)) (k : ℕ) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fun t ↦ trigMode ω N t j) k =
      if j.val = 0 then 0
      else if j.val % 2 = 1 then 0
      else if k = j.val / 2 then 1 else 0 := by
  rw [FourierSeries.realFourierSinCoeff_def, fourierFreq_two_mul_pi_div]
  simp only [trigMode_apply]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, one_mul]
    rw [show (fun t ↦ Real.sin ((k : ℝ) * ω * t)) = fun t ↦ Real.sin (((k : ℤ) : ℝ) * ω * t)
        from rfl,
      integral_sin_int_mul_period hω k, mul_zero]
  · by_cases hmod : j.val % 2 = 1
    · simp only [h0, hmod, ↓reduceIte]
      simp_rw [mul_comm (Real.cos _) (Real.sin _)]
      rw [integral_sin_mul_cos_period hω k ((j.val + 1) / 2), mul_zero]
    · simp only [h0, hmod, ↓reduceIte]
      rw [integral_sin_mul_sin_period hω (j.val / 2) k]
      have hpos : j.val / 2 ≠ 0 := by omega
      by_cases hk : k = j.val / 2
      · rw [hk]
        have hl : (if j.val / 2 = j.val / 2 ∧ j.val / 2 ≠ 0 then Real.pi / ω else 0) =
            Real.pi / ω := by
          split_ifs with h <;> first | rfl | exact absurd ⟨rfl, hpos⟩ h
        have hr : (if j.val / 2 = j.val / 2 then (1 : ℝ) else 0) = 1 := by
          split_ifs with h <;> first | rfl | exact absurd rfl h
        rw [hl, hr]
        field_simp [hω, Real.pi_ne_zero]
      · have hswap : j.val / 2 ≠ k := fun h ↦ hk h.symm
        simp only [hk, hswap, false_and, ↓reduceIte, mul_zero]

private lemma realFourierCosCoeff_fourierSeriesEval_sum {ω : ℝ} {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) (k : ℕ) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k =
      ∑ j : Fin (2 * N + 1),
        xHat j *
          FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fun t ↦ trigMode ω N t j) k := by
  have hfun : fourierSeriesEval ω xHat =
      fun t ↦ ∑ j : Fin (2 * N + 1), xHat j * trigMode ω N t j := by
    ext t; simp only [fourierSeriesEval_apply, smul_eq_mul, mul_comm]
  rw [hfun, FourierSeries.realFourierCosCoeff_sum (f := fun j t ↦ xHat j * trigMode ω N t j)
    Finset.univ fun j _ ↦ (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FourierSeries.realFourierCosCoeff_smul]

private lemma realFourierSinCoeff_fourierSeriesEval_sum {ω : ℝ} {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) (k : ℕ) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k =
      ∑ j : Fin (2 * N + 1),
        xHat j *
          FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fun t ↦ trigMode ω N t j) k := by
  have hfun : fourierSeriesEval ω xHat =
      fun t ↦ ∑ j : Fin (2 * N + 1), xHat j * trigMode ω N t j := by
    ext t; simp only [fourierSeriesEval_apply, smul_eq_mul, mul_comm]
  rw [hfun, FourierSeries.realFourierSinCoeff_sum (f := fun j t ↦ xHat j * trigMode ω N t j)
    Finset.univ fun j _ ↦ (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FourierSeries.realFourierSinCoeff_smul]

/-- The `0`-th Euler--Fourier cosine coefficient of `fourierSeriesEval ω xHat` is `2 * xHat 0`. -/
theorem realFourierCosCoeff_fourierSeriesEval_zero {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) 0 =
      2 * xHat 0 := by
  rw [realFourierCosCoeff_fourierSeriesEval_sum, Finset.sum_eq_single 0]
  · rw [realFourierCosCoeff_trigMode hω]
    simp [mul_comm]
  · intro j _ hj
    have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [realFourierCosCoeff_trigMode hω]
    have hne : (0 : ℕ) ≠ (j.val + 1) / 2 := by omega
    simp [hjv, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For `1 ≤ k ≤ N`, the `k`-th Euler--Fourier cosine coefficient of `fourierSeriesEval ω xHat`
is `xHat ⟨2 * k - 1, _⟩`. -/
theorem realFourierCosCoeff_fourierSeriesEval_pos {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ N) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k =
      xHat ⟨2 * k - 1, by omega⟩ := by
  rw [realFourierCosCoeff_fourierSeriesEval_sum, Finset.sum_eq_single ⟨2 * k - 1, by omega⟩]
  · rw [realFourierCosCoeff_trigMode hω]
    have hk : 2 * k - 1 ≠ 0 ∧ (2 * k - 1) % 2 = 1 ∧ (2 * k - 1 + 1) / 2 = k := by omega
    simp [hk.1, hk.2.1, hk.2.2]
  · intro j _ hj
    have hjv : j.val ≠ 2 * k - 1 := fun h ↦ hj (Fin.ext h)
    have hzero : FourierSeries.realFourierCosCoeff (2 * Real.pi / ω)
        (fun t ↦ trigMode ω N t j) k = 0 := by
      rw [realFourierCosCoeff_trigMode hω]
      split_ifs <;> first | rfl | omega
    rw [hzero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For `1 ≤ k ≤ N`, the `k`-th Euler--Fourier sine coefficient of `fourierSeriesEval ω xHat`
is `xHat ⟨2 * k, _⟩`. -/
theorem realFourierSinCoeff_fourierSeriesEval_pos {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ N) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k =
      xHat ⟨2 * k, by omega⟩ := by
  rw [realFourierSinCoeff_fourierSeriesEval_sum, Finset.sum_eq_single ⟨2 * k, by omega⟩]
  · rw [realFourierSinCoeff_trigMode hω]
    have hk : 2 * k ≠ 0 ∧ (2 * k) % 2 ≠ 1 ∧ (2 * k) / 2 = k := by omega
    simp only [hk.1, hk.2.1, hk.2.2, ↓reduceIte, mul_one]
  · intro j _ hj
    have hjv : j.val ≠ 2 * k := fun h ↦ hj (Fin.ext h)
    have hzero : FourierSeries.realFourierSinCoeff (2 * Real.pi / ω)
        (fun t ↦ trigMode ω N t j) k = 0 := by
      rw [realFourierSinCoeff_trigMode hω]
      split_ifs <;> first | rfl | omega
    rw [hzero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every Euler--Fourier cosine coefficient strictly above the truncation order `N` vanishes. -/
theorem realFourierCosCoeff_fourierSeriesEval_eq_zero_of_lt {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) {k : ℕ} (hk : N < k) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k = 0 := by
  rw [realFourierCosCoeff_fourierSeriesEval_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [realFourierCosCoeff_trigMode hω]
  have hjle : j.val < 2 * N + 1 := j.isLt
  have hne0 : k ≠ 0 := by omega
  have hne1 : k ≠ (j.val + 1) / 2 := by omega
  simp [hne0, hne1]

/-- Every Euler--Fourier sine coefficient strictly above the truncation order `N` vanishes. -/
theorem realFourierSinCoeff_fourierSeriesEval_eq_zero_of_lt {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) {k : ℕ} (hk : N < k) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) k = 0 := by
  rw [realFourierSinCoeff_fourierSeriesEval_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [realFourierSinCoeff_trigMode hω]
  have hjle : j.val < 2 * N + 1 := j.isLt
  have hne : k ≠ j.val / 2 := by omega
  simp [hne]

/-- Projecting a higher-order truncation (`D ≥ N`) onto modes `≤ N` via
`FourierSeries.realFourierPartialSum` restricts `xHat` to the first `2N + 1` coefficients. -/
theorem realFourierPartialSum_fourierSeriesEval_of_le {ω : ℝ} (hω : ω ≠ 0) {N D : ℕ}
    (hND : N ≤ D) (xHat : Fin (2 * D + 1) → ℝ) (t : ℝ) :
    FourierSeries.realFourierPartialSum (2 * Real.pi / ω) (fourierSeriesEval ω xHat) N t =
      fourierSeriesEval ω (fun j : Fin (2 * N + 1) ↦ xHat ⟨j.val, by omega⟩) t := by
  rw [FourierSeries.realFourierPartialSum_def, realFourierCosCoeff_fourierSeriesEval_zero hω,
    fourierSeriesEval_eq_sum_Icc]
  have h0 : 2 * xHat 0 / 2 = xHat ⟨(0 : Fin (2 * N + 1)).val, by omega⟩ := by
    have hz : (⟨(0 : Fin (2 * N + 1)).val, by omega⟩ : Fin (2 * D + 1)) = 0 := rfl
    rw [hz]; ring
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hnD : n ≤ D := hn₂.trans hND
  rw [realFourierCosCoeff_fourierSeriesEval_pos hω xHat hn₁ hnD,
    realFourierSinCoeff_fourierSeriesEval_pos hω xHat hn₁ hnD,
    fourierFreq_two_mul_pi_div, smul_eq_mul, smul_eq_mul, mul_comm (Real.cos _),
    mul_comm (Real.sin _), ofNat_fin_eq_mk (by omega), ofNat_fin_eq_mk (by omega)]

/-- Exact equality between `HarmonicBalance.fourierSeriesEval` and
`FourierSeries.realFourierPartialSum` at truncation order `N` (and any `D ≥ N`). -/
theorem fourierSeriesEval_eq_realFourierPartialSum_of_le {ω : ℝ} (hω : ω ≠ 0) {N D : ℕ}
    (hND : N ≤ D) (xHat : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    fourierSeriesEval ω xHat t =
      FourierSeries.realFourierPartialSum (2 * Real.pi / ω) (fourierSeriesEval ω xHat) D t := by
  rw [FourierSeries.realFourierPartialSum_def, realFourierCosCoeff_fourierSeriesEval_zero hω,
    fourierSeriesEval_eq_sum_Icc, show 2 * xHat 0 / 2 = xHat 0 by ring]
  congr 1
  let term : ℕ → ℝ := fun n ↦
    FourierSeries.realFourierCosCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) n *
        Real.cos (FourierSeries.fourierFreq (2 * Real.pi / ω) n * t) +
      FourierSeries.realFourierSinCoeff (2 * Real.pi / ω) (fourierSeriesEval ω xHat) n *
        Real.sin (FourierSeries.fourierFreq (2 * Real.pi / ω) n * t)
  have hsub : ∑ n ∈ Finset.Icc 1 D, term n = ∑ n ∈ Finset.Icc 1 N, term n := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hND) fun n hnD hnN ↦ ?_).symm
    have hngt : N < n := by simp only [Finset.mem_Icc] at hnD hnN; omega
    simp only [term, realFourierCosCoeff_fourierSeriesEval_eq_zero_of_lt hω xHat hngt,
      realFourierSinCoeff_fourierSeriesEval_eq_zero_of_lt hω xHat hngt, zero_mul, add_zero]
  change _ = ∑ n ∈ Finset.Icc 1 D, term n
  rw [hsub]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn₂ : n ≤ N := (Finset.mem_Icc.mp hn).2
  dsimp only [term]
  rw [realFourierCosCoeff_fourierSeriesEval_pos hω xHat hn₁ hn₂,
    realFourierSinCoeff_fourierSeriesEval_pos hω xHat hn₁ hn₂,
    fourierFreq_two_mul_pi_div, smul_eq_mul, smul_eq_mul, mul_comm (Real.cos _),
    mul_comm (Real.sin _), ofNat_fin_eq_mk (by omega), ofNat_fin_eq_mk (by omega)]

/-- Exact equality between `HarmonicBalance.fourierSeriesEval` and
`FourierSeries.realFourierPartialSum` at the same truncation order `N`. -/
theorem fourierSeriesEval_eq_realFourierPartialSum {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    fourierSeriesEval ω xHat t =
      FourierSeries.realFourierPartialSum (2 * Real.pi / ω) (fourierSeriesEval ω xHat) N t :=
  fourierSeriesEval_eq_realFourierPartialSum_of_le hω le_rfl xHat t

end EulerFourierOrthogonality

/-! ### 5. Uniqueness of Fourier Coefficients and Harmonic Balance Equivalence -/

section HBEquivalence

private lemma fourierSeriesEval_real_eq_zero_iff {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    (xHat : Fin (2 * N + 1) → ℝ) :
    (∀ t : ℝ, fourierSeriesEval ω xHat t = 0) ↔ xHat = 0 := by
  refine ⟨fun ht ↦ funext fun j ↦ ?_, fun h t ↦ by simp [h]⟩
  simp only [Pi.zero_apply]
  have hfun : fourierSeriesEval ω xHat = 0 := funext ht
  by_cases h0 : j.val = 0
  · have hj0 : j = 0 := Fin.ext h0
    have hcoeff := realFourierCosCoeff_fourierSeriesEval_zero hω xHat
    rw [hfun, FourierSeries.realFourierCosCoeff_zero_fun] at hcoeff
    rw [hj0]; linarith
  · by_cases hmod : j.val % 2 = 1
    · have hk₁ : 1 ≤ (j.val + 1) / 2 := by omega
      have hk₂ : (j.val + 1) / 2 ≤ N := by have := j.isLt; omega
      have hjk : j = ⟨2 * ((j.val + 1) / 2) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hcoeff := realFourierCosCoeff_fourierSeriesEval_pos hω xHat hk₁ hk₂
      rw [hfun, FourierSeries.realFourierCosCoeff_zero_fun] at hcoeff
      rw [hjk, ← hcoeff]
    · have hk₁ : 1 ≤ j.val / 2 := by omega
      have hk₂ : j.val / 2 ≤ N := by have := j.isLt; omega
      have hjk : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      have hcoeff := realFourierSinCoeff_fourierSeriesEval_pos hω xHat hk₁ hk₂
      rw [hfun, FourierSeries.realFourierSinCoeff_zero_fun] at hcoeff
      rw [hjk, ← hcoeff]

/-- **Uniqueness of trigonometric Fourier coefficients**: for `ω ≠ 0` and any real vector space
`E`, `fourierSeriesEval ω xHat` vanishes identically on `ℝ` if and only if `xHat = 0`. -/
theorem fourierSeriesEval_eq_zero_iff {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (xHat : Fin (2 * N + 1) → E) :
    (∀ t : ℝ, fourierSeriesEval ω xHat t = 0) ↔ xHat = 0 := by
  refine ⟨fun ht ↦ funext fun j ↦ ?_, fun h t ↦ by simp [h]⟩
  simp only [Pi.zero_apply]
  let b := Module.Free.chooseBasis ℝ E
  rw [← b.repr.map_eq_zero_iff]
  ext i
  have hscalar : ∀ t : ℝ, fourierSeriesEval ω (fun m ↦ b.coord i (xHat m)) t = 0 := fun t ↦ by
    have heval : fourierSeriesEval ω (fun m ↦ b.coord i (xHat m)) t =
        b.coord i (fourierSeriesEval ω xHat t) := by
      simp only [fourierSeriesEval_apply, map_sum, map_smul, smul_eq_mul]
    rw [heval, ht t, map_zero]
  have hzero := (fourierSeriesEval_real_eq_zero_iff hω (fun m ↦ b.coord i (xHat m))).mp hscalar
  exact congrFun hzero j

/-- Injectivity of `HarmonicBalance.fourierSeriesEval ω` on coefficient vectors for `ω ≠ 0`. -/
theorem fourierSeriesEval_inj {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {xHat yHat : Fin (2 * N + 1) → E} :
    (∀ t : ℝ, fourierSeriesEval ω xHat t = fourierSeriesEval ω yHat t) ↔ xHat = yHat := by
  refine ⟨fun h ↦ ?_, fun h t ↦ by rw [h]⟩
  have hdiff : ∀ t : ℝ, fourierSeriesEval ω (xHat - yHat) t = 0 := fun t ↦ by
    simp only [fourierSeriesEval_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact h t
  exact sub_eq_zero.mp ((fourierSeriesEval_eq_zero_iff hω (xHat - yHat)).mp hdiff)

/-- A function `x : ℝ → E` is a `T`-periodic solution of the nonautonomous ODE `x'(t) = f t (x t)`
if it is `T`-periodic and satisfies `HasDerivAt x (f t (x t)) t` for every `t : ℝ`. -/
def IsNonautPeriodicODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → E → E) (x : ℝ → E) : Prop :=
  Function.Periodic x T ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t

/-- Defining equality for `HarmonicBalance.IsNonautPeriodicODESol`. -/
theorem isNonautPeriodicODESol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → E → E) (x : ℝ → E) :
    IsNonautPeriodicODESol T f x =
      (Function.Periodic x T ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t) := rfl

/-- Characterization of `HarmonicBalance.IsNonautPeriodicODESol`. -/
@[simp, grind =]
theorem isNonautPeriodicODESol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → E → E} {x : ℝ → E} :
    IsNonautPeriodicODESol T f x ↔
      Function.Periodic x T ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t := Iff.rfl

/-- Every solution of `HarmonicBalance.IsNonautPeriodicODESol` is continuous on `ℝ`. -/
theorem IsNonautPeriodicODESol.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → E → E} {x : ℝ → E} (hx : IsNonautPeriodicODESol T f x) :
    Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx.2 t).continuousAt

/-- Solution predicate for the classical harmonic balance algebraic system `ω • A x̂ = f̂(x̂)`. -/
def IsHBAlgebraicSol (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fHat : (Fin (2 * N + 1) → E) → (Fin (2 * N + 1) → E))
    (xHat : Fin (2 * N + 1) → E) : Prop :=
  ω • matrixVecAct (harmonicDerivMatrix N) xHat = fHat xHat

/-- Defining equality for `HarmonicBalance.IsHBAlgebraicSol`. -/
theorem isHBAlgebraicSol_def (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fHat : (Fin (2 * N + 1) → E) → (Fin (2 * N + 1) → E))
    (xHat : Fin (2 * N + 1) → E) :
    IsHBAlgebraicSol ω fHat xHat =
      (ω • matrixVecAct (harmonicDerivMatrix N) xHat = fHat xHat) := rfl

/-- Characterization of `HarmonicBalance.IsHBAlgebraicSol`. -/
@[simp, grind =]
theorem isHBAlgebraicSol_iff (ω : ℝ) {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fHat : (Fin (2 * N + 1) → E) → (Fin (2 * N + 1) → E))
    (xHat : Fin (2 * N + 1) → E) :
    IsHBAlgebraicSol ω fHat xHat ↔
      ω • matrixVecAct (harmonicDerivMatrix N) xHat = fHat xHat := Iff.rfl

/-- **Harmonic balance / periodic ODE equivalence**: whenever `ω ≠ 0` and the vector field `f`
closes inside the `N`-mode trigonometric subspace along `fourierSeriesEval ω xHat`
(`∀ t, f t (fourierSeriesEval ω xHat t) = fourierSeriesEval ω (fHat xHat) t`), the algebraic
harmonic balance equation `ω • A x̂ = f̂(x̂)` is equivalent to `fourierSeriesEval ω xHat` being a
`(2π / ω)`-periodic solution of `x'(t) = f t (x t)`. -/
theorem isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed {ω : ℝ} (hω : ω ≠ 0) {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E)
    (fHat : (Fin (2 * N + 1) → E) → (Fin (2 * N + 1) → E))
    (xHat : Fin (2 * N + 1) → E)
    (hclosed : ∀ t : ℝ, f t (fourierSeriesEval ω xHat t) = fourierSeriesEval ω (fHat xHat) t) :
    IsHBAlgebraicSol ω fHat xHat ↔
      IsNonautPeriodicODESol (2 * Real.pi / ω) f (fourierSeriesEval ω xHat) := by
  rw [isHBAlgebraicSol_iff, isNonautPeriodicODESol_iff]
  constructor
  · intro hsol
    refine ⟨fourierSeriesEval_periodic hω xHat, fun t ↦ ?_⟩
    rw [hclosed t, ← hsol]
    exact hasDerivAt_fourierSeriesEval ω xHat t
  · rintro ⟨_, hderiv⟩
    refine (fourierSeriesEval_inj hω).mp fun t ↦ ?_
    rw [← hclosed t]
    exact (hasDerivAt_fourierSeriesEval ω xHat t).unique (hderiv t)

end HBEquivalence

end Papers.arxiv_2203_02990.HarmonicBalance
