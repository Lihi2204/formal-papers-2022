module

public import Papers.arxiv_2202_06482.SplittingODE
public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import PaperLib.Analysis.Matrix.BlockSVD

import Mathlib.LinearAlgebra.Matrix.Permutation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Song, "Splitting numerical
   integration for matrix completion", arXiv:2202.06482 (v1), https://arxiv.org/abs/2202.06482.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Splitting Numerical Integration Algorithm (OBA Scheme)

Formalizes Algorithm 1 and the OBA splitting scheme (`main.tex` lines
587–720) of Qianqian Song, *Splitting numerical integration for matrix completion*
(`arXiv:2202.06482v1`):

1. **General QR-based single step (`IsSNIStep`)**: captures one iteration of Algorithm 1 with
   descent direction `Adot = -∇f(Y) = M - Y`:
   - `Q = Adot * V`, `K = U * S + Q`;
   - thin QR factorization `U_next * S₁₃ = K` with `U_nextᵀ * U_next = 1`;
   - `S₂₃ = S₁₃ - U_nextᵀ * Q`, `L = V * S₂₃ᵀ + Adotᵀ * U_next`;
   - thin QR factorization `V_next * S_nextᵀ = L` with `V_nextᵀ * V_next = 1`.
2. **Exact algebraic telescoping identities**: proves `K = M * V`, `S₂₃ = U_nextᵀ * U * S`,
   `L = Mᵀ * U_next`, and `Y_next = U_next * S_next * V_nextᵀ = P_{U_next} * M`.
3. **Explicit Householder realization (`sniStep`, `sniIter`)**: instantiates Algorithm 1 on
   `Matrix (Fin m) (Fin n) ℝ` (`r ≤ m`, `r ≤ n`) via `Matrix.householderLeadingCols` and
   `Matrix.householderUpperFactor`, proving upper triangularity of `S₁₃` and `S_nextᵀ`,
   column-orthonormality preservation, and rank bound `rank(Y_k) ≤ r`.
4. **Final SVD post-processing (`exists_svd_reorthogonalization`)**: factors `S_T = U_s * D * V_sᵀ`
   via `Matrix.exists_isBlockSVD` so `(U_T * U_s) * D * (V_T * V_s)ᵀ = Y_T` with
   column-orthonormal factors `U_T * U_s` and `V_T * V_s`.

## Main declarations

- `IsSNIStep`, `IsSNISequence`, `IsSNIStep.k_eq`, `IsSNIStep.sTwoThirds_eq`,
  `IsSNIStep.l_eq`, `IsSNIStep.yNext_eq`.
- `sniStep`, `sniIter`, `sniU`, `sniS`, `sniV`, `sniY`, `sniStep_isSNIStep`,
  `sniIter_isSNISequence`, `sniIter_orthonormal_U`, `sniIter_orthonormal_V`, `sniIter_rank_le`.
- `exists_svd_reorthogonalization`.

## Source correspondence

- `main.tex`:
  - Algorithm 1: `IsSNIStep`, `IsSNISequence`, `sniStep`, `sniIter`,
    `sniStep_k_eq`, `sniStep_sTwoThirds_eq`, `sniStep_l_eq`, `sniStep_yNext_eq`,
    `exists_svd_reorthogonalization`.

## Formalization Notes

- In `main.tex` (, Step 2, line 703), the
  displayed pseudocode writes `\dot{\bfA} = \nabla f(X_{i-1})` (both using `X_{i-1}` for
  `\bfY_{i-1}` and omitting the minus sign from `\dot{\bfA} \triangleq -\nabla f(\bfY)`
  `= \bfM - \bfY`, lines 349 and 444). `IsSNIStep` and `sniStep` use `Adot = M - Y`.
-/

public section

namespace Papers.arxiv_2202_06482

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section GeneralSNIStep

/-- Predicate expressing that `(U_next, S_next, V_next)` with intermediate factors
`(S₁₃, S₂₃)` arises from `(U, S, V)` by one valid thin-QR iteration of Algorithm 1 on target
matrix `M` with descent direction `Adot = M - U * S * Vᵀ`. -/
structure IsSNIStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (M : Matrix m n ℝ)
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (U_next : Matrix m r ℝ) (S_one_third : Matrix r r ℝ)
    (V_next : Matrix n r ℝ) (S_next : Matrix r r ℝ) : Prop where
  /-- Left factor `U_next` has orthonormal columns. -/
  orthonormal_U : IsColumnOrthonormal U_next
  /-- First thin QR factorization `U_next * S_{i-1+1/3} = U * S + (M - U * S * Vᵀ) * V`. -/
  qr_left : U_next * S_one_third = U * S + (M - U * S * Vᵀ) * V
  /-- Right factor `V_next` has orthonormal columns. -/
  orthonormal_V : IsColumnOrthonormal V_next
  /-- Second thin QR factorization
  `V_next * S_nextᵀ = V * S_{i-1+2/3}ᵀ + (M - U * S * Vᵀ)ᵀ * U_next`
  where `S_{i-1+2/3} = S_{i-1+1/3} - U_nextᵀ * ((M - U * S * Vᵀ) * V)`. -/
  qr_right :
    V_next * S_nextᵀ =
      V * (S_one_third - U_nextᵀ * ((M - U * S * Vᵀ) * V))ᵀ +
        (M - U * S * Vᵀ)ᵀ * U_next

/-- Algebraic simplification of Step 4 of Algorithm 1: when `Vᵀ * V = 1`,
`K = U * S + (M - U * S * Vᵀ) * V = M * V`. -/
theorem sniStep_k_eq {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M : Matrix m n ℝ) {U : Matrix m r ℝ} {S : Matrix r r ℝ}
    {V : Matrix n r ℝ} (hV : IsColumnOrthonormal V) :
    U * S + (M - U * S * Vᵀ) * V = M * V := by
  have hVV : Vᵀ * V = 1 := hV
  calc
    U * S + (M - U * S * Vᵀ) * V = U * S + (M * V - U * S * (Vᵀ * V)) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc]
    _ = U * S + (M * V - U * S) := by rw [hVV, Matrix.mul_one]
    _ = M * V := add_sub_cancel _ _

/-- Algebraic simplification of Step 6 of Algorithm 1: when `U_next * S₁₃ = U * S + Q` and
`U_nextᵀ * U_next = 1`, `S₂₃ = S₁₃ - U_nextᵀ * Q = U_nextᵀ * U * S`. -/
theorem sniStep_sTwoThirds_eq {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U U_next : Matrix m r ℝ} {S S_one_third : Matrix r r ℝ}
    {Q : Matrix m r ℝ} (hU_next : IsColumnOrthonormal U_next)
    (hqr : U_next * S_one_third = U * S + Q) :
    S_one_third - U_nextᵀ * Q = U_nextᵀ * U * S := by
  have hUU : U_nextᵀ * U_next = 1 := hU_next
  have hS13 : S_one_third = U_nextᵀ * U * S + U_nextᵀ * Q := by
    calc
      S_one_third = (U_nextᵀ * U_next) * S_one_third := by rw [hUU, Matrix.one_mul]
      _ = U_nextᵀ * (U_next * S_one_third) := by simp only [Matrix.mul_assoc]
      _ = U_nextᵀ * (U * S + Q) := by rw [hqr]
      _ = U_nextᵀ * U * S + U_nextᵀ * Q := by rw [Matrix.mul_add, Matrix.mul_assoc]
  rw [hS13, add_sub_cancel_right]

/-- Algebraic simplification of Step 7 of Algorithm 1: when `Vᵀ * V = 1`, `U_nextᵀ * U_next = 1`,
and `U_next * S₁₃ = U * S + (M - U * S * Vᵀ) * V`, we have `L = Mᵀ * U_next`. -/
theorem sniStep_l_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (M : Matrix m n ℝ) {U U_next : Matrix m r ℝ} {S S_one_third : Matrix r r ℝ}
    {V : Matrix n r ℝ} (hV : IsColumnOrthonormal V) (hU_next : IsColumnOrthonormal U_next)
    (hqr : U_next * S_one_third = U * S + (M - U * S * Vᵀ) * V) :
    V * (S_one_third - U_nextᵀ * ((M - U * S * Vᵀ) * V))ᵀ +
      (M - U * S * Vᵀ)ᵀ * U_next = Mᵀ * U_next := by
  rw [sniStep_sTwoThirds_eq hU_next hqr]
  have hVV : Vᵀ * V = 1 := hV
  calc
    V * (U_nextᵀ * U * S)ᵀ + (M - U * S * Vᵀ)ᵀ * U_next =
        V * Sᵀ * Uᵀ * U_next + (Mᵀ * U_next - V * Sᵀ * Uᵀ * U_next) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_assoc]
    _ = Mᵀ * U_next := add_sub_cancel _ _

/-- Identity `U_next * S₁₃ = M * V` for any valid Algorithm 1 step when `V` is column-orthonormal.
-/
theorem IsSNIStep.left_factor_mul_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    U_next * S_one_third = M * V :=
  hstep.qr_left.trans (sniStep_k_eq M hV)

/-- Identity `V_next * S_nextᵀ = Mᵀ * U_next` for any valid Algorithm 1 step when `V` is
column-orthonormal. -/
theorem IsSNIStep.right_factor_mul_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    V_next * S_nextᵀ = Mᵀ * U_next :=
  hstep.qr_right.trans (sniStep_l_eq M hV hstep.orthonormal_U hstep.qr_left)

/-- Exact closed-form expression `Y_next = U_next * S_next * V_nextᵀ = P_{U_next} * M` for the
updated low-rank iterate in Algorithm 1. -/
theorem IsSNIStep.yNext_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    U_next * S_next * V_nextᵀ = colProj U_next * M := by
  have hR := congrArg Matrix.transpose (hstep.right_factor_mul_eq hV)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at hR
  calc
    U_next * S_next * V_nextᵀ = U_next * (S_next * V_nextᵀ) := by simp only [Matrix.mul_assoc]
    _ = U_next * (U_nextᵀ * M) := by rw [hR]
    _ = colProj U_next * M := by simp only [colProj_def, Matrix.mul_assoc]

/-- A sequence `(U_i, S_i, V_i)` generated by Algorithm 1 starting from `(U₀, S₀, V₀)` where
every step `i ↦ i + 1` is a valid QR splitting step. -/
structure IsSNISequence {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (M : Matrix m n ℝ)
    (U : ℕ → Matrix m r ℝ) (S : ℕ → Matrix r r ℝ) (V : ℕ → Matrix n r ℝ) : Prop where
  /-- Initial left factor `U 0` has orthonormal columns. -/
  orthonormal_U₀ : IsColumnOrthonormal (U 0)
  /-- Initial right factor `V 0` has orthonormal columns. -/
  orthonormal_V₀ : IsColumnOrthonormal (V 0)
  /-- Each transition `i ↦ i + 1` is a valid Algorithm 1 step. -/
  step : ∀ i : ℕ, ∃ S_one_third : Matrix r r ℝ,
    IsSNIStep M (U i) (S i) (V i) (U (i + 1)) S_one_third (V (i + 1)) (S (i + 1))

theorem IsSNISequence.orthonormal_U {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) (i : ℕ) : IsColumnOrthonormal (U i) := by
  cases i with
  | zero => exact hseq.orthonormal_U₀
  | succ k =>
    obtain ⟨_, hk⟩ := hseq.step k
    exact hk.orthonormal_U

theorem IsSNISequence.orthonormal_V {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) (i : ℕ) : IsColumnOrthonormal (V i) := by
  cases i with
  | zero => exact hseq.orthonormal_V₀
  | succ k =>
    obtain ⟨_, hk⟩ := hseq.step k
    exact hk.orthonormal_V

end GeneralSNIStep

section ExplicitHouseholderSNI

private lemma isColumnOrthonormal_householderLeadingCols {r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin N) (Fin r) ℝ) :
    IsColumnOrthonormal (Matrix.householderLeadingCols hr A) := by
  have h := Matrix.isUnitaryCols_iff.mp (Matrix.isUnitaryCols_householderLeadingCols hr A)
  simpa [isColumnOrthonormal_def, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Explicit single-step update of Algorithm 1 on `Matrix (Fin m) (Fin n) ℝ` (`r ≤ m`, `r ≤ n`)
using thin Householder QR factorizations (`Matrix.householderLeadingCols` and
`Matrix.householderUpperFactor`). -/
noncomputable def sniStep {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (state : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  let U := state.1
  let S := state.2.1
  let V := state.2.2
  let Y := U * S * Vᵀ
  let Adot := M - Y
  let Q := Adot * V
  let K := U * S + Q
  let U_next := Matrix.householderLeadingCols hr_m K
  let S_one_third := Matrix.householderUpperFactor hr_m K
  let S_two_thirds := S_one_third - U_nextᵀ * Q
  let L := V * S_two_thirdsᵀ + Adotᵀ * U_next
  let V_next := Matrix.householderLeadingCols hr_n L
  let S_next := (Matrix.householderUpperFactor hr_n L)ᵀ
  (U_next, S_next, V_next)

/-- `sniStep` satisfies `IsSNIStep` and produces upper-triangular QR factors `S_{i-1+1/3}` and
`S_iᵀ`. -/
theorem sniStep_isSNIStep {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) :
    let K := U * S + (M - U * S * Vᵀ) * V
    let S_one_third := Matrix.householderUpperFactor hr_m K
    let next := sniStep hr_m hr_n M (U, S, V)
    IsSNIStep M U S V next.1 S_one_third next.2.2 next.2.1 ∧
      S_one_third.IsUpperTriangular ∧ next.2.1ᵀ.IsUpperTriangular := by
  dsimp only [sniStep]
  set K := U * S + (M - U * S * Vᵀ) * V
  set U_next := Matrix.householderLeadingCols hr_m K
  set S_one_third := Matrix.householderUpperFactor hr_m K
  set L := V * (S_one_third - U_nextᵀ * ((M - U * S * Vᵀ) * V))ᵀ +
    (M - U * S * Vᵀ)ᵀ * U_next
  refine ⟨⟨isColumnOrthonormal_householderLeadingCols hr_m K,
    Matrix.householderLeadingCols_mul_householderUpperFactor hr_m K,
    isColumnOrthonormal_householderLeadingCols hr_n L, ?_⟩,
    Matrix.isUpperTriangular_householderUpperFactor hr_m K, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact Matrix.householderLeadingCols_mul_householderUpperFactor hr_n L
  · rw [Matrix.transpose_transpose]
    exact Matrix.isUpperTriangular_householderUpperFactor hr_n L

/-- Multi-step trajectory `(U_i, S_i, V_i)` generated by iterating `sniStep` from `(U₀, S₀, V₀)`.
-/
@[expose] noncomputable def sniIter {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ
  | 0 => (U₀, S₀, V₀)
  | i + 1 => sniStep hr_m hr_n M (sniIter hr_m hr_n M U₀ S₀ V₀ i)

@[simp]
theorem sniIter_zero {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    sniIter hr_m hr_n M U₀ S₀ V₀ 0 = (U₀, S₀, V₀) := rfl

@[simp]
theorem sniIter_succ {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) :
    sniIter hr_m hr_n M U₀ S₀ V₀ (i + 1) =
      sniStep hr_m hr_n M (sniIter hr_m hr_n M U₀ S₀ V₀ i) := rfl

/-- Left column-orthonormal factor `U_i` at iteration `i` of `sniIter`. -/
noncomputable def sniU {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) : Matrix (Fin m) (Fin r) ℝ :=
  (sniIter hr_m hr_n M U₀ S₀ V₀ i).1

/-- Core `r × r` factor `S_i` at iteration `i` of `sniIter`. -/
noncomputable def sniS {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  (sniIter hr_m hr_n M U₀ S₀ V₀ i).2.1

/-- Right column-orthonormal factor `V_i` at iteration `i` of `sniIter`. -/
noncomputable def sniV {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  (sniIter hr_m hr_n M U₀ S₀ V₀ i).2.2

/-- Low-rank matrix iterate `Y_i = U_i * S_i * V_iᵀ` at iteration `i` of `sniIter`. -/
@[expose] noncomputable def sniY {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  sniU hr_m hr_n M U₀ S₀ V₀ i * sniS hr_m hr_n M U₀ S₀ V₀ i * (sniV hr_m hr_n M U₀ S₀ V₀ i)ᵀ

theorem sniY_eq {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) :
    sniY hr_m hr_n M U₀ S₀ V₀ i =
      sniU hr_m hr_n M U₀ S₀ V₀ i * sniS hr_m hr_n M U₀ S₀ V₀ i *
        (sniV hr_m hr_n M U₀ S₀ V₀ i)ᵀ := rfl

/-- When `U₀` and `V₀` are column-orthonormal, `(sniU, sniS, sniV)` satisfies `IsSNISequence`.
-/
theorem sniIter_isSNISequence {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : IsColumnOrthonormal U₀) (hV₀ : IsColumnOrthonormal V₀) :
    IsSNISequence M (sniU hr_m hr_n M U₀ S₀ V₀) (sniS hr_m hr_n M U₀ S₀ V₀)
      (sniV hr_m hr_n M U₀ S₀ V₀) := by
  refine ⟨hU₀, hV₀, fun i ↦ ?_⟩
  obtain ⟨hstep, _, _⟩ :=
    sniStep_isSNIStep hr_m hr_n M
      (sniU hr_m hr_n M U₀ S₀ V₀ i) (sniS hr_m hr_n M U₀ S₀ V₀ i) (sniV hr_m hr_n M U₀ S₀ V₀ i)
  exact ⟨_, hstep⟩

/-- Every iterate `Y_i = U_i * S_i * V_iᵀ` of `sniIter` has rank at most `r`. -/
theorem sniIter_rank_le {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) :
    (sniY hr_m hr_n M U₀ S₀ V₀ i).rank ≤ r := by
  rw [sniY]
  have h1 := Matrix.rank_mul_le_right
    (sniU hr_m hr_n M U₀ S₀ V₀ i * sniS hr_m hr_n M U₀ S₀ V₀ i)
    (sniV hr_m hr_n M U₀ S₀ V₀ i)ᵀ
  have h2 : (sniV hr_m hr_n M U₀ S₀ V₀ i)ᵀ.rank ≤ r := by
    rw [Matrix.rank_transpose]
    simpa using Matrix.rank_le_width (sniV hr_m hr_n M U₀ S₀ V₀ i)
  exact h1.trans h2

end ExplicitHouseholderSNI

section FinalSVDPostProcessing

/-- Step 13 of Algorithm 1: given column-orthonormal `U : Matrix m r ℝ`, `V : Matrix n r ℝ` and
an `r × r` core matrix `S`, performing a full SVD `S = U_s * diagonal σ * V_sᵀ` yields
column-orthonormal factors `U * U_s` and `V * V_s` and a nonnegative diagonal matrix `diagonal σ`
such that `(U * U_s) * diagonal σ * (V * V_s)ᵀ = U * S * Vᵀ`. -/
theorem exists_svd_reorthogonalization {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (S : Matrix r r ℝ) :
    ∃ (U_s V_s : Matrix r r ℝ) (σ : r → ℝ),
      IsColumnOrthonormal U_s ∧ IsColumnOrthonormal V_s ∧
      (∀ i : r, 0 ≤ σ i) ∧
      S = U_s * Matrix.diagonal σ * V_sᵀ ∧
      IsColumnOrthonormal (U * U_s) ∧ IsColumnOrthonormal (V * V_s) ∧
      (U * U_s) * Matrix.diagonal σ * (V * V_s)ᵀ = U * S * Vᵀ := by
  obtain ⟨eRow, eCol, U_s, d, V_s₀, hsvd⟩ := Matrix.exists_isBlockSVD S
  let p : Equiv.Perm r := eCol.symm.trans eRow
  let P : Matrix r r ℝ := Matrix.of fun i j ↦ if p i = j then 1 else 0
  let V_s : Matrix r r ℝ := V_s₀ * P
  let σ : r → ℝ := fun i ↦ Sum.elim d (fun _ ↦ (0 : ℝ)) (eRow.symm i)
  have hUs_orth : IsColumnOrthonormal U_s := hsvd.transpose_mul_left
  have hVs0_orth : IsColumnOrthonormal V_s₀ := hsvd.transpose_mul_right
  have hP_orth : IsColumnOrthonormal P := by
    rw [isColumnOrthonormal_def]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (p.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : ¬ (p k = i) := fun h ↦ hk (p.injective (h.trans (p.apply_symm_apply i).symm))
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ (p.symm i)) hi
  have hVs_orth : IsColumnOrthonormal V_s := isColumnOrthonormal_mul hVs0_orth hP_orth
  have hσ_nonneg : ∀ i : r, 0 ≤ σ i := by
    intro i
    dsimp only [σ]
    cases eRow.symm i with
    | inl j => exact le_of_lt (hsvd.pos j)
    | inr _ => exact le_rfl
  have h_diag_eq :
      Matrix.reindex eRow eCol (Matrix.fromBlocks (Matrix.diagonal d) 0 0 0) =
        Matrix.diagonal σ * Pᵀ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, P, Matrix.of_apply, σ, p, Equiv.trans_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      by_cases hmatch : eCol.symm j = eRow.symm i
      · have hp : eRow (eCol.symm j) = i := by
          rw [hmatch]
          exact eRow.apply_symm_apply i
        simp only [hp, ↓reduceIte, mul_one, Matrix.submatrix_apply]
        cases h : eRow.symm i <;> simp [hmatch, h]
      · have hp : ¬ (eRow (eCol.symm j) = i) := fun h ↦
          hmatch (eRow.injective (h.trans (eRow.apply_symm_apply i).symm))
        simp only [hp, ↓reduceIte, mul_zero, Matrix.submatrix_apply]
        cases h1 : eRow.symm i with
        | inl a =>
          cases h2 : eCol.symm j with
          | inl c =>
            have hac : a ≠ c := fun h ↦ hmatch (by rw [h1, h2, h])
            simp [Matrix.diagonal_apply_ne d hac]
          | inr d' => simp
        | inr b =>
          cases h2 : eCol.symm j with
          | inl c => simp
          | inr d' => simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hS_eq : S = U_s * Matrix.diagonal σ * V_sᵀ := by
    calc
      S = U_s * Matrix.reindex eRow eCol (Matrix.fromBlocks (Matrix.diagonal d) 0 0 0) * V_s₀ᵀ :=
        hsvd.eq_mul
      _ = U_s * (Matrix.diagonal σ * Pᵀ) * V_s₀ᵀ := by rw [h_diag_eq]
      _ = U_s * Matrix.diagonal σ * (V_s₀ * P)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨U_s, V_s, σ, hUs_orth, hVs_orth, hσ_nonneg, hS_eq,
    isColumnOrthonormal_mul hU hUs_orth, isColumnOrthonormal_mul hV hVs_orth, ?_⟩
  calc
    (U * U_s) * Matrix.diagonal σ * (V * V_s)ᵀ =
        U * (U_s * Matrix.diagonal σ * V_sᵀ) * Vᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U * S * Vᵀ := by rw [← hS_eq]

end FinalSVDPostProcessing

end Papers.arxiv_2202_06482
