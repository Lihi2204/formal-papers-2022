module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oja's Online PCA Differential Equation, Orthogonality Invariance, and Equilibrium Set

Formalization of Sections 1.1, 2.1, 2.2, 4.1 (equilibrium set and signed permutation
cardinality), and 4.3 (Oja–Brockett and LLG vector fields on `O(n)`) of Jian-Guo Liu and Zibu
Liu, *Convergence of Oja's online principal component flow* (`arXiv:2202.11308`).

## Main declarations

- `diagUnit`: coordinate diagonal matrix `E_j` with `1` at `(j, j)` and `0` elsewhere.
- `ojaSkew`: skew-symmetric matrix `Σ(A, Q) = ∑_{k < j} (E_j Qᵀ A Q E_k - E_k Qᵀ A Q E_j)`.
- `ojaField`: full Oja SGA matrix vector field `G(A, Q) = A Q - Q Qᵀ A Q + Q Σ(A, Q)`.
- `ojaFlowField`: simplified flow vector field `F(A, Q) = Q Σ(A, Q)` on `O(n)`.
- `ojaUpperTri`: upper-triangular matrix `T(A, Q)` satisfying `A Q - Q T(A, Q) = G(A, Q)`.
- `ojaFullODE_eq_ojaField`, `ojaField_col`, `ojaField_eq_ojaFlowField_of_mem_orthogonalGroup`,
  `ojaField_eq_sub_mul_ojaUpperTri`, `ojaFlowField_eq_sub_mul_ojaUpperTri`: algebraic
  reformulations `(1.5)`–`(1.6) = (2.1) = (2.5)` and `(5.5)`.
- `riccatiGram_hasDerivAt_of_ojaField`, `mem_orthogonalGroup_of_hasDerivAt_ojaField`,
  `mem_orthogonalGroup_of_hasDerivAt_mul_skew`, `mem_orthogonalGroup_of_hasDerivAt_ojaFlowField`:
  matrix Riccati ODE `(2.4)` and orthogonality invariance on `O(n)` (Lemma 1.1).
- `signedPermSet`, `card_signedPermSet`, `mem_signedPermSet_iff_offDiag_eq_zero`: finite
  equilibrium set `E = {diag(ε) P : ε ∈ {±1}^n, P ∈ S_n}` with `|E| = 2^n * n!` and
  characterization of orthogonal matrices diagonalizing `diag(λ)`.
- `brockettField`, `ojaLLGField`, `brockettLLGField`: Oja–Brockett gradient vector field
  `A Q N - Q N Qᵀ A Q` and the two Stiefel-manifold LLG vector fields `\eqref{eq:LLGtildeg}` and
  `\eqref{eq:LLGg}`.

## Source correspondence

- Equations `(1.5)`–`(1.6)` and Lemma 1.1 (, Section 1.1 & Section 2.1):
  `ojaField`, `ojaField_col`, `ojaFullODE_eq_ojaField`, `riccatiGram_hasDerivAt_of_ojaField`,
  `mem_orthogonalGroup_of_hasDerivAt_ojaField`.
- Equations `(2.1)`–`(2.7)`:
  `ojaSkew`, `ojaSkew_eq_sum`, `ojaField`, `ojaFlowField`,
  `ojaField_eq_ojaFlowField_of_mem_orthogonalGroup`.
- Equation `\eqref{def:E}` and Lemma 4.2(iv): `signedPermSet`,
  `card_signedPermSet`, `mem_signedPermSet_iff_offDiag_eq_zero`.
- Equations `\eqref{eq:LLGtildeg}`, `\eqref{eq:LLGg}`, and `\eqref{def:T}`:
  `ojaLLGField`, `brockettField`, `brockettLLGField`, `ojaUpperTri`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

namespace Papers.arxiv_2202_11308

section FrobeniusContinuity

variable {n : ℕ}

/-- Coordinate projection `M ↦ M r c` as a continuous linear map under the Frobenius norm. -/
def matrixEntryCLM (r c : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hsq : (M r c) ^ 2 ≤ ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        calc (M r c) ^ 2 = M r c * M r c := sq _
          _ ≤ ∑ j : Fin n, M r j * M r j :=
              Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (M r j)) (Finset.mem_univ c)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * M i j :=
              Finset.single_le_sum
                (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (M i j))
                (Finset.mem_univ r)
      change |M r c| ≤ ‖M‖
      nlinarith [sq_abs (M r c), abs_nonneg (M r c), norm_nonneg M]

@[simp]
theorem matrixEntryCLM_apply (r c : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntryCLM r c M = M r c := by rfl

/-- Matrix transposition as a continuous linear map under the Frobenius norm. -/
def matrixTransposeCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }
    1
    fun M ↦ by
      rw [one_mul]
      have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simpa [Matrix.transpose_apply] using
          (Finset.sum_comm (f := fun i j : Fin n ↦ M j i * M j i))
      change ‖Mᵀ‖ ≤ ‖M‖
      nlinarith [norm_nonneg Mᵀ, norm_nonneg M]

@[simp]
theorem matrixTransposeCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixTransposeCLM M = Mᵀ := by rfl

/-- Matrix trace as a continuous linear map under the Frobenius norm. -/
def matrixTraceCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin n, matrixEntryCLM i i

@[simp]
theorem matrixTraceCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixTraceCLM M = M.trace := by
  simp [matrixTraceCLM, Matrix.trace, Matrix.diag]

/-- Matrix transpose is continuous under the Frobenius topology. -/
theorem continuous_matrixTranspose :
    Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  matrixTransposeCLM.continuous

/-- Matrix trace is continuous under the Frobenius topology. -/
theorem continuous_matrixTrace :
    Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) = matrixTraceCLM := by
    funext M; exact (matrixTraceCLM_apply M).symm
  rw [heq]
  exact matrixTraceCLM.continuous

/-- Coordinate projection `M ↦ M r c` is continuous under the Frobenius topology. -/
theorem continuous_matrixEntry (r c : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) :=
  (matrixEntryCLM r c).continuous

private lemma matrix_eq_sum_single (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ r : Fin n, ∑ c : Fin n, (M r c) • Matrix.single r c (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : β))
  | insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A function into `Matrix (Fin n) (Fin n) ℝ` is continuous under the Frobenius norm iff every
entry is continuous. -/
theorem continuous_matrix_of_entries {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ r c : Fin n, Continuous fun x ↦ f x r c) :
    Continuous f := by
  have heq : f = fun x ↦ ∑ r : Fin n, ∑ c : Fin n, (f x r c) • Matrix.single r c (1 : ℝ) := by
    funext x; exact matrix_eq_sum_single (f x)
  rw [heq]
  exact continuous_sum_finset Finset.univ fun r _ ↦ continuous_sum_finset Finset.univ fun c _ ↦
    (hf r c).smul continuous_const

/-- Entrywise characterization of `HasDerivAt` for curves in `Matrix (Fin n) (Fin n) ℝ` under the
Frobenius norm. -/
theorem hasDerivAt_matrix_iff {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ r c : Fin n, HasDerivAt (fun s ↦ f s r c) (f' r c) t := by
  constructor
  · intro hf r c
    exact (matrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt t hf
  · intro hf
    have heq : f = fun s ↦ ∑ r : Fin n, ∑ c : Fin n, (f s r c) • Matrix.single r c (1 : ℝ) := by
      funext s; exact matrix_eq_sum_single (f s)
    have heq' : f' = ∑ r : Fin n, ∑ c : Fin n, (f' r c) • Matrix.single r c (1 : ℝ) :=
      matrix_eq_sum_single f'
    rw [heq, heq']
    exact HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun c _ ↦
      (hf r c).smul_const (Matrix.single r c (1 : ℝ))

/-- Product rule for `ℝ → Matrix (Fin n) (Fin n) ℝ` under the Frobenius norm. -/
theorem hasDerivAt_matrix_mul {f g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' g' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  rw [hasDerivAt_matrix_iff] at hf hg ⊢
  intro r c
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hf r k).mul (hg k c)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Transpose rule for `ℝ → Matrix (Fin n) (Fin n) ℝ` under the Frobenius norm. -/
theorem hasDerivAt_matrix_transpose {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  matrixTransposeCLM.hasFDerivAt.comp_hasDerivAt t hf

end FrobeniusContinuity

section MatrixDefs

variable {n : ℕ}

/-- The diagonal matrix `E_j` with `1` at entry `(j, j)` and `0` elsewhere. -/
def diagUnit (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single j j (1 : ℝ)

theorem diagUnit_def (j : Fin n) : diagUnit j = Matrix.single j j (1 : ℝ) := by rfl

@[simp]
theorem diagUnit_apply (j r c : Fin n) :
    diagUnit j r c = if r = j ∧ c = j then 1 else 0 := by
  simp only [diagUnit, Matrix.single, Matrix.of_apply]
  by_cases h1 : r = j <;> by_cases h2 : c = j
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

@[simp]
theorem diagUnit_transpose (j : Fin n) : (diagUnit j)ᵀ = diagUnit j := by
  ext r c
  simp [and_comm]

@[simp]
theorem diagUnit_mul_diagUnit (j : Fin n) : diagUnit j * diagUnit j = diagUnit j := by
  ext r c
  simp only [Matrix.mul_apply, diagUnit_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hr : r = j <;> by_cases hc : c = j <;> simp [hr, hc]
  · intro x _ hxj; simp [hxj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma diagUnit_mul_mul_diagUnit_apply (a b : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    (diagUnit a * M * diagUnit b) r c = if r = a ∧ c = b then M a b else 0 := by
  simp only [Matrix.mul_apply, diagUnit_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · by_cases hr : r = a <;> by_cases hc : c = b <;> simp [hr, hc]
    · intro y _ hya; simp [hya]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro x _ hxb; simp [hxb]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The skew-symmetric matrix `Σ(A, Q) = ∑_{k < j} (E_j Qᵀ A Q E_k - E_k Qᵀ A Q E_j)`
from `\eqref{def:G}`. Entrywise, `(Σ(A, Q))_{r, c}` equals `(Qᵀ A Q)_{r, c}` for `c < r`,
`-(Qᵀ A Q)_{r, c}` for `r < c`, and `0` on the diagonal. -/
def ojaSkew (A Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if c < r then (Qᵀ * A * Q) r c
    else if r < c then -((Qᵀ * A * Q) r c)
    else 0

theorem ojaSkew_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaSkew A Q = Matrix.of fun r c ↦
      if c < r then (Qᵀ * A * Q) r c
      else if r < c then -((Qᵀ * A * Q) r c)
      else 0 := by rfl

@[simp]
theorem ojaSkew_apply (A Q : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    ojaSkew A Q r c =
      if c < r then (Qᵀ * A * Q) r c
      else if r < c then -((Qᵀ * A * Q) r c)
      else 0 := by rfl

/-- `ojaSkew` equals the double sum `∑_{j} ∑_{k < j} (E_j Qᵀ A Q E_k - E_k Qᵀ A Q E_j)`
matching equation `\eqref{def:G}` of the paper. -/
theorem ojaSkew_eq_sum (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaSkew A Q =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
        (diagUnit j * (Qᵀ * A * Q) * diagUnit k - diagUnit k * (Qᵀ * A * Q) * diagUnit j) := by
  ext r c
  simp only [ojaSkew_apply, Matrix.sum_apply, Matrix.sub_apply, diagUnit_mul_mul_diagUnit_apply]
  by_cases hcr : c < r
  · rw [ite_eq_left hcr]
    symm
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · have hnot : ¬ (r = c ∧ c = r) := fun h ↦ (ne_of_gt hcr) h.1
        simp [hnot]
      · intro k _ hkc
        have h2 : ¬ (r = k ∧ c = r) := fun h ↦ (ne_of_gt hcr) h.2.symm
        simp [hkc.symm, h2]
      · intro hc
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr⟩) hc
    · intro j _ hjr
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k < j := (Finset.mem_filter.mp hk).2
      have h1 : ¬ (r = j ∧ c = k) := fun h ↦ hjr h.1.symm
      have h2 : ¬ (r = k ∧ c = j) := fun h ↦ by
        rcases h with ⟨rfl, rfl⟩
        exact lt_asymm hcr hkj
      simp [h1, h2]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right hcr]
    by_cases hrc : r < c
    · rw [ite_eq_left hrc]
      symm
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · have hnot : ¬ (r = c ∧ c = r) := fun h ↦ (ne_of_lt hrc) h.1
          simp [hnot]
        · intro k _ hkr
          have h1 : ¬ (r = c ∧ c = k) := fun h ↦ (ne_of_lt hrc) h.1
          simp [h1, hkr.symm]
        · intro hr
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrc⟩) hr
      · intro j _ hjc
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k < j := (Finset.mem_filter.mp hk).2
        have h1 : ¬ (r = j ∧ c = k) := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩
          exact lt_asymm hrc hkj
        have h2 : ¬ (r = k ∧ c = j) := fun h ↦ hjc h.2.symm
        simp [h1, h2]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · rw [ite_eq_right hrc]
      have hreq : r = c := le_antisymm (not_lt.mp hcr) (not_lt.mp hrc)
      subst hreq
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k < j := (Finset.mem_filter.mp hk).2
      have h1 : ¬ (r = j ∧ r = k) := fun h ↦ (ne_of_lt hkj) (h.2.symm.trans h.1)
      have h2 : ¬ (r = k ∧ r = j) := fun h ↦ (ne_of_lt hkj) (h.1.symm.trans h.2)
      simp [h1, h2]

/-- If `A` is symmetric, then `ojaSkew A Q` is skew-symmetric (`(ojaSkew A Q)ᵀ = -ojaSkew A Q`). -/
theorem ojaSkew_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Q : Matrix (Fin n) (Fin n) ℝ) : (ojaSkew A Q)ᵀ = -ojaSkew A Q := by
  have hsym : (Qᵀ * A * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  ext r c
  simp only [Matrix.transpose_apply, Matrix.neg_apply, ojaSkew_apply]
  have hcr : (Qᵀ * A * Q) c r = (Qᵀ * A * Q) r c := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym.eq r) c
  by_cases h1 : r < c
  · have h2 : ¬ c < r := not_lt_of_gt h1
    simp [h1, h2, hcr]
  · by_cases h2 : c < r
    · simp [h1, h2, hcr]
    · simp [h1, h2]

/-- The full Oja SGA matrix vector field `G(A, Q) = A Q - Q Qᵀ A Q + Q Σ(A, Q)`
from `\eqref{def:G}`. -/
def ojaField (A Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * Q - Q * Qᵀ * A * Q + Q * ojaSkew A Q

theorem ojaField_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaField A Q = A * Q - Q * Qᵀ * A * Q + Q * ojaSkew A Q := by rfl

/-- The simplified Stiefel-manifold Oja vector field `F(A, Q) = Q Σ(A, Q)` of `\eqref{def:F}`. -/
def ojaFlowField (A Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * ojaSkew A Q

theorem ojaFlowField_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaFlowField A Q = Q * ojaSkew A Q := by rfl

/-- The upper-triangular matrix `T(A, Q)` from `\eqref{def:T}`: entry `(r, c)` is
`2 (Qᵀ A Q)_{r, c}` for `r < c`, `(Qᵀ A Q)_{r, r}` for `r = c`, and `0` for `c < r`. -/
def ojaUpperTri (A Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r < c then 2 * (Qᵀ * A * Q) r c
    else if r = c then (Qᵀ * A * Q) r c
    else 0

theorem ojaUpperTri_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaUpperTri A Q = Matrix.of fun r c ↦
      if r < c then 2 * (Qᵀ * A * Q) r c
      else if r = c then (Qᵀ * A * Q) r c
      else 0 := by rfl

@[simp]
theorem ojaUpperTri_apply (A Q : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    ojaUpperTri A Q r c =
      if r < c then 2 * (Qᵀ * A * Q) r c
      else if r = c then (Qᵀ * A * Q) r c
      else 0 := by rfl

/-- `ojaUpperTri A Q` is upper triangular (`BlockTriangular id`). -/
theorem ojaUpperTri_isUpperTriangular (A Q : Matrix (Fin n) (Fin n) ℝ) :
    (ojaUpperTri A Q).BlockTriangular id := by
  intro r c hrc
  have hlt : c < r := hrc
  simp [ojaUpperTri_apply, not_lt_of_gt hlt, ne_of_gt hlt]

/-- Algebraic identity `\eqref{def:T}`: `T(A, Q) = Qᵀ A Q - Σ(A, Q)`. -/
theorem ojaUpperTri_eq_sub_ojaSkew (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaUpperTri A Q = Qᵀ * A * Q - ojaSkew A Q := by
  ext r c
  simp only [ojaUpperTri_apply, Matrix.sub_apply, ojaSkew_apply]
  by_cases hlt : r < c
  · have hgt : ¬ c < r := not_lt_of_gt hlt
    simp [hlt, hgt]; ring
  · by_cases heq : r = c
    · subst heq; simp
    · have hgt : c < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      simp [hlt, heq, hgt]

/-- Algebraic equivalence `\eqref{eq:rewriteODE}`: `G(A, Q) = A Q - Q T(A, Q)`. -/
theorem ojaField_eq_sub_mul_ojaUpperTri (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaField A Q = A * Q - Q * ojaUpperTri A Q := by
  rw [ojaField_def, ojaUpperTri_eq_sub_ojaSkew, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- On `O(n)`, the full SGA vector field `G(A, Q)` coincides with the simplified flow field
`F(A, Q) = Q Σ(A, Q)` (`\eqref{eq:smpODE}`). -/
theorem ojaField_eq_ojaFlowField_of_mem_orthogonalGroup (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaField A Q = ojaFlowField A Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  rw [ojaField_def, ojaFlowField_def, hQQ, Matrix.one_mul, sub_self, zero_add]

/-- On `O(n)`, `F(A, Q) = A Q - Q T(A, Q)` (reformulation `\eqref{eq:rewriteODE}`). -/
theorem ojaFlowField_eq_sub_mul_ojaUpperTri (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaFlowField A Q = A * Q - Q * ojaUpperTri A Q := by
  rw [← ojaField_eq_ojaFlowField_of_mem_orthogonalGroup A hQ, ojaField_eq_sub_mul_ojaUpperTri]

/-- Column-wise equivalence between `\eqref{eq:ndODE}` and `\eqref{eq:mtrxODE}`:
the `j`-th column of `G(A, Q)` equals
`A q_j - (q_j · A q_j) q_j - 2 ∑_{i < j} (q_i · A q_j) q_i`. -/
theorem ojaField_col (A Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (ojaField A Q).col j =
      A *ᵥ Q.col j - (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) • Q.col j -
        (2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
          (Q.col i ⬝ᵥ (A *ᵥ Q.col j)) • Q.col i := by
  rw [ojaField_eq_sub_mul_ojaUpperTri]
  ext r
  simp only [Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  have hmul : (A * Q) r j = (A *ᵥ Q.col j) r := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hqAq (i : Fin n) : (Qᵀ * A * Q) i j = Q.col i ⬝ᵥ (A *ᵥ Q.col j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hQT : (Q * ojaUpperTri A Q) r j =
      Q r j * (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
          2 * (Q r i * (Q.col i ⬝ᵥ (A *ᵥ Q.col j))) := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : Q r j * ojaUpperTri A Q j j = Q r j * (Q.col j ⬝ᵥ (A *ᵥ Q.col j)) := by
      simp [ojaUpperTri_apply, hqAq]
    rw [hdiag]
    congr 1
    have hsub : Finset.univ.filter (fun i : Fin n ↦ i < j) ⊆ Finset.univ.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hi).2
      simp only [ojaUpperTri_apply, hij, ↓reduceIte, hqAq]
      ring
    · intro i hi hni
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬ i < j := fun h ↦ hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [ojaUpperTri_apply, hnotlt, hne]
  rw [hmul, hQT, Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
        2 * (Q r i * (Q.col i ⬝ᵥ (A *ᵥ Q.col j))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j),
        2 * ((Q.col i ⬝ᵥ (A *ᵥ Q.col j)) * Q r i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Matrix reformulation `(1.6) = (2.1)`: the original matrix ODE right-hand side equals
`ojaField`. -/
theorem ojaFullODE_eq_ojaField (A Q : Matrix (Fin n) (Fin n) ℝ) :
    A * Q - Q * ∑ j : Fin n, diagUnit j * Qᵀ * A * Q * diagUnit j -
      (2 : ℝ) • (Q * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
        diagUnit k * Qᵀ * A * Q * diagUnit j) = ojaField A Q := by
  rw [ojaField_eq_sub_mul_ojaUpperTri]
  have hsum :
      (∑ j : Fin n, diagUnit j * Qᵀ * A * Q * diagUnit j) +
        (2 : ℝ) • ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          diagUnit k * Qᵀ * A * Q * diagUnit j = ojaUpperTri A Q := by
    ext r c
    have hsingle (a b : Fin n) :
        (diagUnit a * Qᵀ * A * Q * diagUnit b) r c =
          if r = a ∧ c = b then (Qᵀ * A * Q) a b else 0 := by
      have hassoc : diagUnit a * Qᵀ * A * Q * diagUnit b =
          diagUnit a * (Qᵀ * A * Q) * diagUnit b := by simp only [Matrix.mul_assoc]
      rw [hassoc, diagUnit_mul_mul_diagUnit_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hsingle,
      ojaUpperTri_apply]
    by_cases hlt : r < c
    · rw [ite_eq_left hlt]
      have h1 : (∑ j : Fin n, if r = j ∧ c = j then (Qᵀ * A * Q) j j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ (ne_of_lt hlt) (h.1.trans h.2.symm)
      have h2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          if r = k ∧ c = j then (Qᵀ * A * Q) k j else 0) = (Qᵀ * A * Q) r c := by
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro k _ hkr; exact ite_eq_right fun h ↦ hkr h.1.symm
          · intro hr; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩) hr
        · intro j _ hjc
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hjc h.2.symm
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [h1, h2, zero_add]
    · rw [ite_eq_right hlt]
      have h2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          if r = k ∧ c = j then (Qᵀ * A * Q) k j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦
          ite_eq_right fun h ↦ by
            rcases h with ⟨rfl, rfl⟩
            exact hlt (Finset.mem_filter.mp hk).2
      rw [h2, mul_zero, add_zero]
      by_cases heq : r = c
      · subst heq
        rw [ite_eq_left rfl, Finset.sum_eq_single r]
        · simp
        · intro j _ hjr; exact ite_eq_right fun h ↦ hjr h.1.symm
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rw [ite_eq_right heq]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ heq (h.1.trans h.2.symm)
  calc A * Q - Q * ∑ j : Fin n, diagUnit j * Qᵀ * A * Q * diagUnit j -
        (2 : ℝ) • (Q * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          diagUnit k * Qᵀ * A * Q * diagUnit j)
      = A * Q - Q * ((∑ j : Fin n, diagUnit j * Qᵀ * A * Q * diagUnit j) +
          (2 : ℝ) • ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            diagUnit k * Qᵀ * A * Q * diagUnit j) := by
        rw [Matrix.mul_add, Matrix.mul_smul]
        abel
    _ = A * Q - Q * ojaUpperTri A Q := by rw [hsum]

/-- Continuous dependence of `ojaSkew A` on `Q` under the Frobenius topology. -/
theorem continuous_ojaSkew (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ojaSkew A) := by
  refine continuous_matrix_of_entries fun r c ↦ ?_
  have hQ : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Qᵀ * A * Q) r c) :=
    (continuous_matrixEntry r c).comp
      ((continuous_matrixTranspose.mul continuous_const).mul continuous_id)
  simp only [ojaSkew_apply]
  split_ifs
  · exact hQ
  · exact hQ.neg
  · exact continuous_const

/-- Continuous dependence of `ojaFlowField A` on `Q` under the Frobenius topology. -/
theorem continuous_ojaFlowField (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ojaFlowField A) :=
  continuous_id.mul (continuous_ojaSkew A)

/-- Continuous dependence of `ojaField A` on `Q` under the Frobenius topology. -/
theorem continuous_ojaField (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ojaField A) := by
  have h1 : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ A * Q) :=
    continuous_const.mul continuous_id
  have h2 : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q * Qᵀ * A * Q) :=
    (((continuous_id.mul continuous_matrixTranspose).mul continuous_const).mul continuous_id)
  exact (h1.sub h2).add (continuous_ojaFlowField A)

end MatrixDefs

section OrthogonalityInvariance

variable {n : ℕ}

/-- Along any solution `Q` of `\eqref{eq:mtrxODE}` (`\dot Q = G(A, Q)`) with symmetric `A`,
`P(t) = Q(t) Q(t)ᵀ` satisfies the matrix Riccati ODE `\dot P = A P + P A - 2 P A P`
(`\eqref{eq:RED}`). -/
theorem riccatiGram_hasDerivAt_of_ojaField {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (ojaField A (Q t)) t) :
    HasDerivAt (fun s ↦ Q s * (Q s)ᵀ)
      (A * (Q t * (Q t)ᵀ) + (Q t * (Q t)ᵀ) * A -
        (2 : ℝ) • ((Q t * (Q t)ᵀ) * A * (Q t * (Q t)ᵀ))) t := by
  have hprod := hasDerivAt_matrix_mul hQ (hasDerivAt_matrix_transpose hQ)
  have hskew := ojaSkew_transpose hA (Q t)
  have hsimp :
      ojaField A (Q t) * (Q t)ᵀ + Q t * (ojaField A (Q t))ᵀ =
        A * (Q t * (Q t)ᵀ) + (Q t * (Q t)ᵀ) * A -
          (2 : ℝ) • ((Q t * (Q t)ᵀ) * A * (Q t * (Q t)ᵀ)) := by
    rw [ojaField_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, hskew, Matrix.neg_mul]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.mul_assoc, two_smul]
    abel
  rwa [hsimp] at hprod

/-- If `A` is symmetric and `Q : ℝ → Matrix (Fin n) (Fin n) ℝ` solves `\dot Q = G(A, Q)` on
`[0, ∞)` with `Q 0 ∈ O(n)`, then `Q t ∈ O(n)` for all `t ≥ 0`
(Lemma ). -/
theorem mem_orthogonalGroup_of_hasDerivAt_ojaField {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ0 : Q 0 ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaField A (Q t)) t) (t : ℝ) (ht : 0 ≤ t) :
    Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Q s * (Q s)ᵀ
  let D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ P s - 1
  have hP_cont : ContinuousOn P (Set.Icc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · exact fun s hs ↦ (hQ s hs.1).continuousAt.continuousWithinAt
    · exact continuous_matrixTranspose.comp_continuousOn fun s hs ↦
        (hQ s hs.1).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn D (Set.Icc 0 t) := hP_cont.sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  let K : ℝ := 2 * (1 + M) * ‖A‖
  have hD_zero : D 0 = 0 := by
    simp [D, P, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ0]
  have hD_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt D (A * D s - D s * A - (2 : ℝ) • (P s * A * D s)) (Set.Ici s) s := by
    intro s hs
    have hdP := (riccatiGram_hasDerivAt_of_ojaField hA (hQ s hs.1)).sub_const
      (1 : Matrix (Fin n) (Fin n) ℝ)
    have halg :
        A * P s + P s * A - (2 : ℝ) • (P s * A * P s) =
          A * D s - D s * A - (2 : ℝ) • (P s * A * D s) := by
      have hPeq : P s = D s + 1 := by simp [D]
      simp only [hPeq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        smul_add, two_smul]
      abel
    rw [halg] at hdP
    exact hdP.hasDerivWithinAt
  have hD_bound : ∀ s ∈ Set.Ico 0 t,
      ‖A * D s - D s * A - (2 : ℝ) • (P s * A * D s)‖ ≤ K * ‖D s‖ := by
    intro s hs
    have hPs : ‖P s‖ ≤ M := hM s ⟨hs.1, hs.2.le⟩
    have h1 : ‖A * D s‖ ≤ ‖A‖ * ‖D s‖ := norm_mul_le A (D s)
    have h2 : ‖D s * A‖ ≤ ‖D s‖ * ‖A‖ := norm_mul_le (D s) A
    have h3 : ‖P s * A * D s‖ ≤ M * ‖A‖ * ‖D s‖ := by
      calc ‖P s * A * D s‖ ≤ ‖P s * A‖ * ‖D s‖ := norm_mul_le _ _
        _ ≤ (‖P s‖ * ‖A‖) * ‖D s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ M * ‖A‖ * ‖D s‖ := by gcongr
    calc ‖A * D s - D s * A - (2 : ℝ) • (P s * A * D s)‖
        ≤ ‖A * D s - D s * A‖ + ‖(2 : ℝ) • (P s * A * D s)‖ := norm_sub_le _ _
      _ ≤ (‖A * D s‖ + ‖D s * A‖) + 2 * ‖P s * A * D s‖ := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (‖A‖ * ‖D s‖ + ‖D s‖ * ‖A‖) + 2 * (M * ‖A‖ * ‖D s‖) := by linarith
      _ = K * ‖D s‖ := by simp only [K]; ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hD_cont hD_deriv hD_zero hD_bound t ⟨ht, le_refl t⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  exact sub_eq_zero.mp hzero

/-- Orthogonality invariance along any tangent flow `\dot Q = Q Ω(t)` with skew-symmetric `Ω(t)`. -/
theorem mem_orthogonalGroup_of_hasDerivAt_mul_skew {Q Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : Q 0 ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hΩ : ∀ t ≥ 0, (Ω t)ᵀ = -Ω t)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (Q t * Ω t) t) (t : ℝ) (ht : 0 ≤ t) :
    Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Q s * (Q s)ᵀ
  have hderiv : ∀ s ≥ 0, HasDerivAt P 0 s := fun s hs ↦ by
    have h1 := hasDerivAt_matrix_mul (hQ s hs) (hasDerivAt_matrix_transpose (hQ s hs))
    have hzero : (Q s * Ω s) * (Q s)ᵀ + Q s * (Q s * Ω s)ᵀ = 0 := by
      rw [Matrix.transpose_mul, hΩ s hs, Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc, add_neg_cancel]
    rwa [hzero] at h1
  let D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ P s - 1
  have hD_cont : ContinuousOn D (Set.Icc 0 t) :=
    ContinuousOn.sub (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt) continuousOn_const
  have hD_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt D 0 (Set.Ici s) s := fun s hs ↦
    ((hderiv s hs.1).sub_const (1 : Matrix (Fin n) (Fin n) ℝ)).hasDerivWithinAt
  have hD0 : D 0 = 0 := by
    simp [D, P, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ0]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    hD_cont hD_deriv hD0 (fun s _ ↦ by simp) t ⟨ht, le_refl t⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  exact sub_eq_zero.mp hzero

/-- Solutions of `\dot Q = F(A, Q) = Q Σ(A, Q)` starting in `O(n)` stay in `O(n)` for all
`t ≥ 0`. -/
theorem mem_orthogonalGroup_of_hasDerivAt_ojaFlowField {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : Q 0 ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) (t : ℝ) (ht : 0 ≤ t) :
    Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  mem_orthogonalGroup_of_hasDerivAt_mul_skew hQ0 (fun s _ ↦ ojaSkew_transpose hA (Q s))
    (fun s hs ↦ by simpa only [ojaFlowField_def] using hQ s hs) t ht

end OrthogonalityInvariance

section EquilibriumSet

variable {n : ℕ}

/-- The finite set of signed permutation matrices
`E = {diag(ε) * P_σ : ε : Fin n → {±1}, σ ∈ Equiv.Perm (Fin n)}` (`\eqref{def:E}`). -/
def signedPermSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | ∃ (ε : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ Q = Matrix.diagonal ε * σ.permMatrix ℝ}

theorem signedPermSet_def (n : ℕ) :
    signedPermSet n = {Q | ∃ (ε : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ Q = Matrix.diagonal ε * σ.permMatrix ℝ} := by rfl

@[simp]
theorem mem_signedPermSet_iff {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ signedPermSet n ↔
      ∃ (ε : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ Q = Matrix.diagonal ε * σ.permMatrix ℝ := by rfl

private lemma permMatrix_apply_eq (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]

/-- Every signed permutation matrix belongs to the orthogonal group `O(n)`. -/
theorem mem_orthogonalGroup_of_mem_signedPermSet {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ signedPermSet n) : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rcases hQ with ⟨ε, σ, hε, rfl⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  have hdiag : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases hε i with hi | hi <;> simp [hi]
    · simp [hij]
  have hperm : σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp [Matrix.permMatrix_one]
  calc Matrix.diagonal ε * σ.permMatrix ℝ * (Matrix.diagonal ε * σ.permMatrix ℝ)ᵀ
      = Matrix.diagonal ε * (σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ) * Matrix.diagonal ε := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hperm, Matrix.mul_one, hdiag]

private def signedPermParamMap (p : (Fin n → Bool) × Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ if p.1 i then (1 : ℝ) else -1) * p.2.permMatrix ℝ

private lemma signedPermParamMap_apply (p : (Fin n → Bool) × Equiv.Perm (Fin n)) (i j : Fin n) :
    signedPermParamMap p i j =
      if p.2 i = j then (if p.1 i then (1 : ℝ) else -1) else 0 := by
  simp only [signedPermParamMap, Matrix.diagonal_mul, permMatrix_apply_eq]
  split_ifs <;> ring

private lemma signedPermParamMap_injective :
    Function.Injective (signedPermParamMap (n := n)) := by
  intro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ h
  have hσ : σ₁ = σ₂ := by
    ext i
    by_contra hne
    have hne' : σ₂ i ≠ σ₁ i := fun heq ↦ hne (congr_arg Fin.val heq.symm)
    have hi := congr_fun (congr_fun h i) (σ₁ i)
    simp only [signedPermParamMap_apply, ↓reduceIte, ite_eq_right hne'] at hi
    cases hb : b₁ i <;> simp [hb] at hi
  subst hσ
  have hb : b₁ = b₂ := by
    funext i
    have hi := congr_fun (congr_fun h i) (σ₁ i)
    simp only [signedPermParamMap_apply, ↓reduceIte] at hi
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢ <;> norm_num at hi
  subst hb
  rfl

private lemma range_signedPermParamMap :
    Set.range (signedPermParamMap (n := n)) = signedPermSet n := by
  ext Q
  constructor
  · rintro ⟨⟨b, σ⟩, rfl⟩
    refine ⟨fun i ↦ if b i then 1 else -1, σ, fun i ↦ ?_, rfl⟩
    cases hb : b i <;> simp [hb]
  · rintro ⟨ε, σ, hε, rfl⟩
    let b : Fin n → Bool := fun i ↦ decide (ε i = 1)
    refine ⟨⟨b, σ⟩, ?_⟩
    have hεb : (fun i ↦ if b i then (1 : ℝ) else -1) = ε := by
      funext i
      rcases hε i with hi | hi
      · simp [b, hi]
      · norm_num [b, hi]
    simp [signedPermParamMap, hεb]

/-- `signedPermSet n` is finite. -/
theorem finite_signedPermSet (n : ℕ) : (signedPermSet n).Finite := by
  rw [← range_signedPermParamMap]
  exact Set.finite_range _

/-- Cardinality of the equilibrium set `E`: `|E| = 2^n * n!` (Lemma 4.2(iv)). -/
theorem card_signedPermSet (n : ℕ) :
    (signedPermSet n).ncard = 2 ^ n * Nat.factorial n := by
  rw [← range_signedPermParamMap, Set.ncard_range_of_injective signedPermParamMap_injective]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Characterization of `signedPermSet n`: an orthogonal matrix `Q ∈ O(n)` belongs to
`signedPermSet n` if and only if `Qᵀ * diag(λ) * Q` is diagonal (for any injective `λ`), i.e.,
off-diagonal entries `(Qᵀ * diag(λ) * Q)_{k, j}` vanish for `k ≠ j`. -/
theorem mem_signedPermSet_iff_offDiag_eq_zero {lmb : Fin n → ℝ} (hlmb : Function.Injective lmb)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q ∈ signedPermSet n ↔ ∀ k j : Fin n, k ≠ j → (Qᵀ * Matrix.diagonal lmb * Q) k j = 0 := by
  constructor
  · rintro ⟨ε, σ, hε, rfl⟩ k j hkj
    set P : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal ε * σ.permMatrix ℝ
    have hentry (a b : Fin n) : P a b = if σ a = b then ε a else 0 := by
      simp only [P, Matrix.diagonal_mul, permMatrix_apply_eq]
      split_ifs <;> ring
    have hmul : Pᵀ * Matrix.diagonal lmb * P = Matrix.diagonal (fun i ↦ lmb (σ.symm i)) := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, hentry]
      calc ∑ x : Fin n, (∑ y : Fin n,
              (if σ y = r then ε y else 0) * (if y = x then lmb y else 0)) *
                (if σ x = c then ε x else 0)
          = ∑ x : Fin n,
              (if σ x = r then ε x * lmb x else 0) * (if σ x = c then ε x else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte]; split_ifs <;> ring
            · intro y _ hyx; simp [hyx]
            · intro hx; exact absurd (Finset.mem_univ x) hx
        _ = (if σ (σ.symm r) = r then ε (σ.symm r) * lmb (σ.symm r) else 0) *
              (if σ (σ.symm r) = c then ε (σ.symm r) else 0) := by
            rw [Finset.sum_eq_single (σ.symm r)]
            · intro x _ hx
              have hne : σ x ≠ r := fun h ↦ hx (by rw [← h, Equiv.symm_apply_apply])
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = if r = c then lmb (σ.symm r) else 0 := by
            simp only [Equiv.apply_symm_apply, ↓reduceIte]
            by_cases hrc : r = c
            · subst hrc
              rw [ite_eq_left rfl, ite_eq_left rfl]
              rcases hε (σ.symm r) with h1 | h1 <;> simp [h1]
            · simp [hrc]
    rw [hmul, Matrix.diagonal_apply, ite_eq_right hkj]
  · intro hoff
    have hdiag_comm :
        Matrix.diagonal lmb * Q =
          Q * Matrix.diagonal (fun j ↦ (Qᵀ * Matrix.diagonal lmb * Q) j j) := by
      have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
      have hD : Qᵀ * Matrix.diagonal lmb * Q =
          Matrix.diagonal (fun j ↦ (Qᵀ * Matrix.diagonal lmb * Q) j j) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc; simp
        · simp [hrc, hoff r c hrc]
      calc Matrix.diagonal lmb * Q
          = (Q * Qᵀ) * Matrix.diagonal lmb * Q := by rw [hQQ, Matrix.one_mul]
        _ = Q * (Qᵀ * Matrix.diagonal lmb * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal (fun j ↦ (Qᵀ * Matrix.diagonal lmb * Q) j j) := by
            exact congrArg (Q * ·) hD
    let μ : Fin n → ℝ := fun j ↦ (Qᵀ * Matrix.diagonal lmb * Q) j j
    have hEntry (i j : Fin n) : lmb i * Q i j = Q i j * μ j := by
      have h := congr_fun (congr_fun hdiag_comm i) j
      simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using h
    have hcol_norm (j : Fin n) : ∑ i : Fin n, (Q i j) ^ 2 = 1 := by
      have hQtQ := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ) j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hQtQ
      simpa [sq] using hQtQ
    have hrow_norm (i : Fin n) : ∑ j : Fin n, (Q i j) ^ 2 = 1 := by
      have hQQt := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ) i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hQQt
      simpa [sq] using hQQt
    have hex_row (j : Fin n) : ∃ i : Fin n, Q i j ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := hcol_norm j
      simp [h] at h0
    have huniq_row (j i₁ i₂ : Fin n) (h₁ : Q i₁ j ≠ 0) (h₂ : Q i₂ j ≠ 0) : i₁ = i₂ := by
      have e₁ : lmb i₁ = μ j := mul_right_cancel₀ h₁ (by linarith [hEntry i₁ j])
      have e₂ : lmb i₂ = μ j := mul_right_cancel₀ h₂ (by linarith [hEntry i₂ j])
      exact hlmb (e₁.trans e₂.symm)
    let τ : Fin n → Fin n := fun j ↦ Classical.choose (hex_row j)
    have hτ_ne (j : Fin n) : Q (τ j) j ≠ 0 := Classical.choose_spec (hex_row j)
    have hQ_zero_of_ne (i j : Fin n) (h : i ≠ τ j) : Q i j = 0 := by
      by_contra hne
      exact h (huniq_row j i (τ j) hne (hτ_ne j))
    have hQ_sq_one (j : Fin n) : (Q (τ j) j) ^ 2 = 1 := by
      have h := hcol_norm j
      rw [Finset.sum_eq_single (τ j)] at h
      · exact h
      · intro i _ hi; simp [hQ_zero_of_ne i j hi]
      · intro h'; exact absurd (Finset.mem_univ (τ j)) h'
    have hτ_inj : Function.Injective τ := by
      intro j₁ j₂ h12
      by_contra hne
      have h1 : (Q (τ j₁) j₁) ^ 2 = 1 := hQ_sq_one j₁
      have h2 : (Q (τ j₁) j₂) ^ 2 = 1 := by rw [h12]; exact hQ_sq_one j₂
      have hsum := hrow_norm (τ j₁)
      have hpair : (Q (τ j₁) j₁) ^ 2 + (Q (τ j₁) j₂) ^ 2 ≤ ∑ j : Fin n, (Q (τ j₁) j) ^ 2 := by
        have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin n ↦ (Q (τ j₁) j) ^ 2)
          hsub fun _ _ _ ↦ sq_nonneg _
        simpa [Finset.sum_pair hne] using hle
      linarith
    let τEquiv : Equiv.Perm (Fin n) :=
      Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    let σ : Equiv.Perm (Fin n) := τEquiv.symm
    let ε : Fin n → ℝ := fun i ↦ Q i (σ i)
    refine ⟨ε, σ, fun i ↦ ?_, ?_⟩
    · have hsq : (ε i) ^ 2 = 1 := by
        have hτσ : τ (σ i) = i := τEquiv.apply_symm_apply i
        simpa only [ε, hτσ] using hQ_sq_one (σ i)
      exact sq_eq_one_iff.mp hsq
    · ext i j
      simp only [Matrix.diagonal_mul, permMatrix_apply_eq]
      by_cases h : σ i = j
      · subst h
        simp [ε]
      · rw [ite_eq_right h, mul_zero]
        have hne : i ≠ τ j := fun hi ↦ h (by
          have : τEquiv (σ i) = τEquiv j := by simpa [τEquiv, σ] using hi
          exact τEquiv.injective this)
        exact hQ_zero_of_ne i j hne

end EquilibriumSet

section LLGFields

variable {n : ℕ}

/-- The Oja–Brockett Euclidean gradient vector field
`\nabla_{g_e} \mathcal{E} = A Q N - Q N Qᵀ A Q` of `\eqref{eq:Brockett}` and Section 4.3. -/
def brockettField (A N Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * Q * N - Q * N * Qᵀ * A * Q

theorem brockettField_def (A N Q : Matrix (Fin n) (Fin n) ℝ) :
    brockettField A N Q = A * Q * N - Q * N * Qᵀ * A * Q := by rfl

/-- On `O(n)`, `brockettField A N Q = Q * (Qᵀ A Q N - N Qᵀ A Q)` with skew-symmetric right factor
whenever `A` and `N` are symmetric. -/
theorem brockettField_eq_mul_skew {A N Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    brockettField A N Q = Q * (Qᵀ * A * Q * N - N * Qᵀ * A * Q) := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  rw [brockettField_def, Matrix.mul_sub]
  simp only [← Matrix.mul_assoc]
  rw [hQQ, Matrix.one_mul]

/-- Skew-symmetry of `Qᵀ A Q N - N Qᵀ A Q` for symmetric `A, N`. -/
theorem brockettSkew_transpose {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hN : N.IsSymm)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Qᵀ * A * Q * N - N * Qᵀ * A * Q)ᵀ = -(Qᵀ * A * Q * N - N * Qᵀ * A * Q) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, hN.eq]
  simp only [Matrix.mul_assoc]
  abel

/-- Continuous dependence of `brockettField A N` on `Q` under the Frobenius topology. -/
theorem continuous_brockettField (A N : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (brockettField A N) := by
  have h1 : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ A * Q * N) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h2 : Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q * N * Qᵀ * A * Q) :=
    ((((continuous_id.mul continuous_const).mul continuous_matrixTranspose).mul
      continuous_const).mul continuous_id)
  exact h1.sub h2

/-- The LLG equation vector field `\eqref{eq:LLGtildeg}` on `(O(n) \ E, \tilde{g})` extended
smoothly to all of `O(n)`:
`2 tr(N Qᵀ A F(Q)) Q S(Q) - 2 tr(N Qᵀ A Q S(Q)) F(Q) + F(Q)`. -/
def ojaLLGField (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * (N * Qᵀ * A * ojaFlowField A Q).trace) • (Q * S Q) -
    (2 * (N * Qᵀ * A * Q * S Q).trace) • ojaFlowField A Q +
    ojaFlowField A Q

theorem ojaLLGField_def (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaLLGField A N S Q =
      (2 * (N * Qᵀ * A * ojaFlowField A Q).trace) • (Q * S Q) -
        (2 * (N * Qᵀ * A * Q * S Q).trace) • ojaFlowField A Q +
        ojaFlowField A Q := by rfl

/-- Taking `S = 0` in `ojaLLGField` recovers `ojaFlowField` (`\eqref{eq:finvODE}`). -/
@[simp]
theorem ojaLLGField_zero (A N Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaLLGField A N (fun _ ↦ 0) Q = ojaFlowField A Q := by
  simp [ojaLLGField]

/-- Continuous dependence of `ojaLLGField A N S` on `Q` when `S` is continuous. -/
theorem continuous_ojaLLGField (A N : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : Continuous S) :
    Continuous (ojaLLGField A N S) := by
  have hF := continuous_ojaFlowField A
  have htr1 : Continuous (fun Q ↦ 2 * (N * Qᵀ * A * ojaFlowField A Q).trace) :=
    continuous_const.mul <| continuous_matrixTrace.comp <|
      (((continuous_const.mul continuous_matrixTranspose).mul continuous_const).mul hF)
  have htr2 : Continuous (fun Q ↦ 2 * (N * Qᵀ * A * Q * S Q).trace) :=
    continuous_const.mul <| continuous_matrixTrace.comp <|
      ((((continuous_const.mul continuous_matrixTranspose).mul continuous_const).mul
        continuous_id).mul hS)
  exact ((htr1.smul (continuous_id.mul hS)).sub (htr2.smul hF)).add hF

/-- The Euclidean-metric LLG vector field `\eqref{eq:LLGg}` on `(O(n), g_e)`:
`‖∇_{g_e} E‖_{g_e}^2 (Q S(Q)) - ⟨∇_{g_e} E, Q S(Q)⟩_{g_e} ∇_{g_e} E + ∇_{g_e} E`. -/
def brockettLLGField (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (‖brockettField A N Q‖ ^ 2) • (Q * S Q) -
    (⟪brockettField A N Q, Q * S Q⟫_ℝ) • brockettField A N Q +
    brockettField A N Q

theorem brockettLLGField_def (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    brockettLLGField A N S Q =
      (‖brockettField A N Q‖ ^ 2) • (Q * S Q) -
        (⟪brockettField A N Q, Q * S Q⟫_ℝ) • brockettField A N Q +
        brockettField A N Q := by rfl

/-- Taking `S = 0` in `brockettLLGField` recovers the Oja–Brockett flow `\eqref{eq:Brockett}`. -/
@[simp]
theorem brockettLLGField_zero (A N Q : Matrix (Fin n) (Fin n) ℝ) :
    brockettLLGField A N (fun _ ↦ 0) Q = brockettField A N Q := by
  simp [brockettLLGField]

/-- Continuous dependence of `brockettLLGField A N S` on `Q` when `S` is continuous. -/
theorem continuous_brockettLLGField (A N : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : Continuous S) :
    Continuous (brockettLLGField A N S) := by
  have hB := continuous_brockettField A N
  have hQS : Continuous (fun Q ↦ Q * S Q) := continuous_id.mul hS
  have h1 : Continuous (fun Q ↦ (‖brockettField A N Q‖ ^ 2) • (Q * S Q)) :=
    ((continuous_norm.comp hB).pow 2).smul hQS
  have hinner : Continuous (fun Q ↦ ⟪brockettField A N Q, Q * S Q⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) hB hQS
  have h2 : Continuous (fun Q ↦ (⟪brockettField A N Q, Q * S Q⟫_ℝ) • brockettField A N Q) :=
    hinner.smul hB
  exact (h1.sub h2).add hB

/-- On `O(n)` for symmetric `A, N`, the squared Frobenius norm of `brockettField A N Q` equals
`2 * tr((Qᵀ A Q)^2 N^2 - (Qᵀ A Q N)^2)`. -/
theorem norm_sq_brockettField_eq_trace {A N Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖brockettField A N Q‖ ^ 2 =
      2 * ((Qᵀ * A * Q * (Qᵀ * A * Q) * (N * N)).trace -
        ((Qᵀ * A * Q * N) * (Qᵀ * A * Q * N)).trace) := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  set M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * A * Q
  have hM : M.IsSymm := by
    dsimp only [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  rw [brockettField_eq_mul_skew hQ, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hNM : N * Qᵀ * A * Q = N * M := by simp only [M, Matrix.mul_assoc]
  have hMdef : Qᵀ * A * Q = M := rfl
  rw [hNM, hMdef]
  have hH : (Q * (M * N - N * M))ᴴ = (M * N - N * M)ᵀ * Qᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  rw [hH]
  have hassoc : (M * N - N * M)ᵀ * Qᵀ * (Q * (M * N - N * M)) =
      (M * N - N * M)ᵀ * (M * N - N * M) := by
    calc (M * N - N * M)ᵀ * Qᵀ * (Q * (M * N - N * M))
        = (M * N - N * M)ᵀ * (Qᵀ * Q) * (M * N - N * M) := by simp only [Matrix.mul_assoc]
      _ = (M * N - N * M)ᵀ * (M * N - N * M) := by rw [hQtQ, Matrix.mul_one]
  rw [hassoc]
  have hT : (M * N - N * M)ᵀ = N * M - M * N := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul M N, Matrix.transpose_mul N M, hM.eq, hN.eq]
  rw [hT]
  have hexp : (N * M - M * N) * (M * N - N * M) =
      N * M * M * N - N * M * N * M - M * N * M * N + M * N * N * M := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have ht1 : (N * M * M * N).trace = (M * M * (N * N)).trace := by
    rw [show N * M * M * N = N * (M * M * N) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht2 : (M * N * N * M).trace = (M * M * (N * N)).trace := by
    rw [show M * N * N * M = (M * N * N) * M by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht3 : (N * M * N * M).trace = ((M * N) * (M * N)).trace := by
    rw [show N * M * N * M = N * (M * N * M) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht4 : (M * N * M * N).trace = ((M * N) * (M * N)).trace := by
    simp only [Matrix.mul_assoc]
  rw [ht1, ht2, ht3, ht4]
  ring

/-- On `O(n)` for symmetric `A, N`, the Frobenius inner product
`⟪brockettField A N Q, Q * S⟫` equals `tr(N Qᵀ A Q S - Qᵀ A Q N S)`. -/
theorem inner_brockettField_mul_skew {A N Q S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ⟪brockettField A N Q, Q * S⟫_ℝ =
      (N * Qᵀ * A * Q * S - Qᵀ * A * Q * N * S).trace := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  set M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * A * Q
  have hM : M.IsSymm := by
    dsimp only [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  rw [brockettField_eq_mul_skew hQ, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hNM : N * Qᵀ * A * Q = N * M := by simp only [M, Matrix.mul_assoc]
  have hMdef : Qᵀ * A * Q = M := rfl
  rw [hNM, hMdef]
  have hassoc : (M * N - N * M)ᵀ * Qᵀ * (Q * S) = (M * N - N * M)ᵀ * S := by
    calc (M * N - N * M)ᵀ * Qᵀ * (Q * S)
        = (M * N - N * M)ᵀ * (Qᵀ * Q) * S := by simp only [Matrix.mul_assoc]
      _ = (M * N - N * M)ᵀ * S := by rw [hQtQ, Matrix.mul_one]
  rw [hassoc, Matrix.transpose_sub, Matrix.transpose_mul M N, Matrix.transpose_mul N M, hM.eq,
    hN.eq, Matrix.sub_mul]

end LLGFields

end Papers.arxiv_2202_11308
