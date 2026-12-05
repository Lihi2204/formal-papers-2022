module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v1, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.FieldTheory.Minpoly.Charpoly
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Interwoven Interconnection Matrices and Spectral Block Decomposition

This module formalizes the interwoven global interconnection matrix
`P = ∑ j, M j ⊗ₖ D j` for multi-channel cellular signalling networks, together with its input-to-
output linear coupling, preservation of row-stochasticity and homogeneous channel states, the
explicit two-cell two-channel `4 × 4` expansion, similarity to a contiguous block-diagonal direct
sum under the stride permutation matrix, reducibility for multi-channel networks, and the complete
algebraic and spectral calculus (characteristic polynomial, eigenvalue multiplicities, spectrum,
nonsingular inverse, trace, determinant, Perron root, and matrix powers) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2209.06753».kroneckerDiag`: the single-entry diagonal matrix `D_j` selecting
  signalling channel `j`, with idempotent orthogonality `kroneckerDiag_mul_kroneckerDiag` and
  partition of unity `sum_kroneckerDiag`.
* `Papers.«arxiv-2209.06753».interwovenMatrix`: the interwoven matrix `∑ j, M j ⊗ₖ kroneckerDiag j`
  indexed by `n × ι`, identified entrywise with `Matrix.blockDiagonal M` via
  `interwovenMatrix_eq_blockDiagonal`.
* `Papers.«arxiv-2209.06753».inputFromOutput`, `mulVec_interwovenMatrix_apply`,
  `interwovenMatrix_mulVec_const_fst`, `interwovenMatrix_mem_rowStochastic`: channelwise linear
  coupling `u = P *ᵥ y`, invariance of spatially homogeneous vectors under row-normalised layers,
  and preservation of `Matrix.rowStochastic`.
* `Papers.«arxiv-2209.06753».example_interweave_mats`: reindexing `interwovenMatrix ![W₁, W₂]`
  along `finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4` yields the interleaved `4 × 4` matrix.
* `Papers.«arxiv-2209.06753».stridePerm`, `stridePermMatrix`,
  `stridePermMatrix_transpose_mul_interwovenMatrix_mul`, `not_isIrreducible_interwovenMatrix`:
  the stride permutation equivalence and orthogonal permutation matrix conjugating
  `interwovenMatrix M` to the direct sum `Matrix.blockDiagonal' M`, and reducibility when `ι` is
  nontrivial.
* `Papers.«arxiv-2209.06753».interwovenMatrix_mulVec_kroneckerVec`, `charpoly_interwovenMatrix`,
  `roots_charpoly_interwovenMatrix`, `spectrum_interwovenMatrix`, `inv_interwovenMatrix`,
  `trace_interwovenMatrix`, `det_interwovenMatrix`, `perronRoot_interwovenMatrix`,
  `isGreatest_spectrum_perronRoot_interwovenMatrix`, `interwovenMatrix_pow`: Kronecker eigenvector
  lifts, spectral and algebraic invariants, Perron-root maximization, and exponentiation.

## Source correspondence

* `arXiv:2209.06753v1`, Section 2.1 (`\label{sec:model_definition}`, lines 253–305):
  Kronecker delta diagonal matrices (`\label{eqn:Kron_delta}`), global interwoven adjacency matrix
  (`\label{eqn:interwoven_adj_mat}`), input-output relation (`\label{eqn:input_to_output}`), and
  Example 2.1 (`\label{example:interweave_mats}`).
* `arXiv:2209.06753v1`, Section 3.2 (line 649) and Appendix A (`\label{Appendix:Interweave}`,
  lines 1102–1255): general interwoven constructor matrices (`\label{eqn: interwoven_Q}`),
  Lemma A.1 (`\label{lemma:permutation}`, `\label{eqn:tau_map}`), Lemma A.2
  (`\label{lemma:interweave_spec}`, `\label{kronecker_mat_prop}`, and Perron-root consequence on
  lines 1228–1232), and Lemma A.3 (`\label{appendB:expo_lemma}`, `\label{eqn:induction_equation}`).

-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Polynomial
open scoped ENNReal Kronecker Matrix NNReal

/-! ### 1. Channel-selecting Kronecker diagonal matrices -/

section KroneckerDiag

/-- The channel-selecting diagonal matrix `D_j` on `ι` with `1` at `(j, j)` and `0` elsewhere. -/
def kroneckerDiag {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (j : ι) : Matrix ι ι R :=
  Matrix.single j j 1

theorem kroneckerDiag_def {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (j : ι) :
    kroneckerDiag (R := R) j = Matrix.single j j 1 := by rfl

@[simp]
theorem kroneckerDiag_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (j a b : ι) :
    kroneckerDiag (R := R) j a b = if a = j ∧ b = j then 1 else 0 := by
  simp [kroneckerDiag_def, Matrix.single, eq_comm]

/-- `kroneckerDiag j` equals `Matrix.diagonal (Pi.single j 1)`. -/
theorem kroneckerDiag_eq_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (j : ι) :
    kroneckerDiag (R := R) j = Matrix.diagonal (Pi.single j 1) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j <;> simp [haj]
  · by_cases haj : a = j
    · subst haj; simp [hab, Ne.symm hab]
    · simp [hab, haj]

/-- Orthogonality and idempotence: `D_i * D_j = D_i` when `i = j` and `0` otherwise. -/
theorem kroneckerDiag_mul_kroneckerDiag {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonAssocSemiring R] (i j : ι) :
    kroneckerDiag (R := R) i * kroneckerDiag j = if i = j then kroneckerDiag i else 0 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      by_cases hai : a = i <;> by_cases hbi : b = i <;> simp [hai, hbi]
    · simp [hij]
  · intro k hki; simp [hki]

@[simp]
theorem sum_kroneckerDiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R] [One R] :
    (∑ j : ι, kroneckerDiag (R := R) j) = (1 : Matrix ι ι R) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro j _ hja; simp [Ne.symm hja]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

@[simp]
theorem trace_kroneckerDiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R] [One R]
    (j : ι) : (kroneckerDiag (R := R) j).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp
  · intro a _ haj; simp [haj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

@[simp]
theorem transpose_kroneckerDiag {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (j : ι) :
    (kroneckerDiag (R := R) j)ᵀ = kroneckerDiag j := by
  ext a b; simp [and_comm]

end KroneckerDiag

/-! ### 2. Interwoven matrices, linear signal coupling, and row-stochasticity -/

section InterwovenMatrix

variable {n ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- The interwoven matrix `∑ j, M j ⊗ₖ kroneckerDiag j` formed from constructor matrices `M`. -/
def interwovenMatrix [Semiring R] (M : ι → Matrix n n R) : Matrix (n × ι) (n × ι) R :=
  ∑ j : ι, M j ⊗ₖ kroneckerDiag j

theorem interwovenMatrix_def [Semiring R] (M : ι → Matrix n n R) :
    interwovenMatrix M = ∑ j : ι, M j ⊗ₖ kroneckerDiag j := by rfl

@[simp]
theorem interwovenMatrix_apply [Semiring R] (M : ι → Matrix n n R) (p q : n × ι) :
    interwovenMatrix M p q = if p.2 = q.2 then M p.2 p.1 q.1 else 0 := by
  rw [interwovenMatrix_def, Matrix.sum_apply, Finset.sum_eq_single p.2]
  · by_cases hpq : p.2 = q.2
    · simp [Matrix.kroneckerMap_apply, hpq]
    · simp [Matrix.kroneckerMap_apply, hpq, Ne.symm hpq]
  · intro j _ hjp; simp [Matrix.kroneckerMap_apply, Ne.symm hjp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p.2))

/-- Entrywise identification of `interwovenMatrix M` with `Matrix.blockDiagonal M` on `n × ι`. -/
theorem interwovenMatrix_eq_blockDiagonal [Semiring R] (M : ι → Matrix n n R) :
    interwovenMatrix M = Matrix.blockDiagonal M := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.blockDiagonal_apply]

theorem interwovenMatrix_apply_eq [Semiring R] (M : ι → Matrix n n R) (a b : n) (j : ι) :
    interwovenMatrix M (a, j) (b, j) = M j a b := by simp

theorem interwovenMatrix_apply_ne [Semiring R] (M : ι → Matrix n n R) (a b : n) {i j : ι}
    (hij : i ≠ j) : interwovenMatrix M (a, i) (b, j) = 0 := by simp [hij]

/-- Mapping entries by a zero-preserving function commutes with `interwovenMatrix`. -/
theorem map_interwovenMatrix {S : Type*} [Semiring R] [Semiring S] (M : ι → Matrix n n R)
    (f : R → S) (hf : f 0 = 0) :
    (interwovenMatrix M).map f = interwovenMatrix fun j ↦ (M j).map f := by
  rw [interwovenMatrix_eq_blockDiagonal, interwovenMatrix_eq_blockDiagonal,
    Matrix.blockDiagonal_map _ f hf]

@[simp]
theorem transpose_interwovenMatrix [Semiring R] (M : ι → Matrix n n R) :
    (interwovenMatrix M)ᵀ = interwovenMatrix fun j ↦ (M j)ᵀ := by
  rw [interwovenMatrix_eq_blockDiagonal, interwovenMatrix_eq_blockDiagonal,
    Matrix.blockDiagonal_transpose]

@[simp]
theorem isSymm_interwovenMatrix_iff [Semiring R] {M : ι → Matrix n n R} :
    (interwovenMatrix M).IsSymm ↔ ∀ j : ι, (M j).IsSymm := by
  rw [Matrix.IsSymm, transpose_interwovenMatrix, interwovenMatrix_eq_blockDiagonal,
    interwovenMatrix_eq_blockDiagonal, Matrix.blockDiagonal_inj, funext_iff]
  rfl

/-- `interwovenMatrix M` is entrywise nonnegative iff every `M j` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_interwovenMatrix_iff [Semiring R] [Preorder R]
    {M : ι → Matrix n n R} :
    (interwovenMatrix M).IsEntrywiseNonneg ↔ ∀ j : ι, (M j).IsEntrywiseNonneg := by
  constructor
  · intro h j a b; simpa using h (a, j) (b, j)
  · intro h ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij; simpa using h i a b
    · simp [hij]

/-- Global cellular signal input vector `u = P *ᵥ y` induced by `interwovenMatrix M`. -/
def inputFromOutput [Fintype n] [Semiring R] (M : ι → Matrix n n R) (y : n × ι → R) :
    n × ι → R :=
  interwovenMatrix M *ᵥ y

theorem inputFromOutput_def [Fintype n] [Semiring R] (M : ι → Matrix n n R) (y : n × ι → R) :
    inputFromOutput M y = interwovenMatrix M *ᵥ y := by rfl

@[simp]
theorem mulVec_interwovenMatrix_apply [Fintype n] [Semiring R] (M : ι → Matrix n n R)
    (y : n × ι → R) (p : n × ι) :
    (interwovenMatrix M *ᵥ y) p = ∑ k : n, M p.2 p.1 k * y (k, p.2) := by
  rcases p with ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product_right,
    Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hlj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Channelwise action of `interwovenMatrix M` on an arbitrary vector `y : n × ι → R`. -/
theorem mulVec_interwovenMatrix [Fintype n] [Semiring R] (M : ι → Matrix n n R)
    (y : n × ι → R) :
    interwovenMatrix M *ᵥ y = fun p ↦ ∑ k : n, M p.2 p.1 k * y (k, p.2) := by
  ext p; exact mulVec_interwovenMatrix_apply M y p

@[simp]
theorem inputFromOutput_apply [Fintype n] [Semiring R] (M : ι → Matrix n n R) (y : n × ι → R)
    (i : n) (j : ι) :
    inputFromOutput M y (i, j) = ∑ k : n, M j i k * y (k, j) := by
  rw [inputFromOutput_def, mulVec_interwovenMatrix_apply]

/-- Any spatially homogeneous vector `p ↦ v p.2` is fixed by `interwovenMatrix M` whenever each
constructor matrix `M j` has unit row sums `M j *ᵥ 1 = 1`. -/
theorem interwovenMatrix_mulVec_const_fst [Fintype n] [Semiring R] {M : ι → Matrix n n R}
    (hM : ∀ j : ι, M j *ᵥ 1 = 1) (v : ι → R) :
    interwovenMatrix M *ᵥ (fun p : n × ι ↦ v p.2) = fun p ↦ v p.2 := by
  ext ⟨i, j⟩
  simp only [mulVec_interwovenMatrix_apply]
  rw [← Finset.sum_mul]
  have hrow : ∑ k : n, M j i k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (hM j) i
  rw [hrow, one_mul]

/-- `interwovenMatrix M` has unit row sums iff every `M j` has unit row sums. -/
theorem interwovenMatrix_mulVec_one_iff [Fintype n] [Semiring R] {M : ι → Matrix n n R} :
    interwovenMatrix M *ᵥ 1 = 1 ↔ ∀ j : ι, M j *ᵥ 1 = 1 := by
  constructor
  · intro h j
    ext i
    have hij := congr_fun h (i, j)
    rw [mulVec_interwovenMatrix_apply] at hij
    simpa [Matrix.mulVec, dotProduct] using hij
  · intro h; exact interwovenMatrix_mulVec_const_fst h 1

/-- If every constructor matrix `M j` has unit row sums, so does `interwovenMatrix M`. -/
theorem interwovenMatrix_mulVec_one [Fintype n] [Semiring R] {M : ι → Matrix n n R}
    (hM : ∀ j : ι, M j *ᵥ 1 = 1) : interwovenMatrix M *ᵥ 1 = 1 :=
  interwovenMatrix_mulVec_one_iff.mpr hM

/-- `interwovenMatrix M` is row-stochastic iff every `M j` is row-stochastic. -/
theorem interwovenMatrix_mem_rowStochastic_iff [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {M : ι → Matrix n n R} :
    interwovenMatrix M ∈ Matrix.rowStochastic R (n × ι) ↔
      ∀ j : ι, M j ∈ Matrix.rowStochastic R n := by
  simp only [Matrix.mem_rowStochastic, ← Matrix.isEntrywiseNonneg_iff,
    isEntrywiseNonneg_interwovenMatrix_iff, interwovenMatrix_mulVec_one_iff, forall_and]

/-- Interweaving row-stochastic adjacency matrices preserves row-stochasticity. -/
theorem interwovenMatrix_mem_rowStochastic [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {M : ι → Matrix n n R}
    (hM : ∀ j : ι, M j ∈ Matrix.rowStochastic R n) :
    interwovenMatrix M ∈ Matrix.rowStochastic R (n × ι) :=
  interwovenMatrix_mem_rowStochastic_iff.mpr hM

end InterwovenMatrix

/-! ### 3. Explicit two-channel and `4 × 4` interwoven expansion -/

section ExampleTwoByTwo

/-- Two-channel Kronecker expansion `interwovenMatrix ![W₁, W₂] = W₁ ⊗ₖ D₀ + W₂ ⊗ₖ D₁`. -/
theorem interwovenMatrix_fin_two {n R : Type*} [Semiring R] (W₁ W₂ : Matrix n n R) :
    interwovenMatrix ![W₁, W₂] = W₁ ⊗ₖ kroneckerDiag 0 + W₂ ⊗ₖ kroneckerDiag 1 := by
  rw [interwovenMatrix_def, Fin.sum_univ_two]; rfl

/-- Reindexing `interwovenMatrix ![W₁, W₂]` along `finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4`
yields the explicit interleaved `4 × 4` matrix. -/
theorem example_interweave_mats {R : Type*} [Semiring R] (W₁ W₂ : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (interwovenMatrix ![W₁, W₂]) =
      Matrix.of ![![W₁ 0 0, 0, W₁ 0 1, 0],
                  ![0, W₂ 0 0, 0, W₂ 0 1],
                  ![W₁ 1 0, 0, W₁ 1 1, 0],
                  ![0, W₂ 1 0, 0, W₂ 1 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finProdFinEquiv, Fin.modNat, Fin.divNat]

end ExampleTwoByTwo

/-! ### 4. Stride permutation, block-diagonal similarity, and reducibility -/

section StridePermutation

/-- The stride equivalence `ι × n ≃ n × ι` exchanging channel and cell coordinates. -/
def stridePerm (n ι : Type*) : ι × n ≃ n × ι :=
  Equiv.prodComm ι n

theorem stridePerm_def (n ι : Type*) : stridePerm n ι = Equiv.prodComm ι n := by rfl

@[simp]
theorem stridePerm_apply (n ι : Type*) (p : ι × n) : stridePerm n ι p = (p.2, p.1) := by rfl

@[simp]
theorem stridePerm_symm_apply (n ι : Type*) (p : n × ι) :
    (stridePerm n ι).symm p = (p.2, p.1) := by rfl

/-- Under lexicographic flattening `finProdFinEquiv`, the stride permutation maps flat index
`x : Fin (N * r)` to `(x % r) * N + x / r` in `Fin (r * N)`. -/
theorem finProdFinEquiv_stridePerm_symm_val {N r : ℕ} (x : Fin (N * r)) :
    (finProdFinEquiv ((stridePerm (Fin N) (Fin r)).symm (finProdFinEquiv.symm x))).val =
      (x.val % r) * N + x.val / r := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, stridePerm_symm_apply,
    Fin.divNat, Fin.modNat]
  ring

/-- The stride permutation matrix `Q : Matrix (n × ι) (ι × n) R` rearranging interleaved `(cell,
channel)` coordinates into contiguous channel blocks `(channel, cell)`. -/
def stridePermMatrix (n ι R : Type*) [DecidableEq n] [DecidableEq ι] [Zero R] [One R] :
    Matrix (n × ι) (ι × n) R :=
  Matrix.reindex (Equiv.prodComm ι n) (Equiv.refl (ι × n)) 1

theorem stridePermMatrix_def (n ι R : Type*) [DecidableEq n] [DecidableEq ι] [Zero R] [One R] :
    stridePermMatrix n ι R = Matrix.reindex (Equiv.prodComm ι n) (Equiv.refl (ι × n)) 1 := by rfl

@[simp]
theorem stridePermMatrix_apply {n ι R : Type*} [DecidableEq n] [DecidableEq ι] [Zero R] [One R]
    (p : n × ι) (q : ι × n) :
    stridePermMatrix n ι R p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  rcases p with ⟨a, j⟩; rcases q with ⟨i, b⟩
  simp [stridePermMatrix_def, Matrix.one_apply, Prod.ext_iff, and_comm]

/-- Column-block Kronecker form `Q = [I_n ⊗ e_1, ..., I_n ⊗ e_r]`: the `i`-th channel block of
columns of `stridePermMatrix n ι R` equals `1 ⊗ₖ Matrix.single i () 1`. -/
theorem stridePermMatrix_eq_one_kronecker_single {n ι R : Type*} [DecidableEq n] [DecidableEq ι]
    [MulZeroOneClass R] (a b : n) (j i : ι) :
    stridePermMatrix n ι R (a, j) (i, b) =
      ((1 : Matrix n n R) ⊗ₖ Matrix.single i () (1 : R)) (a, j) (b, ()) := by
  by_cases hab : a = b <;> by_cases hji : j = i <;>
    simp [Matrix.kroneckerMap_apply, Matrix.single, hab, hji, eq_comm]

/-- Entrywise factorization of `stridePermMatrix` via `1 : Matrix n n R` and `kroneckerDiag`. -/
theorem stridePermMatrix_eq_one_mul_kroneckerDiag {n ι R : Type*} [DecidableEq n] [DecidableEq ι]
    [MulZeroOneClass R] (a b : n) (j i : ι) :
    stridePermMatrix n ι R (a, j) (i, b) =
      (1 : Matrix n n R) a b * kroneckerDiag (R := R) i j j := by
  by_cases hab : a = b <;> by_cases hji : j = i <;> simp [Matrix.one_apply, hab, hji]

@[simp]
theorem stridePermMatrix_transpose_mul_self {n ι R : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [Semiring R] :
    (stridePermMatrix n ι R)ᵀ * stridePermMatrix n ι R = 1 := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a₁, i₁)]
  · by_cases hi : i₁ = i₂
    · subst hi
      by_cases ha : a₁ = a₂
      · subst ha; simp
      · simp [ha]
    · simp [hi]
  · intro ⟨b, j⟩ hne
    have hnot : ¬(b = a₁ ∧ j = i₁) := fun h ↦ hne (Prod.ext h.1 h.2)
    simp [hnot]

@[simp]
theorem stridePermMatrix_mul_transpose {n ι R : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [Semiring R] :
    stridePermMatrix n ι R * (stridePermMatrix n ι R)ᵀ = 1 := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i₁, a₁)]
  · by_cases ha : a₁ = a₂
    · subst ha
      by_cases hi : i₁ = i₂
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    · simp [ha, Ne.symm ha]
  · intro ⟨j, b⟩ hne
    have hnot : ¬(a₁ = b ∧ i₁ = j) := fun h ↦ hne (Prod.ext h.2.symm h.1.symm)
    simp [hnot]

@[simp]
theorem stridePermMatrix_transpose_mul_interwovenMatrix_mul_apply {n ι R : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] [Semiring R] (M : ι → Matrix n n R)
    (p q : ι × n) :
    ((stridePermMatrix n ι R)ᵀ * interwovenMatrix M * stridePermMatrix n ι R) p q =
      if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  rcases p with ⟨i₁, a₁⟩; rcases q with ⟨i₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a₂, i₂)]
  · simp only [stridePermMatrix_apply, and_self, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (a₁, i₁)]
    · simp
    · intro ⟨b, j⟩ hne
      have hnot : ¬(b = a₁ ∧ j = i₁) := fun h ↦ hne (Prod.ext h.1 h.2)
      simp [hnot]
  · intro ⟨b, j⟩ hne
    have hnot : ¬(b = a₂ ∧ j = i₂) := fun h ↦ hne (Prod.ext h.1 h.2)
    simp [hnot]

/-- Conjugating `interwovenMatrix M` by `stridePermMatrix n ι R` transforms it into the contiguous
block-diagonal direct sum `Matrix.blockDiagonal' M` (reindexed along `Equiv.sigmaEquivProd`). -/
theorem stridePermMatrix_transpose_mul_interwovenMatrix_mul {n ι R : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] [Semiring R] (M : ι → Matrix n n R) :
    (stridePermMatrix n ι R)ᵀ * interwovenMatrix M * stridePermMatrix n ι R =
      Matrix.reindex (Equiv.sigmaEquivProd ι n) (Equiv.sigmaEquivProd ι n)
        (Matrix.blockDiagonal' fun i : ι ↦ M i) := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  rw [stridePermMatrix_transpose_mul_interwovenMatrix_mul_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp [Equiv.sigmaEquivProd]
  · simp [Equiv.sigmaEquivProd, Matrix.blockDiagonal'_apply_ne _ _ _ hi, hi]

/-- Direct-sum form on `Σ _ : ι, n`: reindexing `Qᵀ * interwovenMatrix M * Q` to `Σ _ : ι, n`
yields `Matrix.blockDiagonal' (fun i ↦ M i)` literally. -/
theorem reindex_stridePermMatrix_transpose_mul_interwovenMatrix_mul {n ι R : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] [Semiring R] (M : ι → Matrix n n R) :
    Matrix.reindex (Equiv.sigmaEquivProd ι n).symm (Equiv.sigmaEquivProd ι n).symm
      ((stridePermMatrix n ι R)ᵀ * interwovenMatrix M * stridePermMatrix n ι R) =
      Matrix.blockDiagonal' fun i : ι ↦ M i := by
  rw [stridePermMatrix_transpose_mul_interwovenMatrix_mul]
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; simp

private lemma snd_eq_of_quiver_path {n ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    [LinearOrder R] {M : ι → Matrix n n R} {u v : n × ι}
    (p : @Quiver.Path (n × ι) (Matrix.toQuiver (interwovenMatrix M)) u v) :
    u.2 = v.2 := by
  induction p with
  | nil => rfl
  | @cons b c _ e ih =>
    refine ih.trans ?_
    have hpos : 0 < interwovenMatrix M b c := e.down
    by_contra hbc
    simp [hbc] at hpos

/-- Whenever there is at least one cell (`Nonempty n`) and at least two distinct signalling
channels (`Nontrivial ι`), `interwovenMatrix M` is not irreducible. -/
theorem not_isIrreducible_interwovenMatrix {n ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    [LinearOrder R] [Nonempty n] [Nontrivial ι] (M : ι → Matrix n n R) :
    ¬ (interwovenMatrix M).IsIrreducible := by
  intro hIrr
  obtain ⟨a⟩ := ‹Nonempty n›
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨p, _⟩ := hIrr.connected (a, i) (a, j)
  exact hij (snd_eq_of_quiver_path p)

/-- Cardinality form of `not_isIrreducible_interwovenMatrix` when `2 ≤ Fintype.card ι`. -/
theorem not_isIrreducible_interwovenMatrix_of_two_le_card {n ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Ring R] [LinearOrder R] [Nonempty n] (hι : 2 ≤ Fintype.card ι)
    (M : ι → Matrix n n R) : ¬ (interwovenMatrix M).IsIrreducible := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι
  exact not_isIrreducible_interwovenMatrix M

end StridePermutation

/-! ### 5. Products, identity, and powers of interwoven matrices -/

section Powers

variable {n ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixed-product cancellation of Kronecker summands: `(A ⊗ₖ D_i) * (B ⊗ₖ D_j)` equals
`(A * B) ⊗ₖ D_i` when `i = j` and `0` otherwise. -/
theorem kronecker_kroneckerDiag_mul [Fintype n] [CommSemiring R] (A B : Matrix n n R) (i j : ι) :
    (A ⊗ₖ kroneckerDiag i) * (B ⊗ₖ kroneckerDiag j) =
      if i = j then (A * B) ⊗ₖ kroneckerDiag i else 0 := by
  rw [← Matrix.mul_kronecker_mul, kroneckerDiag_mul_kroneckerDiag]
  split_ifs
  · rfl
  · exact Matrix.kronecker_zero _

@[simp]
theorem interwovenMatrix_mul [Fintype n] [Semiring R] (M N : ι → Matrix n n R) :
    interwovenMatrix M * interwovenMatrix N = interwovenMatrix fun i ↦ M i * N i := by
  simp only [interwovenMatrix_eq_blockDiagonal, Matrix.blockDiagonal_mul]

@[simp]
theorem interwovenMatrix_one [DecidableEq n] [Semiring R] :
    interwovenMatrix (fun _ : ι ↦ (1 : Matrix n n R)) = 1 := by
  rw [interwovenMatrix_eq_blockDiagonal]; exact Matrix.blockDiagonal_one

/-- Every natural-number power of an interwoven matrix is the interwoven matrix of the
corresponding powers of its constructor matrices. -/
@[simp]
theorem interwovenMatrix_pow [Fintype n] [DecidableEq n] [Semiring R] (M : ι → Matrix n n R)
    (k : ℕ) : interwovenMatrix M ^ k = interwovenMatrix fun i ↦ M i ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, interwovenMatrix_mul]; simp only [pow_succ]

end Powers

/-! ### 6. Spectrum, multiplicities, inverse, trace, determinant, and Perron root -/

section SpectralAndInvariants

variable {n ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of `interwovenMatrix M` on a vector supported on a single channel `j`. -/
theorem interwovenMatrix_mulVec_ite {R : Type*} [Fintype n] [Semiring R] (M : ι → Matrix n n R)
    (j : ι) (v : n → R) :
    interwovenMatrix M *ᵥ (fun p : n × ι ↦ if p.2 = j then v p.1 else 0) =
      fun p : n × ι ↦ if p.2 = j then (M j *ᵥ v) p.1 else 0 := by
  ext ⟨a, i⟩
  rw [mulVec_interwovenMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [Matrix.mulVec, dotProduct]
  · simp [hij]

/-- Kronecker eigenvector lift: if `M j *ᵥ v = lam • v`, then the channel-`j` Kronecker extension
of `v` is an eigenvector of `interwovenMatrix M` with eigenvalue `lam`. -/
theorem interwovenMatrix_mulVec_kroneckerVec {R : Type*} [Fintype n] [Semiring R]
    {M : ι → Matrix n n R} {j : ι} {v : n → R} {lam : R} (hv : M j *ᵥ v = lam • v) :
    interwovenMatrix M *ᵥ (fun p : n × ι ↦ if p.2 = j then v p.1 else 0) =
      lam • (fun p : n × ι ↦ if p.2 = j then v p.1 else 0) := by
  rw [interwovenMatrix_mulVec_ite, hv]
  ext ⟨a, i⟩; by_cases hij : i = j <;> simp [hij]

/-- The characteristic polynomial of `interwovenMatrix M` is the product of `(M i).charpoly`. -/
@[simp]
theorem charpoly_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : ι → Matrix n n R) :
    (interwovenMatrix M).charpoly = ∏ i : ι, (M i).charpoly := by
  rw [interwovenMatrix_eq_blockDiagonal, Matrix.charpoly_blockDiagonal]

/-- Over an integral domain, the multiset of characteristic roots of `interwovenMatrix M`
(counting multiplicities) is the multiset sum of `(M i).charpoly.roots`. -/
theorem roots_charpoly_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsDomain R] (M : ι → Matrix n n R) :
    (interwovenMatrix M).charpoly.roots = ∑ i : ι, (M i).charpoly.roots := by
  have hroots : ∀ s : Finset ι,
      (∏ i ∈ s, (M i).charpoly).roots = ∑ i ∈ s, (M i).charpoly.roots := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Polynomial.roots_mul, Finset.sum_cons, ih]
      exact mul_ne_zero (Matrix.charpoly_monic (M a)).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Matrix.charpoly_monic (M i)).ne_zero)
  rw [charpoly_interwovenMatrix, hroots]

/-- Over an integral domain, the algebraic multiplicity of any scalar `μ` as a root of
`(interwovenMatrix M).charpoly` is the sum of its multiplicities in `(M i).charpoly`. -/
theorem rootMultiplicity_charpoly_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (M : ι → Matrix n n R) (μ : R) :
    (interwovenMatrix M).charpoly.rootMultiplicity μ =
      ∑ i : ι, (M i).charpoly.rootMultiplicity μ := by
  classical
  rw [← Polynomial.count_roots, roots_charpoly_interwovenMatrix, Multiset.count_sum']
  exact Finset.sum_congr rfl fun i _ ↦ Polynomial.count_roots (M i).charpoly

/-- A scalar `μ` in an integral domain is a root of `(interwovenMatrix M).charpoly` iff it is a
root of `(M i).charpoly` for some channel `i : ι`. -/
theorem isRoot_charpoly_interwovenMatrix_iff {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsDomain R] (M : ι → Matrix n n R) (μ : R) :
    (interwovenMatrix M).charpoly.IsRoot μ ↔ ∃ i : ι, (M i).charpoly.IsRoot μ := by
  simp only [Polynomial.IsRoot.def, charpoly_interwovenMatrix, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-- Set union form of `isRoot_charpoly_interwovenMatrix_iff`. -/
theorem setOf_isRoot_charpoly_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (M : ι → Matrix n n R) :
    {μ : R | (interwovenMatrix M).charpoly.IsRoot μ} =
      ⋃ i : ι, {μ : R | (M i).charpoly.IsRoot μ} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact isRoot_charpoly_interwovenMatrix_iff M μ

/-- Over any field `K`, `spectrum K (interwovenMatrix M)` is the union of `spectrum K (M i)`. -/
@[simp]
theorem spectrum_interwovenMatrix {K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : ι → Matrix n n K) :
    spectrum K (interwovenMatrix M) = ⋃ i : ι, spectrum K (M i) := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_interwovenMatrix_iff, Set.mem_iUnion]
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]

private lemma blockDiag_interwovenMatrix_mul {R : Type*} [Fintype n] [Semiring R]
    (M : ι → Matrix n n R) (B : Matrix (n × ι) (n × ι) R) (i : ι) :
    Matrix.blockDiag (interwovenMatrix M * B) i = M i * Matrix.blockDiag B i := by
  ext a b
  rw [Matrix.blockDiag_apply, Matrix.mul_apply, ← Finset.univ_product_univ,
    Finset.sum_product_right, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, Matrix.blockDiag_apply]
  · intro j _ hji; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma blockDiag_mul_interwovenMatrix {R : Type*} [Fintype n] [Semiring R]
    (B : Matrix (n × ι) (n × ι) R) (M : ι → Matrix n n R) (i : ι) :
    Matrix.blockDiag (B * interwovenMatrix M) i = Matrix.blockDiag B i * M i := by
  ext a b
  rw [Matrix.blockDiag_apply, Matrix.mul_apply, ← Finset.univ_product_univ,
    Finset.sum_product_right, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, Matrix.blockDiag_apply]
  · intro j _ hji; exact Finset.sum_eq_zero fun c _ ↦ by simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- `interwovenMatrix M` is a unit if and only if every constructor matrix `M i` is a unit. -/
@[simp]
theorem isUnit_interwovenMatrix_iff {R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    {M : ι → Matrix n n R} :
    IsUnit (interwovenMatrix M) ↔ ∀ i : ι, IsUnit (M i) := by
  constructor
  · rintro ⟨u, hu⟩ i
    refine ⟨⟨M i, Matrix.blockDiag (↑u⁻¹ : Matrix (n × ι) (n × ι) R) i, ?_, ?_⟩, rfl⟩
    · rw [← blockDiag_interwovenMatrix_mul, ← hu, Units.mul_inv, Matrix.blockDiag_one,
        Pi.one_apply]
    · rw [← blockDiag_mul_interwovenMatrix, ← hu, Units.inv_mul, Matrix.blockDiag_one,
        Pi.one_apply]
  · intro hM
    let N : ι → Matrix n n R := fun i ↦ (((hM i).unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
    refine ⟨⟨interwovenMatrix M, interwovenMatrix N, ?_, ?_⟩, rfl⟩
    · rw [interwovenMatrix_mul]
      have hmul : (fun i ↦ M i * N i) = fun _ : ι ↦ (1 : Matrix n n R) :=
        funext fun i ↦ (hM i).mul_val_inv
      rw [hmul, interwovenMatrix_one]
    · rw [interwovenMatrix_mul]
      have hmul : (fun i ↦ N i * M i) = fun _ : ι ↦ (1 : Matrix n n R) :=
        funext fun i ↦ (hM i).val_inv_mul
      rw [hmul, interwovenMatrix_one]

/-- If every constructor matrix `M i` is invertible, then `(interwovenMatrix M)⁻¹` is the
interwoven matrix of the block inverses `(M i)⁻¹`. -/
theorem inv_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : ι → Matrix n n R} (hM : ∀ i : ι, IsUnit (M i)) :
    (interwovenMatrix M)⁻¹ = interwovenMatrix fun i ↦ (M i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [interwovenMatrix_mul]
  have hmul : (fun i ↦ M i * (M i)⁻¹) = fun _ : ι ↦ (1 : Matrix n n R) :=
    funext fun i ↦ Matrix.mul_nonsing_inv (M i) ((Matrix.isUnit_iff_isUnit_det (M i)).mp (hM i))
  rw [hmul, interwovenMatrix_one]

/-- The trace of an interwoven matrix is the sum of the traces of its constructor matrices. -/
@[simp]
theorem trace_interwovenMatrix {R : Type*} [Fintype n] [Semiring R] (M : ι → Matrix n n R) :
    (interwovenMatrix M).trace = ∑ i : ι, (M i).trace := by
  rw [interwovenMatrix_def, Matrix.trace_sum]
  simp [Matrix.trace_kronecker]

/-- The determinant of an interwoven matrix is the product of `(M i).det`. -/
@[simp]
theorem det_interwovenMatrix {R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : ι → Matrix n n R) :
    (interwovenMatrix M).det = ∏ i : ι, (M i).det := by
  rw [interwovenMatrix_eq_blockDiagonal, Matrix.det_blockDiagonal]

/-- Over any normed field `𝕜`, the `ℝ≥0∞`-valued spectral radius of `interwovenMatrix M` is the
supremum of the spectral radii of its constructor matrices `M i`. -/
theorem spectralRadius_interwovenMatrix {𝕜 : Type*} [Fintype n] [NormedField 𝕜]
    (M : ι → Matrix n n 𝕜) :
    spectralRadius 𝕜 (interwovenMatrix M) = ⨆ i : ι, spectralRadius 𝕜 (M i) := by
  classical
  simp_rw [spectralRadius_eq_of_unital, spectrum_interwovenMatrix, Set.mem_iUnion, iSup_exists]
  exact iSup_comm

/-- Over a nonempty finite channel index `ι`, the real Perron root of `interwovenMatrix M` equals
the maximum of `Matrix.perronRoot (M i)` across `i : ι`. -/
theorem perronRoot_interwovenMatrix [Fintype n] [Nonempty ι] (M : ι → Matrix n n ℝ) :
    Matrix.perronRoot (interwovenMatrix M) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ Matrix.perronRoot (M i) := by
  have hsup_nonneg :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ Matrix.perronRoot (M i) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (Matrix.perronRoot_nonneg (M i₀))
      (Finset.le_sup' (fun i ↦ Matrix.perronRoot (M i)) (Finset.mem_univ i₀))
  have hENN :
      ENNReal.ofReal (Matrix.perronRoot (interwovenMatrix M)) =
        ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Matrix.perronRoot (M i)) := by
    rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      map_interwovenMatrix _ Complex.ofReal Complex.ofReal_zero, spectralRadius_interwovenMatrix]
    simp_rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    rw [← Finset.sup'_univ_eq_ciSup,
      Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty ENNReal.ofReal
        (fun _ _ ↦ ENNReal.ofReal_max _ _)]
    rfl
  simpa [ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg _),
    ENNReal.toReal_ofReal hsup_nonneg] using congr_arg ENNReal.toReal hENN

private lemma perronRoot_mem_spectrum_of_isEntrywiseNonneg [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) :
    Matrix.perronRoot A ∈ spectrum ℝ A := by
  obtain ⟨r, hr, hspec, v, _, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  rw [hr_eq, spectrum.mem_iff, ← Matrix.mulVec_injective_iff_isUnit]
  intro hinj
  apply hv0
  apply hinj
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    hAv, sub_self, Matrix.mulVec_zero]

private lemma le_perronRoot_of_mem_spectrum [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    μ ≤ Matrix.perronRoot A := by
  have hrootR : A.charpoly.IsRoot μ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  have hrootC : (A.map Complex.ofReal).charpoly.IsRoot (μ : ℂ) := by
    have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.IsRoot.def]
    change Polynomial.eval (Complex.ofRealHom μ) (A.charpoly.map Complex.ofRealHom) = 0
    rw [Polynomial.eval_map_apply]
    simp [Polynomial.IsRoot.def.mp hrootR]
  have hmemC : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootC
  have hle : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Matrix.perronRoot A) := by
    rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital]
    exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hmemC
  have hnorm : (‖(μ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |μ| := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle
  exact le_trans (le_abs_self μ) hle

/-- If every constructor matrix `M i` is entrywise nonnegative and `n` and `ι` are nonempty, then
`Matrix.perronRoot (interwovenMatrix M)` belongs to `spectrum ℝ (interwovenMatrix M)`. -/
theorem perronRoot_interwovenMatrix_mem_spectrum [Fintype n] [DecidableEq n] [Nonempty n]
    [Nonempty ι] {M : ι → Matrix n n ℝ} (hM : ∀ i : ι, (M i).IsEntrywiseNonneg) :
    Matrix.perronRoot (interwovenMatrix M) ∈ spectrum ℝ (interwovenMatrix M) :=
  perronRoot_mem_spectrum_of_isEntrywiseNonneg (isEntrywiseNonneg_interwovenMatrix_iff.mpr hM)

/-- For entrywise nonnegative constructor matrices `M i` on nonempty index types `n` and `ι`,
`Matrix.perronRoot (interwovenMatrix M)` is the greatest element of `⋃ i, spectrum ℝ (M i)`. -/
theorem isGreatest_spectrum_perronRoot_interwovenMatrix [Fintype n] [DecidableEq n] [Nonempty n]
    [Nonempty ι] {M : ι → Matrix n n ℝ} (hM : ∀ i : ι, (M i).IsEntrywiseNonneg) :
    IsGreatest (⋃ i : ι, spectrum ℝ (M i)) (Matrix.perronRoot (interwovenMatrix M)) := by
  rw [← spectrum_interwovenMatrix]
  exact ⟨perronRoot_interwovenMatrix_mem_spectrum hM,
    fun μ hμ ↦ le_perronRoot_of_mem_spectrum hμ⟩

end SpectralAndInvariants

end Papers.arxiv_2209_06753
