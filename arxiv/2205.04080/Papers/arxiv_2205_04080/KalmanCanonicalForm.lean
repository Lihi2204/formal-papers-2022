module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.ControlConcepts

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Quantum Kalman Canonical Form, Non-Orthogonality Counterexample, and Autonomous QMFS

Formalizes Theorem 6.1 (`\label{thm:kalman}`) in Subsection 6.1 of Guofeng Zhang and Zhiyuan Dong,
*"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms: the
blockwise-symplectic quantum Kalman canonical decomposition, a counterexample to unconditional
Euclidean orthogonality of $\mathbb{T}$ with its orthogonal upgrades, and the autonomous QMFS
evolution of $\mathbf{p}_h$.

## Main declarations
- `KalmanIdx`, `KalmanRearrangedIdx`, `kalmanRearrangeEquiv`, `blockJSymp`, `blockSharpAdjoint`,
  `IsBlockwiseSymplectic`, `kalmanSysA`, `kalmanSysB`, `kalmanSysC`, `kalmanBlockAcb`,
  `IsKalmanForm`.
- `kalmanNonOrthogonalSLH`, `kalmanNonOrthogonalSLH_H_D_C`, `kalmanNonOrthogonalSLH_subspace_dims`,
  `kalmanNonOrthogonalSLH_dfs_finrank`, `exists_reachable_unobservable_dotProduct_ne_zero`,
  `not_exists_orthogonal_kalmanCanonicalForm_zero_one_one`,
  `not_exists_orthogonal_kalmanCanonicalForm`.
- `exists_kalmanCanonicalForm`, `finrank_decoherenceFreeSubmodule_eq`,
  `exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal`,
  `exists_orthogonal_kalmanCanonicalForm_of_le`, `kalmanPH_autonomous_deriv`,
  `isQuadratureQMFS_kalmanPH`, `exists_unobservable_eigenpair_of_kalmanBlockAcb_eigenpair`,
  `re_eq_zero_of_kalmanBlockAcb_eigenpair_of_posSemidef`,
  `re_eq_zero_of_kalmanBlockAcb_eigenpair_of_passive`.

## Source correspondence
- Subsection 6.1, Theorem 6.1 (`\label{thm:kalman}`, Eqs. `aug31_3`–`real_Kalman_io_2`, lines
  2029–2145) and Proposition 6.1(iv) (`\label{prop:3nov}`, lines 2015–2016): `KalmanIdx`,
  `KalmanRearrangedIdx`, `kalmanRearrangeEquiv`, `IsBlockwiseSymplectic`, `kalmanSysA`,
  `kalmanSysB`, `kalmanSysC`, `kalmanBlockAcb`, `kalmanSysA_rearranged`, `kalmanSysB_rearranged`,
  `kalmanSysC_rearranged`, `exists_kalmanCanonicalForm`, `finrank_decoherenceFreeSubmodule_eq`,
  `exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal`,
  `exists_orthogonal_kalmanCanonicalForm_of_le`, `kalmanPH_autonomous_deriv`,
  `isQuadratureQMFS_kalmanPH`, `exists_unobservable_eigenpair_of_kalmanBlockAcb_eigenpair`,
  `re_eq_zero_of_kalmanBlockAcb_eigenpair_of_posSemidef`,
  `re_eq_zero_of_kalmanBlockAcb_eigenpair_of_passive`.

## Formalization notes
- Subsection 6.1 (`thm:kalman`, `arXiv:2205.04080v1`, lines 2029–2040): asserts $\mathbb{T}$ can
  always be chosen both real orthogonal and blockwise symplectic. Because $\mathscr{U} =
  \mathscr{R}^{\perp_\omega}$, when $n_1, n_2 > 0$ the complements of $\mathscr{R} \cap
  \mathscr{U}$ need not be Euclidean-orthogonal (`kalmanNonOrthogonalSLH`,
  `not_exists_orthogonal_kalmanCanonicalForm`). An invertible blockwise-symplectic $\mathbb{T}$
  always exists (`exists_kalmanCanonicalForm`), and an orthogonal one exists whenever those
  complements are Euclidean-orthogonal (`exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal`,
  `exists_orthogonal_kalmanCanonicalForm_of_le`).
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix Filter Topology
open scoped Matrix

private lemma dot_mulVec {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] (M : Matrix m n R)
    (u : m → R) (v : n → R) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma map_ofReal_inj {m n : Type*} :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map Complex.ofReal) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma dotProduct_self_eq_zero_iff {α : Type*} [Fintype α] {v : α → ℝ} :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩; by_contra hvi
  exact (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hvi⟩).ne' h
private lemma dotProduct_realJSymp_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι ⊕ ι → ℝ) : x ⬝ᵥ (realJSymp ι *ᵥ y) = -(y ⬝ᵥ (realJSymp ι *ᵥ x)) := by
  rw [dot_mulVec, realJSymp_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
private lemma dotProduct_realJSymp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι ⊕ ι → ℝ) : (realJSymp ι *ᵥ x) ⬝ᵥ (realJSymp ι *ᵥ y) = x ⬝ᵥ y := by
  rw [dot_mulVec, realJSymp_transpose, neg_mulVec, mulVec_mulVec, realJSymp_mul_self,
    neg_mulVec, one_mulVec, neg_neg]
private lemma realJSymp_apply_val {ι : Type*} [DecidableEq ι] (a b : ι ⊕ ι) :
    realJSymp ι a b = match a, b with
      | .inl i, .inr j => if i = j then (1 : ℝ) else 0
      | .inr i, .inl j => if i = j then (-1 : ℝ) else 0 | _, _ => 0 := by
  rcases a with i | i <;> rcases b with j | j <;> by_cases h : i = j <;> simp [realJSymp_def, h]

/-! ### Blockwise-Symplectic Index Types and Canonical Block Matrices -/
/-- Four-block state index $(\mathbf{q}_h, \mathbf{p}_h) \oplus \mathbf{x}_{co} \oplus
\mathbf{x}_{\bar{c}\bar{o}}$ of the quantum Kalman canonical form. -/
abbrev KalmanIdx (n₃ n₁ n₂ : ℕ) : Type :=
  (Fin n₃ ⊕ Fin n₃) ⊕ (Fin n₁ ⊕ Fin n₁) ⊕ (Fin n₂ ⊕ Fin n₂)
/-- Rearranged index $\mathbf{q}_h \oplus \mathbf{x}_{co} \oplus \mathbf{x}_{\bar{c}\bar{o}} \oplus
\mathbf{p}_h$ of the upper-block-triangular Kalman form. -/
abbrev KalmanRearrangedIdx (n₃ n₁ n₂ : ℕ) : Type :=
  Fin n₃ ⊕ (Fin n₁ ⊕ Fin n₁) ⊕ (Fin n₂ ⊕ Fin n₂) ⊕ Fin n₃
/-- Coordinate permutation from $(\mathbf{q}_h, \mathbf{x}_{co}, \mathbf{x}_{\bar{c}\bar{o}},
\mathbf{p}_h)$ to $((\mathbf{q}_h, \mathbf{p}_h), \mathbf{x}_{co}, \mathbf{x}_{\bar{c}\bar{o}})$. -/
def kalmanRearrangeEquiv (n₃ n₁ n₂ : ℕ) : KalmanRearrangedIdx n₃ n₁ n₂ ≃ KalmanIdx n₃ n₁ n₂ where
  toFun | .inl i => .inl (.inl i) | .inr (.inl x) => .inr (.inl x)
        | .inr (.inr (.inl y)) => .inr (.inr y) | .inr (.inr (.inr i)) => .inl (.inr i)
  invFun | .inl (.inl i) => .inl i | .inl (.inr i) => .inr (.inr (.inr i))
         | .inr (.inl x) => .inr (.inl x) | .inr (.inr y) => .inr (.inr (.inl y))
  left_inv x := by rcases x with i | (x | (y | i)) <;> rfl
  right_inv x := by rcases x with (i | i) | (x | y) <;> rfl
theorem kalmanRearrangeEquiv_apply (n₃ n₁ n₂ : ℕ) (r : KalmanRearrangedIdx n₃ n₁ n₂) :
    kalmanRearrangeEquiv n₃ n₁ n₂ r = match r with
      | .inl i => .inl (.inl i) | .inr (.inl x) => .inr (.inl x)
      | .inr (.inr (.inl y)) => .inr (.inr y) | .inr (.inr (.inr i)) => .inl (.inr i) := by
  rcases r with i | (x | (y | i)) <;> rfl
/-- Blockwise canonical symplectic matrix $\mathrm{diag}(\mathbb{J}_{n_3}, \mathbb{J}_{n_1},
\mathbb{J}_{n_2})$ on `KalmanIdx n₃ n₁ n₂`. -/
def blockJSymp (n₃ n₁ n₂ : ℕ) : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ :=
  fromBlocks (realJSymp (Fin n₃)) 0 0 (fromBlocks (realJSymp (Fin n₁)) 0 0 (realJSymp (Fin n₂)))
theorem blockJSymp_def (n₃ n₁ n₂ : ℕ) :
    blockJSymp n₃ n₁ n₂ =
      fromBlocks (realJSymp (Fin n₃)) 0 0
        (fromBlocks (realJSymp (Fin n₁)) 0 0 (realJSymp (Fin n₂))) := rfl
@[simp, grind =] theorem blockJSymp_transpose (n₃ n₁ n₂ : ℕ) :
    (blockJSymp n₃ n₁ n₂)ᵀ = -blockJSymp n₃ n₁ n₂ := by
  simp [blockJSymp, fromBlocks_transpose, fromBlocks_neg]
@[simp, grind =] theorem blockJSymp_mul_self (n₃ n₁ n₂ : ℕ) :
    blockJSymp n₃ n₁ n₂ * blockJSymp n₃ n₁ n₂ = -1 := by
  simp [blockJSymp, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
/-- Blockwise symplectic adjoint $\mathbb{T}^{\sharp_b} = -\mathbb{J}_{\mathrm{blk}} \mathbb{T}^\top
\mathbb{J}_\iota$. -/
def blockSharpAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {n₃ n₁ n₂ : ℕ}
    (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ) : Matrix (KalmanIdx n₃ n₁ n₂) (ι ⊕ ι) ℝ :=
  -blockJSymp n₃ n₁ n₂ * Tᵀ * realJSymp ι
theorem blockSharpAdjoint_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n₃ n₁ n₂ : ℕ}
    (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ) :
    blockSharpAdjoint T = -blockJSymp n₃ n₁ n₂ * Tᵀ * realJSymp ι := rfl
/-- Predicate $\mathbb{T}^\top \mathbb{J}_\iota \mathbb{T} = \mathrm{diag}(\mathbb{J}_{n_3},
\mathbb{J}_{n_1}, \mathbb{J}_{n_2})$ for a blockwise-symplectic matrix. -/
def IsBlockwiseSymplectic {ι : Type*} [Fintype ι] [DecidableEq ι] {n₃ n₁ n₂ : ℕ}
    (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ) : Prop :=
  Tᵀ * realJSymp ι * T = blockJSymp n₃ n₁ n₂
private lemma right_inv_of_left_inv_of_card_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    {M : Matrix α β ℝ} {N : Matrix β α ℝ} (hNM : N * M = 1) : M * N = 1 := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  have hsq : N.submatrix (e : α → β) id * M.submatrix id (e : α → β) = 1 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hNM (e i)) (e j)
  have hsq' := mul_eq_one_comm.mp hsq; ext i j
  simpa [Matrix.mul_apply, ← e.sum_comp, Matrix.one_apply] using congr_fun (congr_fun hsq' i) j
private lemma card_kalmanIdx_eq {ι : Type*} [Fintype ι] {n₃ n₁ n₂ : ℕ}
    (hcard : n₃ + n₁ + n₂ = Fintype.card ι) :
    Fintype.card (ι ⊕ ι) = Fintype.card (KalmanIdx n₃ n₁ n₂) := by
  simp only [KalmanIdx, Fintype.card_sum, Fintype.card_fin]; omega
/-- `blockSharpAdjoint T` is a left inverse of any blockwise-symplectic matrix `T`. -/
theorem IsBlockwiseSymplectic.blockSharpAdjoint_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ} (hT : IsBlockwiseSymplectic T) :
    blockSharpAdjoint T * T = 1 := by
  calc blockSharpAdjoint T * T = -blockJSymp n₃ n₁ n₂ * (Tᵀ * realJSymp ι * T) := by
        simp [blockSharpAdjoint, Matrix.mul_assoc]
    _ = 1 := by rw [hT, Matrix.neg_mul, blockJSymp_mul_self, neg_neg]
/-- Under $n_3 + n_1 + n_2 = |\iota|$, `blockSharpAdjoint T` is a right inverse of `T`. -/
theorem IsBlockwiseSymplectic.mul_blockSharpAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ} (hT : IsBlockwiseSymplectic T)
    (hcard : n₃ + n₁ + n₂ = Fintype.card ι) : T * blockSharpAdjoint T = 1 :=
  right_inv_of_left_inv_of_card_eq (card_kalmanIdx_eq hcard) hT.blockSharpAdjoint_mul_self
/-- When `T` is both blockwise symplectic and Euclidean-orthogonal, `blockSharpAdjoint T = Tᵀ`. -/
theorem IsBlockwiseSymplectic.blockSharpAdjoint_eq_transpose_of_orthogonal {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι) (horth : Tᵀ * T = 1) :
    blockSharpAdjoint T = Tᵀ ∧ T * Tᵀ = 1 := by
  have hR := hT.mul_blockSharpAdjoint hcard
  have heq : Tᵀ = blockSharpAdjoint T := by
    rw [← Matrix.mul_one Tᵀ, ← hR, ← Matrix.mul_assoc, horth, Matrix.one_mul]
  exact ⟨heq.symm, heq ▸ hR⟩
/-- Canonical drift matrix $\bar{\mathbb{A}}$ of the quantum Kalman canonical form. -/
def kalmanSysA {n₃ n₁ n₂ : ℕ} (Ah11 Ah12 Ah22 : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A12 : Matrix (Fin n₃) (Fin n₁ ⊕ Fin n₁) ℝ) (A13 : Matrix (Fin n₃) (Fin n₂ ⊕ Fin n₂) ℝ)
    (A21 : Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₃) ℝ) (Aco : Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₁ ⊕ Fin n₁) ℝ)
    (A31 : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₃) ℝ)
    (Acb : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ) :
    Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ :=
  fromBlocks (fromBlocks Ah11 Ah12 0 Ah22) (fromBlocks A12 A13 0 0)
    (fromBlocks 0 A21 0 A31) (fromBlocks Aco 0 0 Acb)
/-- Canonical input matrix $\bar{\mathbb{B}}$ of the quantum Kalman canonical form. -/
def kalmanSysB {κ : Type*} {n₃ n₁ : ℕ} (n₂ : ℕ) (Bh : Matrix (Fin n₃) (κ ⊕ κ) ℝ)
    (Bco : Matrix (Fin n₁ ⊕ Fin n₁) (κ ⊕ κ) ℝ) : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ :=
  fromRows (fromRows Bh 0) (fromRows Bco 0)
/-- Canonical output matrix $\bar{\mathbb{C}} = [0\;\;C_h \mid C_{co} \mid 0]$. -/
def kalmanSysC {κ : Type*} {n₃ n₁ : ℕ} (n₂ : ℕ) (Ch : Matrix (κ ⊕ κ) (Fin n₃) ℝ)
    (Cco : Matrix (κ ⊕ κ) (Fin n₁ ⊕ Fin n₁) ℝ) : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ :=
  fromCols (fromCols 0 Ch) (fromCols Cco 0)
/-- Block zero-structure predicate matching `kalmanSysA`, `kalmanSysB`, `kalmanSysC`. -/
def IsKalmanForm {κ : Type*} {n₃ n₁ n₂ : ℕ}
    (A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ)
    (B : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ)
    (C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ) : Prop :=
  (∀ i j, A (.inl (.inr i)) (.inl (.inl j)) = 0) ∧ (∀ i x, A (.inl (.inr i)) (.inr (.inl x)) = 0) ∧
    (∀ i y, A (.inl (.inr i)) (.inr (.inr y)) = 0) ∧
    (∀ x j, A (.inr (.inl x)) (.inl (.inl j)) = 0) ∧
    (∀ x y, A (.inr (.inl x)) (.inr (.inr y)) = 0) ∧
    (∀ y j, A (.inr (.inr y)) (.inl (.inl j)) = 0) ∧
    (∀ y x, A (.inr (.inr y)) (.inr (.inl x)) = 0) ∧ (∀ i u, B (.inl (.inr i)) u = 0) ∧
    (∀ y u, B (.inr (.inr y)) u = 0) ∧ (∀ y j, C y (.inl (.inl j)) = 0) ∧
    (∀ y z, C y (.inr (.inr z)) = 0)
/-- Subblock extraction of `Aco` on `Fin n₁ ⊕ Fin n₁`. -/
def kalmanBlockAco {n₃ n₁ n₂ : ℕ} (A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₁ ⊕ Fin n₁) ℝ :=
  Matrix.of fun x x' ↦ A (.inr (.inl x)) (.inr (.inl x'))
theorem kalmanBlockAco_def {n₃ n₁ n₂ : ℕ}
    (A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ) :
    kalmanBlockAco A = Matrix.of fun x x' ↦ A (.inr (.inl x)) (.inr (.inl x')) := rfl
/-- Subblock extraction of `Bco` on `Fin n₁ ⊕ Fin n₁`. -/
def kalmanBlockBco {κ : Type*} {n₃ n₁ n₂ : ℕ} (B : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₁) (κ ⊕ κ) ℝ := Matrix.of fun x u ↦ B (.inr (.inl x)) u
theorem kalmanBlockBco_def {κ : Type*} {n₃ n₁ n₂ : ℕ} (B : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ) :
    kalmanBlockBco B = Matrix.of fun x u ↦ B (.inr (.inl x)) u := rfl
/-- Subblock extraction of `Cco` on `Fin n₁ ⊕ Fin n₁`. -/
def kalmanBlockCco {κ : Type*} {n₃ n₁ n₂ : ℕ} (C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ) :
    Matrix (κ ⊕ κ) (Fin n₁ ⊕ Fin n₁) ℝ := Matrix.of fun y x ↦ C y (.inr (.inl x))
theorem kalmanBlockCco_def {κ : Type*} {n₃ n₁ n₂ : ℕ} (C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ) :
    kalmanBlockCco C = Matrix.of fun y x ↦ C y (.inr (.inl x)) := rfl
/-- Subblock extraction of $A_{\bar{c}\bar{o}}$ on `Fin n₂ ⊕ Fin n₂`. -/
def kalmanBlockAcb {n₃ n₁ n₂ : ℕ} (A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ) :
    Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ :=
  Matrix.of fun y y' ↦ A (.inr (.inr y)) (.inr (.inr y'))
theorem kalmanBlockAcb_def {n₃ n₁ n₂ : ℕ}
    (A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ) :
    kalmanBlockAcb A = Matrix.of fun y y' ↦ A (.inr (.inr y)) (.inr (.inr y')) := rfl
/-- Rearranged upper-block-triangular form of `kalmanSysA` along `kalmanRearrangeEquiv`. -/
theorem kalmanSysA_rearranged {n₃ n₁ n₂ : ℕ} (Ah11 Ah12 Ah22 : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A12 : Matrix (Fin n₃) (Fin n₁ ⊕ Fin n₁) ℝ) (A13 : Matrix (Fin n₃) (Fin n₂ ⊕ Fin n₂) ℝ)
    (A21 : Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₃) ℝ) (Aco : Matrix (Fin n₁ ⊕ Fin n₁) (Fin n₁ ⊕ Fin n₁) ℝ)
    (A31 : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₃) ℝ)
    (Acb : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℝ) :
    (kalmanSysA Ah11 Ah12 Ah22 A12 A13 A21 Aco A31 Acb).submatrix
        (kalmanRearrangeEquiv n₃ n₁ n₂) (kalmanRearrangeEquiv n₃ n₁ n₂) =
      fromBlocks Ah11 (fromCols A12 (fromCols A13 Ah12)) 0
        (fromBlocks Aco (fromCols 0 A21) 0 (fromBlocks Acb A31 0 Ah22)) := by
  ext (i | (x | (y | i))) (j | (x' | (y' | j))) <;> rfl
/-- Rearranged four-row form of `kalmanSysB` along `kalmanRearrangeEquiv`. -/
theorem kalmanSysB_rearranged {κ : Type*} {n₃ n₁ : ℕ} (n₂ : ℕ) (Bh : Matrix (Fin n₃) (κ ⊕ κ) ℝ)
    (Bco : Matrix (Fin n₁ ⊕ Fin n₁) (κ ⊕ κ) ℝ) :
    (kalmanSysB n₂ Bh Bco).submatrix (kalmanRearrangeEquiv n₃ n₁ n₂) id =
      fromRows Bh (fromRows Bco (fromRows 0 0)) := by ext (i | (x | (y | i))) u <;> rfl
/-- Rearranged four-column form $[0\;\;C_{co}\;\;0\;\;C_h]$ of `kalmanSysC`. -/
theorem kalmanSysC_rearranged {κ : Type*} {n₃ n₁ : ℕ} (n₂ : ℕ) (Ch : Matrix (κ ⊕ κ) (Fin n₃) ℝ)
    (Cco : Matrix (κ ⊕ κ) (Fin n₁ ⊕ Fin n₁) ℝ) :
    (kalmanSysC n₂ Ch Cco).submatrix id (kalmanRearrangeEquiv n₃ n₁ n₂) =
      fromCols 0 (fromCols Cco (fromCols 0 Ch)) := by ext y (i | (x | (z | i))) <;> rfl
/-- Coordinate reachable subspace $\{z \mid z_{p_h} = 0 \wedge z_{x_{\bar{c}\bar{o}}} = 0\}$. -/
def kalmanReachableCoordSubmodule (n₃ n₁ n₂ : ℕ) : Submodule ℝ (KalmanIdx n₃ n₁ n₂ → ℝ) where
  carrier := { z | (∀ i, z (.inl (.inr i)) = 0) ∧ ∀ y, z (.inr (.inr y)) = 0 }
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun i ↦ by simp [ha.1 i, hb.1 i], fun y ↦ by simp [ha.2 y, hb.2 y]⟩
  smul_mem' _ _ ha := ⟨fun i ↦ by simp [ha.1 i], fun y ↦ by simp [ha.2 y]⟩
/-- Coordinate unobservable subspace $\{z \mid z_{p_h} = 0 \wedge z_{x_{co}} = 0\}$. -/
def kalmanUnobservableCoordSubmodule (n₃ n₁ n₂ : ℕ) : Submodule ℝ (KalmanIdx n₃ n₁ n₂ → ℝ) where
  carrier := { z | (∀ i, z (.inl (.inr i)) = 0) ∧ ∀ x, z (.inr (.inl x)) = 0 }
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun i ↦ by simp [ha.1 i, hb.1 i], fun x ↦ by simp [ha.2 x, hb.2 x]⟩
  smul_mem' _ _ ha := ⟨fun i ↦ by simp [ha.1 i], fun x ↦ by simp [ha.2 x]⟩

/-! ### Counterexample to Unconditional Euclidean Orthogonality of $\mathbb{T}$ -/
/-- Two-mode, one-channel bosonic SLH system ($\Omega = 0$, $S = I_1$) whose reachable and
unobservable quadrature subspaces are complementary symplectic planes not Euclidean-orthogonal. -/
noncomputable def kalmanNonOrthogonalSLH : BosonicSLH (Fin 2) (Fin 1) (Fin 0) where
  Ωminus := 0; Ωplus := 0
  Cminus := Matrix.of fun _ j ↦ if j = 0 then (3 / 4 : ℂ) else (1 / 2 : ℂ) * Complex.I
  Cplus := Matrix.of fun _ j ↦ if j = 0 then (1 / 4 : ℂ) else (1 / 2 : ℂ) * Complex.I
  S := 1; K := 0; hΩminus := isHermitian_zero; hΩplus := transpose_zero
  hS_mul := by simp
  hS_conj_mul := by simp
/-- Explicit real quadrature parameters $(H, D, C)$ of `kalmanNonOrthogonalSLH`. -/
theorem kalmanNonOrthogonalSLH_H_D_C :
    kalmanNonOrthogonalSLH.toQuadratureSLH.H = 0 ∧ kalmanNonOrthogonalSLH.toQuadratureSLH.D = 1 ∧
      kalmanNonOrthogonalSLH.toQuadratureSLH.C =
        fromBlocks (Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0) 0
          (Matrix.of fun _ j ↦ if j = 0 then 0 else (1 : ℝ))
          (Matrix.of fun _ j ↦ if j = 0 then (1 / 2 : ℝ) else 0) := by
  refine ⟨map_ofReal_inj ?_, map_ofReal_inj ?_, map_ofReal_inj ?_⟩ <;> dsimp only
  · rw [map_ofReal_toQuadratureSLH_H, show quadH kalmanNonOrthogonalSLH = quadratureUnitary (Fin 2)
      * omegaMat kalmanNonOrthogonalSLH * (quadratureUnitary (Fin 2))ᴴ from rfl, omegaMat_def]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [kalmanNonOrthogonalSLH]
  · rw [map_ofReal_toQuadratureSLH_D, quadD_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [kalmanNonOrthogonalSLH]
  · rw [map_ofReal_toQuadratureSLH_C, quadC_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [kalmanNonOrthogonalSLH] <;>
      norm_num
private noncomputable def witnessReachVec₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 0] ![0, -1]
private def witnessReachVec₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 0] ![-1, 0]
private noncomputable def witnessUnobsVec₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, -1 / 2] ![1, 0]
private def witnessUnobsVec₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 0] ![0, 1]
private lemma reachable_unobservable_kalmanNonOrthogonalSLH_eq_span :
    let P := kalmanNonOrthogonalSLH.toQuadratureSLH
    Matrix.reachableSubmodule (realSysA P) (realSysB P) =
        Submodule.span ℝ {witnessReachVec₁, witnessReachVec₂} ∧
      Matrix.unobservableSubmodule (realSysA P) P.C =
        Submodule.span ℝ {witnessUnobsVec₁, witnessUnobsVec₂} := by
  rcases kalmanNonOrthogonalSLH_H_D_C with ⟨hH, _, hC⟩
  let P := kalmanNonOrthogonalSLH.toQuadratureSLH
  change Matrix.reachableSubmodule (realSysA P) (realSysB P) = _ ∧
    Matrix.unobservableSubmodule (realSysA P) P.C = _
  rw [reachableSubmodule_realSysA_eq, unobservableSubmodule_realSysA_eq, hH, Matrix.mul_zero]
  have hdec (u : Fin 1 ⊕ Fin 1 → ℝ) : (realJSymp (Fin 2) * P.Cᵀ) *ᵥ u =
      u (.inr 0) • witnessReachVec₁ + u (.inl 0) • witnessReachVec₂ := by
    rw [hC]; ext (i | i) <;> fin_cases i <;>
      simp [witnessReachVec₁, witnessReachVec₂, realJSymp_def, fromBlocks_transpose,
        fromBlocks_multiply, Matrix.mulVec, dotProduct]; ring
  refine ⟨le_antisymm ?_ (Submodule.span_le.mpr ?_), ?_⟩
  · rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    rcases k with _ | k
    · change ((0 : Matrix _ _ ℝ) ^ 0 * (realJSymp (Fin 2) * P.Cᵀ)) *ᵥ u ∈ _
      rw [pow_zero, Matrix.one_mul, hdec u]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · simp [zero_pow (Nat.succ_ne_zero k)]
  · rintro w (rfl | rfl)
    · have h1 : witnessReachVec₁ = (realJSymp (Fin 2) * P.Cᵀ) *ᵥ Pi.single (.inr 0) 1 := by
        simpa using (hdec (Pi.single (.inr 0) 1)).symm
      rw [h1]; simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
        (0 : Matrix _ _ ℝ) (realJSymp (Fin 2) * P.Cᵀ) 0 (Pi.single (.inr 0) 1)
    · have h2 : witnessReachVec₂ = (realJSymp (Fin 2) * P.Cᵀ) *ᵥ Pi.single (.inl 0) 1 := by
        simpa using (hdec (Pi.single (.inl 0) 1)).symm
      rw [h2]; simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
        (0 : Matrix _ _ ℝ) (realJSymp (Fin 2) * P.Cᵀ) 0 (Pi.single (.inl 0) 1)
  · ext v; rw [Matrix.mem_unobservableSubmodule_iff, Submodule.mem_span_pair]
    refine ⟨fun hv ↦ ?_, fun ⟨a, b, h⟩ k ↦ ?_⟩
    · have h0 := hv 0; simp only [pow_zero, Matrix.mul_one] at h0; rw [hC] at h0
      have hc1 : v (.inl 0) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 (.inl 0)
      have hc2 : v (.inl 1) + (1 / 2 : ℝ) * v (.inr 0) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 (.inr 0)
      exact ⟨v (.inr 0), v (.inr 1), by
        ext (i | i) <;> fin_cases i <;> simp [witnessUnobsVec₁, witnessUnobsVec₂] <;> linarith⟩
    · subst h; rcases k with _ | k
      · simp only [pow_zero, Matrix.mul_one]; rw [hC]; ext (i | i) <;> fin_cases i <;>
          simp [witnessUnobsVec₁, witnessUnobsVec₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [zero_pow (Nat.succ_ne_zero k)]
/-- Dimensions and trivial intersection ($n_3 = 0, n_1 = 1, n_2 = 1$) of the reachable and
unobservable subspaces of `kalmanNonOrthogonalSLH.toQuadratureSLH`. -/
theorem kalmanNonOrthogonalSLH_subspace_dims :
    let P := kalmanNonOrthogonalSLH.toQuadratureSLH
    Module.finrank ℝ (Matrix.reachableSubmodule (realSysA P) (realSysB P)) = 2 ∧
      Module.finrank ℝ (Matrix.unobservableSubmodule (realSysA P) P.C) = 2 ∧
      Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
        Matrix.unobservableSubmodule (realSysA P) P.C = ⊥ := by
  rcases reachable_unobservable_kalmanNonOrthogonalSLH_eq_span with ⟨hR, hN⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hR, ← Matrix.range_cons_cons_empty witnessReachVec₁ witnessReachVec₂ ![]]
    exact (finrank_span_eq_card <| LinearIndependent.pair_iff.mpr fun s t hst ↦
      ⟨by simpa [witnessReachVec₁, witnessReachVec₂] using congr_fun hst (.inl 0),
       by simpa [witnessReachVec₁, witnessReachVec₂] using congr_fun hst (.inr 0)⟩).trans
      (Fintype.card_fin 2)
  · rw [hN, ← Matrix.range_cons_cons_empty witnessUnobsVec₁ witnessUnobsVec₂ ![]]
    exact (finrank_span_eq_card <| LinearIndependent.pair_iff.mpr fun s t hst ↦
      ⟨by simpa [witnessUnobsVec₁, witnessUnobsVec₂] using congr_fun hst (.inr 0),
       by simpa [witnessUnobsVec₁, witnessUnobsVec₂] using congr_fun hst (.inr 1)⟩).trans
      (Fintype.card_fin 2)
  · rw [hR, hN, Submodule.eq_bot_iff]; intro v ⟨hvR, hvN⟩
    change v ∈ Submodule.span ℝ _ at hvR hvN; rw [Submodule.mem_span_pair] at hvR hvN
    rcases hvR with ⟨a, b, rfl⟩; rcases hvN with ⟨c, d, heq⟩
    have h1 := congr_fun heq (.inl 0); have h2 := congr_fun heq (.inl 1)
    have h3 := congr_fun heq (.inr 0)
    simp only [witnessReachVec₁, witnessReachVec₂, witnessUnobsVec₁, witnessUnobsVec₂,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h1 h2 h3
    simp [show a = 0 by linarith, show b = 0 by linarith]
/-- Non-orthogonality witness $[0, 0, -1, 0] \cdot [0, -1/2, 1, 0] = -1 \neq 0$ between reachable
and unobservable states of `kalmanNonOrthogonalSLH.toQuadratureSLH`. -/
theorem exists_reachable_unobservable_dotProduct_ne_zero :
    let P := kalmanNonOrthogonalSLH.toQuadratureSLH
    ∃ r ∈ Matrix.reachableSubmodule (realSysA P) (realSysB P),
      ∃ u ∈ Matrix.unobservableSubmodule (realSysA P) P.C, r ⬝ᵥ u ≠ 0 := by
  rcases reachable_unobservable_kalmanNonOrthogonalSLH_eq_span with ⟨hR, hN⟩
  exact ⟨witnessReachVec₂, hR ▸ Submodule.subset_span (by simp), witnessUnobsVec₁,
    hN ▸ Submodule.subset_span (by simp), by
      simp [witnessReachVec₂, witnessUnobsVec₁, dotProduct, Fin.sum_univ_two]⟩
private lemma pow_mem_kalmanReachableCoord {κ : Type*} {n₃ n₁ n₂ : ℕ}
    {A : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ}
    {B : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hF : IsKalmanForm A B C) (k : ℕ) {z : KalmanIdx n₃ n₁ n₂ → ℝ}
    (hz : z ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂) :
    (A ^ k) *ᵥ z ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
      (fun x ↦ ((A ^ k) *ᵥ z) (.inr (.inl x))) =
        (kalmanBlockAco A ^ k) *ᵥ fun x ↦ z (.inr (.inl x)) := by
  induction k with
  | zero => exact ⟨by simpa using hz, by simp⟩
  | succ m ih =>
    rcases ih with ⟨⟨hm1, hm2⟩, hmco⟩
    rw [pow_succ', ← mulVec_mulVec]; generalize hw : A ^ m *ᵥ z = w at hm1 hm2 hmco ⊢
    refine ⟨⟨fun i ↦ ?_, fun y ↦ ?_⟩, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.1, hF.2.1, hm1, hm2]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hm1,
        hm2]
    · ext x; rw [pow_succ', ← mulVec_mulVec, ← hmco]
      simp [kalmanBlockAco, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.1, hm1, hm2]
private lemma mulVec_C_eq_co {κ : Type*} {n₃ n₁ n₂ : ℕ}
    (C : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ) (hCq : ∀ y j, C y (.inl (.inl j)) = 0)
    (hCcb : ∀ y z, C y (.inr (.inr z)) = 0) {w : KalmanIdx n₃ n₁ n₂ → ℝ}
    (hp : ∀ i, w (.inl (.inr i)) = 0) :
    C *ᵥ w = kalmanBlockCco C *ᵥ fun x ↦ w (.inr (.inl x)) := by
  ext y; simp [kalmanBlockCco, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hCq, hCcb, hp]
private lemma conj_pow {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {A' : Matrix β β ℝ} {T : Matrix α β ℝ} {Tinv : Matrix β α ℝ}
    (hR : T * Tinv = 1) (hA : Tinv * A * T = A') (k : ℕ) : A ^ k * T = T * A' ^ k := by
  have hAT : A * T = T * A' := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc, ← pow_succ']
private lemma similarity_reachable_unobservable {α β κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype κ] {A : Matrix α α ℝ} {B : Matrix α κ ℝ} {C : Matrix κ α ℝ}
    {A' : Matrix β β ℝ} {B' : Matrix β κ ℝ} {C' : Matrix κ β ℝ}
    {T : Matrix α β ℝ} {Tinv : Matrix β α ℝ} (hL : Tinv * T = 1) (hR : T * Tinv = 1)
    (hA : Tinv * A * T = A') (hB : Tinv * B = B') (hC : C * T = C') :
    let e : (β → ℝ) ≃ₗ[ℝ] (α → ℝ) := LinearEquiv.ofLinearMap T.mulVecLin Tinv.mulVecLin
      (LinearMap.ext fun v ↦ by simp [mulVec_mulVec, hR])
      (LinearMap.ext fun v ↦ by simp [mulVec_mulVec, hL])
    (Matrix.reachableSubmodule A' B').map e.toLinearMap = Matrix.reachableSubmodule A B ∧
      (Matrix.unobservableSubmodule A' C').map e.toLinearMap =
        Matrix.unobservableSubmodule A C := by
  intro e; have hBT : B = T * B' := by rw [← hB, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have hpow := conj_pow hR hA
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Submodule.map_le_iff_le_comap, Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩; change T *ᵥ ((A' ^ k * B') *ᵥ u) ∈ Matrix.reachableSubmodule A B
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hpow k, Matrix.mul_assoc, ← hBT]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A B k u
  · rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    refine ⟨(A' ^ k * B') *ᵥ u, Matrix.pow_mul_mulVec_mem_reachableSubmodule A' B' k u, ?_⟩
    change T *ᵥ ((A' ^ k * B') *ᵥ u) = (A ^ k * B) *ᵥ u
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hpow k, Matrix.mul_assoc, ← hBT]
  · ext v; rw [Submodule.mem_map, Matrix.mem_unobservableSubmodule_iff]
    refine ⟨?_, fun hv ↦ ⟨Tinv *ᵥ v, Matrix.mem_unobservableSubmodule_iff.mpr fun k ↦ ?_,
      by change T *ᵥ (Tinv *ᵥ v) = v; simp [mulVec_mulVec, hR]⟩⟩
    · rintro ⟨w, hw, rfl⟩ k; change (C * A ^ k) *ᵥ (T *ᵥ w) = 0
      rw [mulVec_mulVec, Matrix.mul_assoc, hpow k, ← Matrix.mul_assoc, hC,
        Matrix.mem_unobservableSubmodule_iff.mp hw k]
    · calc (C' * A' ^ k) *ᵥ (Tinv *ᵥ v) = (C * (T * A' ^ k) * Tinv) *ᵥ v := by
            rw [← hC]; simp [mulVec_mulVec, Matrix.mul_assoc]
        _ = (C * A ^ k * (T * Tinv)) *ᵥ v := by rw [← hpow k]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hR, Matrix.mul_one]; exact hv k
private lemma not_orth_of_coord_le {n₁ n₂ : ℕ} {T : Matrix (Fin 2 ⊕ Fin 2) (KalmanIdx 0 n₁ n₂) ℝ}
    (horth : Tᵀ * T = 1) (hR : ∀ r ∈ Matrix.reachableSubmodule
      (realSysA kalmanNonOrthogonalSLH.toQuadratureSLH)
      (realSysB kalmanNonOrthogonalSLH.toQuadratureSLH),
      ∃ zr ∈ kalmanReachableCoordSubmodule 0 n₁ n₂, T *ᵥ zr = r)
    (hN : ∀ u ∈ Matrix.unobservableSubmodule
      (realSysA kalmanNonOrthogonalSLH.toQuadratureSLH) kalmanNonOrthogonalSLH.toQuadratureSLH.C,
      ∃ zu ∈ kalmanUnobservableCoordSubmodule 0 n₁ n₂, T *ᵥ zu = u) : False := by
  rcases exists_reachable_unobservable_dotProduct_ne_zero with ⟨r, hr, u, hu, hne⟩
  rcases hR r hr with ⟨zr, hzr, rfl⟩; rcases hN u hu with ⟨zu, hzu, rfl⟩
  exact hne <| by
    rw [dot_mulVec, mulVec_mulVec, horth, one_mulVec]
    simp [dotProduct, Fintype.sum_sum_type, hzu.2, hzr.2]
/-- No real orthogonal matrix $\mathbb{T}$ on `KalmanIdx 0 1 1` puts
`kalmanNonOrthogonalSLH.toQuadratureSLH` into the quantum Kalman canonical block form. -/
theorem not_exists_orthogonal_kalmanCanonicalForm_zero_one_one :
    let P := kalmanNonOrthogonalSLH.toQuadratureSLH
    ¬∃ (T : Matrix (Fin 2 ⊕ Fin 2) (KalmanIdx 0 1 1) ℝ)
      (Abar : Matrix (KalmanIdx 0 1 1) (KalmanIdx 0 1 1) ℝ)
      (Bbar : Matrix (KalmanIdx 0 1 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Cbar : Matrix (Fin 1 ⊕ Fin 1) (KalmanIdx 0 1 1) ℝ),
      IsKalmanForm Abar Bbar Cbar ∧ Tᵀ * T = 1 ∧
        Tᵀ * realSysA P * T = Abar ∧ Tᵀ * realSysB P = Bbar ∧ P.C * T = Cbar := by
  intro P; rintro ⟨T, Abar, Bbar, Cbar, hF, horth, hA, hB, hC⟩
  have hTT : T * Tᵀ = 1 := right_inv_of_left_inv_of_card_eq (card_kalmanIdx_eq (by decide)) horth
  rcases similarity_reachable_unobservable horth hTT hA hB hC with ⟨hRmap, hNmap⟩
  have hRle : Matrix.reachableSubmodule Abar Bbar ≤ kalmanReachableCoordSubmodule 0 1 1 := by
    rw [Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩
    change (Abar ^ k * Bbar) *ᵥ u ∈ _; rw [← mulVec_mulVec]
    exact (pow_mem_kalmanReachableCoord hF k
      ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [Matrix.mulVec, dotProduct, hF.2.2.2.2.2.2.2.2.1]⟩).1
  have hNge : kalmanUnobservableCoordSubmodule 0 1 1 ≤ Matrix.unobservableSubmodule Abar Cbar := by
    have hpow (k : ℕ) {z} (hz : z ∈ kalmanUnobservableCoordSubmodule 0 1 1) :
        (Abar ^ k) *ᵥ z ∈ kalmanUnobservableCoordSubmodule 0 1 1 := by
      induction k with
      | zero => simpa using hz
      | succ m ih =>
        rcases ih with ⟨_, hm2⟩; rw [pow_succ', ← mulVec_mulVec]
        generalize hw : Abar ^ m *ᵥ z = w at hm2 ⊢
        refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.2.1, hm2]
    intro z hz; rw [Matrix.mem_unobservableSubmodule_iff]; intro k
    rcases hpow k hz with ⟨hp, hco⟩
    rw [← mulVec_mulVec, mulVec_C_eq_co Cbar hF.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2 hp]
    simp [show (fun x ↦ (Abar ^ k *ᵥ z) (.inr (.inl x))) = 0 from funext hco]
  have hdimN' : Module.finrank ℝ (Matrix.unobservableSubmodule Abar Cbar) = 2 := by
    have heq := LinearEquiv.finrank_map_eq (LinearEquiv.ofLinearMap T.mulVecLin Tᵀ.mulVecLin
      (LinearMap.ext fun v ↦ by change T *ᵥ (Tᵀ *ᵥ v) = v; simp [mulVec_mulVec, hTT])
      (LinearMap.ext fun v ↦ by change Tᵀ *ᵥ (T *ᵥ v) = v; simp [mulVec_mulVec, horth]))
      (Matrix.unobservableSubmodule Abar Cbar)
    rw [hNmap, kalmanNonOrthogonalSLH_subspace_dims.2.1] at heq; exact heq.symm
  have hdimU : Module.finrank ℝ (kalmanUnobservableCoordSubmodule 0 1 1) = 2 := by
    let f : (Fin 1 ⊕ Fin 1 → ℝ) ≃ₗ[ℝ] kalmanUnobservableCoordSubmodule 0 1 1 :=
      { toFun := fun w ↦ ⟨fun | .inr (.inr y) => w y | _ => 0, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext <| funext fun idx ↦ by
          rcases idx with (_ | _) | (_ | _) <;> simp
        map_smul' := fun _ _ ↦ Subtype.ext <| funext fun idx ↦ by
          rcases idx with (_ | _) | (_ | _) <;> simp
        invFun := fun z y ↦ z.1 (.inr (.inr y))
        left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ Subtype.ext <| funext fun
          | .inl (.inl i) | .inl (.inr i) => Fin.elim0 i
          | .inr (.inl x) => (z.2.2 x).symm | .inr (.inr _) => rfl }
    simpa using f.symm.finrank_eq
  have heqU := Submodule.eq_of_le_of_finrank_eq hNge (hdimU.trans hdimN'.symm)
  exact not_orth_of_coord_le horth
    (fun r hr ↦ by rcases (hRmap ▸ hr) with ⟨zr, hzr, rfl⟩; exact ⟨zr, hRle hzr, rfl⟩)
    (fun u hu ↦ by rcases (hNmap ▸ hu) with ⟨zu, hzu, rfl⟩; exact ⟨zu, heqU ▸ hzu, rfl⟩)
/-- For arbitrary block dimensions $n_3 + n_1 + n_2 = 2$, no real orthogonal matrix $\mathbb{T}$
transforms `kalmanNonOrthogonalSLH.toQuadratureSLH` into a Kalman decomposition aligning the
coordinate reachable and unobservable subspaces. -/
theorem not_exists_orthogonal_kalmanCanonicalForm (n₃ n₁ n₂ : ℕ) (hcard : n₃ + n₁ + n₂ = 2) :
    let P := kalmanNonOrthogonalSLH.toQuadratureSLH
    ¬∃ (T : Matrix (Fin 2 ⊕ Fin 2) (KalmanIdx n₃ n₁ n₂) ℝ)
      (Abar : Matrix (KalmanIdx n₃ n₁ n₂) (KalmanIdx n₃ n₁ n₂) ℝ)
      (Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (Fin 1 ⊕ Fin 1) ℝ)
      (Cbar : Matrix (Fin 1 ⊕ Fin 1) (KalmanIdx n₃ n₁ n₂) ℝ),
      IsKalmanForm Abar Bbar Cbar ∧ Tᵀ * T = 1 ∧
        Tᵀ * realSysA P * T = Abar ∧ Tᵀ * realSysB P = Bbar ∧ P.C * T = Cbar ∧
        Matrix.reachableSubmodule Abar Bbar = kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.unobservableSubmodule Abar Cbar = kalmanUnobservableCoordSubmodule n₃ n₁ n₂ := by
  intro P; rintro ⟨T, Abar, Bbar, Cbar, _, horth, hA, hB, hC, hRc, hNc⟩
  have hTT : T * Tᵀ = 1 :=
    right_inv_of_left_inv_of_card_eq (card_kalmanIdx_eq (by simpa using hcard)) horth
  rcases similarity_reachable_unobservable horth hTT hA hB hC with ⟨hRmap, hNmap⟩
  have hn₃ : n₃ = 0 := by
    by_contra hn₃_pos; let i0 : Fin n₃ := ⟨0, Nat.pos_of_ne_zero hn₃_pos⟩
    let z0 : KalmanIdx n₃ n₁ n₂ → ℝ := Pi.single (.inl (.inl i0)) 1
    have hTz : T *ᵥ z0 ∈ Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
        Matrix.unobservableSubmodule (realSysA P) P.C :=
      ⟨hRmap ▸ ⟨z0, hRc.symm ▸ ⟨fun _ ↦ by simp [z0], fun _ ↦ by simp [z0]⟩, rfl⟩,
       hNmap ▸ ⟨z0, hNc.symm ▸ ⟨fun _ ↦ by simp [z0], fun _ ↦ by simp [z0]⟩, rfl⟩⟩
    rw [kalmanNonOrthogonalSLH_subspace_dims.2.2, Submodule.mem_bot] at hTz
    have hz0 : z0 = 0 := by simpa [mulVec_mulVec, horth] using congrArg (Tᵀ *ᵥ ·) hTz
    simpa [z0] using congr_fun hz0 (.inl (.inl i0))
  subst hn₃
  exact not_orth_of_coord_le horth
    (fun r hr ↦ by rcases (hRmap ▸ hr) with ⟨zr, hzr, rfl⟩; exact ⟨zr, hRc ▸ hzr, rfl⟩)
    (fun u hu ↦ by rcases (hNmap ▸ hu) with ⟨zu, hzu, rfl⟩; exact ⟨zu, hNc ▸ hzu, rfl⟩)

/-! ### Constructive Blockwise-Symplectic Quantum Kalman Canonical Form and QMFS Structure -/
section SymplecticKalmanConstruction
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section OrthonormalHelper
open scoped InnerProductSpace
omit [DecidableEq ι] in
private lemma exists_orthonormal_vec_family (S : Submodule ℝ (ι ⊕ ι → ℝ)) :
    let d := Module.finrank ℝ S
    ∃ q : Module.Basis (Fin d) ℝ S, ∀ i j : Fin d, (q i : ι ⊕ ι → ℝ) ⬝ᵥ (q j : ι ⊕ ι → ℝ) =
      if i = j then 1 else 0 := by
  intro d; classical
  let e : (ι ⊕ ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) := (WithLp.linearEquiv 2 ℝ (ι ⊕ ι → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ (ι ⊕ ι)) := S.map e.toLinearMap
  let ob : OrthonormalBasis (Fin d) ℝ S' :=
    (stdOrthonormalBasis ℝ S').reindex (finCongr (LinearEquiv.finrank_map_eq e S))
  let equivS : S' ≃ₗ[ℝ] S := (e.submoduleMap S).symm
  refine ⟨ob.toBasis.map equivS, fun i j ↦ ?_⟩
  have hinner : @inner ℝ S' _ (ob i) (ob j) = if i = j then (1 : ℝ) else 0 := by
    by_cases h : i = j
    · subst h; rw [real_inner_self_eq_norm_sq, ob.orthonormal.1 i]; norm_num
    · simp [h, ob.orthonormal.2 h]
  change @inner ℝ (EuclideanSpace ℝ (ι ⊕ ι)) _ (ob i : EuclideanSpace ℝ (ι ⊕ ι))
    (ob j : EuclideanSpace ℝ (ι ⊕ ι)) = _ at hinner
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
  have h1 : ∀ x : S', (equivS x : ι ⊕ ι → ℝ) = (x : EuclideanSpace ℝ (ι ⊕ ι)).ofLp :=
    fun ⟨_, ⟨_, _, rfl⟩⟩ ↦ rfl
  change (equivS (ob i) : ι ⊕ ι → ℝ) ⬝ᵥ (equivS (ob j) : ι ⊕ ι → ℝ) = _; rwa [h1, h1]
end OrthonormalHelper

private noncomputable def stdQuadSymplecticForm : TauCeti.SymplecticForm (ι ⊕ ι → ℝ) where
  toBilinForm := LinearMap.mk₂ ℝ (fun x y ↦ x ⬝ᵥ (realJSymp ι *ᵥ y))
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ by simp [mulVec_add, dotProduct_add])
    (fun _ _ _ ↦ by simp [mulVec_smul, dotProduct_smul])
  isAlt x := by change x ⬝ᵥ (realJSymp ι *ᵥ x) = 0; linarith [dotProduct_realJSymp_comm x x]
  nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y h ↦ by
      change y ⬝ᵥ (realJSymp ι *ᵥ x) = 0; rwa [dotProduct_realJSymp_comm, neg_eq_zero]).mpr
    fun x hx ↦ dotProduct_self_eq_zero_iff.mp <| by
      simpa [mulVec_neg, mulVec_mulVec, neg_mulVec] using hx (-(realJSymp ι *ᵥ x))

omit [DecidableEq ι] in
private lemma isCompl_dotOrthogonal (S : Submodule ℝ (ι ⊕ ι → ℝ)) :
    IsCompl S (dotOrthogonal S) := by
  let B : LinearMap.BilinForm ℝ (ι ⊕ ι → ℝ) := LinearMap.mk₂ ℝ dotProduct
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)
  have hrefl : B.IsRefl := fun x y h ↦ by change y ⬝ᵥ x = 0; rwa [dotProduct_comm]
  have hdisj : Disjoint S (dotOrthogonal S) := Submodule.disjoint_def.mpr fun x hx hx' ↦
    dotProduct_self_eq_zero_iff.mp (hx' x hx)
  exact (B.isCompl_orthogonal_iff_disjoint hrefl).mpr hdisj

omit [DecidableEq ι] in
private lemma compl_sup_of_le {S T : Submodule ℝ (ι ⊕ ι → ℝ)} (hle : S ≤ T) :
    S ⊔ (T ⊓ dotOrthogonal S) = T :=
  le_antisymm (sup_le hle inf_le_left) fun t ht ↦ by
    obtain ⟨s, hs, z, hz, rfl⟩ :=
      Submodule.mem_sup.mp ((isCompl_dotOrthogonal S).sup_eq_top ▸ Submodule.mem_top (x := t))
    exact Submodule.mem_sup.mpr ⟨s, hs, z, ⟨by simpa using sub_mem ht (hle hs), hz⟩, rfl⟩

private lemma exists_jInvariant_orthonormal_symplectic_basis :
    ∀ k : ℕ, ∀ W : Submodule ℝ (ι ⊕ ι → ℝ), (∀ w ∈ W, realJSymp ι *ᵥ w ∈ W) →
      Module.finrank ℝ W ≤ k → ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) ℝ W),
        (∀ x y, (b x : ι ⊕ ι → ℝ) ⬝ᵥ (b y : ι ⊕ ι → ℝ) = if x = y then 1 else 0) ∧
        (∀ x y, (b x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (b y : ι ⊕ ι → ℝ)) =
          realJSymp (Fin m) x y) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W hJW hle; by_cases hW : W = ⊥
    · subst hW; let _ : Subsingleton (⊥ : Submodule ℝ (ι ⊕ ι → ℝ)) := ⟨fun a b ↦ Subtype.ext (by
        rw [(Submodule.mem_bot ℝ).mp a.2, (Submodule.mem_bot ℝ).mp b.2])⟩
      exact ⟨0, Module.Basis.empty _, fun x ↦ x.elim Fin.elim0 Fin.elim0,
        fun x ↦ x.elim Fin.elim0 Fin.elim0⟩
    · obtain ⟨v0, hv0W, hv0_ne⟩ := (Submodule.ne_bot_iff W).mp hW
      have hv0_sq : 0 < v0 ⬝ᵥ v0 := not_le.mp fun h0 ↦ hv0_ne <| dotProduct_self_eq_zero_iff.mp <|
        le_antisymm h0 (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v0 j))
      obtain ⟨q, hqW, hqq⟩ : ∃ q ∈ W, q ⬝ᵥ q = 1 :=
        ⟨(Real.sqrt (v0 ⬝ᵥ v0))⁻¹ • v0, Submodule.smul_mem W _ hv0W, by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hv0_sq.le, inv_mul_cancel₀ hv0_sq.ne']⟩
      let p : ι ⊕ ι → ℝ := -(realJSymp ι *ᵥ q)
      have hpW : p ∈ W := Submodule.neg_mem W (hJW q hqW)
      have hpp : p ⬝ᵥ p = 1 := by simp [p, dotProduct_realJSymp_mulVec, hqq]
      have hqp_dot : q ⬝ᵥ p = 0 := by
        change q ⬝ᵥ (-(realJSymp ι *ᵥ q)) = 0
        rw [dotProduct_neg, neg_eq_zero]; exact stdQuadSymplecticForm.isAlt q
      have hpq_dot : p ⬝ᵥ q = 0 := by rw [dotProduct_comm, hqp_dot]
      let P2 : Submodule ℝ (ι ⊕ ι → ℝ) := Submodule.span ℝ {q, p}
      let W' : Submodule ℝ (ι ⊕ ι → ℝ) := W ⊓ dotOrthogonal P2
      have hJW' : ∀ w ∈ W', realJSymp ι *ᵥ w ∈ W' := fun w ⟨hwW, hwO⟩ ↦ by
        refine ⟨hJW w hwW, mem_dotOrthogonal_iff.mpr fun z hz ↦ ?_⟩
        rcases Submodule.mem_span_pair.mp hz with ⟨a, b, rfl⟩
        have h1 : q ⬝ᵥ (realJSymp ι *ᵥ w) = p ⬝ᵥ w := by
          rw [dot_mulVec, realJSymp_transpose, neg_mulVec]
        have h2 : p ⬝ᵥ (realJSymp ι *ᵥ w) = -(q ⬝ᵥ w) := by
          change (-(realJSymp ι *ᵥ q)) ⬝ᵥ (realJSymp ι *ᵥ w) = -(q ⬝ᵥ w)
          rw [neg_dotProduct, dotProduct_realJSymp_mulVec]
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h1, h2,
          hwO p (Submodule.subset_span (by simp)), hwO q (Submodule.subset_span (by simp))]; simp
      have hP2W : P2 ≤ W := Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
      have hsup : P2 ⊔ W' = W := compl_sup_of_le hP2W
      have hdisj : Disjoint P2 W' := (isCompl_dotOrthogonal P2).disjoint.mono_right inf_le_right
      have hdimP2 : Module.finrank ℝ P2 = 2 := by
        have hli : LinearIndependent ℝ ![q, p] := LinearIndependent.pair_iff.mpr fun a b hab ↦
          ⟨by simpa [dotProduct_add, dotProduct_smul, hqq, hqp_dot] using congrArg (q ⬝ᵥ ·) hab,
           by simpa [dotProduct_add, dotProduct_smul, hpp, hpq_dot] using congrArg (p ⬝ᵥ ·) hab⟩
        rw [show P2 = Submodule.span ℝ (Set.range ![q, p]) by rw [Matrix.range_cons_cons_empty],
          finrank_span_eq_card hli, Fintype.card_fin]
      have hdimW : Module.finrank ℝ P2 + Module.finrank ℝ W' = Module.finrank ℝ W := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq P2 W'
        rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hs; exact hs.symm
      obtain ⟨m, c, hc_orth, hc_symp⟩ := ih (Module.finrank ℝ W') (by omega) W' hJW' le_rfl
      let d : Fin (m + 1) ⊕ Fin (m + 1) → W :=
        Sum.elim (Fin.cons ⟨q, hqW⟩ fun i ↦ ⟨(c (.inl i) : ι ⊕ ι → ℝ), (c (.inl i)).2.1⟩)
          (Fin.cons ⟨p, hpW⟩ fun i ↦ ⟨(c (.inr i) : ι ⊕ ι → ℝ), (c (.inr i)).2.1⟩)
      have hqc (x) : q ⬝ᵥ (c x : ι ⊕ ι → ℝ) = 0 := (c x).2.2 q (Submodule.subset_span (by simp))
      have hpc (x) : p ⬝ᵥ (c x : ι ⊕ ι → ℝ) = 0 := (c x).2.2 p (Submodule.subset_span (by simp))
      have hd_orth (x y) : (d x : ι ⊕ ι → ℝ) ⬝ᵥ (d y : ι ⊕ ι → ℝ) = if x = y then 1 else 0 := by
        rcases x with x | x <;> rcases y with y | y <;>
          induction x using Fin.cases <;> induction y using Fin.cases <;>
          simp [d, hqq, hpp, hqp_dot, hpq_dot, hqc, hpc, dotProduct_comm _ q, dotProduct_comm _ p,
            hc_orth, Fin.succ_inj, Fin.succ_ne_zero, fun a : Fin m ↦ (Fin.succ_ne_zero a).symm]
      have hd_symp (x y) : (d x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (d y : ι ⊕ ι → ℝ)) =
          realJSymp (Fin (m + 1)) x y := by
        have hJq : realJSymp ι *ᵥ q = -p := by simp [p]
        have hJp : realJSymp ι *ᵥ p = q := by
          change realJSymp ι *ᵥ (-(realJSymp ι *ᵥ q)) = q
          simp [mulVec_neg, mulVec_mulVec, neg_mulVec]
        have hqJc (z) : q ⬝ᵥ (realJSymp ι *ᵥ (c z : ι ⊕ ι → ℝ)) = 0 := by
          rw [dot_mulVec, realJSymp_transpose, neg_mulVec]; exact hpc z
        have hpJc (z) : p ⬝ᵥ (realJSymp ι *ᵥ (c z : ι ⊕ ι → ℝ)) = 0 := by
          change (-(realJSymp ι *ᵥ q)) ⬝ᵥ (realJSymp ι *ᵥ (c z : ι ⊕ ι → ℝ)) = 0
          rw [neg_dotProduct, dotProduct_realJSymp_mulVec, hqc z, neg_zero]
        rcases x with x | x <;> rcases y with y | y <;>
          induction x using Fin.cases <;> induction y using Fin.cases <;>
          simp [d, realJSymp_apply_val (ι := Fin (m + 1)), realJSymp_apply_val (ι := Fin m),
            hJq, hJp, hqq, hpp, hqp_dot, hpq_dot, hqJc, hpJc, dotProduct_neg, dotProduct_comm _ q,
            dotProduct_comm _ p, hqc, hpc, hc_symp, Fin.succ_inj, Fin.succ_ne_zero,
            fun a : Fin m ↦ (Fin.succ_ne_zero a).symm]
      have hli_d : LinearIndependent ℝ d := Fintype.linearIndependent_iff.mpr fun g hg x ↦ by
        have h := congrArg ((d x : ι ⊕ ι → ℝ) ⬝ᵥ ·) (congrArg Subtype.val hg)
        simp only [Submodule.coe_sum, SetLike.val_smul, dotProduct_sum, dotProduct_smul, hd_orth,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ZeroMemClass.coe_zero, dotProduct_zero] at h
        exact h
      have hcard_d : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = Module.finrank ℝ W := by
        have hc_card := Module.finrank_eq_card_basis c
        simp only [Fintype.card_sum, Fintype.card_fin] at hc_card ⊢; omega
      let bW := basisOfLinearIndependentOfCardEqFinrank hli_d hcard_d
      refine ⟨m + 1, bW, ?_, ?_⟩ <;>
        intro x y <;> simp [bW, coe_basisOfLinearIndependentOfCardEqFinrank, hd_orth, hd_symp]

private noncomputable def kalmanBasisCol {n₃ n₁ n₂ : ℕ} {K Wco Wcb : Submodule ℝ (ι ⊕ ι → ℝ)}
    (bK : Module.Basis (Fin n₃) ℝ K) (bCo : Module.Basis (Fin n₁ ⊕ Fin n₁) ℝ Wco)
    (bCb : Module.Basis (Fin n₂ ⊕ Fin n₂) ℝ Wcb) : KalmanIdx n₃ n₁ n₂ → ι ⊕ ι → ℝ
  | .inl (.inl i) => (bK i : ι ⊕ ι → ℝ) | .inl (.inr i) => -(realJSymp ι *ᵥ (bK i : ι ⊕ ι → ℝ))
  | .inr (.inl x) => (bCo x : ι ⊕ ι → ℝ) | .inr (.inr y) => (bCb y : ι ⊕ ι → ℝ)
private noncomputable def kalmanBasisMatrix {n₃ n₁ n₂ : ℕ} {K Wco Wcb : Submodule ℝ (ι ⊕ ι → ℝ)}
    (bK : Module.Basis (Fin n₃) ℝ K) (bCo : Module.Basis (Fin n₁ ⊕ Fin n₁) ℝ Wco)
    (bCb : Module.Basis (Fin n₂ ⊕ Fin n₂) ℝ Wcb) : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ :=
  Matrix.of fun r idx ↦ kalmanBasisCol bK bCo bCb idx r

private lemma assemble_kalmanCanonicalForm (P : QuadratureSLH ι κ) {n₃ n₁ n₂ : ℕ}
    (K Wco Wcb : Submodule ℝ (ι ⊕ ι → ℝ))
    (hK : K = Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
      Matrix.unobservableSubmodule (realSysA P) P.C)
    (hR_sup : K ⊔ Wco = Matrix.reachableSubmodule (realSysA P) (realSysB P))
    (hN_sup : K ⊔ Wcb = Matrix.unobservableSubmodule (realSysA P) P.C)
    (hWco_orth : Wco ≤ dotOrthogonal K) (hWcb_orth : Wcb ≤ dotOrthogonal K)
    (bK : Module.Basis (Fin n₃) ℝ K)
    (hbK_orth : ∀ i j, (bK i : ι ⊕ ι → ℝ) ⬝ᵥ (bK j : ι ⊕ ι → ℝ) = if i = j then 1 else 0)
    (bCo : Module.Basis (Fin n₁ ⊕ Fin n₁) ℝ Wco)
    (hbCo_symp : ∀ x y, (bCo x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (bCo y : ι ⊕ ι → ℝ)) =
      realJSymp (Fin n₁) x y)
    (bCb : Module.Basis (Fin n₂ ⊕ Fin n₂) ℝ Wcb)
    (hbCb_symp : ∀ x y, (bCb x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (bCb y : ι ⊕ ι → ℝ)) =
      realJSymp (Fin n₂) x y) (hcard : n₃ + n₁ + n₂ = Fintype.card ι) :
    let T := kalmanBasisMatrix bK bCo bCb; let Abar := blockSharpAdjoint T * realSysA P * T
    let Bbar := blockSharpAdjoint T * realSysB P; let Cbar := P.C * T
    IsBlockwiseSymplectic T ∧ IsKalmanForm Abar Bbar Cbar ∧
      Matrix.reachableSubmodule Abar Bbar = kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
      Matrix.unobservableSubmodule Abar Cbar = kalmanUnobservableCoordSubmodule n₃ n₁ n₂ ∧
      Matrix.IsControllable (kalmanBlockAco Abar) (kalmanBlockBco Bbar) ∧
      Matrix.IsObservable (kalmanBlockAco Abar) (kalmanBlockCco Cbar) := by
  intro T Abar Bbar Cbar
  let R := Matrix.reachableSubmodule (realSysA P) (realSysB P)
  let N := Matrix.unobservableSubmodule (realSysA P) P.C
  have hRN : ∀ r ∈ R, ∀ u ∈ N, r ⬝ᵥ (realJSymp ι *ᵥ u) = 0 := fun r hr u hu ↦
    (mem_unobservableSubmodule_iff_symplectic_orth P u).mp hu r hr
  have hNR : ∀ u ∈ N, ∀ r ∈ R, u ⬝ᵥ (realJSymp ι *ᵥ r) = 0 := fun u hu r hr ↦ by
    rw [dotProduct_realJSymp_comm, neg_eq_zero]; exact hRN r hr u hu
  have hKR (i) : (bK i : ι ⊕ ι → ℝ) ∈ R := ((SetLike.ext_iff.mp hK _).mp (bK i).2).1
  have hKN (i) : (bK i : ι ⊕ ι → ℝ) ∈ N := ((SetLike.ext_iff.mp hK _).mp (bK i).2).2
  have hWcoR (x) : (bCo x : ι ⊕ ι → ℝ) ∈ R :=
    (SetLike.ext_iff.mp hR_sup _).mp (Submodule.mem_sup_right (bCo x).2)
  have hWcbN (y) : (bCb y : ι ⊕ ι → ℝ) ∈ N :=
    (SetLike.ext_iff.mp hN_sup _).mp (Submodule.mem_sup_right (bCb y).2)
  have hTsymp : IsBlockwiseSymplectic T := by
    ext idx₁ idx₂
    have hentry : (Tᵀ * realJSymp ι * T) idx₁ idx₂ =
        (kalmanBasisCol bK bCo bCb idx₁) ⬝ᵥ (realJSymp ι *ᵥ kalmanBasisCol bK bCo bCb idx₂) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, transpose_apply, T, kalmanBasisMatrix,
        Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    rw [hentry]
    rcases idx₁ with (i | i) | (x | y) <;> rcases idx₂ with (j | j) | (x' | y') <;>
      simp only [kalmanBasisCol, blockJSymp, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        realJSymp_apply_val (ι := Fin n₃), mulVec_neg, neg_dotProduct, mulVec_mulVec,
        realJSymp_mul_self, neg_mulVec, one_mulVec, neg_neg, dotProduct_realJSymp_mulVec]
    · exact hRN _ (hKR i) _ (hKN j)
    · exact hbK_orth i j
    · exact hNR _ (hKN i) _ (hWcoR x')
    · exact hRN _ (hKR i) _ (hWcbN y')
    · rw [hbK_orth i j]; split_ifs <;> simp
    · rw [dotProduct_comm, hRN _ (hKR j) _ (hKN i), neg_zero]
    · rw [hWco_orth (bCo x').2 (bK i) (bK i).2, neg_zero]
    · rw [hWcb_orth (bCb y').2 (bK i) (bK i).2, neg_zero]
    · exact hRN _ (hWcoR x) _ (hKN j)
    · rw [dotProduct_comm]; exact hWco_orth (bCo x).2 (bK j) (bK j).2
    · exact hbCo_symp x x'
    · exact hRN _ (hWcoR x) _ (hWcbN y')
    · exact hNR _ (hWcbN y) _ (hKR j)
    · rw [dotProduct_comm]; exact hWcb_orth (bCb y).2 (bK j) (bK j).2
    · exact hNR _ (hWcbN y) _ (hWcoR x')
    · exact hbCb_symp y y'
  have hrow_adj (idx : KalmanIdx n₃ n₁ n₂) (v : ι ⊕ ι → ℝ) : (blockSharpAdjoint T *ᵥ v) idx =
      (-blockJSymp n₃ n₁ n₂ *ᵥ fun idx' ↦ kalmanBasisCol bK bCo bCb idx' ⬝ᵥ (realJSymp ι *ᵥ v))
        idx := by simp only [blockSharpAdjoint, Matrix.mul_assoc, ← mulVec_mulVec]; rfl
  have hrow_ph (i : Fin n₃) (v : ι ⊕ ι → ℝ) :
      (blockSharpAdjoint T *ᵥ v) (.inl (.inr i)) = (bK i : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ v) := by
    rw [hrow_adj]
    generalize hf : (fun idx' ↦ kalmanBasisCol bK bCo bCb idx' ⬝ᵥ (realJSymp ι *ᵥ v)) = f
    have hfi : f (.inl (.inl i)) = (bK i : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ v) := by rw [← hf]; rfl
    simp [blockJSymp, realJSymp_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply, hfi]
  have hrow_co (x : Fin n₁ ⊕ Fin n₁) (v : ι ⊕ ι → ℝ)
      (hv : ∀ x', (bCo x' : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ v) = 0) :
      (blockSharpAdjoint T *ᵥ v) (.inr (.inl x)) = 0 := by
    rw [hrow_adj]
    generalize hf : (fun idx' ↦ kalmanBasisCol bK bCo bCb idx' ⬝ᵥ (realJSymp ι *ᵥ v)) = f
    have hfz (x') : f (.inr (.inl x')) = 0 := by rw [← hf]; exact hv x'
    simp [blockJSymp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hfz]
  have hrow_cb (y : Fin n₂ ⊕ Fin n₂) (v : ι ⊕ ι → ℝ)
      (hv : ∀ y', (bCb y' : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ v) = 0) :
      (blockSharpAdjoint T *ᵥ v) (.inr (.inr y)) = 0 := by
    rw [hrow_adj]
    generalize hf : (fun idx' ↦ kalmanBasisCol bK bCo bCb idx' ⬝ᵥ (realJSymp ι *ᵥ v)) = f
    have hfz (y') : f (.inr (.inr y')) = 0 := by rw [← hf]; exact hv y'
    simp [blockJSymp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hfz]
  have hAR : ∀ v ∈ R, realSysA P *ᵥ v ∈ R := fun v hv ↦
    Matrix.map_mulVecLin_reachableSubmodule_le (realSysA P) (realSysB P) ⟨v, hv, rfl⟩
  have hAN : ∀ v ∈ N, realSysA P *ᵥ v ∈ N := fun v hv ↦
    Matrix.map_mulVecLin_unobservableSubmodule_le (realSysA P) P.C ⟨v, hv, rfl⟩
  have hcol_eq (M : Matrix (KalmanIdx n₃ n₁ n₂) (ι ⊕ ι) ℝ) (i₁ i₂) :
      (M * realSysA P * T) i₁ i₂ = (M *ᵥ (realSysA P *ᵥ kalmanBasisCol bK bCo bCb i₂)) i₁ := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, T, kalmanBasisMatrix, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have hF : IsKalmanForm Abar Bbar Cbar := by
    have hBu (u) : realSysB P *ᵥ Pi.single u 1 ∈ R := by
      simpa only [pow_zero, Matrix.one_mul] using
        Matrix.pow_mul_mulVec_mem_reachableSubmodule (realSysA P) (realSysB P) 0 (Pi.single u 1)
    have hBentry (idx u) :
        Bbar idx u = (blockSharpAdjoint T *ᵥ (realSysB P *ᵥ Pi.single u 1)) idx := by
      rw [mulVec_mulVec]; change Bbar idx u = (Bbar *ᵥ Pi.single u 1) idx
      simp [Matrix.mulVec_single]
    refine ⟨fun i j ↦ ?_, fun i x ↦ ?_, fun i y ↦ ?_, fun x j ↦ ?_, fun x y ↦ ?_, fun y j ↦ ?_,
      fun y x ↦ ?_, fun i u ↦ ?_, fun y u ↦ ?_, fun y j ↦ ?_, fun y z ↦ ?_⟩
    · simp only [Abar, hcol_eq, hrow_ph, kalmanBasisCol]; exact hNR _ (hKN i) _ (hAR _ (hKR j))
    · simp only [Abar, hcol_eq, hrow_ph, kalmanBasisCol]; exact hNR _ (hKN i) _ (hAR _ (hWcoR x))
    · simp only [Abar, hcol_eq, hrow_ph, kalmanBasisCol]; exact hRN _ (hKR i) _ (hAN _ (hWcbN y))
    · simp only [Abar, hcol_eq, kalmanBasisCol]
      exact hrow_co x _ fun x'' ↦ hRN _ (hWcoR x'') _ (hAN _ (hKN j))
    · simp only [Abar, hcol_eq, kalmanBasisCol]
      exact hrow_co x _ fun x'' ↦ hRN _ (hWcoR x'') _ (hAN _ (hWcbN y))
    · simp only [Abar, hcol_eq, kalmanBasisCol]
      exact hrow_cb y _ fun y'' ↦ hNR _ (hWcbN y'') _ (hAR _ (hKR j))
    · simp only [Abar, hcol_eq, kalmanBasisCol]
      exact hrow_cb y _ fun y'' ↦ hNR _ (hWcbN y'') _ (hAR _ (hWcoR x))
    · rw [hBentry, hrow_ph]; exact hNR _ (hKN i) _ (hBu u)
    · rw [hBentry]; exact hrow_cb y _ fun y'' ↦ hNR _ (hWcbN y'') _ (hBu u)
    · simpa [Cbar, Matrix.mul_apply, Matrix.mulVec, dotProduct, T, kalmanBasisMatrix,
        kalmanBasisCol] using congr_fun (mulVec_C_eq_zero_of_mem_unobservableSubmodule P
          (hKN j)) y
    · simpa [Cbar, Matrix.mul_apply, Matrix.mulVec, dotProduct, T, kalmanBasisMatrix,
        kalmanBasisCol] using congr_fun (mulVec_C_eq_zero_of_mem_unobservableSubmodule P
          (hWcbN z)) y
  have hTmul (z : KalmanIdx n₃ n₁ n₂ → ℝ) : T *ᵥ z =
      ((∑ i, z (.inl (.inl i)) • (bK i : ι ⊕ ι → ℝ)) +
        ∑ i, z (.inl (.inr i)) • (-(realJSymp ι *ᵥ (bK i : ι ⊕ ι → ℝ)))) +
      ((∑ x, z (.inr (.inl x)) • (bCo x : ι ⊕ ι → ℝ)) +
        ∑ y, z (.inr (.inr y)) • (bCb y : ι ⊕ ι → ℝ)) := by
    ext r; simp only [T, kalmanBasisMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, kalmanBasisCol, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · congr 1 <;> (congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hL := hTsymp.blockSharpAdjoint_mul_self; have hR_inv := hTsymp.mul_blockSharpAdjoint hcard
  let e : (KalmanIdx n₃ n₁ n₂ → ℝ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    LinearEquiv.ofLinearMap T.mulVecLin (blockSharpAdjoint T).mulVecLin
      (LinearMap.ext fun v ↦ by
        change T *ᵥ (blockSharpAdjoint T *ᵥ v) = v; simp [mulVec_mulVec, hR_inv])
      (LinearMap.ext fun v ↦ by
        change blockSharpAdjoint T *ᵥ (T *ᵥ v) = v; simp [mulVec_mulVec, hL])
  have hK_le {S : Submodule ℝ (KalmanIdx n₃ n₁ n₂ → ℝ)}
      (hS : ∀ z : KalmanIdx n₃ n₁ n₂ → ℝ, (∀ i, z (.inl (.inr i)) = 0) →
        (∀ x, z (.inr (.inl x)) = 0) → (∀ y, z (.inr (.inr y)) = 0) → z ∈ S) :
      K ≤ S.map e.toLinearMap := fun v hv ↦ by
    refine ⟨fun | .inl (.inl i) => bK.repr ⟨v, hv⟩ i | _ => 0,
      hS _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ?_⟩
    change T *ᵥ _ = v; rw [hTmul]
    have hs := congrArg Subtype.val (bK.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hs; simpa using hs
  have hmapR : (kalmanReachableCoordSubmodule n₃ n₁ n₂).map e.toLinearMap = R := by
    change _ = Matrix.reachableSubmodule (realSysA P) (realSysB P); rw [← hR_sup]
    refine le_antisymm ?_ (sup_le (hK_le fun _ h1 _ h3 ↦ ⟨h1, h3⟩) fun v hv ↦ ?_)
    · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; change T *ᵥ z ∈ _; rw [hTmul]
      simp only [hz1, hz2, zero_smul, Finset.sum_const_zero, add_zero]
      exact add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (bK i).2))
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (bCo x).2))
    · refine ⟨fun | .inr (.inl x) => bCo.repr ⟨v, hv⟩ x | _ => 0, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
      change T *ᵥ _ = v; rw [hTmul]
      have hs := congrArg Subtype.val (bCo.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hs; simpa using hs
  have hmapN : (kalmanUnobservableCoordSubmodule n₃ n₁ n₂).map e.toLinearMap = N := by
    change _ = Matrix.unobservableSubmodule (realSysA P) P.C; rw [← hN_sup]
    refine le_antisymm ?_ (sup_le (hK_le fun _ h1 h2 _ ↦ ⟨h1, h2⟩) fun v hv ↦ ?_)
    · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; change T *ᵥ z ∈ _; rw [hTmul]
      simp only [hz1, hz2, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
      exact add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (bK i).2))
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (bCb y).2))
    · refine ⟨fun | .inr (.inr y) => bCb.repr ⟨v, hv⟩ y | _ => 0, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
      change T *ᵥ _ = v; rw [hTmul]
      have hs := congrArg Subtype.val (bCb.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hs; simpa using hs
  rcases similarity_reachable_unobservable (κ := κ ⊕ κ) hL hR_inv rfl rfl rfl with ⟨hRsim, hNsim⟩
  have hRf := Submodule.map_injective_of_injective e.injective (hRsim.trans hmapR.symm)
  have hNf := Submodule.map_injective_of_injective e.injective (hNsim.trans hmapN.symm)
  refine ⟨hTsymp, hF, hRf, hNf, ?_, ?_⟩
  · let proj : (KalmanIdx n₃ n₁ n₂ → ℝ) →ₗ[ℝ] (Fin n₁ ⊕ Fin n₁ → ℝ) :=
      ⟨⟨fun z x ↦ z (.inr (.inl x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
    have hsub : (Matrix.reachableSubmodule Abar Bbar).map proj ≤
        Matrix.reachableSubmodule (kalmanBlockAco Abar) (kalmanBlockBco Bbar) := by
      rw [Submodule.map_le_iff_le_comap, Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
      rintro _ ⟨u, rfl⟩; rw [Submodule.mem_comap]
      have hBu : Bbar *ᵥ u ∈ kalmanReachableCoordSubmodule n₃ n₁ n₂ :=
        ⟨fun _ ↦ by simp [Matrix.mulVec, dotProduct, hF.2.2.2.2.2.2.2.1],
         fun _ ↦ by simp [Matrix.mulVec, dotProduct, hF.2.2.2.2.2.2.2.2.1]⟩
      change (fun x ↦ ((Abar ^ k * Bbar) *ᵥ u) (.inr (.inl x))) ∈ _
      rw [← mulVec_mulVec, (pow_mem_kalmanReachableCoord hF k hBu).2,
        show (fun x ↦ (Bbar *ᵥ u) (.inr (.inl x))) = kalmanBlockBco Bbar *ᵥ u from rfl,
        mulVec_mulVec]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k u
    exact hsub ⟨fun | .inr (.inl x) => v x | _ => 0, hRf ▸ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl⟩
  · rw [Matrix.isObservable_iff, eq_bot_iff]; intro v hv
    let zv : KalmanIdx n₃ n₁ n₂ → ℝ := fun | .inr (.inl x) => v x | _ => 0
    have hzvN : zv ∈ Matrix.unobservableSubmodule Abar Cbar :=
      Matrix.mem_unobservableSubmodule_iff.mpr fun k ↦ by
        rcases pow_mem_kalmanReachableCoord hF k (z := zv) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ with
          ⟨⟨hp, _⟩, hco⟩
        rw [← mulVec_mulVec, mulVec_C_eq_co Cbar hF.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2 hp,
          hco, show (fun x ↦ zv (.inr (.inl x))) = v from rfl, mulVec_mulVec,
          Matrix.mem_unobservableSubmodule_iff.mp hv k]
    rw [hNf] at hzvN; ext x; exact hzvN.2 x

private lemma subspace_complement_setup (P : QuadratureSLH ι κ) :
    let R := Matrix.reachableSubmodule (realSysA P) (realSysB P)
    let N := Matrix.unobservableSubmodule (realSysA P) P.C
    let K := R ⊓ N; let Wco := R ⊓ dotOrthogonal K; let Wcb := N ⊓ dotOrthogonal K
    K ⊔ Wco = R ∧ Disjoint K Wco ∧ K ⊔ Wcb = N ∧ Disjoint K Wcb ∧
      ((-stdQuadSymplecticForm.toBilinForm).restrict Wco).Nondegenerate ∧
      ((-stdQuadSymplecticForm.toBilinForm).restrict Wcb).Nondegenerate ∧
      Module.finrank ℝ R + Module.finrank ℝ N = 2 * Fintype.card ι := by
  intro R N K Wco Wcb
  have hN_orth : N = stdQuadSymplecticForm.orthogonal R :=
    Submodule.ext fun x ↦ mem_unobservableSubmodule_iff_symplectic_orth P x
  have hR_orth : R = stdQuadSymplecticForm.orthogonal N := by
    rw [hN_orth, stdQuadSymplecticForm.orthogonal_orthogonal]
  let Bneg : LinearMap.BilinForm ℝ (ι ⊕ ι → ℝ) := -stdQuadSymplecticForm.toBilinForm
  have hnd_of {S T : Submodule ℝ (ι ⊕ ι → ℝ)} (hKL : K ≤ S)
      (hT : T = stdQuadSymplecticForm.orthogonal S) (hKT : K ≤ T) (hST : S ⊓ T ≤ K) :
      (Bneg.restrict (S ⊓ dotOrthogonal K)).Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y h ↦ by
      change -((x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (y : ι ⊕ ι → ℝ))) = 0 at h
      change -((y : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (x : ι ⊕ ι → ℝ))) = 0
      linarith [dotProduct_realJSymp_comm (x : ι ⊕ ι → ℝ) (y : ι ⊕ ι → ℝ)]).mpr fun x hx ↦ by
      have hxT : (x : ι ⊕ ι → ℝ) ∈ T := by
        rw [hT]; refine (TauCeti.SymplecticForm.mem_orthogonal_iff'
          (ω := stdQuadSymplecticForm)).mpr fun s hs ↦ ?_
        rw [← compl_sup_of_le hKL] at hs
        rcases Submodule.mem_sup.mp hs with ⟨k, hk, w, hw, rfl⟩
        have hk' : k ∈ stdQuadSymplecticForm.orthogonal S := by rw [← hT]; exact hKT hk
        have hxk := (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hk') x x.2.1
        have hxw : stdQuadSymplecticForm x w = 0 := by simpa [Bneg] using hx ⟨w, hw⟩
        simp [hxk, hxw]
      exact Subtype.ext <| Submodule.disjoint_def.mp
        ((isCompl_dotOrthogonal K).disjoint.mono_right inf_le_right) x (hST ⟨x.2.1, hxT⟩) x.2
  have hdim_sum : Module.finrank ℝ R + Module.finrank ℝ N = 2 * Fintype.card ι := by
    rw [hN_orth]; simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul] using
      stdQuadSymplecticForm.finrank_add_finrank_orthogonal R
  exact ⟨compl_sup_of_le inf_le_left, (isCompl_dotOrthogonal K).disjoint.mono_right inf_le_right,
    compl_sup_of_le inf_le_right, (isCompl_dotOrthogonal K).disjoint.mono_right inf_le_right,
    hnd_of inf_le_left hN_orth inf_le_right le_rfl,
    hnd_of inf_le_right hR_orth inf_le_left (by rw [inf_comm]), hdim_sum⟩
omit [DecidableEq ι] in
private lemma kalman_dims_eq {R N K Wco Wcb : Submodule ℝ (ι ⊕ ι → ℝ)} {n₁ n₂ : ℕ}
    (hKR : K ⊔ Wco = R) (hdisj_co : Disjoint K Wco) (hKN : K ⊔ Wcb = N)
    (hdisj_cb : Disjoint K Wcb)
    (hdim_sum : Module.finrank ℝ R + Module.finrank ℝ N = 2 * Fintype.card ι)
    (hco : Module.finrank ℝ Wco = 2 * n₁) (hcb : Module.finrank ℝ Wcb = 2 * n₂) :
    Module.finrank ℝ K + n₁ + n₂ = Fintype.card ι := by
  have hR := Submodule.finrank_sup_add_finrank_inf_eq K Wco
  have hN := Submodule.finrank_sup_add_finrank_inf_eq K Wcb
  rw [hKR, hdisj_co.eq_bot, finrank_bot, add_zero, hco] at hR
  rw [hKN, hdisj_cb.eq_bot, finrank_bot, add_zero, hcb] at hN; omega

/-- Every real quadrature linear quantum system admits an invertible blockwise-symplectic
coordinate transformation $\mathbb{T}$ into the quantum Kalman canonical form with controllable
$(A_{co}, B_{co})$ and observable $(A_{co}, C_{co})$. -/
theorem exists_kalmanCanonicalForm (P : QuadratureSLH ι κ) :
    ∃ (n₃ n₁ n₂ : ℕ) (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ),
      let Abar := blockSharpAdjoint T * realSysA P * T; let Bbar := blockSharpAdjoint T * realSysB P
      let Cbar := P.C * T
      n₃ + n₁ + n₂ = Fintype.card ι ∧ IsBlockwiseSymplectic T ∧ IsKalmanForm Abar Bbar Cbar ∧
        Matrix.reachableSubmodule Abar Bbar = kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.unobservableSubmodule Abar Cbar = kalmanUnobservableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.IsControllable (kalmanBlockAco Abar) (kalmanBlockBco Bbar) ∧
        Matrix.IsObservable (kalmanBlockAco Abar) (kalmanBlockCco Cbar) := by
  let R := Matrix.reachableSubmodule (realSysA P) (realSysB P)
  let N := Matrix.unobservableSubmodule (realSysA P) P.C
  let K := R ⊓ N; let Wco := R ⊓ dotOrthogonal K; let Wcb := N ⊓ dotOrthogonal K
  rcases subspace_complement_setup P with ⟨hKR, hdisj_co, hKN, hdisj_cb, hnd_co, hnd_cb, hdim_sum⟩
  obtain ⟨bK, hbK_orth⟩ := exists_orthonormal_vec_family K
  obtain ⟨n₁, bCo, hbCo⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J
    (B := (-stdQuadSymplecticForm.toBilinForm).restrict Wco) (fun _ ↦ by simp) hnd_co
  obtain ⟨n₂, bCb, hbCb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J
    (B := (-stdQuadSymplecticForm.toBilinForm).restrict Wcb) (fun _ ↦ by simp) hnd_cb
  have hsymp {m : ℕ} {S : Submodule ℝ (ι ⊕ ι → ℝ)} (b : Module.Basis (Fin m ⊕ Fin m) ℝ S)
      (hb : ((-stdQuadSymplecticForm.toBilinForm).restrict S).toMatrix b = Matrix.J (Fin m) ℝ)
      (x y) : (b x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (b y : ι ⊕ ι → ℝ)) =
        realJSymp (Fin m) x y := by
    have h := congr_fun (congr_fun hb x) y
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, LinearMap.neg_apply] at h
    have h' : -((b x : ι ⊕ ι → ℝ) ⬝ᵥ (realJSymp ι *ᵥ (b y : ι ⊕ ι → ℝ))) =
        Matrix.J (Fin m) ℝ x y := h
    rw [realJSymp_eq_neg_J (ι := Fin m), Matrix.neg_apply, ← h', neg_neg]
  have hcard : Module.finrank ℝ K + n₁ + n₂ = Fintype.card ι :=
    kalman_dims_eq hKR hdisj_co hKN hdisj_cb hdim_sum
      (by rw [Module.finrank_eq_card_basis bCo]; simp [two_mul])
      (by rw [Module.finrank_eq_card_basis bCb]; simp [two_mul])
  exact ⟨Module.finrank ℝ K, n₁, n₂, _, hcard,
    assemble_kalmanCanonicalForm P K Wco Wcb rfl hKR hKN inf_le_right inf_le_right
      bK hbK_orth bCo (hsymp bCo hbCo) bCb (hsymp bCb hbCb) hcard⟩

/-- Whenever $\mathscr{R} \cap (\mathscr{R} \cap \mathscr{U})^\perp$ and $\mathscr{U} \cap
(\mathscr{R} \cap \mathscr{U})^\perp$ are Euclidean-orthogonal, $\mathbb{T}$ can be chosen
simultaneously real orthogonal and blockwise symplectic. -/
theorem exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal (P : QuadratureSLH ι κ)
    (horth_sub : (Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
        dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
          Matrix.unobservableSubmodule (realSysA P) P.C)) ≤
      dotOrthogonal (Matrix.unobservableSubmodule (realSysA P) P.C ⊓
        dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
          Matrix.unobservableSubmodule (realSysA P) P.C))) :
    ∃ (n₃ n₁ n₂ : ℕ) (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ),
      let Abar := Tᵀ * realSysA P * T; let Bbar := Tᵀ * realSysB P; let Cbar := P.C * T
      n₃ + n₁ + n₂ = Fintype.card ι ∧ Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ IsBlockwiseSymplectic T ∧
        IsKalmanForm Abar Bbar Cbar ∧
        Matrix.reachableSubmodule Abar Bbar = kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.unobservableSubmodule Abar Cbar = kalmanUnobservableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.IsControllable (kalmanBlockAco Abar) (kalmanBlockBco Bbar) ∧
        Matrix.IsObservable (kalmanBlockAco Abar) (kalmanBlockCco Cbar) := by
  let R := Matrix.reachableSubmodule (realSysA P) (realSysB P)
  let N := Matrix.unobservableSubmodule (realSysA P) P.C
  let K := R ⊓ N; let Wco := R ⊓ dotOrthogonal K; let Wcb := N ⊓ dotOrthogonal K
  rcases subspace_complement_setup P with ⟨hKR, hdisj_co, hKN, hdisj_cb, -, -, hdim_sum⟩
  have hRN : ∀ r ∈ R, ∀ u ∈ N, r ⬝ᵥ (realJSymp ι *ᵥ u) = 0 := fun r hr u hu ↦
    (mem_unobservableSubmodule_iff_symplectic_orth P u).mp hu r hr
  have hNR : ∀ u ∈ N, ∀ r ∈ R, u ⬝ᵥ (realJSymp ι *ᵥ r) = 0 := fun u hu r hr ↦ by
    rw [dotProduct_realJSymp_comm, neg_eq_zero]; exact hRN r hr u hu
  have hJWco : ∀ w ∈ Wco, realJSymp ι *ᵥ w ∈ Wco := fun w ⟨hwR, hwK⟩ ↦ by
    refine ⟨?_, mem_dotOrthogonal_iff.mpr fun k hk ↦ hNR k hk.2 w hwR⟩
    have hR_orth : R = stdQuadSymplecticForm.orthogonal N := by
      have hN_orth : N = stdQuadSymplecticForm.orthogonal R :=
        Submodule.ext fun x ↦ mem_unobservableSubmodule_iff_symplectic_orth P x
      rw [hN_orth, stdQuadSymplecticForm.orthogonal_orthogonal]
    rw [hR_orth]
    refine (TauCeti.SymplecticForm.mem_orthogonal_iff'
      (ω := stdQuadSymplecticForm)).mpr fun u hu ↦ ?_
    change u ∈ Matrix.unobservableSubmodule (realSysA P) P.C at hu; rw [← hKN] at hu
    rcases Submodule.mem_sup.mp hu with ⟨k, hk, z, hz, rfl⟩
    change (realJSymp ι *ᵥ w) ⬝ᵥ (realJSymp ι *ᵥ (k + z)) = 0
    rw [mulVec_add, dotProduct_add, dotProduct_realJSymp_mulVec, dotProduct_realJSymp_mulVec,
      dotProduct_comm w k, hwK k hk, dotProduct_comm w z, horth_sub ⟨hwR, hwK⟩ z hz, add_zero]
  have hJWcb : ∀ w ∈ Wcb, realJSymp ι *ᵥ w ∈ Wcb := fun w ⟨hwN, hwK⟩ ↦ by
    refine ⟨(mem_unobservableSubmodule_iff_symplectic_orth P _).mpr fun r hr ↦ ?_,
      mem_dotOrthogonal_iff.mpr fun k hk ↦ hRN k hk.1 w hwN⟩
    rw [← hKR] at hr; rcases Submodule.mem_sup.mp hr with ⟨k, hk, z, hz, rfl⟩
    rw [mulVec_mulVec, realJSymp_mul_self, neg_mulVec, one_mulVec, dotProduct_neg, add_dotProduct,
      hwK k hk, dotProduct_comm z w, horth_sub hz w ⟨hwN, hwK⟩, add_zero, neg_zero]
  obtain ⟨bK, hbK_orth⟩ := exists_orthonormal_vec_family K
  obtain ⟨n₁, bCo, hbCo_orth, hbCo_symp⟩ :=
    exists_jInvariant_orthonormal_symplectic_basis _ Wco hJWco le_rfl
  obtain ⟨n₂, bCb, hbCb_orth, hbCb_symp⟩ :=
    exists_jInvariant_orthonormal_symplectic_basis _ Wcb hJWcb le_rfl
  have hcard : Module.finrank ℝ K + n₁ + n₂ = Fintype.card ι :=
    kalman_dims_eq hKR hdisj_co hKN hdisj_cb hdim_sum
      (by rw [Module.finrank_eq_card_basis bCo]; simp [two_mul])
      (by rw [Module.finrank_eq_card_basis bCb]; simp [two_mul])
  rcases assemble_kalmanCanonicalForm P K Wco Wcb rfl hKR hKN inf_le_right inf_le_right
      bK hbK_orth bCo hbCo_symp bCb hbCb_symp hcard with
    ⟨hTsymp, hF, hRc, hNc, hCtrl, hObs⟩
  let T := kalmanBasisMatrix bK bCo bCb
  have horth : Tᵀ * T = 1 := by
    ext idx₁ idx₂
    have hentry : (Tᵀ * T) idx₁ idx₂ =
        (kalmanBasisCol bK bCo bCb idx₁) ⬝ᵥ (kalmanBasisCol bK bCo bCb idx₂) := by
      simp [Matrix.mul_apply, dotProduct, T, kalmanBasisMatrix]
    rw [hentry]
    rcases idx₁ with (i | i) | (x | y) <;> rcases idx₂ with (j | j) | (x' | y') <;>
      simp only [kalmanBasisCol, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        ↓reduceIte, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_realJSymp_mulVec]
    · exact hbK_orth i j
    · simp [hRN _ (bK i).2.1 _ (bK j).2.2]
    · exact (bCo x').2.2 (bK i) (bK i).2
    · exact (bCb y').2.2 (bK i) (bK i).2
    · rw [dotProduct_comm, hRN _ (bK j).2.1 _ (bK i).2.2, neg_zero]
    · exact hbK_orth i j
    · rw [dotProduct_comm, hRN _ (bCo x').2.1 _ (bK i).2.2, neg_zero]
    · rw [dotProduct_comm, hNR _ (bCb y').2.1 _ (bK i).2.1, neg_zero]
    · rw [dotProduct_comm]; exact (bCo x).2.2 (bK j) (bK j).2
    · simp [hRN _ (bCo x).2.1 _ (bK j).2.2]
    · exact hbCo_orth x x'
    · rw [dotProduct_comm]; exact horth_sub (bCo x).2 (bCb y') (bCb y').2
    · rw [dotProduct_comm]; exact (bCb y).2.2 (bK j) (bK j).2
    · rw [hNR _ (bCb y).2.1 _ (bK j).2.1, neg_zero]
    · exact horth_sub (bCo x').2 (bCb y) (bCb y).2
    · exact hbCb_orth y y'
  rcases hTsymp.blockSharpAdjoint_eq_transpose_of_orthogonal hcard horth with ⟨hadj, hTT⟩
  rw [hadj] at hF hRc hNc hCtrl hObs
  exact ⟨Module.finrank ℝ K, n₁, n₂, T, hcard, horth, hTT, hTsymp, hF, hRc, hNc, hCtrl, hObs⟩

/-- Whenever $\mathscr{U} \le \mathscr{R}$ or $\mathscr{R} \le \mathscr{U}$ ($n_2 = 0$ or
$n_1 = 0$), $\mathbb{T}$ can be chosen both real orthogonal and blockwise symplectic. -/
theorem exists_orthogonal_kalmanCanonicalForm_of_le (P : QuadratureSLH ι κ)
    (hle : Matrix.unobservableSubmodule (realSysA P) P.C ≤
        Matrix.reachableSubmodule (realSysA P) (realSysB P) ∨
      Matrix.reachableSubmodule (realSysA P) (realSysB P) ≤
        Matrix.unobservableSubmodule (realSysA P) P.C) :
    ∃ (n₃ n₁ n₂ : ℕ) (T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ),
      let Abar := Tᵀ * realSysA P * T; let Bbar := Tᵀ * realSysB P; let Cbar := P.C * T
      n₃ + n₁ + n₂ = Fintype.card ι ∧ Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ IsBlockwiseSymplectic T ∧
        IsKalmanForm Abar Bbar Cbar ∧
        Matrix.reachableSubmodule Abar Bbar = kalmanReachableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.unobservableSubmodule Abar Cbar = kalmanUnobservableCoordSubmodule n₃ n₁ n₂ ∧
        Matrix.IsControllable (kalmanBlockAco Abar) (kalmanBlockBco Bbar) ∧
        Matrix.IsObservable (kalmanBlockAco Abar) (kalmanBlockCco Cbar) := by
  let K := Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
    Matrix.unobservableSubmodule (realSysA P) P.C
  refine exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal P fun r hr u hu ↦ ?_
  rcases hle with hNR | hRN
  · simp [Submodule.disjoint_def.mp (isCompl_dotOrthogonal K).disjoint u ⟨hNR hu.1, hu.1⟩ hu.2]
  · simp [Submodule.disjoint_def.mp (isCompl_dotOrthogonal K).disjoint r ⟨hr.1, hRN hr.1⟩ hr.2]

section AutonomousQMFS
open scoped Matrix.Norms.Operator
/-- Along every unforced trajectory, $\mathbf{p}_h(t)$ evolves autonomously as
$\dot{\mathbf{p}}_h(t) = A_h^{22} \mathbf{p}_h(t)$. -/
theorem kalmanPH_autonomous_deriv (P : QuadratureSLH ι κ) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm (blockSharpAdjoint T * realSysA P * T) Bbar Cbar) (x₀ : ι ⊕ ι → ℝ) (t : ℝ) :
    let Abar := blockSharpAdjoint T * realSysA P * T
    let Ah22 := Matrix.of fun i j : Fin n₃ ↦ Abar (.inl (.inr i)) (.inl (.inr j))
    let pH : ℝ → Fin n₃ → ℝ := fun s i ↦
      (blockSharpAdjoint T *ᵥ (NormedSpace.exp (s • realSysA P) *ᵥ x₀)) (.inl (.inr i))
    HasDerivAt pH (Ah22 *ᵥ pH t) t := by
  intro Abar Ah22 pH
  have h1 : ∀ a b, Abar (.inl (.inr a)) (.inl (.inl b)) = 0 := hF.1
  have h2 : ∀ a x, Abar (.inl (.inr a)) (.inr (.inl x)) = 0 := hF.2.1
  have h3 : ∀ a y, Abar (.inl (.inr a)) (.inr (.inr y)) = 0 := hF.2.2.1
  have hTA : blockSharpAdjoint T * realSysA P = Abar * blockSharpAdjoint T := by
    rw [Matrix.mul_assoc (blockSharpAdjoint T * realSysA P), hT.mul_blockSharpAdjoint hcard,
      Matrix.mul_one]
  let projPH : (ι ⊕ ι → ℝ) →L[ℝ] (Fin n₃ → ℝ) :=
    ({ toFun := fun v i ↦ (blockSharpAdjoint T *ᵥ v) (.inl (.inr i))
       map_add' := fun u v ↦ by ext i; simp [mulVec_add]
       map_smul' := fun c v ↦ by ext i; simp [mulVec_smul] } :
      (ι ⊕ ι → ℝ) →ₗ[ℝ] (Fin n₃ → ℝ)).toContinuousLinearMap
  refine (projPH.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_realSysA_mulVec P x₀ t)).congr_deriv ?_
  change (fun i ↦ (blockSharpAdjoint T *ᵥ (realSysA P *ᵥ (NormedSpace.exp (t • realSysA P) *ᵥ x₀)))
    (.inl (.inr i))) = Ah22 *ᵥ pH t
  rw [mulVec_mulVec, hTA, ← mulVec_mulVec]; ext i
  simp [Ah22, pH, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h1, h2, h3]

private lemma exp_mulVec_intertwine {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix α α ℝ) (N : Matrix β β ℝ) (emb : (α → ℝ) →ₗ[ℝ] (β → ℝ))
    (hinter : ∀ w, N *ᵥ emb w = emb (M *ᵥ w)) (s : ℝ) (w : α → ℝ) :
    NormedSpace.exp (s • N) *ᵥ emb w = emb (NormedSpace.exp (s • M) *ᵥ w) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℝ) := .restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (Matrix β β ℝ) := .restrictScalars ℚ ℝ _
  have hpow (k : ℕ) : ((s • N) ^ k) *ᵥ emb w = emb (((s • M) ^ k) *ᵥ w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, smul_mulVec, hinter, ← map_smul, pow_succ',
        ← mulVec_mulVec, smul_mulVec]
  let g₁ : Matrix β β ℝ →ₗ[ℝ] (β → ℝ) :=
    ⟨⟨fun X ↦ X *ᵥ emb w, fun X Y ↦ add_mulVec X Y _⟩, fun r X ↦ smul_mulVec r X _⟩
  let g₂ : Matrix α α ℝ →ₗ[ℝ] (α → ℝ) :=
    ⟨⟨fun X ↦ X *ᵥ w, fun X Y ↦ add_mulVec X Y _⟩, fun r X ↦ smul_mulVec r X _⟩
  let f₁ := g₁.toContinuousLinearMap; let f₂ := (emb.comp g₂).toContinuousLinearMap
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • N)).map
    f₁.toAddMonoidHom f₁.continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • M)).map
    f₂.toAddMonoidHom f₂.continuous
  change HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (s • N) ^ k) *ᵥ emb w)
    (NormedSpace.exp (s • N) *ᵥ emb w) at h1
  change HasSum (fun k : ℕ ↦ emb (((k.factorial⁻¹ : ℚ) • (s • M) ^ k) *ᵥ w))
    (emb (NormedSpace.exp (s • M) *ᵥ w)) at h2
  have hterm : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (s • N) ^ k) *ᵥ emb w) =
      fun k : ℕ ↦ emb (((k.factorial⁻¹ : ℚ) • (s • M) ^ k) *ᵥ w) := funext fun k ↦ by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ, smul_mulVec, smul_mulVec,
      map_smul, hpow]
  rw [hterm] at h1; exact h1.unique h2

/-- The linear quadrature observables $\mathbf{p}_h$ in any blockwise-symplectic quantum Kalman
canonical form commute across all times and form a QMFS. -/
theorem isQuadratureQMFS_kalmanPH (P : QuadratureSLH ι κ) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hF : IsKalmanForm (blockSharpAdjoint T * realSysA P * T) Bbar Cbar) :
    IsQuadratureQMFS P
      (fun i : Fin n₃ ↦ (blockSharpAdjoint T)ᵀ *ᵥ Pi.single (.inl (.inr i)) 1) := by
  rw [isQuadratureQMFS_iff]; intro i j t₁ _ t₂ _
  let Abar := blockSharpAdjoint T * realSysA P * T
  have h1 : ∀ a b, Abar (.inl (.inr a)) (.inl (.inl b)) = 0 := hF.1
  have h2 : ∀ a x, Abar (.inl (.inr a)) (.inr (.inl x)) = 0 := hF.2.1
  have h3 : ∀ a y, Abar (.inl (.inr a)) (.inr (.inr y)) = 0 := hF.2.2.1
  let Ah22 : Matrix (Fin n₃) (Fin n₃) ℝ := Matrix.of fun a b ↦ Abar (.inl (.inr a)) (.inl (.inr b))
  have hAT : (realSysA P)ᵀ * (blockSharpAdjoint T)ᵀ = (blockSharpAdjoint T)ᵀ * Abarᵀ := by
    have hTA : blockSharpAdjoint T * realSysA P = Abar * blockSharpAdjoint T := by
      rw [Matrix.mul_assoc (blockSharpAdjoint T * realSysA P), hT.mul_blockSharpAdjoint hcard,
        Matrix.mul_one]
    simpa [transpose_mul] using congrArg transpose hTA
  let emb : (Fin n₃ → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun := fun w ↦ (blockSharpAdjoint T)ᵀ *ᵥ fun | .inl (.inr k) => w k | _ => 0
      map_add' := fun v w ↦ by rw [← mulVec_add]; congr 1; ext ((_ | _) | (_ | _)) <;> simp
      map_smul' := fun c w ↦ by rw [← mulVec_smul]; congr 1; ext ((_ | _) | (_ | _)) <;> simp }
  have hemb (k : Fin n₃) :
      (blockSharpAdjoint T)ᵀ *ᵥ Pi.single (.inl (.inr k)) 1 = emb (Pi.single k 1) := by
    change (blockSharpAdjoint T)ᵀ *ᵥ Pi.single (.inl (.inr k)) 1 =
      (blockSharpAdjoint T)ᵀ *ᵥ fun | .inl (.inr m) => (Pi.single k (1 : ℝ) : Fin n₃ → ℝ) m | _ => 0
    congr 1; ext ((_ | _) | (_ | _)) <;> simp [Pi.single_apply]
  have hinter (w : Fin n₃ → ℝ) : (realSysA P)ᵀ *ᵥ emb w = emb (Ah22ᵀ *ᵥ w) := by
    change (realSysA P)ᵀ *ᵥ ((blockSharpAdjoint T)ᵀ *ᵥ fun | .inl (.inr k) => w k | _ => 0) =
      (blockSharpAdjoint T)ᵀ *ᵥ fun | .inl (.inr k) => (Ah22ᵀ *ᵥ w) k | _ => 0
    rw [mulVec_mulVec, hAT, ← mulVec_mulVec]; congr 1
    ext ((_ | _) | (_ | _)) <;> simp [Ah22, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      transpose_apply, h1, h2, h3]
  have hexp (s : ℝ) (w : Fin n₃ → ℝ) : (NormedSpace.exp (s • realSysA P))ᵀ *ᵥ emb w =
      emb ((NormedSpace.exp (s • Ah22))ᵀ *ᵥ w) := by
    rw [← Matrix.exp_transpose, ← Matrix.exp_transpose, transpose_smul, transpose_smul]
    exact exp_mulVec_intertwine Ah22ᵀ (realSysA P)ᵀ emb hinter s w
  rw [hemb i, hemb j, hexp, hexp]
  have hsymp_adj : blockSharpAdjoint T * realJSymp ι * (blockSharpAdjoint T)ᵀ =
      blockJSymp n₃ n₁ n₂ := by
    have htr : (blockSharpAdjoint T)ᵀ = -realJSymp ι * T * blockJSymp n₃ n₁ n₂ := by
      simp [blockSharpAdjoint, transpose_mul, Matrix.mul_assoc]
    calc blockSharpAdjoint T * realJSymp ι * (blockSharpAdjoint T)ᵀ
      _ = -blockJSymp n₃ n₁ n₂ * (Tᵀ * realJSymp ι * T) * blockJSymp n₃ n₁ n₂ := by
          rw [htr]; simp [blockSharpAdjoint, Matrix.mul_assoc]
      _ = blockJSymp n₃ n₁ n₂ := by rw [hT]; simp
  change ((blockSharpAdjoint T)ᵀ *ᵥ _) ⬝ᵥ (realJSymp ι *ᵥ ((blockSharpAdjoint T)ᵀ *ᵥ _)) = 0
  rw [dotProduct_comm, dot_mulVec, dotProduct_comm, transpose_transpose, mulVec_mulVec,
    mulVec_mulVec, hsymp_adj]
  simp [blockJSymp, realJSymp_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
end AutonomousQMFS

/-- In any blockwise-symplectic quantum Kalman decomposition with coordinate-aligned reachable and
unobservable subspaces, `decoherenceFreeSubmodule P` has dimension $2 n_2$. -/
theorem finrank_decoherenceFreeSubmodule_eq (P : QuadratureSLH ι κ) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hcard : n₃ + n₁ + n₂ = Fintype.card ι) (hT : IsBlockwiseSymplectic T)
    (hRc : Matrix.reachableSubmodule (blockSharpAdjoint T * realSysA P * T)
        (blockSharpAdjoint T * realSysB P) = kalmanReachableCoordSubmodule n₃ n₁ n₂)
    (hNc : Matrix.unobservableSubmodule (blockSharpAdjoint T * realSysA P * T) (P.C * T) =
      kalmanUnobservableCoordSubmodule n₃ n₁ n₂) :
    Module.finrank ℝ (decoherenceFreeSubmodule P) = 2 * n₂ := by
  let R := Matrix.reachableSubmodule (realSysA P) (realSysB P)
  let N := Matrix.unobservableSubmodule (realSysA P) P.C; let K := R ⊓ N
  have hL := hT.blockSharpAdjoint_mul_self; have hR_inv := hT.mul_blockSharpAdjoint hcard
  let e : (KalmanIdx n₃ n₁ n₂ → ℝ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    LinearEquiv.ofLinearMap T.mulVecLin (blockSharpAdjoint T).mulVecLin
      (LinearMap.ext fun v ↦ by change T *ᵥ (_ *ᵥ v) = v; simp [mulVec_mulVec, hR_inv])
      (LinearMap.ext fun v ↦ by change _ *ᵥ (T *ᵥ v) = v; simp [mulVec_mulVec, hL])
  rcases similarity_reachable_unobservable (κ := κ ⊕ κ) hL hR_inv rfl rfl rfl with ⟨hRsim, hNsim⟩
  have hR : (kalmanReachableCoordSubmodule n₃ n₁ n₂).map e.toLinearMap = R := hRc ▸ hRsim
  have hN : (kalmanUnobservableCoordSubmodule n₃ n₁ n₂).map e.toLinearMap = N := hNc ▸ hNsim
  let Kc := kalmanReachableCoordSubmodule n₃ n₁ n₂ ⊓ kalmanUnobservableCoordSubmodule n₃ n₁ n₂
  have hK : Kc.map e.toLinearMap = K := by rw [Submodule.map_inf e.toLinearMap e.injective, hR, hN]
  let fN : (Fin n₃ ⊕ (Fin n₂ ⊕ Fin n₂) → ℝ) ≃ₗ[ℝ] kalmanUnobservableCoordSubmodule n₃ n₁ n₂ :=
    { toFun := fun w ↦ ⟨fun
        | .inl (.inl i) => w (.inl i) | .inl (.inr _) => 0
        | .inr (.inl _) => 0 | .inr (.inr y) => w (.inr y), ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by rcases x with (_|_) | (_|_) <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by rcases x with (_|_) | (_|_) <;> simp
      invFun := fun z ↦ Sum.elim (fun i ↦ z.1 (.inl (.inl i))) (fun y ↦ z.1 (.inr (.inr y)))
      left_inv := fun w ↦ funext fun | .inl _ | .inr _ => rfl
      right_inv := fun z ↦ Subtype.ext <| funext fun
        | .inl (.inl _) => rfl | .inl (.inr i) => (z.2.1 i).symm
        | .inr (.inl x) => (z.2.2 x).symm | .inr (.inr _) => rfl }
  let fK : (Fin n₃ → ℝ) ≃ₗ[ℝ] Kc :=
    { toFun := fun w ↦ ⟨fun | .inl (.inl i) => w i | _ => 0,
        ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by rcases x with (_|_) | (_|_) <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun x ↦ by rcases x with (_|_) | (_|_) <;> simp
      invFun := fun z i ↦ z.1 (.inl (.inl i))
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext <| funext fun
        | .inl (.inl _) => rfl | .inl (.inr i) => (z.2.1.1 i).symm
        | .inr (.inl x) => (z.2.2.2 x).symm | .inr (.inr y) => (z.2.1.2 y).symm }
  have hdimN : Module.finrank ℝ N = n₃ + 2 * n₂ := by
    rw [← hN, LinearEquiv.finrank_map_eq, ← fN.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp [two_mul]
  have hdimK : Module.finrank ℝ K = n₃ := by
    rw [← hK, LinearEquiv.finrank_map_eq, ← fK.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  rcases subspace_complement_setup P with ⟨_, _, hKN, hdisj, _, _, _⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq K (N ⊓ dotOrthogonal K)
  rw [hKN, hdisj.eq_bot, finrank_bot, add_zero, hdimN, hdimK,
    show N ⊓ dotOrthogonal K = decoherenceFreeSubmodule P from rfl] at hs; omega

/-- Any complex eigenpair `(lam, v)` of the uncontrollable/unobservable block `kalmanBlockAcb Abar`
lifts to an unobservable eigenpair `(lam, u)` of `(realSysA P, P.C)`. -/
theorem exists_unobservable_eigenpair_of_kalmanBlockAcb_eigenpair (P : QuadratureSLH ι κ)
    {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι) (hC : P.C * T = Cbar)
    (hF : IsKalmanForm (blockSharpAdjoint T * realSysA P * T) Bbar Cbar)
    {lam : ℂ} {v : Fin n₂ ⊕ Fin n₂ → ℂ} (hv : v ≠ 0)
    (heig : (kalmanBlockAcb (blockSharpAdjoint T * realSysA P * T)).map Complex.ofReal *ᵥ v =
      lam • v) :
    ∃ u : ι ⊕ ι → ℂ, u ≠ 0 ∧ (realSysA P).map Complex.ofReal *ᵥ u = lam • u ∧
      P.C.map Complex.ofReal *ᵥ u = 0 := by
  let Abar := blockSharpAdjoint T * realSysA P * T
  let Ah11 : Matrix (Fin n₃) (Fin n₃) ℝ := Matrix.of fun i j ↦ Abar (.inl (.inl i)) (.inl (.inl j))
  let A13 : Matrix (Fin n₃) (Fin n₂ ⊕ Fin n₂) ℝ :=
    Matrix.of fun i y ↦ Abar (.inl (.inl i)) (.inr (.inr y))
  let Acb := kalmanBlockAcb Abar
  let AN : Matrix (Fin n₃ ⊕ (Fin n₂ ⊕ Fin n₂)) (Fin n₃ ⊕ (Fin n₂ ⊕ Fin n₂)) ℝ :=
    fromBlocks Ah11 A13 0 Acb
  have hAcb_det : (lam • (1 : Matrix (Fin n₂ ⊕ Fin n₂) (Fin n₂ ⊕ Fin n₂) ℂ) -
      Acb.map Complex.ofReal).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]⟩
  have hAN_blk : lam • (1 : Matrix (Fin n₃ ⊕ (Fin n₂ ⊕ Fin n₂)) _ ℂ) - AN.map Complex.ofReal =
      fromBlocks (lam • 1 - Ah11.map Complex.ofReal) (-(A13.map Complex.ofReal)) 0
        (lam • 1 - Acb.map Complex.ofReal) := by
    ext (i | y) (j | y') <;> simp [AN, Matrix.one_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  have hAN_det : (lam • (1 : Matrix (Fin n₃ ⊕ (Fin n₂ ⊕ Fin n₂)) _ ℂ) -
      AN.map Complex.ofReal).det = 0 := by
    rw [hAN_blk, Matrix.det_fromBlocks_zero₂₁, hAcb_det, mul_zero]
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAN_det
  have hANw : AN.map Complex.ofReal *ᵥ w = lam • w :=
    eq_comm.mp (sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw_eq))
  let z : KalmanIdx n₃ n₁ n₂ → ℂ := fun
    | .inl (.inl i) => w (.inl i) | .inl (.inr _) => 0
    | .inr (.inl _) => 0 | .inr (.inr y) => w (.inr y)
  have hz_ne : z ≠ 0 := fun hz0 ↦ hw_ne <| funext fun
    | .inl i => by simpa [z] using congrFun hz0 (.inl (.inl i))
    | .inr y => by simpa [z] using congrFun hz0 (.inr (.inr y))
  have hAz : Abar.map Complex.ofReal *ᵥ z = lam • z := by
    ext ((i | i) | (x | y))
    · simpa [AN, Ah11, A13, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun hANw (.inl i)
    · simp [Abar, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.1, hF.2.2.1]
    · simp [Abar, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hF.2.2.2.1, hF.2.2.2.2.1]
    · simpa [AN, Acb, kalmanBlockAcb_def, Abar, z, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, hF.2.2.2.2.2.1] using congrFun hANw (.inr y)
  have hCz : Cbar.map Complex.ofReal *ᵥ z = 0 := by
    ext y; simp [z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2]
  let u : ι ⊕ ι → ℂ := T.map Complex.ofReal *ᵥ z
  refine ⟨u, fun hu0 ↦ hz_ne ?_, ?_, ?_⟩
  · have hL : (blockSharpAdjoint T).map Complex.ofReal * T.map Complex.ofReal = 1 := by
      rw [← map_ofReal_mul, hT.blockSharpAdjoint_mul_self]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simpa [u, mulVec_mulVec, hL] using congrArg ((blockSharpAdjoint T).map Complex.ofReal *ᵥ ·) hu0
  · have hATc : (realSysA P).map Complex.ofReal * T.map Complex.ofReal =
        T.map Complex.ofReal * Abar.map Complex.ofReal := by
      rw [← map_ofReal_mul, ← map_ofReal_mul]; congr 1; dsimp only [Abar]
      rw [← Matrix.mul_assoc T, ← Matrix.mul_assoc T, hT.mul_blockSharpAdjoint hcard,
        Matrix.one_mul]
    rw [show (realSysA P).map Complex.ofReal *ᵥ u =
        ((realSysA P).map Complex.ofReal * T.map Complex.ofReal) *ᵥ z by simp [u, mulVec_mulVec],
      hATc, ← mulVec_mulVec, hAz, mulVec_smul]
  · rw [show P.C.map Complex.ofReal *ᵥ u =
        (P.C.map Complex.ofReal * T.map Complex.ofReal) *ᵥ z by simp [u, mulVec_mulVec],
      ← map_ofReal_mul, hC, hCz]

/-- When $\mathbb{H} \succeq 0$, every complex eigenvalue of `kalmanBlockAcb Abar` lies on the
imaginary axis (`lam.re = 0`). -/
theorem re_eq_zero_of_kalmanBlockAcb_eigenpair_of_posSemidef (P : QuadratureSLH ι κ)
    (hH : P.H.PosSemidef) {n₃ n₁ n₂ : ℕ} {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι) (hC : P.C * T = Cbar)
    (hF : IsKalmanForm (blockSharpAdjoint T * realSysA P * T) Bbar Cbar)
    {lam : ℂ} {v : Fin n₂ ⊕ Fin n₂ → ℂ} (hv : v ≠ 0)
    (heig : (kalmanBlockAcb (blockSharpAdjoint T * realSysA P * T)).map Complex.ofReal *ᵥ v =
      lam • v) : lam.re = 0 :=
  let ⟨_, hu, hAu, hCu⟩ :=
    exists_unobservable_eigenpair_of_kalmanBlockAcb_eigenpair P hT hcard hC hF hv heig
  re_eq_zero_of_unobservable_eigenpair_of_posSemidef P hH hu hAu hCu

/-- For a passive bosonic SLH system, every complex eigenvalue of `kalmanBlockAcb Abar` lies on
the imaginary axis (`lam.re = 0`). -/
theorem re_eq_zero_of_kalmanBlockAcb_eigenpair_of_passive {μ : Type*} [Fintype μ] [DecidableEq μ]
    (B : BosonicSLH ι κ μ) (hP : B.IsPassive) {n₃ n₁ n₂ : ℕ}
    {T : Matrix (ι ⊕ ι) (KalmanIdx n₃ n₁ n₂) ℝ}
    {Bbar : Matrix (KalmanIdx n₃ n₁ n₂) (κ ⊕ κ) ℝ} {Cbar : Matrix (κ ⊕ κ) (KalmanIdx n₃ n₁ n₂) ℝ}
    (hT : IsBlockwiseSymplectic T) (hcard : n₃ + n₁ + n₂ = Fintype.card ι)
    (hC : B.toQuadratureSLH.C * T = Cbar)
    (hF : IsKalmanForm (blockSharpAdjoint T * realSysA B.toQuadratureSLH * T) Bbar Cbar)
    {lam : ℂ} {v : Fin n₂ ⊕ Fin n₂ → ℂ} (hv : v ≠ 0)
    (heig : (kalmanBlockAcb (blockSharpAdjoint T * realSysA B.toQuadratureSLH * T)).map
      Complex.ofReal *ᵥ v = lam • v) : lam.re = 0 :=
  let ⟨_, hu, hAu, hCu⟩ := exists_unobservable_eigenpair_of_kalmanBlockAcb_eigenpair
    B.toQuadratureSLH hT hcard hC hF hv heig
  re_eq_zero_of_passive_unobservable_eigenpair B hP hu hAu hCu
end SymplecticKalmanConstruction

/-- The decoherence-free subsystem of `kalmanNonOrthogonalSLH.toQuadratureSLH` has dimension
$2 n_2 = 2$. -/
theorem kalmanNonOrthogonalSLH_dfs_finrank :
    Module.finrank ℝ (decoherenceFreeSubmodule kalmanNonOrthogonalSLH.toQuadratureSLH) = 2 := by
  rcases kalmanNonOrthogonalSLH_subspace_dims with ⟨_, hNdim, hRN⟩
  have htop : dotOrthogonal (⊥ : Submodule ℝ (Fin 2 ⊕ Fin 2 → ℝ)) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ mem_dotOrthogonal_iff.mpr fun y hy ↦ by
      rw [(Submodule.mem_bot ℝ).mp hy, zero_dotProduct]
  rw [decoherenceFreeSubmodule_def, hRN, htop, inf_top_eq]; exact hNdim
end Papers.arxiv_2205_04080
