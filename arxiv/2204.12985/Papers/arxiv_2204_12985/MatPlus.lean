module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# The Symmetric Monoidal Category `MatPlus` of Complex Matrices with Direct Sum

This module defines the symmetric monoidal category `MatPlus` ($\mathbf{Mat}_\oplus$ in
arXiv:2204.12985, Section 2), whose objects are natural numbers representing finite-dimensional
complex coordinate spaces $\mathbb{C}^m$, whose morphisms `m ⟶ k` are $m \times k$ complex
matrices with sequential composition given by matrix multiplication, and whose monoidal product is
the direct sum (addition of dimensions and block-diagonal composition of matrices).

It also provides entrywise squared-norm matrices $\lVert U \rVert^2$ and proves that every
unitary matrix yields a doubly stochastic matrix (`entryNormSq_isDoublyStochastic`).

## Main definitions

* `Papers.arxiv_2204_12985.MatPlus`: objects of $\mathbf{Mat}_\oplus$.
* `Papers.arxiv_2204_12985.MatPlusHom`: morphisms (`Matrix (Fin m.size) (Fin k.size) ℂ`).
* `Papers.arxiv_2204_12985.blockDiag`: block-diagonal direct sum of two complex matrices.
* `Papers.arxiv_2204_12985.reindexMatrix`: reindexing matrix induced by `Fin m ≃ Fin k`.
* `Papers.arxiv_2204_12985.entryNormSq`: entrywise squared norm $\lVert A \rVert^2$.
* `Papers.arxiv_2204_12985.IsDoublyStochastic`: doubly stochastic real matrices.

## Main results

* Symmetric monoidal category instances on `MatPlus`.
* `Papers.arxiv_2204_12985.blockDiag_mem_unitaryGroup`: direct sum preserves unitarity.
* `Papers.arxiv_2204_12985.entryNormSq_isDoublyStochastic`: $\lVert U \rVert^2$ is doubly
  stochastic for every unitary matrix $U$.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

/-! ### Objects and Matrix Operations -/

/-- Objects of the category $\mathbf{Mat}_\oplus$ of complex matrices under direct sum, indexed
by the dimension `size : ℕ` (representing $\mathbb{C}^{\mathrm{size}}$). -/
@[ext]
structure MatPlus where
  /-- The number of modes / dimension of the coordinate space. -/
  size : ℕ
  deriving DecidableEq

/-- Reindexing (permutation) matrix over `ℂ` associated to an equivalence `e : Fin m ≃ Fin k`.
Its `(i, j)` entry is `1` if `e i = j` and `0` otherwise, matching diagrammatic row-to-column
composition (`(reindexMatrix e₁) * (reindexMatrix e₂) = reindexMatrix (e₁.trans e₂)`). -/
def reindexMatrix {m k : ℕ} (e : Fin m ≃ Fin k) : Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

@[simp]
theorem reindexMatrix_apply {m k : ℕ} (e : Fin m ≃ Fin k) (i : Fin m) (j : Fin k) :
    reindexMatrix e i j = if e i = j then 1 else 0 := by
  rfl

@[simp]
theorem reindexMatrix_refl (m : ℕ) :
    reindexMatrix (Equiv.refl (Fin m)) = (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem reindexMatrix_comp {m k l : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin l) :
    reindexMatrix e₁ * reindexMatrix e₂ = reindexMatrix (e₁.trans e₂) := by
  ext i j
  simp only [Matrix.mul_apply, reindexMatrix_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (e₁ i)]
  · by_cases h : e₂ (e₁ i) = j <;> simp [h]
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem reindexMatrix_mul_left {m k l : ℕ} (e : Fin m ≃ Fin k) (A : Matrix (Fin k) (Fin l) ℂ) :
    reindexMatrix e * A = A.submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, reindexMatrix_apply, Matrix.submatrix_apply, id_eq, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem reindexMatrix_mul_right {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (e : Fin k ≃ Fin l) :
    A * reindexMatrix e = A.submatrix id e.symm := by
  ext i j
  simp only [Matrix.mul_apply, reindexMatrix_apply, Matrix.submatrix_apply, id_eq, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro b _ hb
    have hne : e b ≠ j := fun h ↦ hb (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem reindexMatrix_conjTranspose {m k : ℕ} (e : Fin m ≃ Fin k) :
    (reindexMatrix e)ᴴ = reindexMatrix e.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, reindexMatrix_apply]
  by_cases h : e j = i
  · subst h
    simp
  · have h' : e.symm i ≠ j := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

theorem reindexMatrix_mem_unitaryGroup {m : ℕ} (e : Fin m ≃ Fin m) :
    reindexMatrix e ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change reindexMatrix e * (reindexMatrix e)ᴴ = 1
  rw [reindexMatrix_conjTranspose, reindexMatrix_comp, Equiv.self_trans_symm, reindexMatrix_refl]

/-- Block-diagonal direct sum $A \oplus B$ of matrices $A : m_1 \times k_1$ and
$B : m_2 \times k_2$. -/
def blockDiag {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) : Matrix (Fin (m₁ + m₂)) (Fin (k₁ + k₂)) ℂ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem blockDiag_apply {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin (m₁ + m₂)) (j : Fin (k₁ + k₂)) :
    blockDiag A B i j =
      Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rfl

@[simp]
theorem blockDiag_castAdd_castAdd {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin m₁) (j : Fin k₁) :
    blockDiag A B (Fin.castAdd m₂ i) (Fin.castAdd k₂ j) = A i j := by
  simp [blockDiag_apply]

@[simp]
theorem blockDiag_castAdd_natAdd {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin m₁) (j : Fin k₂) :
    blockDiag A B (Fin.castAdd m₂ i) (Fin.natAdd k₁ j) = 0 := by
  simp [blockDiag_apply]

@[simp]
theorem blockDiag_natAdd_castAdd {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin m₂) (j : Fin k₁) :
    blockDiag A B (Fin.natAdd m₁ i) (Fin.castAdd k₂ j) = 0 := by
  simp [blockDiag_apply]

@[simp]
theorem blockDiag_natAdd_natAdd {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin m₂) (j : Fin k₂) :
    blockDiag A B (Fin.natAdd m₁ i) (Fin.natAdd k₁ j) = B i j := by
  simp [blockDiag_apply]

theorem blockDiag_one (m k : ℕ) :
    blockDiag (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext i j
  rw [blockDiag_apply, Matrix.fromBlocks_one, Matrix.one_apply, Matrix.one_apply]
  simp [finSumFinEquiv.symm.injective.eq_iff]

theorem blockDiag_mul {m₁ k₁ l₁ m₂ k₂ l₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin k₁) ℂ) (A₂ : Matrix (Fin m₂) (Fin k₂) ℂ)
    (B₁ : Matrix (Fin k₁) (Fin l₁) ℂ) (B₂ : Matrix (Fin k₂) (Fin l₂) ℂ) :
    blockDiag A₁ A₂ * blockDiag B₁ B₂ = blockDiag (A₁ * B₁) (A₂ * B₂) := by
  unfold blockDiag
  rw [Matrix.submatrix_mul_equiv (e₂ := finSumFinEquiv.symm), Matrix.fromBlocks_multiply]
  simp

theorem blockDiag_conjTranspose {m₁ k₁ m₂ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ) :
    (blockDiag A B)ᴴ = blockDiag Aᴴ Bᴴ := by
  unfold blockDiag
  rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_zero]

theorem blockDiag_mem_unitaryGroup {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin k) (Fin k) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    blockDiag A B ∈ Matrix.unitaryGroup (Fin (m + k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  change blockDiag A B * (blockDiag A B)ᴴ = 1
  have hA' : A * Aᴴ = 1 := hA
  have hB' : B * Bᴴ = 1 := hB
  rw [blockDiag_conjTranspose, blockDiag_mul, hA', hB', blockDiag_one]

/-- Canonical associativity equivalence `Fin ((a + b) + c) ≃ Fin (a + (b + c))`. -/
def finAddAssocEquiv (a b c : ℕ) : Fin ((a + b) + c) ≃ Fin (a + (b + c)) :=
  finCongr (Nat.add_assoc a b c)

@[simp]
theorem finAddAssocEquiv_val (a b c : ℕ) (i : Fin ((a + b) + c)) :
    (finAddAssocEquiv a b c i).val = i.val := by
  rfl

/-- Canonical left-unit equivalence `Fin (0 + a) ≃ Fin a`. -/
def finZeroAddEquiv (a : ℕ) : Fin (0 + a) ≃ Fin a :=
  finCongr (Nat.zero_add a)

@[simp]
theorem finZeroAddEquiv_val (a : ℕ) (i : Fin (0 + a)) :
    (finZeroAddEquiv a i).val = i.val := by
  rfl

/-- Canonical swap equivalence `Fin (a + b) ≃ Fin (b + a)` exchanging the two summands. -/
def finAddCommBlockEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans finSumFinEquiv)

@[simp]
theorem finAddCommBlockEquiv_castAdd (a b : ℕ) (i : Fin a) :
    finAddCommBlockEquiv a b (Fin.castAdd b i) = Fin.natAdd b i := by
  simp [finAddCommBlockEquiv]

@[simp]
theorem finAddCommBlockEquiv_natAdd (a b : ℕ) (j : Fin b) :
    finAddCommBlockEquiv a b (Fin.natAdd a j) = Fin.castAdd a j := by
  simp [finAddCommBlockEquiv]

theorem finAddCommBlockEquiv_symm (a b : ℕ) :
    (finAddCommBlockEquiv a b).symm = finAddCommBlockEquiv b a := by
  refine Equiv.ext fun x ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · apply (finAddCommBlockEquiv a b).injective
    simp
  · apply (finAddCommBlockEquiv a b).injective
    simp

/-- The $2 \times 2$ swap matrix $\sigma = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  reindexMatrix (finAddCommBlockEquiv 1 1)

theorem swapMatrix_apply (i j : Fin 2) :
    swapMatrix i j = if i ≠ j then 1 else 0 := by
  have h0 : finAddCommBlockEquiv 1 1 0 = 1 := by
    simpa using finAddCommBlockEquiv_castAdd 1 1 (0 : Fin 1)
  have h1 : finAddCommBlockEquiv 1 1 1 = 0 := by
    simpa using finAddCommBlockEquiv_natAdd 1 1 (0 : Fin 1)
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, h0, h1]

/-! ### Category and Symmetric Monoidal Category Structure on `MatPlus` -/

/-- Morphisms in `MatPlus`, bundling an $m \times k$ complex matrix. -/
@[ext]
structure MatPlusHom (m k : MatPlus) where
  /-- The underlying `m.size × k.size` complex matrix. -/
  toMatrix : Matrix (Fin m.size) (Fin k.size) ℂ

instance instCategoryMatPlus : Category.{0, 0} MatPlus where
  Hom := MatPlusHom
  id _ := ⟨1⟩
  comp f g := ⟨f.toMatrix * g.toMatrix⟩
  id_comp _ := by apply MatPlusHom.ext; exact Matrix.one_mul _
  comp_id _ := by apply MatPlusHom.ext; exact Matrix.mul_one _
  assoc _ _ _ := by apply MatPlusHom.ext; exact Matrix.mul_assoc _ _ _

/-- Extensionality for morphisms in `MatPlus`. -/
@[ext]
theorem MatPlus.hom_ext {m k : MatPlus} {f g : m ⟶ k} (h : f.toMatrix = g.toMatrix) : f = g :=
  MatPlusHom.ext h

@[simp]
theorem matPlus_id_toMatrix (m : MatPlus) :
    (𝟙 m : m ⟶ m).toMatrix = (1 : Matrix (Fin m.size) (Fin m.size) ℂ) := by
  rfl

@[simp]
theorem matPlus_comp_toMatrix {m k l : MatPlus} (f : m ⟶ k) (g : k ⟶ l) :
    (f ≫ g).toMatrix = f.toMatrix * g.toMatrix := by
  rfl

/-- Associator isomorphism in `MatPlus`. -/
@[expose] def matPlusAssociator (a b c : MatPlus) :
    MatPlus.mk ((a.size + b.size) + c.size) ≅ MatPlus.mk (a.size + (b.size + c.size)) where
  hom := ⟨reindexMatrix (finAddAssocEquiv a.size b.size c.size)⟩
  inv := ⟨reindexMatrix (finAddAssocEquiv a.size b.size c.size).symm⟩
  hom_inv_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, Equiv.self_trans_symm, reindexMatrix_refl]
  inv_hom_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, Equiv.symm_trans_self, reindexMatrix_refl]

/-- Left unitor isomorphism in `MatPlus`. -/
@[expose] def matPlusLeftUnitor (a : MatPlus) : MatPlus.mk (0 + a.size) ≅ a where
  hom := ⟨reindexMatrix (finZeroAddEquiv a.size)⟩
  inv := ⟨reindexMatrix (finZeroAddEquiv a.size).symm⟩
  hom_inv_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, Equiv.self_trans_symm, reindexMatrix_refl]
  inv_hom_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, Equiv.symm_trans_self, reindexMatrix_refl]

/-- Right unitor isomorphism in `MatPlus` (strict on the right since `a + 0 = a`). -/
@[expose] def matPlusRightUnitor (a : MatPlus) : MatPlus.mk (a.size + 0) ≅ a :=
  Iso.refl a

/-- Braiding isomorphism in `MatPlus` swapping direct-sum blocks. -/
@[expose] def matPlusBraiding (a b : MatPlus) :
    MatPlus.mk (a.size + b.size) ≅ MatPlus.mk (b.size + a.size) where
  hom := ⟨reindexMatrix (finAddCommBlockEquiv a.size b.size)⟩
  inv := ⟨reindexMatrix (finAddCommBlockEquiv b.size a.size)⟩
  hom_inv_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, ← finAddCommBlockEquiv_symm b.size a.size,
      Equiv.symm_trans_self, reindexMatrix_refl]
  inv_hom_id := by
    ext : 1
    simp only [matPlus_comp_toMatrix, matPlus_id_toMatrix]
    rw [reindexMatrix_comp, ← finAddCommBlockEquiv_symm a.size b.size,
      Equiv.symm_trans_self, reindexMatrix_refl]

private lemma finAddAssocEquiv_castAdd_castAdd (a b c : ℕ) (i : Fin a) :
    finAddAssocEquiv a b c (Fin.castAdd c (Fin.castAdd b i)) = Fin.castAdd (b + c) i := by
  ext; simp [finAddAssocEquiv]

private lemma finAddAssocEquiv_castAdd_natAdd (a b c : ℕ) (j : Fin b) :
    finAddAssocEquiv a b c (Fin.castAdd c (Fin.natAdd a j)) =
      Fin.natAdd a (Fin.castAdd c j) := by
  ext; simp [finAddAssocEquiv]

private lemma finAddAssocEquiv_natAdd (a b c : ℕ) (k : Fin c) :
    finAddAssocEquiv a b c (Fin.natAdd (a + b) k) = Fin.natAdd a (Fin.natAdd b k) := by
  ext; simp [finAddAssocEquiv, Nat.add_assoc]

private lemma blockDiag_assoc_nat {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (f : Matrix (Fin a₁) (Fin a₂) ℂ) (g : Matrix (Fin b₁) (Fin b₂) ℂ)
    (h : Matrix (Fin c₁) (Fin c₂) ℂ) :
    blockDiag (blockDiag f g) h * reindexMatrix (finAddAssocEquiv a₂ b₂ c₂) =
      reindexMatrix (finAddAssocEquiv a₁ b₁ c₁) * blockDiag f (blockDiag g h) := by
  rw [reindexMatrix_mul_right, reindexMatrix_mul_left]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  have hsymm_a : ∀ ja : Fin a₂,
      (finAddAssocEquiv a₂ b₂ c₂).symm (Fin.castAdd (b₂ + c₂) ja) =
        Fin.castAdd c₂ (Fin.castAdd b₂ ja) := fun ja ↦ by
    apply (finAddAssocEquiv a₂ b₂ c₂).injective
    simp [finAddAssocEquiv_castAdd_castAdd]
  have hsymm_b : ∀ jb : Fin b₂,
      (finAddAssocEquiv a₂ b₂ c₂).symm (Fin.natAdd a₂ (Fin.castAdd c₂ jb)) =
        Fin.castAdd c₂ (Fin.natAdd a₂ jb) := fun jb ↦ by
    apply (finAddAssocEquiv a₂ b₂ c₂).injective
    simp [finAddAssocEquiv_castAdd_natAdd]
  have hsymm_c : ∀ jc : Fin c₂,
      (finAddAssocEquiv a₂ b₂ c₂).symm (Fin.natAdd a₂ (Fin.natAdd b₂ jc)) =
        Fin.natAdd (a₂ + b₂) jc := fun jc ↦ by
    apply (finAddAssocEquiv a₂ b₂ c₂).injective
    simp [finAddAssocEquiv_natAdd]
  refine Fin.addCases (fun iab ↦ ?_) (fun ic ↦ ?_) i
  · refine Fin.addCases (fun ia ↦ ?_) (fun ib ↦ ?_) iab
    · rw [finAddAssocEquiv_castAdd_castAdd]
      refine Fin.addCases (fun ja ↦ ?_) (fun jbc ↦ ?_) j
      · rw [hsymm_a]; simp
      · refine Fin.addCases (fun jb ↦ ?_) (fun jc ↦ ?_) jbc
        · rw [hsymm_b]; simp
        · rw [hsymm_c]; simp
    · rw [finAddAssocEquiv_castAdd_natAdd]
      refine Fin.addCases (fun ja ↦ ?_) (fun jbc ↦ ?_) j
      · rw [hsymm_a]; simp
      · refine Fin.addCases (fun jb ↦ ?_) (fun jc ↦ ?_) jbc
        · rw [hsymm_b]; simp
        · rw [hsymm_c]; simp
  · rw [finAddAssocEquiv_natAdd]
    refine Fin.addCases (fun ja ↦ ?_) (fun jbc ↦ ?_) j
    · rw [hsymm_a]; simp
    · refine Fin.addCases (fun jb ↦ ?_) (fun jc ↦ ?_) jbc
      · rw [hsymm_b]; simp
      · rw [hsymm_c]; simp

private lemma blockDiag_reindex {m₁ k₁ m₂ k₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin k₁) (e₂ : Fin m₂ ≃ Fin k₂) :
    blockDiag (reindexMatrix e₁) (reindexMatrix e₂) =
      reindexMatrix (finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simp [reindexMatrix_apply]
  · simp only [blockDiag_castAdd_natAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    have hne : Fin.castAdd k₂ (e₁ i₁) ≠ Fin.natAdd k₁ j₂ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · simp only [blockDiag_natAdd_castAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    have hne : Fin.natAdd k₁ (e₂ i₂) ≠ Fin.castAdd k₂ j₁ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · simp [reindexMatrix_apply]

private lemma reindexMatrix_eq_of_val {m k : ℕ} {e₁ e₂ : Fin m ≃ Fin k}
    (h : ∀ i, (e₁ i).val = (e₂ i).val) :
    reindexMatrix e₁ = reindexMatrix e₂ := by
  congr 1
  ext i
  exact h i

private lemma sumCongr_val {m₁ m₂ k₁ k₂ : ℕ} (e₁ : Fin m₁ ≃ Fin k₁) (e₂ : Fin m₂ ≃ Fin k₂)
    (hm : m₁ = k₁) (h₁ : ∀ x, (e₁ x).val = x.val) (h₂ : ∀ y, (e₂ y).val = y.val)
    (i : Fin (m₁ + m₂)) :
    (finSumFinEquiv (Equiv.sumCongr e₁ e₂ (finSumFinEquiv.symm i))).val = i.val := by
  refine Fin.addCases (fun x ↦ ?_) (fun y ↦ ?_) i
  · simp [h₁]
  · simp [h₂, hm]

instance instMonoidalCategoryStructMatPlus : MonoidalCategoryStruct MatPlus where
  tensorObj m k := ⟨m.size + k.size⟩
  whiskerLeft m _ _ f := ⟨blockDiag (1 : Matrix (Fin m.size) (Fin m.size) ℂ) f.toMatrix⟩
  whiskerRight f k := ⟨blockDiag f.toMatrix (1 : Matrix (Fin k.size) (Fin k.size) ℂ)⟩
  tensorHom f g := ⟨blockDiag f.toMatrix g.toMatrix⟩
  tensorUnit := ⟨0⟩
  associator := matPlusAssociator
  leftUnitor := matPlusLeftUnitor
  rightUnitor := matPlusRightUnitor

instance instMonoidalCategoryMatPlus : MonoidalCategory MatPlus where
  tensorHom_def f g := by
    ext : 1
    change blockDiag f.toMatrix g.toMatrix =
      blockDiag f.toMatrix 1 * blockDiag 1 g.toMatrix
    rw [blockDiag_mul, Matrix.mul_one, Matrix.one_mul]
  id_tensorHom_id X Y := by
    ext : 1
    exact blockDiag_one X.size Y.size
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext : 1
    exact blockDiag_mul f₁.toMatrix f₂.toMatrix g₁.toMatrix g₂.toMatrix
  whiskerLeft_id X Y := by
    ext : 1
    exact blockDiag_one X.size Y.size
  id_whiskerRight X Y := by
    ext : 1
    exact blockDiag_one X.size Y.size
  associator_naturality f g h := by
    ext : 1
    exact blockDiag_assoc_nat f.toMatrix g.toMatrix h.toMatrix
  leftUnitor_naturality {X Y} f := by
    ext : 1
    change blockDiag (1 : Matrix (Fin 0) (Fin 0) ℂ) f.toMatrix *
        reindexMatrix (finZeroAddEquiv Y.size) =
      reindexMatrix (finZeroAddEquiv X.size) * f.toMatrix
    rw [reindexMatrix_mul_right, reindexMatrix_mul_left]
    ext i j
    have hi : i = Fin.natAdd 0 (finZeroAddEquiv X.size i) := by
      ext; simp [finZeroAddEquiv]
    have hj : (finZeroAddEquiv Y.size).symm j = Fin.natAdd 0 j := by
      ext; simp [finZeroAddEquiv]
    simp only [Matrix.submatrix_apply, id_eq]
    conv_lhs => rw [hi, hj]
    exact blockDiag_natAdd_natAdd 1 f.toMatrix (finZeroAddEquiv X.size i) j
  rightUnitor_naturality {X Y} f := by
    ext : 1
    change blockDiag f.toMatrix (1 : Matrix (Fin 0) (Fin 0) ℂ) *
        (1 : Matrix (Fin Y.size) (Fin Y.size) ℂ) =
      (1 : Matrix (Fin X.size) (Fin X.size) ℂ) * f.toMatrix
    rw [Matrix.mul_one, Matrix.one_mul]
    ext i j
    have hi : i = Fin.castAdd 0 i := by ext; rfl
    have hj : j = Fin.castAdd 0 j := by ext; rfl
    conv_lhs => rw [hi, hj]
    exact blockDiag_castAdd_castAdd f.toMatrix 1 i j
  pentagon W X Y Z := by
    ext : 1
    change blockDiag (reindexMatrix (finAddAssocEquiv W.size X.size Y.size))
          (1 : Matrix (Fin Z.size) (Fin Z.size) ℂ) *
        (reindexMatrix (finAddAssocEquiv W.size (X.size + Y.size) Z.size) *
          blockDiag (1 : Matrix (Fin W.size) (Fin W.size) ℂ)
            (reindexMatrix (finAddAssocEquiv X.size Y.size Z.size))) =
      reindexMatrix (finAddAssocEquiv (W.size + X.size) Y.size Z.size) *
        reindexMatrix (finAddAssocEquiv W.size X.size (Y.size + Z.size))
    rw [← reindexMatrix_refl Z.size, ← reindexMatrix_refl W.size,
      blockDiag_reindex, blockDiag_reindex,
      reindexMatrix_comp, reindexMatrix_comp, reindexMatrix_comp]
    apply reindexMatrix_eq_of_val
    intro i
    simp only [Equiv.trans_apply]
    rw [sumCongr_val _ _ rfl (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp only [finAddAssocEquiv, finCongr_apply, Fin.val_cast]
    rw [sumCongr_val _ _ (Nat.add_assoc _ _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  triangle X Y := by
    ext : 1
    change reindexMatrix (finAddAssocEquiv X.size 0 Y.size) *
        blockDiag (1 : Matrix (Fin X.size) (Fin X.size) ℂ)
          (reindexMatrix (finZeroAddEquiv Y.size)) =
      blockDiag (1 : Matrix (Fin X.size) (Fin X.size) ℂ) (1 : Matrix (Fin Y.size) (Fin Y.size) ℂ)
    rw [blockDiag_one, ← reindexMatrix_refl X.size, blockDiag_reindex, reindexMatrix_comp,
      ← reindexMatrix_refl (X.size + Y.size)]
    apply reindexMatrix_eq_of_val
    intro i
    simp only [Equiv.trans_apply]
    rw [sumCongr_val _ _ rfl (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rfl

@[simp]
theorem matPlus_tensorObj (a b : MatPlus) : a ⊗ b = ⟨a.size + b.size⟩ := by
  rfl

@[simp]
theorem matPlus_tensorUnit : (𝟙_ MatPlus) = ⟨0⟩ := by
  rfl

@[simp]
theorem matPlus_tensorHom_toMatrix {a₁ b₁ a₂ b₂ : MatPlus} (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂) :
    (f ⊗ₘ g).toMatrix = blockDiag f.toMatrix g.toMatrix := by
  rfl

@[simp]
theorem matPlus_whiskerLeft_toMatrix (a : MatPlus) {b c : MatPlus} (f : b ⟶ c) :
    (a ◁ f).toMatrix = blockDiag (1 : Matrix (Fin a.size) (Fin a.size) ℂ) f.toMatrix := by
  rfl

@[simp]
theorem matPlus_whiskerRight_toMatrix {a b : MatPlus} (f : a ⟶ b) (c : MatPlus) :
    (f ▷ c).toMatrix = blockDiag f.toMatrix (1 : Matrix (Fin c.size) (Fin c.size) ℂ) := by
  rfl

@[simp]
theorem matPlus_associator_hom_toMatrix (a b c : MatPlus) :
    (α_ a b c).hom.toMatrix = reindexMatrix (finAddAssocEquiv a.size b.size c.size) := by
  rfl

@[simp]
theorem matPlus_associator_inv_toMatrix (a b c : MatPlus) :
    (α_ a b c).inv.toMatrix = reindexMatrix (finAddAssocEquiv a.size b.size c.size).symm := by
  rfl

@[simp]
theorem matPlus_leftUnitor_hom_toMatrix (a : MatPlus) :
    (λ_ a).hom.toMatrix = reindexMatrix (finZeroAddEquiv a.size) := by
  rfl

@[simp]
theorem matPlus_leftUnitor_inv_toMatrix (a : MatPlus) :
    (λ_ a).inv.toMatrix = reindexMatrix (finZeroAddEquiv a.size).symm := by
  rfl

@[simp]
theorem matPlus_rightUnitor_hom_toMatrix (a : MatPlus) :
    (ρ_ a).hom.toMatrix = (1 : Matrix (Fin a.size) (Fin a.size) ℂ) := by
  rfl

@[simp]
theorem matPlus_rightUnitor_inv_toMatrix (a : MatPlus) :
    (ρ_ a).inv.toMatrix = (1 : Matrix (Fin a.size) (Fin a.size) ℂ) := by
  rfl

private lemma blockDiag_braiding_nat {a₁ a₂ b₁ b₂ : ℕ}
    (f : Matrix (Fin a₁) (Fin a₂) ℂ) (g : Matrix (Fin b₁) (Fin b₂) ℂ) :
    blockDiag f g * reindexMatrix (finAddCommBlockEquiv a₂ b₂) =
      reindexMatrix (finAddCommBlockEquiv a₁ b₁) * blockDiag g f := by
  rw [reindexMatrix_mul_right, reindexMatrix_mul_left]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, finAddCommBlockEquiv_symm]
  refine Fin.addCases (fun ia ↦ ?_) (fun ib ↦ ?_) i <;>
    refine Fin.addCases (fun jb ↦ ?_) (fun ja ↦ ?_) j <;>
    simp

instance instBraidedCategoryMatPlus : BraidedCategory MatPlus where
  braiding := matPlusBraiding
  braiding_naturality_right X _ _ f := by
    ext : 1
    exact blockDiag_braiding_nat 1 f.toMatrix
  braiding_naturality_left f Z := by
    ext : 1
    exact blockDiag_braiding_nat f.toMatrix 1
  hexagon_forward X Y Z := by
    ext : 1
    change reindexMatrix (finAddAssocEquiv X.size Y.size Z.size) *
        (reindexMatrix (finAddCommBlockEquiv X.size (Y.size + Z.size)) *
          reindexMatrix (finAddAssocEquiv Y.size Z.size X.size)) =
      blockDiag (reindexMatrix (finAddCommBlockEquiv X.size Y.size))
          (1 : Matrix (Fin Z.size) (Fin Z.size) ℂ) *
        (reindexMatrix (finAddAssocEquiv Y.size X.size Z.size) *
          blockDiag (1 : Matrix (Fin Y.size) (Fin Y.size) ℂ)
            (reindexMatrix (finAddCommBlockEquiv X.size Z.size)))
    rw [← reindexMatrix_refl Z.size, ← reindexMatrix_refl Y.size,
      blockDiag_reindex, blockDiag_reindex,
      reindexMatrix_comp, reindexMatrix_comp, reindexMatrix_comp, reindexMatrix_comp]
    apply reindexMatrix_eq_of_val
    intro i
    refine Fin.addCases (fun ixy ↦ ?_) (fun iz ↦ ?_) i
    · refine Fin.addCases (fun ix ↦ ?_) (fun iy ↦ ?_) ixy
      · simp only [Equiv.trans_apply, finAddAssocEquiv_castAdd_castAdd,
          finAddCommBlockEquiv_castAdd, finAddAssocEquiv_natAdd]
        have h1 :
            (finAddAssocEquiv Y.size X.size Z.size)
              (Fin.castAdd Z.size (Fin.natAdd Y.size ix)) =
            Fin.natAdd Y.size (Fin.castAdd Z.size ix) := finAddAssocEquiv_castAdd_natAdd _ _ _ _
        simp [h1]
      · simp only [Equiv.trans_apply, finAddAssocEquiv_castAdd_natAdd,
          finAddCommBlockEquiv_natAdd]
        have h1 :
            (finAddAssocEquiv Y.size Z.size X.size)
              (Fin.castAdd X.size (Fin.castAdd Z.size iy)) =
            Fin.castAdd (Z.size + X.size) iy := finAddAssocEquiv_castAdd_castAdd _ _ _ _
        have h2 :
            (finAddAssocEquiv Y.size X.size Z.size)
              (Fin.castAdd Z.size (Fin.castAdd X.size iy)) =
            Fin.castAdd (X.size + Z.size) iy := finAddAssocEquiv_castAdd_castAdd _ _ _ _
        simp [h1, h2]
    · simp only [Equiv.trans_apply, finAddAssocEquiv_natAdd, finAddCommBlockEquiv_natAdd]
      have h1 :
          (finAddAssocEquiv Y.size Z.size X.size)
            (Fin.castAdd X.size (Fin.natAdd Y.size iz)) =
          Fin.natAdd Y.size (Fin.castAdd X.size iz) := finAddAssocEquiv_castAdd_natAdd _ _ _ _
      have h2 :
          (finAddAssocEquiv Y.size X.size Z.size) (Fin.natAdd (Y.size + X.size) iz) =
          Fin.natAdd Y.size (Fin.natAdd X.size iz) := finAddAssocEquiv_natAdd _ _ _ _
      simp [h1, h2]
  hexagon_reverse X Y Z := by
    ext : 1
    change reindexMatrix (finAddAssocEquiv X.size Y.size Z.size).symm *
        (reindexMatrix (finAddCommBlockEquiv (X.size + Y.size) Z.size) *
          reindexMatrix (finAddAssocEquiv Z.size X.size Y.size).symm) =
      blockDiag (1 : Matrix (Fin X.size) (Fin X.size) ℂ)
          (reindexMatrix (finAddCommBlockEquiv Y.size Z.size)) *
        (reindexMatrix (finAddAssocEquiv X.size Z.size Y.size).symm *
          blockDiag (reindexMatrix (finAddCommBlockEquiv X.size Z.size))
            (1 : Matrix (Fin Y.size) (Fin Y.size) ℂ))
    rw [← reindexMatrix_refl X.size, ← reindexMatrix_refl Y.size,
      blockDiag_reindex, blockDiag_reindex,
      reindexMatrix_comp, reindexMatrix_comp, reindexMatrix_comp, reindexMatrix_comp]
    apply reindexMatrix_eq_of_val
    intro i
    refine Fin.addCases (fun ix ↦ ?_) (fun iyz ↦ ?_) i
    · have h1 : (finAddAssocEquiv X.size Y.size Z.size).symm (Fin.castAdd (Y.size + Z.size) ix) =
          Fin.castAdd Z.size (Fin.castAdd Y.size ix) := by
        apply (finAddAssocEquiv X.size Y.size Z.size).injective
        simp [finAddAssocEquiv_castAdd_castAdd]
      have h2 :
          (finAddAssocEquiv Z.size X.size Y.size).symm (Fin.natAdd Z.size (Fin.castAdd Y.size ix)) =
            Fin.castAdd Y.size (Fin.natAdd Z.size ix) := by
        apply (finAddAssocEquiv Z.size X.size Y.size).injective
        simp [finAddAssocEquiv_castAdd_natAdd]
      have h3 : (finAddAssocEquiv X.size Z.size Y.size).symm (Fin.castAdd (Z.size + Y.size) ix) =
          Fin.castAdd Y.size (Fin.castAdd Z.size ix) := by
        apply (finAddAssocEquiv X.size Z.size Y.size).injective
        simp [finAddAssocEquiv_castAdd_castAdd]
      simp [h1, h2, h3]
    · refine Fin.addCases (fun iy ↦ ?_) (fun iz ↦ ?_) iyz
      · have h1 :
            (finAddAssocEquiv X.size Y.size Z.size).symm
              (Fin.natAdd X.size (Fin.castAdd Z.size iy)) =
            Fin.castAdd Z.size (Fin.natAdd X.size iy) := by
          apply (finAddAssocEquiv X.size Y.size Z.size).injective
          simp [finAddAssocEquiv_castAdd_natAdd]
        have h2 :
            (finAddAssocEquiv Z.size X.size Y.size).symm
              (Fin.natAdd Z.size (Fin.natAdd X.size iy)) =
            Fin.natAdd (Z.size + X.size) iy := by
          apply (finAddAssocEquiv Z.size X.size Y.size).injective
          simp [finAddAssocEquiv_natAdd]
        have h3 :
            (finAddAssocEquiv X.size Z.size Y.size).symm
              (Fin.natAdd X.size (Fin.natAdd Z.size iy)) =
            Fin.natAdd (X.size + Z.size) iy := by
          apply (finAddAssocEquiv X.size Z.size Y.size).injective
          simp [finAddAssocEquiv_natAdd]
        simp [h1, h2, h3, Nat.add_comm]
      · have h1 :
            (finAddAssocEquiv X.size Y.size Z.size).symm
              (Fin.natAdd X.size (Fin.natAdd Y.size iz)) =
            Fin.natAdd (X.size + Y.size) iz := by
          apply (finAddAssocEquiv X.size Y.size Z.size).injective
          simp [finAddAssocEquiv_natAdd]
        have h2 :
            (finAddAssocEquiv Z.size X.size Y.size).symm (Fin.castAdd (X.size + Y.size) iz) =
            Fin.castAdd Y.size (Fin.castAdd X.size iz) := by
          apply (finAddAssocEquiv Z.size X.size Y.size).injective
          simp [finAddAssocEquiv_castAdd_castAdd]
        have h3 :
            (finAddAssocEquiv X.size Z.size Y.size).symm
              (Fin.natAdd X.size (Fin.castAdd Y.size iz)) =
            Fin.castAdd Y.size (Fin.natAdd X.size iz) := by
          apply (finAddAssocEquiv X.size Z.size Y.size).injective
          simp [finAddAssocEquiv_castAdd_natAdd]
        simp [h1, h2, h3]

instance instSymmetricCategoryMatPlus : SymmetricCategory MatPlus where
  symmetry X Y := by
    ext : 1
    change reindexMatrix (finAddCommBlockEquiv X.size Y.size) *
        reindexMatrix (finAddCommBlockEquiv Y.size X.size) = (1 : Matrix _ _ ℂ)
    rw [reindexMatrix_comp, ← finAddCommBlockEquiv_symm Y.size X.size,
      Equiv.symm_trans_self, reindexMatrix_refl]

@[simp]
theorem matPlus_braiding_hom_toMatrix (a b : MatPlus) :
    (β_ a b).hom.toMatrix = reindexMatrix (finAddCommBlockEquiv a.size b.size) := by
  rfl

/-! ### Entrywise Squared Norm and Doubly Stochastic Matrices -/

/-- Entrywise squared norm matrix $\lVert A \rVert^2$ with entries `‖A i j‖ ^ 2`. -/
noncomputable def entryNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ‖A i j‖ ^ 2

@[simp]
theorem entryNormSq_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (j : Fin k) :
    entryNormSq A i j = ‖A i j‖ ^ 2 := by
  rfl

/-- A square real matrix is *doubly stochastic* if all entries are nonnegative and every row
and every column sums to `1`. -/
def IsDoublyStochastic {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

theorem IsDoublyStochastic.nonneg {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (h : IsDoublyStochastic P) (i j : Fin m) : 0 ≤ P i j :=
  h.1 i j

theorem IsDoublyStochastic.sum_row {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (h : IsDoublyStochastic P) (i : Fin m) : ∑ j, P i j = 1 :=
  h.2.1 i

theorem IsDoublyStochastic.sum_col {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (h : IsDoublyStochastic P) (j : Fin m) : ∑ i, P i j = 1 :=
  h.2.2 j

/-- For any complex unitary matrix `U`, the entrywise squared-norm matrix `entryNormSq U` is
doubly stochastic (nonnegative entries with all row and column sums equal to `1`). -/
theorem entryNormSq_isDoublyStochastic {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    IsDoublyStochastic (entryNormSq U) := by
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨fun i j ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hdiag := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ Complex.reAddGroupHom (M i i)) h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      map_sum] at hdiag
    have hre1 : Complex.reAddGroupHom (1 : ℂ) = 1 := rfl
    rw [hre1] at hdiag
    rw [← hdiag]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ‖U i x‖ ^ 2 = (U i x * star (U i x)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · have hdiag := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ Complex.reAddGroupHom (M j j)) h2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      map_sum] at hdiag
    have hre1 : Complex.reAddGroupHom (1 : ℂ) = 1 := rfl
    rw [hre1] at hdiag
    rw [← hdiag]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ‖U x j‖ ^ 2 = (star (U x j) * U x j).re
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

end Papers.arxiv_2204_12985
