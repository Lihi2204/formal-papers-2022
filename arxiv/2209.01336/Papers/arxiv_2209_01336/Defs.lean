module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu
   Sun, "Graph Fourier transforms on directed product graphs", arXiv:2209.01336 (v2),
   https://arxiv.org/abs/2209.01336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Combinatorics.Digraph.BoxProduct
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Definitions for Directed Product Graph Fourier Transforms

Core definitions and basic API for graph Fourier transforms on Cartesian products of directed
graphs, following Sections 2 and 3 of Cheng, Chen, Lee, and Sun (`arXiv:2209.01336v2`).

## Main declarations

* `inLaplacian`, `digraphInLaplacian`, `adjMatrix_boxProd`, `outLaplacian_kroneckerSum`,
  `inLaplacian_kroneckerSum`, `digraphInLaplacian_boxProd`: adjacency and (in-degree) Laplacian
  matrices on directed graphs and their Cartesian box products.
* `l2Norm`: Euclidean $\ell_2$-norm on `W → ℝ` via `EuclideanSpace ℝ W`.
* `MatrixSVD`, `MatrixSVD.IsOrthoSVD`, `MatrixSVD.IsAscSVD`, `exists_isAscSVD`,
  `MatrixSVD.IsAscSVD.s_zero_eq_zero_of_mulVec_one`: orthogonal singular value decompositions
  with singular values in nondecreasing order.
* `svdGFT`, `svdInvGFT`, `gftBox`, `invGftBox`, `lowFreqBox`: the joint graph Fourier transform
  $\mathcal{F}_\square$, inverse $\mathcal{F}_\square^{-1}$, and low-frequency bandlimiting
  component $\mathbf{x}_{M,\square}$ (Definition , Theorem
  ).
* `gftKron`, `invGftKron`, `kronFreqSortEquiv`, `kronFreqSum`, `kronLowFreqSet`, `lowFreqKron`,
  `algGftKron`, `algInvGftKron`: the separable Kronecker-product GFT $\mathcal{F}_\otimes$,
  inverse $\mathcal{F}_\otimes^{-1}$, frequency sorting $\mu_k$, index set $\mathcal{S}_M$,
  low-frequency component $\mathbf{x}_{M,\otimes}$, and directional Algorithms
   and
  (Definition , Theorem ).

## Source correspondence

Formalizes the setup, Definitions  and , and Algorithms
 and  of `arXiv:2209.01336v2`.

## Formalization notes

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2209_01336

open scoped Kronecker Matrix

/-! ### 1. Directed Graph Adjacency, In-Degree Laplacians, and Box Products -/

section Laplacians

/-- The column-sum (in-weight) Laplacian `Matrix.diagonal A.inWeight - A` of a square matrix
`A : Matrix V V R`. -/
def inLaplacian {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) : Matrix V V R :=
  Matrix.diagonal A.inWeight - A

/-- Definitional expansion of `inLaplacian`. -/
theorem inLaplacian_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) :
    inLaplacian A = Matrix.diagonal A.inWeight - A := by
  unfold inLaplacian
  rfl

/-- Entrywise evaluation of `inLaplacian`. -/
@[simp, grind =]
theorem inLaplacian_apply {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) (i j : V) :
    inLaplacian A i j = (if i = j then A.inWeight i else 0) - A i j := by
  simp [inLaplacian_def, Matrix.diagonal_apply]

/-- Relation between `inLaplacian` and `Matrix.outLaplacian` via transposition. -/
theorem inLaplacian_eq_transpose_outLaplacian {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] (A : Matrix V V R) :
    inLaplacian A = (Aᵀ.outLaplacian)ᵀ := by
  ext i j
  by_cases hij : i = j
  · simp [inLaplacian_apply, Matrix.outLaplacian_apply, hij]
  · simp [inLaplacian_apply, Matrix.outLaplacian_apply, hij, Ne.symm hij]

/-- Relation between `Aᵀ.outLaplacian` and `(inLaplacian A)ᵀ` via transposition. -/
theorem outLaplacian_transpose_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] (A : Matrix V V R) :
    Aᵀ.outLaplacian = (inLaplacian A)ᵀ := by
  rw [inLaplacian_eq_transpose_outLaplacian, Matrix.transpose_transpose]

/-- Left multiplication of `inLaplacian A` by the all-ones vector vanishes over any ring. -/
@[simp]
theorem vecMul_one_inLaplacian {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (A : Matrix V V R) :
    (fun _ : V ↦ (1 : R)) ᵥ* inLaplacian A = 0 := by
  ext j
  simp [Matrix.vecMul, dotProduct, inLaplacian_apply, Matrix.inWeight_def]

/-- `inLaplacian A` is symmetric if and only if `A` is symmetric. -/
@[simp]
theorem isSymm_inLaplacian_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) :
    (inLaplacian A).IsSymm ↔ A.IsSymm := by
  rw [inLaplacian_eq_transpose_outLaplacian, Matrix.IsSymm, Matrix.transpose_transpose]
  constructor
  · intro h
    have ht : (Aᵀ.outLaplacian).IsSymm := h.symm
    rw [Matrix.isSymm_outLaplacian_iff] at ht
    simpa [Matrix.IsSymm] using congrArg Matrix.transpose ht
  · intro h
    have ht : (Aᵀ.outLaplacian).IsSymm := by
      rw [Matrix.isSymm_outLaplacian_iff]
      exact congrArg Matrix.transpose h
    exact ht.symm

/-- The in-degree Laplacian `(D.reverse.adjMatrix ℝ).outLaplacian` of a finite digraph `D`, whose
diagonal entry at `i` is the in-degree of `i`, whose `(i, j)` off-diagonal entry is `-1` for an
arc `j → i`, and whose right kernel contains the all-ones vector. -/
noncomputable def digraphInLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : Matrix V V ℝ :=
  (D.reverse.adjMatrix ℝ).outLaplacian

/-- Definitional expansion of `digraphInLaplacian`. -/
theorem digraphInLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    digraphInLaplacian D = (D.reverse.adjMatrix ℝ).outLaplacian := by
  unfold digraphInLaplacian
  rfl

/-- Diagonal-minus-adjacency form `Matrix.diagonal (D.inDegree ·) - D.reverse.adjMatrix ℝ`
of `digraphInLaplacian D`. -/
theorem digraphInLaplacian_eq_diagonal_sub {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    digraphInLaplacian D =
      Matrix.diagonal (fun i ↦ (D.inDegree i : ℝ)) - D.reverse.adjMatrix ℝ := by
  rw [digraphInLaplacian_def, Matrix.outLaplacian_def]
  have hw : (D.reverse.adjMatrix ℝ).outWeight = fun i ↦ (D.inDegree i : ℝ) := by
    ext i
    rw [Matrix.outWeight_def, Digraph.sum_adjMatrix_row D.reverse ℝ i, Digraph.outDegree_reverse]
  rw [hw]

/-- Entrywise evaluation of `digraphInLaplacian`. -/
@[simp, grind =]
theorem digraphInLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    digraphInLaplacian D i j =
      (if i = j then (D.inDegree i : ℝ) else 0) - if D.Adj j i then 1 else 0 := by
  rw [digraphInLaplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  have hsum : ∑ k : V, D.reverse.adjMatrix ℝ i k = (D.inDegree i : ℝ) := by
    rw [Digraph.sum_adjMatrix_row D.reverse ℝ i, Digraph.outDegree_reverse]
  let _ : DecidableRel D.reverse.Adj := fun a b ↦ inferInstanceAs (Decidable (D.Adj b a))
  rw [hsum, Digraph.adjMatrix_apply]
  simp [Digraph.reverse_adj]

/-- Deleting self-loops does not change the in-degree Laplacian `digraphInLaplacian D`. -/
@[simp]
theorem digraphInLaplacian_loopless {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    digraphInLaplacian D.loopless = digraphInLaplacian D := by
  classical
  ext i j
  rw [digraphInLaplacian_apply, digraphInLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag_eq : (if D.loopless.Adj i i then (1 : ℝ) else 0) = 0 := by
      simp [Digraph.loopless_adj]
    simp only [↓reduceIte, hdiag_eq]
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    let s := Finset.univ.filter fun u : V ↦ D.Adj u i
    let sl := Finset.univ.filter fun u : V ↦ D.loopless.Adj u i
    have hsl : sl = s.erase i := by
      ext u
      simp only [sl, s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Digraph.loopless_adj]
      tauto
    by_cases hii : D.Adj i i
    · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hii⟩
      have hcard : sl.card + 1 = s.card := by
        rw [hsl]
        exact Finset.card_erase_add_one his
      have hcardR : (sl.card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hcard
      simp only [hii, ↓reduceIte]
      linarith
    · have his : i ∉ s := fun h ↦ hii (Finset.mem_filter.mp h).2
      have hcard : sl.card = s.card := by
        rw [hsl, Finset.erase_eq_of_notMem his]
      have hcardR : (sl.card : ℝ) = (s.card : ℝ) := by exact_mod_cast hcard
      simp only [hii, ↓reduceIte]
      change (sl.card : ℝ) - 0 = (s.card : ℝ) - 0
      rw [hcardR]
  · simp [hij, Digraph.loopless_adj, Ne.symm hij]

/-- The all-ones vector lies in the right kernel of `digraphInLaplacian D`. -/
@[simp]
theorem digraphInLaplacian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    digraphInLaplacian D *ᵥ (1 : V → ℝ) = 0 :=
  (D.reverse.adjMatrix ℝ).outLaplacian_mulVec_const 1

/-- `digraphInLaplacian D` is symmetric if and only if `D` is symmetric. -/
@[simp]
theorem isSymm_digraphInLaplacian_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    (digraphInLaplacian D).IsSymm ↔ D.IsSymmetric := by
  rw [digraphInLaplacian_def, Matrix.isSymm_outLaplacian_iff]
  constructor
  · intro h u v huv
    have hvu : (D.reverse.adjMatrix ℝ) u v = (D.reverse.adjMatrix ℝ) v u := h.apply v u
    classical
    simp only [Digraph.adjMatrix_apply, Digraph.reverse_adj] at hvu
    by_contra hnu
    simp [huv, hnu] at hvu
  · intro h
    ext u v
    classical
    simp only [Matrix.transpose_apply, Digraph.adjMatrix_apply, Digraph.reverse_adj]
    by_cases huv : D.Adj u v
    · have hvu : D.Adj v u := h huv
      simp [huv, hvu]
    · have hvu : ¬ D.Adj v u := fun h' ↦ huv (h h')
      simp [huv, hvu]

/-- For a simple graph `G`, `digraphInLaplacian G.toDigraph` coincides with `G.lapMatrix ℝ`. -/
@[simp]
theorem digraphInLaplacian_toDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    digraphInLaplacian G.toDigraph = G.lapMatrix ℝ := by
  classical
  ext i j
  rw [digraphInLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hdeg : G.toDigraph.inDegree i = G.degree i := by
    rw [Digraph.inDegree_eq_card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext k
    simp [G.adj_comm]
  simp [hdeg, G.adj_comm]

/-- Adjacency matrix of the Cartesian box product `D₁.boxProd D₂` as the Kronecker sum
`D₁.adjMatrix R ⊗ₖ 1 + 1 ⊗ₖ D₂.adjMatrix R` whenever at least one factor is loopless. -/
theorem adjMatrix_boxProd {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Semiring R]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) :
    (D₁.boxProd D₂).adjMatrix R = Matrix.kroneckerSum (D₁.adjMatrix R) (D₂.adjMatrix R) := by
  classical
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Digraph.adjMatrix_apply, Digraph.boxProd_adj, Matrix.kroneckerSum_apply]
  by_cases he₁ : u₁ = v₁ <;> by_cases he₂ : u₂ = v₂
  · subst he₁ he₂
    by_cases h₁ : D₁.Adj u₁ u₁ <;> by_cases h₂ : D₂.Adj u₂ u₂
    · exact (hloop.elim (fun h ↦ h.not_adj_self u₁ h₁) (fun h ↦ h.not_adj_self u₂ h₂)).elim
    all_goals simp [h₁, h₂]
  all_goals simp [he₁, he₂]

/-- Adjacency matrix of `(D₁.boxProd D₂).reverse` as the Kronecker sum of the reversed factor
adjacency matrices whenever at least one factor is loopless. -/
theorem reverse_adjMatrix_boxProd {V₁ V₂ R : Type*} [DecidableEq V₁] [DecidableEq V₂] [Semiring R]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) :
    (D₁.boxProd D₂).reverse.adjMatrix R =
      Matrix.kroneckerSum (D₁.reverse.adjMatrix R) (D₂.reverse.adjMatrix R) := by
  have hrev : D₁.reverse.IsLoopless ∨ D₂.reverse.IsLoopless := by
    simpa [Digraph.isLoopless_reverse_iff] using hloop
  rw [Digraph.reverse_boxProd, adjMatrix_boxProd hrev]

/-- The out-Laplacian commutes with `Matrix.kroneckerSum`. -/
theorem outLaplacian_kroneckerSum {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) :
    (Matrix.kroneckerSum A₁ A₂).outLaplacian =
      Matrix.kroneckerSum A₁.outLaplacian A₂.outLaplacian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.outLaplacian_apply, Matrix.kroneckerSum_apply, Matrix.outWeight_def,
    Fintype.sum_prod_type, Prod.mk.injEq]
  have hs₁ : ∑ x : V₁, ∑ y : V₂, (if i₂ = y then A₁ i₁ x else 0) = ∑ x : V₁, A₁ i₁ x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have hs₂ : ∑ x : V₁, ∑ y : V₂, (if i₁ = x then A₂ i₂ y else 0) = ∑ y : V₂, A₂ i₂ y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  simp only [Finset.sum_add_distrib, hs₁, hs₂]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]; ring

/-- The in-Laplacian commutes with `Matrix.kroneckerSum`. -/
theorem inLaplacian_kroneckerSum {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) :
    inLaplacian (Matrix.kroneckerSum A₁ A₂) =
      Matrix.kroneckerSum (inLaplacian A₁) (inLaplacian A₂) := by
  rw [inLaplacian_eq_transpose_outLaplacian, Matrix.transpose_kroneckerSum,
    outLaplacian_kroneckerSum, Matrix.transpose_kroneckerSum,
    ← inLaplacian_eq_transpose_outLaplacian, ← inLaplacian_eq_transpose_outLaplacian]

/-- `(Matrix.kroneckerSum A₁ A₂)ᵀ.outLaplacian` equals
`Matrix.kroneckerSum A₁ᵀ.outLaplacian A₂ᵀ.outLaplacian`. -/
theorem outLaplacian_transpose_kroneckerSum {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R]
    (A₁ : Matrix V₁ V₁ R) (A₂ : Matrix V₂ V₂ R) :
    (Matrix.kroneckerSum A₁ A₂)ᵀ.outLaplacian =
      Matrix.kroneckerSum A₁ᵀ.outLaplacian A₂ᵀ.outLaplacian := by
  rw [Matrix.transpose_kroneckerSum, outLaplacian_kroneckerSum]

/-- The in-degree Laplacian of `D₁.boxProd D₂` equals the Kronecker sum of the factor
in-degree Laplacians for arbitrary finite digraphs `D₁` and `D₂`. -/
theorem digraphInLaplacian_boxProd_uncond {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    digraphInLaplacian (D₁.boxProd D₂) =
      Matrix.kroneckerSum (digraphInLaplacian D₁) (digraphInLaplacian D₂) := by
  classical
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  rw [digraphInLaplacian_apply, Matrix.kroneckerSum_apply, digraphInLaplacian_apply,
    digraphInLaplacian_apply]
  simp only [Digraph.boxProd_adj]
  by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂
  · subst h₁ h₂
    simp only [↓reduceIte]
    let f₁ : V₁ ↪ V₁ × V₂ := ⟨fun x ↦ (x, u₂), fun a b h ↦ (Prod.mk.inj h).1⟩
    let f₂ : V₂ ↪ V₁ × V₂ := ⟨fun y ↦ (u₁, y), fun a b h ↦ (Prod.mk.inj h).2⟩
    let s₁ : Finset (V₁ × V₂) :=
      (Finset.univ.filter fun x : V₁ ↦ D₁.Adj x u₁).map f₁
    let s₂ : Finset (V₁ × V₂) :=
      (Finset.univ.filter fun y : V₂ ↦ D₂.Adj y u₂).map f₂
    have hS : Finset.univ.filter (fun p : V₁ × V₂ ↦
        (D₁.Adj p.1 u₁ ∧ p.2 = u₂) ∨ (p.1 = u₁ ∧ D₂.Adj p.2 u₂)) = s₁ ∪ s₂ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, s₁, s₂, f₁, f₂]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      · rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨rfl, hy⟩
    have hInter_eq : s₁ ∩ s₂ =
        if D₁.Adj u₁ u₁ ∧ D₂.Adj u₂ u₂ then {(u₁, u₂)} else ∅ := by
      split_ifs with ha
      · ext ⟨a, b⟩
        simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Prod.mk.injEq, s₁, s₂, f₁, f₂]
        constructor
        · rintro ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩
          rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hy with ⟨hxa, _⟩
          exact ⟨hxa.symm, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨a, ha.1, rfl⟩, ⟨b, ha.2, rfl⟩⟩
      · ext ⟨a, b⟩
        simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, s₁, s₂, f₁, f₂]
        rintro ⟨x, h1, hx⟩ ⟨y, h2, hy⟩
        rcases Prod.mk.inj (hx.trans hy.symm) with ⟨rfl, rfl⟩
        exact ha ⟨h1, h2⟩
    have hInter : (s₁ ∩ s₂).card = if D₁.Adj u₁ u₁ ∧ D₂.Adj u₂ u₂ then 1 else 0 := by
      rw [hInter_eq]
      split_ifs <;> simp
    have hdeg1 : D₁.inDegree u₁ = s₁.card := by
      rw [Digraph.inDegree_eq_card_filter, Finset.card_map]
    have hdeg2 : D₂.inDegree u₂ = s₂.card := by
      rw [Digraph.inDegree_eq_card_filter, Finset.card_map]
    have hdegBox : (D₁.boxProd D₂).inDegree (u₁, u₂) = (s₁ ∪ s₂).card := by
      rw [Digraph.inDegree_eq_card_filter]
      simp [Digraph.boxProd_adj, ← hS]
    have hcard := Finset.card_union_add_card_inter s₁ s₂
    rw [← hdegBox, ← hdeg1, ← hdeg2, hInter] at hcard
    have hcardR : ((D₁.boxProd D₂).inDegree (u₁, u₂) : ℝ) +
        (if D₁.Adj u₁ u₁ ∧ D₂.Adj u₂ u₂ then (1 : ℝ) else 0) =
        (D₁.inDegree u₁ : ℝ) + (D₂.inDegree u₂ : ℝ) := by
      exact_mod_cast hcard
    by_cases ha₁ : D₁.Adj u₁ u₁ <;> by_cases ha₂ : D₂.Adj u₂ u₂ <;>
      simp [ha₁, ha₂] at hcardR ⊢ <;> linarith
  · subst h₁
    simp [h₂, Ne.symm h₂]
  · subst h₂
    simp [h₁, Ne.symm h₁]
  · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

/-- The in-degree Laplacian of `D₁.boxProd D₂` equals the Kronecker sum of the factor
in-degree Laplacians for arbitrary finite digraphs `D₁` and `D₂`. -/
theorem digraphInLaplacian_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} :
    digraphInLaplacian (D₁.boxProd D₂) =
      Matrix.kroneckerSum (digraphInLaplacian D₁) (digraphInLaplacian D₂) :=
  digraphInLaplacian_boxProd_uncond D₁ D₂

end Laplacians

/-! ### 2. Euclidean $\ell_2$-Norm and Orthogonal Isometry Lemmas -/

section L2Norm

/-- The Euclidean $\ell_2$-norm of a real-valued function `x : W → ℝ`, defined via
`EuclideanSpace ℝ W`. -/
noncomputable def l2Norm {W : Type*} [Fintype W] (x : W → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional expansion of `l2Norm`. -/
theorem l2Norm_def {W : Type*} [Fintype W] (x : W → ℝ) :
    l2Norm x = ‖WithLp.toLp 2 x‖ := by
  unfold l2Norm
  rfl

/-- Explicit sum-of-squares formula for `l2Norm`. -/
theorem l2Norm_eq_sqrt_sum_sq {W : Type*} [Fintype W] (x : W → ℝ) :
    l2Norm x = Real.sqrt (∑ w : W, x w ^ 2) := by
  rw [l2Norm_def, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm equals the sum of squared coordinates (and `x ⬝ᵥ x`). -/
theorem l2Norm_sq {W : Type*} [Fintype W] (x : W → ℝ) :
    l2Norm x ^ 2 = ∑ w : W, x w ^ 2 := by
  rw [l2Norm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Squared Euclidean norm equals the dot product `x ⬝ᵥ x`. -/
theorem l2Norm_sq_eq_dotProduct {W : Type*} [Fintype W] (x : W → ℝ) :
    l2Norm x ^ 2 = x ⬝ᵥ x := by
  rw [l2Norm_sq, dotProduct]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {W : Type*} [Fintype W] (x : W → ℝ) : 0 ≤ l2Norm x :=
  norm_nonneg _

/-- `l2Norm 0 = 0`. -/
@[simp]
theorem l2Norm_zero {W : Type*} [Fintype W] : l2Norm (0 : W → ℝ) = 0 := by
  simp [l2Norm_def]

/-- `l2Norm (-x) = l2Norm x`. -/
@[simp]
theorem l2Norm_neg {W : Type*} [Fintype W] (x : W → ℝ) : l2Norm (-x) = l2Norm x := by
  simp [l2Norm_def]

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {W : Type*} [Fintype W] (x y : W → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Scalar homogeneity for `l2Norm`. -/
theorem l2Norm_smul {W : Type*} [Fintype W] (c : ℝ) (x : W → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  simpa [l2Norm_def, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 x)

/-- Parallelogram law for `l2Norm`. -/
theorem l2Norm_add_sq_add_sub_sq {W : Type*} [Fintype W] (x y : W → ℝ) :
    l2Norm (x + y) ^ 2 + l2Norm (x - y) ^ 2 = 2 * (l2Norm x ^ 2 + l2Norm y ^ 2) := by
  simpa [l2Norm_def] using parallelogram_law_with_norm ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Orthonormal matrices preserve `l2Norm` under left multiplication (`Q *ᵥ z`). -/
theorem l2Norm_mulVec_of_transpose_mul {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    {Q : Matrix W ι ℝ} (hQ : Qᵀ * Q = 1) (z : ι → ℝ) :
    l2Norm (Q *ᵥ z) = l2Norm z := by
  have hsq : l2Norm (Q *ᵥ z) ^ 2 = l2Norm z ^ 2 := by
    rw [l2Norm_sq_eq_dotProduct, l2Norm_sq_eq_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _)).mp hsq

/-- Orthogonal matrices preserve `l2Norm` under transpose multiplication (`Qᵀ *ᵥ x`). -/
theorem l2Norm_transpose_mulVec_of_mul_transpose {W ι : Type*} [Fintype W] [Fintype ι]
    [DecidableEq W] {Q : Matrix W ι ℝ} (hQ : Q * Qᵀ = 1) (x : W → ℝ) :
    l2Norm (Qᵀ *ᵥ x) = l2Norm x := by
  apply l2Norm_mulVec_of_transpose_mul
  simpa only [Matrix.transpose_transpose] using hQ

/-- `l2Norm` of a sum of two subvectors over `ι ⊕ ι` equals `√(‖z₁‖₂² + ‖z₂‖₂²)`. -/
theorem l2Norm_sumElim {ι : Type*} [Fintype ι] (z₁ z₂ : ι → ℝ) :
    l2Norm (Sum.elim z₁ z₂) = Real.sqrt (l2Norm z₁ ^ 2 + l2Norm z₂ ^ 2) := by
  rw [l2Norm_eq_sqrt_sum_sq, Fintype.sum_sum_type, l2Norm_sq, l2Norm_sq]
  simp [Sum.elim]

/-- `l2Norm` of the concatenation `Fin.append z₁ z₂ : Fin (m + n) → ℝ` equals
`√(‖z₁‖₂² + ‖z₂‖₂²)`. -/
theorem l2Norm_finAppend {m n : ℕ} (z₁ : Fin m → ℝ) (z₂ : Fin n → ℝ) :
    l2Norm (Fin.append z₁ z₂) = Real.sqrt (l2Norm z₁ ^ 2 + l2Norm z₂ ^ 2) := by
  rw [l2Norm_eq_sqrt_sum_sq, Fin.sum_univ_add, l2Norm_sq, l2Norm_sq]
  simp

/-- Action of a rank-one outer product `Matrix.vecMulVec u v` on a vector `x`. -/
theorem vecMulVec_mulVec_eq {W : Type*} [Fintype W] (u v x : W → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Linear combination of columns of `Q` over `S` as `Q *ᵥ (fun k ↦ if k ∈ S then c k else 0)`. -/
theorem sum_col_smul_eq_mulVec_ite {W ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix W ι ℝ) (S : Finset ι) (c : ι → ℝ) :
    (∑ k ∈ S, c k • (fun w ↦ Q w k)) = Q *ᵥ (fun k ↦ if k ∈ S then c k else 0) := by
  ext w
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  have hsub : ∀ k : ι,
      Q w k * (if k ∈ S then c k else 0) = if k ∈ S then c k * Q w k else 0 := by
    intro k
    split_ifs <;> ring
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [hsub]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Pythagorean identity for a subset linear combination of orthonormal columns of `Q`. -/
theorem l2Norm_sum_col_smul_sq {W ι : Type*} [Fintype W] [Finite ι] [DecidableEq ι]
    {Q : Matrix W ι ℝ} (hQ : Qᵀ * Q = 1) (S : Finset ι) (c : ι → ℝ) :
    l2Norm (∑ k ∈ S, c k • (fun w ↦ Q w k)) ^ 2 = ∑ k ∈ S, c k ^ 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [sum_col_smul_eq_mulVec_ite, l2Norm_mulVec_of_transpose_mul hQ, l2Norm_sq]
  have hite : ∀ k : ι, (if k ∈ S then c k else 0) ^ 2 = if k ∈ S then c k ^ 2 else 0 := by
    intro k
    by_cases hk : k ∈ S <;> simp [hk]
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]

end L2Norm

/-! ### 3. Real Matrix SVDs in Nondecreasing Frequency Order -/

section MatrixSVD

/-- A square-orthogonal singular value decomposition bundle `U, s, V` for matrices `V × V` with
singular-value index type `ι`. -/
@[ext]
structure MatrixSVD (V ι : Type*) where
  /-- Matrix of left singular vectors, of size `V × ι`. -/
  U : Matrix V ι ℝ
  /-- Vector of singular values indexed by `ι`. -/
  s : ι → ℝ
  /-- Matrix of right singular vectors, of size `V × ι`. -/
  V : Matrix V ι ℝ

/-- Reconstructed matrix `D.U * Matrix.diagonal D.s * D.Vᵀ`. -/
def MatrixSVD.eval {V ι : Type*} [Fintype ι] [DecidableEq ι] (D : MatrixSVD V ι) :
    Matrix V V ℝ :=
  D.U * Matrix.diagonal D.s * D.Vᵀ

/-- Definitional expansion of `MatrixSVD.eval`. -/
theorem MatrixSVD.eval_def {V ι : Type*} [Fintype ι] [DecidableEq ι] (D : MatrixSVD V ι) :
    D.eval = D.U * Matrix.diagonal D.s * D.Vᵀ := by
  unfold MatrixSVD.eval
  rfl

/-- Entrywise evaluation of `MatrixSVD.eval`. -/
@[simp, grind =]
theorem MatrixSVD.eval_apply {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : MatrixSVD V ι) (i j : V) :
    D.eval i j = ∑ k : ι, D.U i k * D.s k * D.V j k := by
  rw [MatrixSVD.eval_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Predicate asserting that `D : MatrixSVD V ι` is a full orthogonal SVD of `L` with
nonnegative singular values `D.s`. -/
def MatrixSVD.IsOrthoSVD {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (D : MatrixSVD V ι) (L : Matrix V V ℝ) : Prop :=
  D.Uᵀ * D.U = 1 ∧ D.U * D.Uᵀ = 1 ∧
    D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1 ∧
    (∀ k, 0 ≤ D.s k) ∧ L = D.eval

/-- Definitional expansion of `MatrixSVD.IsOrthoSVD`. -/
theorem MatrixSVD.isOrthoSVD_def {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (D : MatrixSVD V ι) (L : Matrix V V ℝ) :
    D.IsOrthoSVD L ↔
      D.Uᵀ * D.U = 1 ∧ D.U * D.Uᵀ = 1 ∧
        D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1 ∧
        (∀ k, 0 ≤ D.s k) ∧ L = D.eval := by
  unfold MatrixSVD.IsOrthoSVD
  rfl

/-- Predicate asserting that `D : MatrixSVD V ι` is an orthogonal SVD of `L` with singular values
arranged in nondecreasing order (`Monotone D.s`). -/
def MatrixSVD.IsAscSVD {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] (D : MatrixSVD V ι) (L : Matrix V V ℝ) : Prop :=
  D.IsOrthoSVD L ∧ Monotone D.s

/-- Definitional expansion of `MatrixSVD.IsAscSVD`. -/
theorem MatrixSVD.isAscSVD_def {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] (D : MatrixSVD V ι) (L : Matrix V V ℝ) :
    D.IsAscSVD L ↔ D.IsOrthoSVD L ∧ Monotone D.s := by
  unfold MatrixSVD.IsAscSVD
  rfl

/-- View `D : MatrixSVD (Fin N) (Fin r)` as a canonical `Matrix.CompactSVD N N r` from
`PaperLib.Analysis.Matrix.CompactSVD`. -/
def MatrixSVD.toCompactSVD {N r : ℕ} (D : MatrixSVD (Fin N) (Fin r)) :
    Matrix.CompactSVD N N r :=
  ⟨D.U, D.s, D.V⟩

/-- Definitional expansion of `MatrixSVD.toCompactSVD`. -/
theorem MatrixSVD.toCompactSVD_def {N r : ℕ} (D : MatrixSVD (Fin N) (Fin r)) :
    D.toCompactSVD = ⟨D.U, D.s, D.V⟩ := by
  unfold MatrixSVD.toCompactSVD
  rfl

/-- Construct `MatrixSVD (Fin N) (Fin r)` from a canonical `Matrix.CompactSVD N N r`. -/
def MatrixSVD.ofCompactSVD {N r : ℕ} (D : Matrix.CompactSVD N N r) :
    MatrixSVD (Fin N) (Fin r) :=
  ⟨D.U, D.s, D.V⟩

/-- Definitional expansion of `MatrixSVD.ofCompactSVD`. -/
theorem MatrixSVD.ofCompactSVD_def {N r : ℕ} (D : Matrix.CompactSVD N N r) :
    MatrixSVD.ofCompactSVD D = ⟨D.U, D.s, D.V⟩ := by
  unfold MatrixSVD.ofCompactSVD
  rfl

/-- `MatrixSVD.toCompactSVD` preserves `eval`. -/
@[simp]
theorem MatrixSVD.toCompactSVD_eval {N r : ℕ} (D : MatrixSVD (Fin N) (Fin r)) :
    D.toCompactSVD.eval = D.eval := by
  rw [MatrixSVD.toCompactSVD_def, Matrix.CompactSVD.eval_def, MatrixSVD.eval_def]

/-- Equivalence between `MatrixSVD.IsOrthoSVD` and `Matrix.CompactSVD.IsCompactSVD` plus
row-orthonormality on `Fin N`. -/
theorem MatrixSVD.isOrthoSVD_iff_compactSVD {N : ℕ} (D : MatrixSVD (Fin N) (Fin N))
    (L : Matrix (Fin N) (Fin N) ℝ) :
    D.IsOrthoSVD L ↔ D.toCompactSVD.IsCompactSVD L ∧ D.U * D.Uᵀ = 1 ∧ D.V * D.Vᵀ = 1 := by
  rw [MatrixSVD.isOrthoSVD_def, Matrix.CompactSVD.isCompactSVD_iff,
    MatrixSVD.toCompactSVD_def, MatrixSVD.eval_def, Matrix.CompactSVD.eval_def]
  tauto

/-- Reindex a `MatrixSVD V ι` along bijections `eV : V ≃ W` and `eι : ι ≃ ι'`. -/
def MatrixSVD.reindex {V W ι ι' : Type*} (eV : V ≃ W) (eι : ι ≃ ι') (D : MatrixSVD V ι) :
    MatrixSVD W ι' :=
  ⟨D.U.submatrix eV.symm eι.symm, D.s ∘ eι.symm, D.V.submatrix eV.symm eι.symm⟩

/-- Definitional expansion of `MatrixSVD.reindex`. -/
theorem MatrixSVD.reindex_def {V W ι ι' : Type*} (eV : V ≃ W) (eι : ι ≃ ι')
    (D : MatrixSVD V ι) :
    D.reindex eV eι =
      ⟨D.U.submatrix eV.symm eι.symm, D.s ∘ eι.symm, D.V.submatrix eV.symm eι.symm⟩ := by
  unfold MatrixSVD.reindex
  rfl

private lemma submatrix_equiv_transpose_mul {V W ι ι' : Type*} [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq ι'] {Q : Matrix V ι ℝ} (hQ : Qᵀ * Q = 1)
    (eV : V ≃ W) (eι : ι ≃ ι') :
    (Q.submatrix eV.symm eι.symm)ᵀ * Q.submatrix eV.symm eι.symm = 1 := by
  ext a b
  have h := congrFun (congrFun hQ (eι.symm a)) (eι.symm b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    eι.symm.apply_eq_iff_eq] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply] using
    (Equiv.sum_comp eV.symm (fun v ↦ Q v (eι.symm a) * Q v (eι.symm b))).symm ▸ h

private lemma submatrix_equiv_mul_transpose {V W ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq V] [DecidableEq W] {Q : Matrix V ι ℝ} (hQ : Q * Qᵀ = 1)
    (eV : V ≃ W) (eι : ι ≃ ι') :
    Q.submatrix eV.symm eι.symm * (Q.submatrix eV.symm eι.symm)ᵀ = 1 := by
  ext u v
  have h := congrFun (congrFun hQ (eV.symm u)) (eV.symm v)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    eV.symm.apply_eq_iff_eq] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply] using
    (Equiv.sum_comp eι.symm (fun k ↦ Q (eV.symm u) k * Q (eV.symm v) k)).symm ▸ h

/-- Reindexing preserves `MatrixSVD.IsOrthoSVD`. -/
theorem MatrixSVD.IsOrthoSVD.reindex {V W ι ι' : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L)
    (eV : V ≃ W) (eι : ι ≃ ι') :
    (D.reindex eV eι).IsOrthoSVD (L.submatrix eV.symm eV.symm) := by
  rw [MatrixSVD.isOrthoSVD_def] at hD ⊢
  rcases hD with ⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩
  rw [MatrixSVD.reindex_def]
  refine ⟨submatrix_equiv_transpose_mul hUtU eV eι, submatrix_equiv_mul_transpose hUUt eV eι,
    submatrix_equiv_transpose_mul hVtV eV eι, submatrix_equiv_mul_transpose hVVt eV eι,
    fun k ↦ hs_nn (eι.symm k), ?_⟩
  ext u v
  have huv := congrFun (congrFun hL (eV.symm u)) (eV.symm v)
  simp only [Matrix.submatrix_apply, MatrixSVD.eval_apply, Function.comp_apply] at huv ⊢
  rw [huv]
  exact (Equiv.sum_comp eι.symm (fun k ↦ D.U (eV.symm u) k * D.s k * D.V (eV.symm v) k)).symm

/-- Reindexing along an order-preserving bijection `eι : ι ≃o ι'` preserves `MatrixSVD.IsAscSVD`.
-/
theorem MatrixSVD.IsAscSVD.reindex {V W ι ι' : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    [LinearOrder ι] [LinearOrder ι'] {D : MatrixSVD V ι} {L : Matrix V V ℝ}
    (hD : D.IsAscSVD L) (eV : V ≃ W) (eι : ι ≃o ι') :
    (D.reindex eV eι.toEquiv).IsAscSVD (L.submatrix eV.symm eV.symm) := by
  rw [MatrixSVD.isAscSVD_def] at hD ⊢
  refine ⟨hD.1.reindex eV eι.toEquiv, fun a b hab ↦ ?_⟩
  rw [MatrixSVD.reindex_def]
  exact hD.2 (eι.symm.monotone hab)

/-- Convert a canonical `Matrix.FullSVD N N` (whose singular values are antitone) into an
ascending `MatrixSVD (Fin N) (Fin N)` by reversing the singular-value order via `Fin.revPerm`. -/
def MatrixSVD.ofFullSVDRev {N : ℕ} (F : Matrix.FullSVD N N) : MatrixSVD (Fin N) (Fin N) :=
  ⟨F.U.submatrix id Fin.revPerm, fun k ↦ F.s (Fin.cast (min_self N).symm (Fin.revPerm k)),
    F.V.submatrix id Fin.revPerm⟩

/-- Definitional expansion of `MatrixSVD.ofFullSVDRev`. -/
theorem MatrixSVD.ofFullSVDRev_def {N : ℕ} (F : Matrix.FullSVD N N) :
    MatrixSVD.ofFullSVDRev F =
      ⟨F.U.submatrix id Fin.revPerm, fun k ↦ F.s (Fin.cast (min_self N).symm (Fin.revPerm k)),
        F.V.submatrix id Fin.revPerm⟩ := by
  unfold MatrixSVD.ofFullSVDRev
  rfl

/-- If `F : Matrix.FullSVD N N` satisfies `F.IsFullSVD L`, then `MatrixSVD.ofFullSVDRev F`
satisfies `IsAscSVD L`. -/
theorem MatrixSVD.isAscSVD_ofFullSVDRev {N : ℕ} {F : Matrix.FullSVD N N}
    {L : Matrix (Fin N) (Fin N) ℝ} (hF : F.IsFullSVD L) :
    (MatrixSVD.ofFullSVDRev F).IsAscSVD L := by
  rw [Matrix.FullSVD.isFullSVD_def] at hF
  rcases hF with ⟨hFU, hFV, hFs_nn, hFs_anti, hFL⟩
  let rev : Fin N ≃ Fin N := Fin.revPerm
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def, MatrixSVD.ofFullSVDRev_def]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hU' : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFU
    simpa [rev] using submatrix_equiv_transpose_mul hU' (Equiv.refl (Fin N)) rev
  · have hU : F.U * F.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hFU
    simpa [rev] using submatrix_equiv_mul_transpose hU (Equiv.refl (Fin N)) rev
  · have hV' : F.Vᵀ * F.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFV
    simpa [rev] using submatrix_equiv_transpose_mul hV' (Equiv.refl (Fin N)) rev
  · have hV : F.V * F.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hFV
    simpa [rev] using submatrix_equiv_mul_transpose hV (Equiv.refl (Fin N)) rev
  · exact fun k ↦ hFs_nn _
  · ext u v
    have huv := congrFun (congrFun hFL u) v
    rw [huv, Matrix.FullSVD.eval_def, Matrix.mul_apply, MatrixSVD.eval_apply]
    have hsum :
        ∑ b : Fin N, (F.U * F.sigmaMatrix) u b * F.Vᵀ b v =
          ∑ k : Fin N, F.U u k * F.s (Fin.cast (min_self N).symm k) * F.V v k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_eq_single k]
      · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte]
        have hcast : (⟨k.1, Nat.lt_min.2 ⟨k.2, k.2⟩⟩ : Fin (min N N)) =
            Fin.cast (min_self N).symm k := Fin.ext rfl
        rw [hcast]
      · intro a _ ha
        have hne : a.1 ≠ k.1 := fun h ↦ ha (Fin.ext h)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hsum]
    exact (Equiv.sum_comp rev
      (fun k ↦ F.U u k * F.s (Fin.cast (min_self N).symm k) * F.V v k)).symm
  · intro a b hab
    exact hFs_anti (Fin.rev_le_rev.mpr hab)

/-- Convert a `MatrixSVD (Fin N) (Fin N)` into a canonical `Matrix.FullSVD N N` by reversing
the singular-value order via `Fin.revPerm`. -/
def MatrixSVD.toFullSVDRev {N : ℕ} (D : MatrixSVD (Fin N) (Fin N)) : Matrix.FullSVD N N :=
  ⟨D.U.submatrix id Fin.revPerm, fun k ↦ D.s (Fin.revPerm (Fin.cast (min_self N) k)),
    D.V.submatrix id Fin.revPerm⟩

/-- Definitional expansion of `MatrixSVD.toFullSVDRev`. -/
theorem MatrixSVD.toFullSVDRev_def {N : ℕ} (D : MatrixSVD (Fin N) (Fin N)) :
    D.toFullSVDRev =
      ⟨D.U.submatrix id Fin.revPerm, fun k ↦ D.s (Fin.revPerm (Fin.cast (min_self N) k)),
        D.V.submatrix id Fin.revPerm⟩ := by
  unfold MatrixSVD.toFullSVDRev
  rfl

/-- Equivalence between `MatrixSVD.IsAscSVD` and `Matrix.FullSVD.IsFullSVD` via
`MatrixSVD.toFullSVDRev`. -/
theorem MatrixSVD.isAscSVD_iff_fullSVDRev {N : ℕ} (D : MatrixSVD (Fin N) (Fin N))
    (L : Matrix (Fin N) (Fin N) ℝ) :
    D.IsAscSVD L ↔ D.toFullSVDRev.IsFullSVD L := by
  let rev : Fin N ≃ Fin N := Fin.revPerm
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def, Matrix.FullSVD.isFullSVD_def,
    MatrixSVD.toFullSVDRev_def]
  have hU_iff :
      D.Uᵀ * D.U = 1 ∧ D.U * D.Uᵀ = 1 ↔
        D.U.submatrix id Fin.revPerm ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    constructor
    · rintro ⟨_, hUUt⟩
      simpa [rev] using submatrix_equiv_mul_transpose hUUt (Equiv.refl (Fin N)) rev
    · intro hsub
      have hsub' : (D.U.submatrix id Fin.revPerm)ᵀ * D.U.submatrix id Fin.revPerm = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp
          ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr hsub)
      have hcomp : ((⇑Fin.revPerm : Fin N → Fin N) ∘ ⇑Fin.revPerm) = id := by
        ext k
        simp [Fin.revPerm_apply, Fin.rev_rev]
      have hUUt : D.U * D.Uᵀ = 1 := by
        have h' := submatrix_equiv_mul_transpose hsub (Equiv.refl (Fin N)) rev.symm
        simpa [rev, Matrix.submatrix_submatrix, Equiv.symm_apply_eq, Fin.revPerm_symm, hcomp]
          using h'
      have hUtU : D.Uᵀ * D.U = 1 := by
        have h' := submatrix_equiv_transpose_mul hsub' (Equiv.refl (Fin N)) rev.symm
        simpa [rev, Matrix.submatrix_submatrix, Equiv.symm_apply_eq, Fin.revPerm_symm, hcomp]
          using h'
      exact ⟨hUtU, hUUt⟩
  have hV_iff :
      D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1 ↔
        D.V.submatrix id Fin.revPerm ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    constructor
    · rintro ⟨_, hVVt⟩
      simpa [rev] using submatrix_equiv_mul_transpose hVVt (Equiv.refl (Fin N)) rev
    · intro hsub
      have hsub' : (D.V.submatrix id Fin.revPerm)ᵀ * D.V.submatrix id Fin.revPerm = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp
          ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr hsub)
      have hcomp : ((⇑Fin.revPerm : Fin N → Fin N) ∘ ⇑Fin.revPerm) = id := by
        ext k
        simp [Fin.revPerm_apply, Fin.rev_rev]
      have hVVt : D.V * D.Vᵀ = 1 := by
        have h' := submatrix_equiv_mul_transpose hsub (Equiv.refl (Fin N)) rev.symm
        simpa [rev, Matrix.submatrix_submatrix, Equiv.symm_apply_eq, Fin.revPerm_symm, hcomp]
          using h'
      have hVtV : D.Vᵀ * D.V = 1 := by
        have h' := submatrix_equiv_transpose_mul hsub' (Equiv.refl (Fin N)) rev.symm
        simpa [rev, Matrix.submatrix_submatrix, Equiv.symm_apply_eq, Fin.revPerm_symm, hcomp]
          using h'
      exact ⟨hVtV, hVVt⟩
  have hnn_iff :
      (∀ k : Fin N, 0 ≤ D.s k) ↔
        ∀ k : Fin (min N N), 0 ≤ D.s (Fin.revPerm (Fin.cast (min_self N) k)) := by
    constructor
    · intro h k; exact h _
    · intro h k
      have hk := h (Fin.cast (min_self N).symm (Fin.revPerm k))
      simpa [Fin.revPerm_apply, Fin.rev_rev] using hk
  have hmono_iff :
      Monotone D.s ↔
        Antitone (fun k : Fin (min N N) ↦ D.s (Fin.revPerm (Fin.cast (min_self N) k))) := by
    constructor
    · intro h a b hab
      refine h ?_
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_le_rev, Fin.cast_le_cast]
      exact hab
    · intro h a b hab
      have h' := h (a := Fin.cast (min_self N).symm (Fin.revPerm b))
        (b := Fin.cast (min_self N).symm (Fin.revPerm a))
        (by
          rw [Fin.cast_le_cast, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_le_rev]
          exact hab)
      simpa [Fin.revPerm_apply, Fin.rev_rev] using h'
  have heval_eq :
      D.eval =
        (⟨D.U.submatrix id Fin.revPerm, fun k ↦ D.s (Fin.revPerm (Fin.cast (min_self N) k)),
          D.V.submatrix id Fin.revPerm⟩ : Matrix.FullSVD N N).eval := by
    ext u v
    rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, MatrixSVD.eval_apply]
    have hsum :
        ∑ b : Fin N,
            (D.U.submatrix id Fin.revPerm *
              (⟨D.U.submatrix id Fin.revPerm,
                fun k ↦ D.s (Fin.revPerm (Fin.cast (min_self N) k)),
                D.V.submatrix id Fin.revPerm⟩ : Matrix.FullSVD N N).sigmaMatrix) u b *
              (D.V.submatrix id Fin.revPerm)ᵀ b v =
          ∑ b : Fin N, D.U u (Fin.revPerm b) * D.s (Fin.revPerm b) * D.V v (Fin.revPerm b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_eq_single b]
      · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte, Matrix.submatrix_apply, id_eq]
        have hcast :
            Fin.cast (min_self N) (⟨b.1, Nat.lt_min.2 ⟨b.2, b.2⟩⟩ : Fin (min N N)) = b :=
          Fin.ext rfl
        rw [hcast]
      · intro a _ ha
        have hne : a.1 ≠ b.1 := fun h ↦ ha (Fin.ext h)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    rw [hsum]
    exact (Equiv.sum_comp rev (fun k ↦ D.U u k * D.s k * D.V v k)).symm
  rw [heval_eq]
  constructor
  · rintro ⟨⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩, hs_mono⟩
    exact ⟨hU_iff.mp ⟨hUtU, hUUt⟩, hV_iff.mp ⟨hVtV, hVVt⟩, hnn_iff.mp hs_nn,
      hmono_iff.mp hs_mono, hL⟩
  · rintro ⟨hU, hV, hs_nn, hs_anti, hL⟩
    obtain ⟨hUtU, hUUt⟩ := hU_iff.mpr hU
    obtain ⟨hVtV, hVVt⟩ := hV_iff.mpr hV
    exact ⟨⟨hUtU, hUUt, hVtV, hVVt, hnn_iff.mpr hs_nn, hL⟩, hmono_iff.mpr hs_anti⟩

/-- Equivalence between `MatrixSVD.IsOrthoSVD` and membership in `Matrix.orthogonalGroup`
for square index type `ι = V`. -/
theorem MatrixSVD.isOrthoSVD_iff_orthogonalGroup {V : Type*} [Fintype V] [DecidableEq V]
    (D : MatrixSVD V V) (L : Matrix V V ℝ) :
    D.IsOrthoSVD L ↔
      D.U ∈ Matrix.orthogonalGroup V ℝ ∧ D.V ∈ Matrix.orthogonalGroup V ℝ ∧
        (∀ k, 0 ≤ D.s k) ∧ L = D.eval := by
  rw [MatrixSVD.isOrthoSVD_def]
  constructor
  · rintro ⟨_, hUUt, _, hVVt, hs, hL⟩
    exact ⟨(Matrix.mem_orthogonalGroup_iff V ℝ).mpr hUUt,
      (Matrix.mem_orthogonalGroup_iff V ℝ).mpr hVVt, hs, hL⟩
  · rintro ⟨hU, hV, hs, hL⟩
    exact ⟨(Matrix.mem_orthogonalGroup_iff' V ℝ).mp hU,
      (Matrix.mem_orthogonalGroup_iff V ℝ).mp hU,
      (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hV,
      (Matrix.mem_orthogonalGroup_iff V ℝ).mp hV, hs, hL⟩

/-- For any orthogonal SVD `D : MatrixSVD V ι`, the vertex type `V` and singular-value index
type `ι` have the same cardinality. -/
theorem MatrixSVD.IsOrthoSVD.card_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L) :
    Fintype.card V = Fintype.card ι := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨hUtU, hUUt, _, _, _, _⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofLinearMap
    D.U.mulVecLin D.Uᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hUUt, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hUtU, Matrix.mulVecLin_one])
  have hfin := LinearEquiv.finrank_eq e
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
  exact hfin.symm

/-- Every real square matrix `L : Matrix V V ℝ` admits an orthogonal SVD with singular values in
nondecreasing order. -/
theorem exists_isAscSVD {V : Type*} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) :
    ∃ D : MatrixSVD V (Fin (Fintype.card V)), D.IsAscSVD L := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Lf : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    L.submatrix e.symm e.symm
  obtain ⟨F, hF⟩ := Matrix.exists_fullSVD Lf
  have hAsc : (MatrixSVD.ofFullSVDRev F).IsAscSVD Lf :=
    MatrixSVD.isAscSVD_ofFullSVDRev hF
  refine ⟨(MatrixSVD.ofFullSVDRev F).reindex e.symm (OrderIso.refl _).toEquiv, ?_⟩
  have hRe := hAsc.reindex e.symm (OrderIso.refl _)
  have hL : Lf.submatrix e.symm.symm e.symm.symm = L := by
    ext u v
    simp [Lf]
  rwa [hL] at hRe

/-- Every real square matrix `L : Matrix V V ℝ` on a vertex type of cardinality `n` admits an
ascending orthogonal SVD indexed by `Fin n`. -/
theorem exists_isAscSVD_fin {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : Fintype.card V = n) (L : Matrix V V ℝ) :
    ∃ D : MatrixSVD V (Fin n), D.IsAscSVD L := by
  obtain ⟨D, hD⟩ := exists_isAscSVD L
  let e : Fin (Fintype.card V) ≃o Fin n := Fin.castOrderIso hn
  refine ⟨D.reindex (Equiv.refl V) e.toEquiv, ?_⟩
  simpa using hD.reindex (Equiv.refl V) e

/-- If `L *ᵥ 1 = 0` on a nonempty finite vertex set, the smallest singular value `D.s 0` in any
ascending SVD of `L` equals `0` (`0 = σ₀`). -/
theorem MatrixSVD.IsAscSVD.s_zero_eq_zero_of_mulVec_one {V : Type*} {N : ℕ}
    [Fintype V] [DecidableEq V] [NeZero N] {L : Matrix V V ℝ}
    {D : MatrixSVD V (Fin N)} (hD : D.IsAscSVD L) (hV : Nonempty V) (h1 : L *ᵥ (1 : V → ℝ) = 0) :
    D.s 0 = 0 := by
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩, hs_mono⟩
  have hl2 : l2Norm (L *ᵥ (1 : V → ℝ)) ^ 2 = 0 := by simp [h1]
  have heval : l2Norm (L *ᵥ (1 : V → ℝ)) ^ 2 =
      ∑ k : Fin N, D.s k ^ 2 * (D.Vᵀ *ᵥ (1 : V → ℝ)) k ^ 2 := by
    rw [hL, MatrixSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      l2Norm_mulVec_of_transpose_mul hUtU, l2Norm_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mulVec_diagonal, mul_pow]
  have hge : D.s 0 ^ 2 * l2Norm (D.Vᵀ *ᵥ (1 : V → ℝ)) ^ 2 ≤ l2Norm (L *ᵥ (1 : V → ℝ)) ^ 2 := by
    rw [heval, l2Norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : D.s 0 ^ 2 ≤ D.s k ^ 2 :=
      pow_le_pow_left₀ (hs_nn 0) (hs_mono (Fin.zero_le k)) 2
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  rw [l2Norm_transpose_mulVec_of_mul_transpose hVVt, hl2] at hge
  have hpos : 0 < l2Norm (1 : V → ℝ) ^ 2 := by
    rw [l2Norm_sq]
    simp only [Pi.one_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsq : D.s 0 ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- If `1 ᵥ* L = 0` on a nonempty finite vertex set, the smallest singular value `D.s 0` in any
ascending SVD of `L` equals `0` (`0 = σ₀`). -/
theorem MatrixSVD.IsAscSVD.s_zero_eq_zero_of_vecMul_one {V : Type*} {N : ℕ}
    [Fintype V] [DecidableEq V] [NeZero N] {L : Matrix V V ℝ}
    {D : MatrixSVD V (Fin N)} (hD : D.IsAscSVD L) (hV : Nonempty V)
    (h1 : (1 : V → ℝ) ᵥ* L = 0) : D.s 0 = 0 := by
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩, hs_mono⟩
  have hT : (⟨D.V, D.s, D.U⟩ : MatrixSVD V (Fin N)).IsAscSVD Lᵀ := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    refine ⟨⟨hVtV, hVVt, hUtU, hUUt, hs_nn, ?_⟩, hs_mono⟩
    rw [hL, MatrixSVD.eval_def, MatrixSVD.eval_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  exact hT.s_zero_eq_zero_of_mulVec_one hV (by rwa [Matrix.mulVec_transpose])

/-- For any ascending SVD `D` of the in-degree Laplacian `digraphInLaplacian G` on a nonempty
finite vertex set, the smallest singular value `D.s 0` equals `0` (`0 = σ₀`). -/
theorem digraphInLaplacian_s_zero_eq_zero {V : Type*} {N : ℕ} [Fintype V] [DecidableEq V]
    [Nonempty V] [NeZero N] {G : Digraph V} {D : MatrixSVD V (Fin N)}
    (hD : D.IsAscSVD (digraphInLaplacian G)) : D.s 0 = 0 :=
  MatrixSVD.IsAscSVD.s_zero_eq_zero_of_mulVec_one hD inferInstance
    (digraphInLaplacian_mulVec_one G)

end MatrixSVD

/-! ### 4. GFT $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$, Bandlimiting, and Algorithms -/

section GFTDefinitions

/-- General SVD-based graph Fourier transform sending `x : W → ℝ` to
`((1/2) • (U + V)ᵀ *ᵥ x, (1/2) • (U - V)ᵀ *ᵥ x)`. -/
noncomputable def svdGFT {W ι : Type*} [Fintype W] (U V : Matrix W ι ℝ) (x : W → ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  ((1 / 2 : ℝ) • ((U + V)ᵀ *ᵥ x), (1 / 2 : ℝ) • ((U - V)ᵀ *ᵥ x))

/-- Definitional expansion of `svdGFT`. -/
theorem svdGFT_def {W ι : Type*} [Fintype W] (U V : Matrix W ι ℝ) (x : W → ℝ) :
    svdGFT U V x = ((1 / 2 : ℝ) • ((U + V)ᵀ *ᵥ x), (1 / 2 : ℝ) • ((U - V)ᵀ *ᵥ x)) := by
  unfold svdGFT
  rfl

/-- Entrywise formula for the first component of `svdGFT`. -/
@[simp, grind =]
theorem svdGFT_fst_apply {W ι : Type*} [Fintype W] (U V : Matrix W ι ℝ) (x : W → ℝ) (k : ι) :
    (svdGFT U V x).1 k = (1 / 2 : ℝ) * ∑ w : W, (U w k + V w k) * x w := by
  simp [svdGFT_def, Matrix.mulVec, dotProduct]

/-- Entrywise formula for the second component of `svdGFT`. -/
@[simp, grind =]
theorem svdGFT_snd_apply {W ι : Type*} [Fintype W] (U V : Matrix W ι ℝ) (x : W → ℝ) (k : ι) :
    (svdGFT U V x).2 k = (1 / 2 : ℝ) * ∑ w : W, (U w k - V w k) * x w := by
  simp [svdGFT_def, Matrix.mulVec, dotProduct]

/-- General SVD-based inverse graph Fourier transform sending `(z₁, z₂)` to
`(1/2) • (U *ᵥ (z₁ + z₂) + V *ᵥ (z₁ - z₂))`. -/
noncomputable def svdInvGFT {W ι : Type*} [Fintype ι] (U V : Matrix W ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : W → ℝ :=
  (1 / 2 : ℝ) • (U *ᵥ (z.1 + z.2) + V *ᵥ (z.1 - z.2))

/-- Definitional expansion of `svdInvGFT`. -/
theorem svdInvGFT_def {W ι : Type*} [Fintype ι] (U V : Matrix W ι ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    svdInvGFT U V z = (1 / 2 : ℝ) • (U *ᵥ (z.1 + z.2) + V *ᵥ (z.1 - z.2)) := by
  unfold svdInvGFT
  rfl

/-- Entrywise expansion of `svdInvGFT`. -/
@[simp, grind =]
theorem svdInvGFT_apply {W ι : Type*} [Fintype ι] (U V : Matrix W ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) (w : W) :
    svdInvGFT U V z w =
      (1 / 2 : ℝ) * ∑ k : ι, ((z.1 k + z.2 k) * U w k + (z.1 k - z.2 k) * V w k) := by
  simp only [svdInvGFT_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Column-sum expansion of `svdInvGFT` matching  and
. -/
theorem svdInvGFT_eq_sum {W ι : Type*} [Fintype ι] (U V : Matrix W ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) :
    svdInvGFT U V z =
      (1 / 2 : ℝ) • ∑ k : ι,
        ((z.1 k + z.2 k) • (fun w ↦ U w k) + (z.1 k - z.2 k) • (fun w ↦ V w k)) := by
  ext w
  rw [svdInvGFT_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The joint GFT $\mathcal{F}_\square$ on the Cartesian product graph from an SVD `D` of
$\mathbf{L}_\square$ (Definition ). -/
noncomputable def gftBox {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] (D : MatrixSVD (V₁ × V₂) ι)
    (x : V₁ × V₂ → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  svdGFT D.U D.V x

/-- Definitional expansion of `gftBox`. -/
theorem gftBox_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] (D : MatrixSVD (V₁ × V₂) ι)
    (x : V₁ × V₂ → ℝ) :
    gftBox D x = svdGFT D.U D.V x := by
  unfold gftBox
  rfl

/-- The inverse joint GFT $\mathcal{F}_\square^{-1}$ on the Cartesian product graph
(Definition ). -/
noncomputable def invGftBox {V₁ V₂ ι : Type*} [Fintype ι] (D : MatrixSVD (V₁ × V₂) ι)
    (z : (ι → ℝ) × (ι → ℝ)) : V₁ × V₂ → ℝ :=
  svdInvGFT D.U D.V z

/-- Definitional expansion of `invGftBox`. -/
theorem invGftBox_def {V₁ V₂ ι : Type*} [Fintype ι] (D : MatrixSVD (V₁ × V₂) ι)
    (z : (ι → ℝ) × (ι → ℝ)) :
    invGftBox D z = svdInvGFT D.U D.V z := by
  unfold invGftBox
  rfl

/-- Low-frequency component $\mathbf{x}_{M,\square}$ of a signal `x` with bandwidth `M` for
$\mathcal{F}_\square$. -/
noncomputable def lowFreqBox {W : Type*} {N : ℕ} [Fintype W] (D : MatrixSVD W (Fin N)) (M : ℕ)
    (x : W → ℝ) : W → ℝ :=
  let z := svdGFT D.U D.V x
  (1 / 2 : ℝ) • ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
    ((z.1 k + z.2 k) • (fun w ↦ D.U w k) + (z.1 k - z.2 k) • (fun w ↦ D.V w k))

/-- Definitional expansion of `lowFreqBox`. -/
theorem lowFreqBox_def {W : Type*} {N : ℕ} [Fintype W] (D : MatrixSVD W (Fin N)) (M : ℕ)
    (x : W → ℝ) :
    lowFreqBox D M x =
      let z := svdGFT D.U D.V x
      (1 / 2 : ℝ) • ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
        ((z.1 k + z.2 k) • (fun w ↦ D.U w k) + (z.1 k - z.2 k) • (fun w ↦ D.V w k)) := by
  unfold lowFreqBox
  rfl

/-- The separable Kronecker-product GFT $\mathcal{F}_\otimes$ constructed from factor SVDs `D₁`
and `D₂` (Definition , ). -/
noncomputable def gftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (x : V₁ × V₂ → ℝ) :
    (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ) :=
  svdGFT (D₁.U ⊗ₖ D₂.U) (D₁.V ⊗ₖ D₂.V) x

/-- Definitional expansion of `gftKron`. -/
theorem gftKron_def {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (x : V₁ × V₂ → ℝ) :
    gftKron D₁ D₂ x = svdGFT (D₁.U ⊗ₖ D₂.U) (D₁.V ⊗ₖ D₂.V) x := by
  unfold gftKron
  rfl

/-- The separable inverse GFT $\mathcal{F}_\otimes^{-1}$ (Definition ,
). -/
noncomputable def invGftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂)
    (z : (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ)) : V₁ × V₂ → ℝ :=
  svdInvGFT (D₁.U ⊗ₖ D₂.U) (D₁.V ⊗ₖ D₂.V) z

/-- Definitional expansion of `invGftKron`. -/
theorem invGftKron_def {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂)
    (z : (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ)) :
    invGftKron D₁ D₂ z = svdInvGFT (D₁.U ⊗ₖ D₂.U) (D₁.V ⊗ₖ D₂.V) z := by
  unfold invGftKron
  rfl

/-- Bijection `Fin (N₁ * N₂) ≃ Fin N₁ × Fin N₂` sorting the pairwise frequency sums
`σ₁ i + σ₂ j` in nondecreasing order. -/
noncomputable def kronFreqSortEquiv {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ) :
    Fin (N₁ * N₂) ≃ Fin N₁ × Fin N₂ :=
  let f : Fin (N₁ * N₂) → ℝ := fun k ↦
    σ₁ (finProdFinEquiv.symm k).1 + σ₂ (finProdFinEquiv.symm k).2
  (Tuple.sort f).trans finProdFinEquiv.symm

/-- Definitional expansion of `kronFreqSortEquiv`. -/
theorem kronFreqSortEquiv_def {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ) :
    kronFreqSortEquiv σ₁ σ₂ =
      (Tuple.sort (fun k : Fin (N₁ * N₂) ↦
        σ₁ (finProdFinEquiv.symm k).1 + σ₂ (finProdFinEquiv.symm k).2)).trans
        finProdFinEquiv.symm := by
  unfold kronFreqSortEquiv
  rfl

/-- The `k`-th smallest frequency sum `μ_k` among `σ₁ i + σ₂ j` (Theorem
). -/
noncomputable def kronFreqSum {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ)
    (k : Fin (N₁ * N₂)) : ℝ :=
  σ₁ (kronFreqSortEquiv σ₁ σ₂ k).1 + σ₂ (kronFreqSortEquiv σ₁ σ₂ k).2

/-- Definitional expansion of `kronFreqSum`. -/
theorem kronFreqSum_def {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ)
    (k : Fin (N₁ * N₂)) :
    kronFreqSum σ₁ σ₂ k =
      σ₁ (kronFreqSortEquiv σ₁ σ₂ k).1 + σ₂ (kronFreqSortEquiv σ₁ σ₂ k).2 := by
  unfold kronFreqSum
  rfl

/-- `kronFreqSum σ₁ σ₂` is nondecreasing (`μ₀ ≤ μ₁ ≤ ... ≤ μ_{N-1}`). -/
theorem monotone_kronFreqSum {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ) :
    Monotone (kronFreqSum σ₁ σ₂) := by
  unfold kronFreqSum kronFreqSortEquiv
  let f : Fin (N₁ * N₂) → ℝ := fun k ↦
    σ₁ (finProdFinEquiv.symm k).1 + σ₂ (finProdFinEquiv.symm k).2
  intro a b hab
  exact Tuple.monotone_sort f hab

/-- The low-frequency index set $\mathcal{S}_M$ of pairs `(i, j)` whose frequency sum
`σ₁ i + σ₂ j` equals some `μ_k` with `k < M` (Theorem ). -/
noncomputable def kronLowFreqSet {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ)
    (M : ℕ) : Finset (Fin N₁ × Fin N₂) :=
  by
    classical
    exact Finset.univ.filter fun p : Fin N₁ × Fin N₂ ↦
      ∃ k : Fin (N₁ * N₂), k.1 < M ∧ σ₁ p.1 + σ₂ p.2 = kronFreqSum σ₁ σ₂ k

/-- Membership characterization for `kronLowFreqSet`. -/
@[simp, grind =]
theorem mem_kronLowFreqSet_iff {N₁ N₂ : ℕ} (σ₁ : Fin N₁ → ℝ) (σ₂ : Fin N₂ → ℝ)
    (M : ℕ) (p : Fin N₁ × Fin N₂) :
    p ∈ kronLowFreqSet σ₁ σ₂ M ↔
      ∃ k : Fin (N₁ * N₂), k.1 < M ∧ σ₁ p.1 + σ₂ p.2 = kronFreqSum σ₁ σ₂ k := by
  classical
  simp [kronLowFreqSet]

/-- Low-frequency component $\mathbf{x}_{M,\otimes}$ over a frequency pair subset `S`. -/
noncomputable def lowFreqKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (S : Finset (ι₁ × ι₂))
    (x : V₁ × V₂ → ℝ) : V₁ × V₂ → ℝ :=
  (1 / 2 : ℝ) • ∑ p ∈ S,
    (Matrix.vecMulVec (fun uv : V₁ × V₂ ↦ (D₁.U ⊗ₖ D₂.U) uv p)
        (fun uv : V₁ × V₂ ↦ (D₁.U ⊗ₖ D₂.U) uv p) *ᵥ x +
      Matrix.vecMulVec (fun uv : V₁ × V₂ ↦ (D₁.V ⊗ₖ D₂.V) uv p)
        (fun uv : V₁ × V₂ ↦ (D₁.V ⊗ₖ D₂.V) uv p) *ᵥ x)

/-- Definitional expansion of `lowFreqKron`. -/
theorem lowFreqKron_def {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (S : Finset (ι₁ × ι₂))
    (x : V₁ × V₂ → ℝ) :
    lowFreqKron D₁ D₂ S x =
      (1 / 2 : ℝ) • ∑ p ∈ S,
        (Matrix.vecMulVec (fun uv : V₁ × V₂ ↦ (D₁.U ⊗ₖ D₂.U) uv p)
            (fun uv : V₁ × V₂ ↦ (D₁.U ⊗ₖ D₂.U) uv p) *ᵥ x +
          Matrix.vecMulVec (fun uv : V₁ × V₂ ↦ (D₁.V ⊗ₖ D₂.V) uv p)
            (fun uv : V₁ × V₂ ↦ (D₁.V ⊗ₖ D₂.V) uv p) *ᵥ x) := by
  unfold lowFreqKron
  rfl

/-- Directional matrix implementation of $\mathcal{F}_\otimes$ (Algorithm
). -/
noncomputable def algGftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (X : Matrix V₂ V₁ ℝ) :
    Matrix ι₂ ι₁ ℝ × Matrix ι₂ ι₁ ℝ :=
  let Y₁ := X * D₁.U
  let Y₁' := X * D₁.V
  let Y₂ := D₂.Uᵀ * Y₁
  let Y₂' := D₂.Vᵀ * Y₁'
  ((1 / 2 : ℝ) • (Y₂ + Y₂'), (1 / 2 : ℝ) • (Y₂ - Y₂'))

/-- Definitional expansion of `algGftKron`. -/
theorem algGftKron_def {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂) (X : Matrix V₂ V₁ ℝ) :
    algGftKron D₁ D₂ X =
      ((1 / 2 : ℝ) • (D₂.Uᵀ * (X * D₁.U) + D₂.Vᵀ * (X * D₁.V)),
        (1 / 2 : ℝ) • (D₂.Uᵀ * (X * D₁.U) - D₂.Vᵀ * (X * D₁.V))) := by
  unfold algGftKron
  rfl

/-- Directional matrix implementation of $\mathcal{F}_\otimes^{-1}$ (Algorithm
). -/
noncomputable def algInvGftKron {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂)
    (z : (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ)) : Matrix V₂ V₁ ℝ :=
  let Z₁ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.1
  let Z₂ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.2
  let W₁ := (Z₁ + Z₂) * D₁.Uᵀ
  let W₁' := (Z₁ - Z₂) * D₁.Vᵀ
  let W₂ := D₂.U * W₁
  let W₂' := D₂.V * W₁'
  (1 / 2 : ℝ) • (W₂ + W₂')

/-- Definitional expansion of `algInvGftKron`. -/
theorem algInvGftKron_def {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : MatrixSVD V₁ ι₁) (D₂ : MatrixSVD V₂ ι₂)
    (z : (ι₁ × ι₂ → ℝ) × (ι₁ × ι₂ → ℝ)) :
    algInvGftKron D₁ D₂ z =
      let Z₁ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.1
      let Z₂ := (Matrix.vecLinearEquiv ℝ ι₂ ι₁).symm z.2
      (1 / 2 : ℝ) • (D₂.U * ((Z₁ + Z₂) * D₁.Uᵀ) + D₂.V * ((Z₁ - Z₂) * D₁.Vᵀ)) := by
  unfold algInvGftKron
  rfl

end GFTDefinitions

end Papers.arxiv_2209_01336
