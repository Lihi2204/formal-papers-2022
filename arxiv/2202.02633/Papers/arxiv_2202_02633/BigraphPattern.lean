module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Bipartite
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases

/-!
# Bigraph Patterns, Potentially Orthogonal Patterns, and Upper Hessenberg Superpatterns

This module formalizes the second half of Section 3 of `arXiv:2202.02633v1`
(`main.tex`, lines 554--612) on canonical `SimpleGraph`,
`Matrix`, and `EuclideanSpace` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- **Matrix patterns & bigraph patterns (`main.tex:554--558`)**: `matrixPattern`,
  `qualitativeClass`, `IsPotentiallyOrthogonalPattern`, and `bigraphPattern` with full `_def`,
  `_iff`, `_apply`, trace-equality, square-simplification, and reindexing APIs.
- **Theorem 3.11 (`\label{t:bipart-unitary}`)**:
  `minDistinctEigenvalues_eq_two_iff_card_eq_and_isPotentiallyOrthogonalPattern`, proving
  `q(G) = 2 ↔ |X| = |Y| ∧ IsPotentiallyOrthogonalPattern (bigraphPattern G X Y)` for bipartite
  graphs `G` with no isolated vertices.
- **Example 3.12**: `minDistinctEigenvalues_sum_top_two_one`, `isBipartite_sum_top_two_one`, and
  `ne_card_and_not_isPotentiallyOrthogonalPattern_sum_top_two_one` for $K_2 \sqcup K_1$.
- **Corollary 3.13 (`\label{t:bipart-unitary-q}`)**:
  `minHollowDistinctEigenvalues_eq_two_iff_minDistinctEigenvalues_eq_two`, proving
  `q_0(G) = 2 ↔ q(G) = 2` for nonempty bipartite graphs without isolated vertices.
- **Example 3.14**: `orderedMultiplicityLists_spider211`, `minDistinctEigenvalues_spider211`
  ($q = 4$), `hollowOrderedMultiplicityLists_spider211`, and
  `minHollowDistinctEigenvalues_spider211` ($q_0 = 5$) on canonical
  `SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)` ($S(2, 1, 1)$).
- **Theorem 3.15 (`[JMN08]`)**: `upperHessenbergPattern`, `IsSuperpattern`, Hessenberg matrix
  correspondence, and `isPotentiallyOrthogonalPattern_of_isSuperpattern_upperHessenbergPattern`,
  proving every superpattern of the upper Hessenberg pattern is potentially orthogonal.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 3
(`lines 554--612`).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Section 1: Matrix Patterns, Qualitative Classes, and Bigraph Patterns -/

section MatrixPatterns

/-- The nonzero pattern $\mathcal{P}(B)$ of a real matrix `B`, mapping `(i, j)` to `true`
iff `B i j ≠ 0`. -/
noncomputable def matrixPattern {m n : Type*} (B : Matrix m n ℝ) : m → n → Bool :=
  fun i j ↦ let _ := Classical.propDecidable (B i j ≠ 0); decide (B i j ≠ 0)

theorem matrixPattern_def {m n : Type*} (B : Matrix m n ℝ) :
    matrixPattern B =
      fun i j ↦ let _ := Classical.propDecidable (B i j ≠ 0); decide (B i j ≠ 0) := by
  rfl

@[simp, grind =]
theorem matrixPattern_apply {m n : Type*} (B : Matrix m n ℝ) (i : m) (j : n) :
    matrixPattern B i j = true ↔ B i j ≠ 0 := by
  rw [matrixPattern_def]; simp

theorem matrixPattern_apply_eq_false_iff {m n : Type*} (B : Matrix m n ℝ) (i : m) (j : n) :
    matrixPattern B i j = false ↔ B i j = 0 := by
  rw [Bool.eq_false_iff, ne_eq, matrixPattern_apply, not_not]

/-- The qualitative class $\mathcal{Q}(P)$ of real matrices whose nonzero pattern equals `P`. -/
def qualitativeClass {m n : Type*} (P : m → n → Bool) : Set (Matrix m n ℝ) :=
  { B : Matrix m n ℝ | ∀ i j, B i j ≠ 0 ↔ P i j = true }

theorem qualitativeClass_def {m n : Type*} (P : m → n → Bool) :
    qualitativeClass P = { B : Matrix m n ℝ | ∀ i j, B i j ≠ 0 ↔ P i j = true } := by
  rfl

@[simp, grind =]
theorem mem_qualitativeClass_iff {m n : Type*} {P : m → n → Bool} {B : Matrix m n ℝ} :
    B ∈ qualitativeClass P ↔ ∀ i j, B i j ≠ 0 ↔ P i j = true := by
  rfl

theorem mem_qualitativeClass_iff_matrixPattern_eq {m n : Type*} {P : m → n → Bool}
    {B : Matrix m n ℝ} : B ∈ qualitativeClass P ↔ matrixPattern B = P := by
  refine ⟨fun h ↦ funext fun i ↦ funext fun j ↦ ?_, fun h i j ↦ ?_⟩
  · exact Bool.eq_iff_iff.mpr ((matrixPattern_apply B i j).trans (h i j))
  · rw [← h, matrixPattern_apply]

theorem matrixPattern_mem_qualitativeClass {m n : Type*} (B : Matrix m n ℝ) :
    B ∈ qualitativeClass (matrixPattern B) :=
  mem_qualitativeClass_iff_matrixPattern_eq.mpr rfl

theorem smul_mem_qualitativeClass_iff {m n : Type*} {P : m → n → Bool} {c : ℝ} (hc : c ≠ 0)
    {B : Matrix m n ℝ} : c • B ∈ qualitativeClass P ↔ B ∈ qualitativeClass P := by
  simp only [mem_qualitativeClass_iff, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact forall₂_congr fun _ _ ↦ by simp [hc]

theorem transpose_mem_qualitativeClass_iff {m n : Type*} {P : m → n → Bool} {B : Matrix m n ℝ} :
    Bᵀ ∈ qualitativeClass (flip P) ↔ B ∈ qualitativeClass P := by
  simp only [mem_qualitativeClass_iff, Matrix.transpose_apply, flip]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

/-- A nonzero pattern `P : m → n → Bool` is **potentially orthogonal** if there exists an
orthogonal real matrix `B ∈ qualitativeClass P` (`Bᵀ * B = 1` and `B * Bᵀ = 1`). -/
def IsPotentiallyOrthogonalPattern {m n : Type*} [Fintype m] [Fintype n]
    (P : m → n → Bool) : Prop :=
  let _ : DecidableEq m := Classical.decEq m
  let _ : DecidableEq n := Classical.decEq n
  ∃ B ∈ qualitativeClass P, Bᵀ * B = 1 ∧ B * Bᵀ = 1

theorem isPotentiallyOrthogonalPattern_def {m n : Type*} [Fintype m] [Fintype n]
    (P : m → n → Bool) :
    IsPotentiallyOrthogonalPattern P ↔
      (let _ : DecidableEq m := Classical.decEq m
      let _ : DecidableEq n := Classical.decEq n
      ∃ B ∈ qualitativeClass P, Bᵀ * B = 1 ∧ B * Bᵀ = 1) := by
  rfl

theorem isPotentiallyOrthogonalPattern_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : m → n → Bool} :
    IsPotentiallyOrthogonalPattern P ↔
      ∃ B ∈ qualitativeClass P, Bᵀ * B = 1 ∧ B * Bᵀ = 1 := by
  have hm : Classical.decEq m = ‹DecidableEq m› := Subsingleton.elim _ _
  have hn : Classical.decEq n = ‹DecidableEq n› := Subsingleton.elim _ _
  rw [isPotentiallyOrthogonalPattern_def]; dsimp only; rw [hm, hn]

/-- Any potentially orthogonal pattern `P : m → n → Bool` satisfies `|m| = |n|`. -/
theorem IsPotentiallyOrthogonalPattern.card_eq {m n : Type*} [Fintype m] [Fintype n]
    {P : m → n → Bool} (hP : IsPotentiallyOrthogonalPattern P) :
    Fintype.card m = Fintype.card n := by
  classical
  obtain ⟨B, -, hBB₁, hBB₂⟩ := isPotentiallyOrthogonalPattern_iff.mp hP
  have htr1 : (Bᵀ * B).trace = (Fintype.card n : ℝ) := by rw [hBB₁, Matrix.trace_one]
  have htr2 : (B * Bᵀ).trace = (Fintype.card m : ℝ) := by rw [hBB₂, Matrix.trace_one]
  have hcomm : (Bᵀ * B).trace = (B * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ B
  exact Nat.cast_injective (htr2.symm.trans (hcomm.symm.trans htr1))

theorem isPotentiallyOrthogonalPattern_square_iff {m : Type*} [Fintype m] [DecidableEq m]
    {P : m → m → Bool} :
    IsPotentiallyOrthogonalPattern P ↔ ∃ B ∈ qualitativeClass P, Bᵀ * B = 1 := by
  rw [isPotentiallyOrthogonalPattern_iff]
  exact ⟨fun ⟨B, hB, h1, _⟩ ↦ ⟨B, hB, h1⟩,
    fun ⟨B, hB, h1⟩ ↦ ⟨B, hB, h1, mul_eq_one_comm.mp h1⟩⟩

theorem isPotentiallyOrthogonalPattern_flip_iff {m n : Type*} [Fintype m] [Fintype n]
    {P : m → n → Bool} :
    IsPotentiallyOrthogonalPattern (flip P) ↔ IsPotentiallyOrthogonalPattern P := by
  classical
  simp only [isPotentiallyOrthogonalPattern_iff]
  refine ⟨fun ⟨B, hB, h1, h2⟩ ↦ ⟨Bᵀ, transpose_mem_qualitativeClass_iff.mp hB, ?_, ?_⟩,
    fun ⟨B, hB, h1, h2⟩ ↦ ⟨Bᵀ, transpose_mem_qualitativeClass_iff.mpr hB, ?_, ?_⟩⟩ <;>
    simpa using ‹_›

theorem isPotentiallyOrthogonalPattern_comp_equiv_iff {m m' n n' : Type*} [Fintype m]
    [Fintype m'] [Fintype n] [Fintype n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n) (P : m → n → Bool) :
    IsPotentiallyOrthogonalPattern (fun i j ↦ P (e₁ i) (e₂ j)) ↔
      IsPotentiallyOrthogonalPattern P := by
  classical
  simp only [isPotentiallyOrthogonalPattern_iff]
  constructor
  · rintro ⟨B, hB, h1, h2⟩
    refine ⟨B.submatrix e₁.symm e₂.symm, fun i j ↦ by simpa using hB (e₁.symm i) (e₂.symm j),
      ?_, ?_⟩
    · simpa [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv] using
        congrArg (fun M : Matrix n' n' ℝ ↦ M.submatrix e₂.symm e₂.symm) h1
    · simpa [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv] using
        congrArg (fun M : Matrix m' m' ℝ ↦ M.submatrix e₁.symm e₁.symm) h2
  · rintro ⟨B, hB, h1, h2⟩
    refine ⟨B.submatrix e₁ e₂, fun i j ↦ by simpa using hB (e₁ i) (e₂ j), ?_, ?_⟩
    · simpa [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv] using
        congrArg (fun M : Matrix n n ℝ ↦ M.submatrix e₂ e₂) h1
    · simpa [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv] using
        congrArg (fun M : Matrix m m ℝ ↦ M.submatrix e₁ e₁) h2

/-- The **bigraph pattern** $\mathcal{B}_G$ of a bipartite graph `G` with respect to partite sets
`X, Y : Set V`, mapping `(x, y) : X × Y` to `true` iff `G.Adj x.1 y.1`. -/
noncomputable def bigraphPattern {V : Type*} (G : SimpleGraph V) (X Y : Set V) : X → Y → Bool :=
  fun x y ↦ let _ := Classical.propDecidable (G.Adj x.1 y.1); decide (G.Adj x.1 y.1)

theorem bigraphPattern_def {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    bigraphPattern G X Y =
      fun x y ↦ let _ := Classical.propDecidable (G.Adj x.1 y.1); decide (G.Adj x.1 y.1) := by
  rfl

@[simp, grind =]
theorem bigraphPattern_apply {V : Type*} (G : SimpleGraph V) (X Y : Set V) (x : X) (y : Y) :
    bigraphPattern G X Y x y = true ↔ G.Adj x.1 y.1 := by
  rw [bigraphPattern_def]; simp

theorem bigraphPattern_apply_eq_false_iff {V : Type*} (G : SimpleGraph V) (X Y : Set V)
    (x : X) (y : Y) : bigraphPattern G X Y x y = false ↔ ¬ G.Adj x.1 y.1 := by
  rw [Bool.eq_false_iff, ne_eq, bigraphPattern_apply]

end MatrixPatterns

/-! ### Section 2: Theorem 3.11, Example 3.12, and Corollary 3.13 -/

section BipartiteOrthogonal

private lemma not_bot_of_forall_not_isIsolated {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ¬ G.IsIsolated v) : G ≠ ⊥ := fun hbot ↦ by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact hnoiso v fun w hadj ↦ by rw [hbot] at hadj; exact hadj

private lemma union_eq_univ_of_isBipartiteWith_of_forall_not_isIsolated {V : Type*}
    {G : SimpleGraph V} {X Y : Set V} (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    (hbip : G.IsBipartiteWith X Y) : X ∪ Y = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦
    isBipartiteWith_support_subset hbip ((mem_support_iff_not_isIsolated G).mpr (hnoiso v))

private noncomputable def bipartEquiv {V : Type*} {X Y : Set V}
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) : X ⊕ Y ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := by
    classical
    exact if hv : v ∈ X then Sum.inl ⟨v, hv⟩ else
      Sum.inr ⟨v, (Set.mem_union v X Y).mp (hcov ▸ Set.mem_univ v) |>.resolve_left hv⟩
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · simp [hx]
    · simp [Set.disjoint_right.mp hdisj hy]
  right_inv v := by dsimp only; split_ifs <;> rfl

private lemma fromBlocks_bigraphPattern_mem_hollowSymmPattern {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {B : Matrix X Y ℝ}
    (hB : B ∈ qualitativeClass (bigraphPattern G X Y)) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ)).reindex
        (bipartEquiv hbip.disjoint hcov) (bipartEquiv hbip.disjoint hcov) ∈
      hollowSymmPattern G ℝ := by
  let e := bipartEquiv hbip.disjoint hcov
  let U₀ : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := Matrix.fromBlocks 0 B Bᵀ 0
  have hU₀_sym : U₀.IsSymm := by ext (i | i) (j | j) <;> simp [U₀]
  have hU₀_hol : IsHollow U₀ := IsHollow.zero.fromBlocks B Bᵀ IsHollow.zero
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
  refine ⟨⟨hU₀_sym.submatrix e.symm, fun i j _ ↦ ?_⟩, hU₀_hol.submatrix e.symm⟩
  rcases hp : e.symm i with x | y <;> rcases hq : e.symm j with x' | y'
  · have hi : i = x.1 := (e.apply_symm_apply i).symm.trans (congrArg e hp)
    have hj : j = x'.1 := (e.apply_symm_apply j).symm.trans (congrArg e hq)
    have hnadj : ¬ G.Adj i j := fun hadj ↦
      Set.disjoint_left.mp hbip.disjoint x'.2 (hbip.mem_of_mem_adj x.2 (hi ▸ hj ▸ hadj))
    change U₀ (e.symm i) (e.symm j) ≠ 0 ↔ G.Adj i j; rw [hp, hq]; simp [U₀, hnadj]
  · have hi : i = x.1 := (e.apply_symm_apply i).symm.trans (congrArg e hp)
    have hj : j = y'.1 := (e.apply_symm_apply j).symm.trans (congrArg e hq)
    change U₀ (e.symm i) (e.symm j) ≠ 0 ↔ G.Adj i j; rw [hp, hq]; dsimp only [U₀]
    simpa [hi, hj, bigraphPattern_apply] using (mem_qualitativeClass_iff.mp hB x y')
  · have hi : i = y.1 := (e.apply_symm_apply i).symm.trans (congrArg e hp)
    have hj : j = x'.1 := (e.apply_symm_apply j).symm.trans (congrArg e hq)
    change U₀ (e.symm i) (e.symm j) ≠ 0 ↔ G.Adj i j; rw [hp, hq]; dsimp only [U₀]
    simpa [hi, hj, G.adj_comm, bigraphPattern_apply] using (mem_qualitativeClass_iff.mp hB x' y)
  · have hi : i = y.1 := (e.apply_symm_apply i).symm.trans (congrArg e hp)
    have hj : j = y'.1 := (e.apply_symm_apply j).symm.trans (congrArg e hq)
    have hnadj : ¬ G.Adj i j := fun hadj ↦
      Set.disjoint_right.mp hbip.disjoint y'.2 (hbip.mem_of_mem_adj' y.2 (hi ▸ hj ▸ hadj).symm)
    change U₀ (e.symm i) (e.symm j) ≠ 0 ↔ G.Adj i j; rw [hp, hq]; simp [U₀, hnadj]

private lemma isPotentiallyHollowOrthogonal_of_bigraphPattern {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V} [Fintype X] [Fintype Y]
    (hbip : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (horth : IsPotentiallyOrthogonalPattern (bigraphPattern G X Y)) :
    IsPotentiallyHollowOrthogonal G := by
  classical
  obtain ⟨B, hB, hB1, hB2⟩ := isPotentiallyOrthogonalPattern_iff.mp horth
  let U₀ : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := Matrix.fromBlocks 0 B Bᵀ 0
  have hU₀_orth : U₀ᵀ * U₀ = 1 := by
    have hsym : U₀ᵀ = U₀ := by ext (i | i) (j | j) <;> simp [U₀]
    rw [hsym]; simp [U₀, Matrix.fromBlocks_multiply, hB1, hB2]
  refine isPotentiallyHollowOrthogonal_iff_mul_eq_one.mpr
    ⟨U₀.reindex (bipartEquiv hbip.disjoint hcov) (bipartEquiv hbip.disjoint hcov),
      fromBlocks_bigraphPattern_mem_hollowSymmPattern hbip hcov hB, ?_⟩
  rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hU₀_orth,
    Matrix.submatrix_one_equiv]

private lemma eq_zero_of_rank_eq_zero_loc {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.rank = 0) : M = 0 := by
  classical
  ext i j
  have h : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (V → ℝ)) :=
    (Submodule.finrank_eq_zero.mp hM) ▸ LinearMap.mem_range_self _ _
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun ((Submodule.mem_bot ℝ).mp h) i

private lemma orthogonal_of_isSymm_of_symmSpectrum_subset_pm_one {V : Type*} [Fintype V]
    [DecidableEq V] {U : Matrix V V ℝ} (hU_sym : U.IsSymm)
    (hspec : ∀ μ ∈ symmSpectrum U, μ = -1 ∨ μ = 1) : Uᵀ * U = 1 := by
  have hU2_sym : (U ^ 2).IsSymm := by rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hU_sym.eq]
  have hsub_rank : (U ^ 2 - (1 : ℝ) • (1 : Matrix V V ℝ)).rank = 0 := by
    rw [rank_eq_countP_symmSpectrum_ne_zero (hU2_sym.sub (isSymm_one.smul 1)),
      symmSpectrum_sub_smul_one hU2_sym 1, symmSpectrum_sq hU_sym, Multiset.countP_eq_zero]
    rintro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy
    rcases hspec ν hν with rfl | rfl <;> norm_num
  rw [hU_sym.eq, ← sq]
  simpa [one_smul] using sub_eq_zero.mp (eq_zero_of_rank_eq_zero_loc hsub_rank)

/-- If `minDistinctEigenvalues G = 2`, then shifting and scaling a realizing matrix yields an
orthogonal matrix `U ∈ G.symmPattern ℝ` (`Uᵀ * U = 1`). -/
theorem exists_orthogonal_mem_symmPattern_of_minDistinctEigenvalues_eq_two {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hq : minDistinctEigenvalues G = 2) :
    ∃ U ∈ G.symmPattern ℝ, Uᵀ * U = 1 := by
  obtain ⟨A, hA, hAq⟩ := exists_mem_symmPattern_distinctEigenvalueCount_eq G
  have hlen : (distinctEigenvalues A).length = 2 := by rw [length_distinctEigenvalues, hAq, hq]
  obtain ⟨μ₁, μ₂, hdist⟩ : ∃ μ₁ μ₂, distinctEigenvalues A = [μ₁, μ₂] := by
    rcases hd : distinctEigenvalues A with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      first | exact ⟨_, _, rfl⟩ | (simp only [hd, List.length_nil, List.length_cons] at hlen; omega)
  have hlt : μ₁ < μ₂ :=
    (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1 μ₂ (by simp)
  let d : ℝ := (μ₁ + μ₂) / 2
  let c : ℝ := 2 / (μ₂ - μ₁)
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr hlt.ne')
  let U : Matrix V V ℝ := c • (A - d • (1 : Matrix V V ℝ))
  have hsub_mem : A - d • (1 : Matrix V V ℝ) ∈ G.symmPattern ℝ := by
    rw [Matrix.smul_one_eq_diagonal]; exact G.sub_diagonal_mem_symmPattern ℝ hA (fun _ ↦ d)
  have hU_mem : U ∈ G.symmPattern ℝ := G.smul_mem_symmPattern ℝ hc hsub_mem
  have hU_spec : ∀ ν ∈ symmSpectrum U, ν = -1 ∨ ν = 1 := fun ν hν ↦ by
    rw [symmSpectrum_smul hsub_mem.1, symmSpectrum_sub_smul_one hA.1] at hν
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hν
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [← mem_distinctEigenvalues_iff, hdist] at hx
    rcases by simpa using hx with rfl | rfl
    · left; dsimp [c, d]; field_simp [sub_ne_zero.mpr hlt.ne']; ring
    · right; dsimp [c, d]; field_simp [sub_ne_zero.mpr hlt.ne']; ring
  exact ⟨U, hU_mem, orthogonal_of_isSymm_of_symmSpectrum_subset_pm_one hU_mem.1 hU_spec⟩

private lemma sum_bipart_split {V : Type*} [Fintype V] {X Y : Set V} [Fintype X] [Fintype Y]
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) (g : V → ℝ) :
    (∑ v : V, g v) = (∑ x : X, g x.1) + ∑ y : Y, g y.1 := by
  let e := bipartEquiv hdisj hcov
  calc (∑ v : V, g v) = ∑ p : X ⊕ Y, g (e p) :=
        (Fintype.sum_equiv e (fun p ↦ g (e p)) g (fun _ ↦ rfl)).symm
    _ = (∑ x : X, g x.1) + ∑ y : Y, g y.1 := Fintype.sum_sum_type _

/-- **Theorem 3.11 (`\label{t:bipart-unitary}`)**: Let `G` be a nonempty bipartite graph with
no isolated vertices and partite sets `X, Y : Set V`. Then `minDistinctEigenvalues G = 2` if and
only if `Fintype.card X = Fintype.card Y` and
`IsPotentiallyOrthogonalPattern (bigraphPattern G X Y)`. -/
theorem minDistinctEigenvalues_eq_two_iff_card_eq_and_isPotentiallyOrthogonalPattern
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {X Y : Set V}
    [Fintype X] [Fintype Y] (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    (hbip : G.IsBipartiteWith X Y) :
    minDistinctEigenvalues G = 2 ↔
      Fintype.card X = Fintype.card Y ∧
        IsPotentiallyOrthogonalPattern (bigraphPattern G X Y) := by
  classical
  have hcov := union_eq_univ_of_isBipartiteWith_of_forall_not_isIsolated hnoiso hbip
  have hG_ne := not_bot_of_forall_not_isIsolated hnoiso
  constructor
  · intro hq
    obtain ⟨U, hU_mem, hU_orth⟩ :=
      exists_orthogonal_mem_symmPattern_of_minDistinctEigenvalues_eq_two hq
    have hUU : U * U = 1 := by rwa [hU_mem.1.eq] at hU_orth
    have hdiag_neg {u v : V} (hadj : G.Adj u v) : U v v = -U u u := by
      have hmul : (U * U) u v = 0 := by rw [hUU, Matrix.one_apply_ne (G.ne_of_adj hadj)]
      have hterm (w : V) (hwu : w ≠ u) (hwv : w ≠ v) : U u w * U w v = 0 := by
        by_contra hnz; obtain ⟨hn1, hn2⟩ := mul_ne_zero_iff.mp hnz
        have h1 := (hU_mem.2 u w hwu.symm).mp hn1
        have h2 := (hU_mem.2 w v hwv).mp hn2
        rcases hbip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
        · exact Set.disjoint_left.mp hbip.disjoint
            (hbip.mem_of_mem_adj' hvY h2) (hbip.mem_of_mem_adj huX h1)
        · exact Set.disjoint_left.mp hbip.disjoint
            (hbip.mem_of_mem_adj' huY h1.symm) (hbip.mem_of_mem_adj hvX h2.symm)
      have hsum : (U * U) u v = U u u * U u v + U u v * U v v := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ v⟩),
          Finset.sum_eq_zero fun w hw ↦ hterm w
            (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1,
          add_zero]
      have hUuv_ne : U u v ≠ 0 := (hU_mem.2 u v (G.ne_of_adj hadj)).mpr hadj
      linarith [(mul_eq_zero.mp (show U u v * (U u u + U v v) = 0 by linarith)).resolve_left
        hUuv_ne]
    let f : V → ℝ := fun v ↦ if v ∈ X then U v v else -U v v
    have hf_adj {u v : V} (hadj : G.Adj u v) : f u = f v := by
      rcases hbip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · simp [f, huX, Set.disjoint_right.mp hbip.disjoint hvY, hdiag_neg hadj]
      · simp [f, Set.disjoint_right.mp hbip.disjoint huY, hvX, hdiag_neg hadj]
    have hf_reach {u v : V} (hr : G.Reachable u v) : f u = f v := by
      obtain ⟨p⟩ := hr; induction p with | nil => rfl | cons h _ ih => exact (hf_adj h).trans ih
    have hf_sq_lt_one (v : V) : f v ^ 2 < 1 := by
      obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso v)
      have hvw : v ≠ w := G.ne_of_adj hadj
      have hUvw_ne : U v w ≠ 0 := (hU_mem.2 v w hvw).mpr hadj
      have hdiag : (U * U) v v = 1 := by rw [hUU, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)] at hdiag
      have hnn : 0 ≤ ∑ z ∈ (Finset.univ.erase v).erase w, U v z * U z v :=
        Finset.sum_nonneg fun z _ ↦ by rw [hU_mem.1.apply z v]; exact mul_self_nonneg _
      have hvw_sq : 0 < U v w * U w v := by
        rw [← hU_mem.1.apply w v]; exact mul_self_pos.mpr hUvw_ne
      have hf_sq : f v ^ 2 = U v v * U v v := by dsimp [f]; split_ifs <;> ring
      linarith
    let s : V → ℝ := fun v ↦ (Real.sqrt (1 - f v ^ 2))⁻¹
    have hs_pos (v : V) : 0 < s v :=
      inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hf_sq_lt_one v)))
    have hs_sq (v : V) : s v * s v * (1 - f v ^ 2) = 1 := by
      have hpos : 0 < 1 - f v ^ 2 := sub_pos.mpr (hf_sq_lt_one v)
      have hsq := Real.mul_self_sqrt hpos.le
      dsimp [s]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith [hsq]
    have hs_reach {u v : V} (hr : G.Reachable u v) : s u = s v := by simp only [s, hf_reach hr]
    let B : Matrix X Y ℝ := Matrix.of fun x y ↦ s x.1 * U x.1 y.1
    have hB_qual : B ∈ qualitativeClass (bigraphPattern G X Y) := fun x y ↦ by
      have hxy : x.1 ≠ y.1 := fun h ↦ Set.disjoint_left.mp hbip.disjoint x.2 (h ▸ y.2)
      simp only [B, Matrix.of_apply, mul_ne_zero_iff, (hs_pos x.1).ne', ne_eq, not_false_eq_true,
        true_and, hU_mem.2 x.1 y.1 hxy, bigraphPattern_apply]
    have hXX {a b : X} (hab : a ≠ b) : U a.1 b.1 = 0 :=
      not_ne_iff.mp ((hU_mem.2 a.1 b.1 (fun h ↦ hab (Subtype.ext h))).not.mpr
        fun hadj ↦ Set.disjoint_left.mp hbip.disjoint b.2 (hbip.mem_of_mem_adj a.2 hadj))
    have hYY {a b : Y} (hab : a ≠ b) : U a.1 b.1 = 0 :=
      not_ne_iff.mp ((hU_mem.2 a.1 b.1 (fun h ↦ hab (Subtype.ext h))).not.mpr
        fun hadj ↦ Set.disjoint_right.mp hbip.disjoint b.2 (hbip.mem_of_mem_adj' a.2 hadj.symm))
    have hblock_X (x₁ x₂ : X) :
        (∑ y : Y, U x₁.1 y.1 * U y.1 x₂.1) = if x₁ = x₂ then 1 - f x₁.1 ^ 2 else 0 := by
      have hmul : (U * U) x₁.1 x₂.1 =
          (∑ x : X, U x₁.1 x.1 * U x.1 x₂.1) + ∑ y : Y, U x₁.1 y.1 * U y.1 x₂.1 := by
        rw [Matrix.mul_apply]; exact sum_bipart_split hbip.disjoint hcov _
      have hsumX : (∑ x : X, U x₁.1 x.1 * U x.1 x₂.1) =
          if x₁ = x₂ then U x₁.1 x₁.1 * U x₁.1 x₁.1 else 0 := by
        rw [Finset.sum_eq_single x₁ (fun x _ hx ↦ by rw [hXX hx.symm, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hx : x₁ = x₂ <;> simp [hx, hXX]
      have hUU_entry : (U * U) x₁.1 x₂.1 = if x₁ = x₂ then 1 else 0 := by
        rw [hUU, Matrix.one_apply]; by_cases hx : x₁ = x₂ <;> simp [hx, Subtype.coe_inj]
      have hfsq : f x₁.1 ^ 2 = U x₁.1 x₁.1 * U x₁.1 x₁.1 := by simp [f, x₁.2, sq]
      rw [hUU_entry, hsumX] at hmul; split_ifs at hmul ⊢ <;> linarith
    have hblock_Y (y₁ y₂ : Y) :
        (∑ x : X, U y₁.1 x.1 * U x.1 y₂.1) = if y₁ = y₂ then 1 - f y₁.1 ^ 2 else 0 := by
      have hmul : (U * U) y₁.1 y₂.1 =
          (∑ x : X, U y₁.1 x.1 * U x.1 y₂.1) + ∑ y : Y, U y₁.1 y.1 * U y.1 y₂.1 := by
        rw [Matrix.mul_apply]; exact sum_bipart_split hbip.disjoint hcov _
      have hsumY : (∑ y : Y, U y₁.1 y.1 * U y.1 y₂.1) =
          if y₁ = y₂ then U y₁.1 y₁.1 * U y₁.1 y₁.1 else 0 := by
        rw [Finset.sum_eq_single y₁ (fun y _ hy ↦ by rw [hYY hy.symm, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hy : y₁ = y₂ <;> simp [hy, hYY]
      have hUU_entry : (U * U) y₁.1 y₂.1 = if y₁ = y₂ then 1 else 0 := by
        rw [hUU, Matrix.one_apply]; by_cases hy : y₁ = y₂ <;> simp [hy, Subtype.coe_inj]
      have hfsq : f y₁.1 ^ 2 = U y₁.1 y₁.1 * U y₁.1 y₁.1 := by
        simp [f, Set.disjoint_right.mp hbip.disjoint y₁.2, sq]
      rw [hUU_entry, hsumY] at hmul; split_ifs at hmul ⊢ <;> linarith
    have hBB₁ : Bᵀ * B = 1 := by
      ext y₁ y₂; rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm (x : X) : Bᵀ y₁ x * B x y₂ = s y₁.1 * s y₁.1 * (U y₁.1 x.1 * U x.1 y₂.1) := by
        simp only [B, Matrix.transpose_apply, Matrix.of_apply]
        by_cases h0 : U x.1 y₁.1 = 0
        · rw [h0, hU_mem.1.apply x.1 y₁.1, h0]; ring
        · have hadj := (hU_mem.2 x.1 y₁.1
            fun h ↦ Set.disjoint_left.mp hbip.disjoint x.2 (h ▸ y₁.2)).mp h0
          rw [hs_reach hadj.reachable, hU_mem.1.apply y₁.1 x.1]; ring
      simp_rw [hterm, ← Finset.mul_sum, hblock_Y y₁ y₂]
      split_ifs with hy <;> [exact hs_sq y₁.1; ring]
    have hBB₂ : B * Bᵀ = 1 := by
      ext x₁ x₂; rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm (y : Y) : B x₁ y * Bᵀ y x₂ = s x₁.1 * s x₁.1 * (U x₁.1 y.1 * U y.1 x₂.1) := by
        simp only [B, Matrix.transpose_apply, Matrix.of_apply]
        by_cases h01 : U x₁.1 y.1 = 0
        · rw [h01]; ring
        · by_cases h02 : U x₂.1 y.1 = 0
          · rw [h02, hU_mem.1.apply x₂.1 y.1, h02]; ring
          · have hr : G.Reachable x₁.1 x₂.1 :=
              ((hU_mem.2 x₁.1 y.1 fun h ↦ Set.disjoint_left.mp hbip.disjoint x₁.2 (h ▸ y.2)).mp
                h01).reachable.trans ((hU_mem.2 x₂.1 y.1 fun h ↦
                  Set.disjoint_left.mp hbip.disjoint x₂.2 (h ▸ y.2)).mp h02).reachable.symm
            rw [hs_reach hr, hU_mem.1.apply y.1 x₂.1]; ring
      simp_rw [hterm, ← Finset.mul_sum, hblock_X x₁ x₂]
      split_ifs with hx <;> [exact hs_sq x₁.1; ring]
    have horth : IsPotentiallyOrthogonalPattern (bigraphPattern G X Y) :=
      isPotentiallyOrthogonalPattern_iff.mpr ⟨B, hB_qual, hBB₁, hBB₂⟩
    exact ⟨horth.card_eq, horth⟩
  · rintro ⟨_, horth⟩
    have hq0 := (minHollowDistinctEigenvalues_eq_two_and_even_card_of_isPotentiallyHollowOrthogonal
      (isPotentiallyHollowOrthogonal_of_bigraphPattern hbip hcov horth)).1
    have hlo : 2 ≤ minDistinctEigenvalues G := by
      have := minDistinctEigenvalues_pos G
      have := mt minDistinctEigenvalues_eq_one_iff.mp hG_ne; omega
    have hhi := (minDistinctEigenvalues_le_minHollowDistinctEigenvalues G).trans_eq hq0
    omega

/-- **Example 3.12 (`main.tex:577--578`, part 1)**: $q(K_2 \sqcup K_1) = 2$. -/
theorem minDistinctEigenvalues_sum_top_two_one :
    minDistinctEigenvalues ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))) = 2 := by
  let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := by simp [G]
    rw [hbot] at hadj; exact hadj
  have hlo : 2 ≤ minDistinctEigenvalues G := by
    have := minDistinctEigenvalues_pos G
    have := mt minDistinctEigenvalues_eq_one_iff.mp hG_ne; omega
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
  let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks A₀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hA_mem : A ∈ G.symmPattern ℝ := by
    rw [mem_symmPattern_iff]
    refine ⟨by ext (i | i) (j | j) <;> simp [A, A₀, Matrix.one_apply, eq_comm], fun i j hij ↦ ?_⟩
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [A, A₀, G] at hij ⊢
    · simp [A, G]
    · simp [A, G]
    · exact absurd (congrArg Sum.inr (Subsingleton.elim i j)) hij
  have hspec : symmSpectrum A = {(-1 : ℝ)} + {1} + {1} := by
    have h2 : symmSpectrum A₀ = {(-1 : ℝ)} + {1} := by
      have h := symmSpectrum_adjMatrix_top (n := 2) (by norm_num)
      norm_num at h; simpa [A₀, Multiset.singleton_add] using h
    rw [show A = Matrix.fromBlocks A₀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      symmSpectrum_fromBlocks_zero, h2, symmSpectrum_one, Fintype.card_fin, Multiset.replicate_one]
  have hAq : distinctEigenvalueCount A = 2 := by
    rw [distinctEigenvalueCount_def, hspec, Multiset.toFinset_add, Multiset.toFinset_add,
      Multiset.toFinset_singleton]
    simp [Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)]
  exact le_antisymm ((minDistinctEigenvalues_le hA_mem).trans_eq hAq) hlo

/-- **Example 3.12 (`main.tex:577--578`, part 2)**: $K_2 \sqcup K_1$ is bipartite. -/
theorem isBipartite_sum_top_two_one :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim ![0, 1] ![0]) ?_⟩
  rintro (i | i) (j | j) hadj
  · fin_cases i <;> fin_cases j <;> simp at hadj ⊢
  · simp at hadj
  · simp at hadj
  · fin_cases i; fin_cases j; simp at hadj

/-- **Example 3.12 (`main.tex:577--578`, part 3)**: For any full-vertex bipartition `X, Y` of
$K_2 \sqcup K_1$, `|X| ≠ |Y|` and the bigraph pattern is not potentially orthogonal. -/
theorem ne_card_and_not_isPotentiallyOrthogonalPattern_sum_top_two_one
    {X Y : Set (Fin 2 ⊕ Fin 1)} [Fintype X] [Fintype Y]
    (hbip : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))).IsBipartiteWith X Y)
    (hcov : X ∪ Y = Set.univ) :
    Fintype.card X ≠ Fintype.card Y ∧
      ¬ IsPotentiallyOrthogonalPattern
        (bigraphPattern ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))) X Y) := by
  have hsum : Fintype.card X + Fintype.card Y = 3 := by
    simpa [Fintype.card_sum] using Fintype.card_congr (bipartEquiv hbip.disjoint hcov)
  have hne : Fintype.card X ≠ Fintype.card Y := by omega
  exact ⟨hne, fun h ↦ hne h.card_eq⟩

/-- **Corollary 3.13 (`\label{t:bipart-unitary-q}`)**: For any nonempty bipartite graph `G`
with no isolated vertices, `minHollowDistinctEigenvalues G = 2 ↔ minDistinctEigenvalues G = 2`. -/
theorem minHollowDistinctEigenvalues_eq_two_iff_minDistinctEigenvalues_eq_two
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v : V, ¬ G.IsIsolated v) :
    minHollowDistinctEigenvalues G = 2 ↔ minDistinctEigenvalues G = 2 := by
  classical
  constructor
  · intro hq0
    have hlo : 2 ≤ minDistinctEigenvalues G := by
      have := minDistinctEigenvalues_pos G
      have := mt minDistinctEigenvalues_eq_one_iff.mp (not_bot_of_forall_not_isIsolated hnoiso)
      omega
    have hhi := (minDistinctEigenvalues_le_minHollowDistinctEigenvalues G).trans_eq hq0
    omega
  · intro hq
    obtain ⟨X, Y, hbipXY⟩ := hbip.exists_isBipartiteWith
    have horth := ((minDistinctEigenvalues_eq_two_iff_card_eq_and_isPotentiallyOrthogonalPattern
      hnoiso hbipXY).mp hq).2
    have hcov := union_eq_univ_of_isBipartiteWith_of_forall_not_isIsolated hnoiso hbipXY
    exact (isPotentiallyHollowOrthogonal_iff_minHollowDistinctEigenvalues_eq_two_of_isBipartite
      hbip).mp (isPotentiallyHollowOrthogonal_of_bigraphPattern hbipXY hcov horth)

end BipartiteOrthogonal

/-! ### Section 3: Example 3.14 — The Spider $S(2, 1, 1)$ -/

section Spider211

private def spider211 : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private lemma spider211_adj (i j : Fin 5) :
    spider211.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) :=
  Iff.rfl

private lemma isBipartite_spider211 : spider211.IsBipartite := by
  refine ⟨Coloring.mk ![0, 1, 0, 1, 1] ?_⟩
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [spider211_adj] at hij ⊢

private lemma not_isIsolated_spider211 (v : Fin 5) : ¬ spider211.IsIsolated v := by
  rw [← exists_adj_iff_not_isIsolated]
  fin_cases v <;> [exact ⟨1, by simp [spider211_adj]⟩; exact ⟨0, by simp [spider211_adj]⟩;
    exact ⟨1, by simp [spider211_adj]⟩; exact ⟨0, by simp [spider211_adj]⟩;
    exact ⟨0, by simp [spider211_adj]⟩]

private lemma finrank_ker_le_one_of_coord_inj {K : Submodule ℝ (Fin 5 → ℝ)} (idx : Fin 5)
    (h : ∀ v ∈ K, v idx = 0 → v = 0) : Module.finrank ℝ K ≤ 1 := by
  let L : K →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1 idx, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective L := fun v w hvw ↦ Subtype.ext (sub_eq_zero.mp
    (h (v.1 - w.1) (K.sub_mem v.2 w.2) (sub_eq_zero.mpr hvw)))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private lemma finrank_ker_le_two_of_pair_inj {K : Submodule ℝ (Fin 5 → ℝ)} (i₁ i₂ : Fin 5)
    (h : ∀ v ∈ K, v i₁ = 0 → v i₂ = 0 → v = 0) : Module.finrank ℝ K ≤ 2 := by
  let L : K →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (v.1 i₁, v.1 i₂), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective L := fun v w hvw ↦ Subtype.ext (sub_eq_zero.mp
    (h (v.1 - w.1) (K.sub_mem v.2 w.2) (sub_eq_zero.mpr (congrArg Prod.fst hvw))
      (sub_eq_zero.mpr (congrArg Prod.snd hvw))))
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma eigenvalueMultiplicity_eq_finrank_ker {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    eigenvalueMultiplicity A μ =
      Module.finrank ℝ (LinearMap.ker (A - μ • (1 : Matrix V V ℝ)).mulVecLin) := by
  have hrn := (A - μ • (1 : Matrix V V ℝ)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change (A - μ • (1 : Matrix V V ℝ)).rank +
    Module.finrank ℝ (LinearMap.ker (A - μ • (1 : Matrix V V ℝ)).mulVecLin) =
      Fintype.card V at hrn
  rw [eigenvalueMultiplicity_eq_sub_rank hA μ]; omega

private lemma spider211_ker_row_eqs {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A ∈ spider211.symmPattern ℝ) (μ : ℝ) {v : Fin 5 → ℝ}
    (hv : v ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin 5) (Fin 5) ℝ)).mulVecLin) :
    ((A 0 0 - μ) * v 0 + A 0 1 * v 1 + A 0 3 * v 3 + A 0 4 * v 4 = 0) ∧
    (A 0 1 * v 0 + (A 1 1 - μ) * v 1 + A 1 2 * v 2 = 0) ∧
    (A 1 2 * v 1 + (A 2 2 - μ) * v 2 = 0) ∧
    (A 0 3 * v 0 + (A 3 3 - μ) * v 3 = 0) ∧
    (A 0 4 * v 0 + (A 4 4 - μ) * v 4 = 0) := by
  have hz {i j : Fin 5} (hij : i ≠ j) (hn : ¬ spider211.Adj i j) : A i j = 0 :=
    not_ne_iff.mp ((hA.2 i j hij).not.mpr hn)
  have h02 : A 0 2 = 0 := hz (by decide) (by simp [spider211_adj])
  have h13 : A 1 3 = 0 := hz (by decide) (by simp [spider211_adj])
  have h14 : A 1 4 = 0 := hz (by decide) (by simp [spider211_adj])
  have h23 : A 2 3 = 0 := hz (by decide) (by simp [spider211_adj])
  have h24 : A 2 4 = 0 := hz (by decide) (by simp [spider211_adj])
  have h34 : A 3 4 = 0 := hz (by decide) (by simp [spider211_adj])
  have hsym := hA.1
  have hmv : (A - μ • (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have hrow (i : Fin 5) : (∑ j : Fin 5, A i j * v j) - μ * v i = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmv i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hrow 0; rw [Fin.sum_univ_five, h02] at h; linarith
  · have h := hrow 1; rw [Fin.sum_univ_five, hsym.apply 0 1, h13, h14] at h; linarith
  · have h := hrow 2; rw [Fin.sum_univ_five, hsym.apply 0 2, h02, hsym.apply 1 2, h23, h24] at h
    linarith
  · have h := hrow 3; rw [Fin.sum_univ_five, hsym.apply 0 3, hsym.apply 1 3, h13,
      hsym.apply 2 3, h23, h34] at h; linarith
  · have h := hrow 4; rw [Fin.sum_univ_five, hsym.apply 0 4, hsym.apply 1 4, h14,
      hsym.apply 2 4, h24, hsym.apply 3 4, h34] at h; linarith

private lemma spider211_mult_le_and_eq_two_imp {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A ∈ spider211.symmPattern ℝ) (μ : ℝ) :
    eigenvalueMultiplicity A μ ≤ 2 ∧
      (eigenvalueMultiplicity A μ = 2 → μ = A 3 3 ∧ μ = A 4 4) := by
  have ha01 : A 0 1 ≠ 0 := (hA.2 0 1 (by decide)).mpr (by simp [spider211_adj])
  have ha12 : A 1 2 ≠ 0 := (hA.2 1 2 (by decide)).mpr (by simp [spider211_adj])
  have ha03 : A 0 3 ≠ 0 := (hA.2 0 3 (by decide)).mpr (by simp [spider211_adj])
  have ha04 : A 0 4 ≠ 0 := (hA.2 0 4 (by decide)).mpr (by simp [spider211_adj])
  have hres {a b : ℝ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 :=
    (mul_eq_zero.mp hab).resolve_left ha
  rw [eigenvalueMultiplicity_eq_finrank_ker hA.1 μ]
  by_cases h3 : μ = A 3 3 <;> by_cases h4 : μ = A 4 4
  · refine ⟨finrank_ker_le_two_of_pair_inj 2 4 fun v hv hv2 hv4 ↦ ?_, fun _ ↦ ⟨h3, h4⟩⟩
    obtain ⟨r0, _, r2, r3, _⟩ := spider211_ker_row_eqs hA μ hv
    have hv0 : v 0 = 0 := hres ha03 (by rw [← h3, sub_self, zero_mul, add_zero] at r3; exact r3)
    have hv1 : v 1 = 0 := hres ha12 (by rw [hv2, mul_zero, add_zero] at r2; exact r2)
    have hv3 : v 3 = 0 := hres ha03 (by rw [hv0, hv1, hv4] at r0; linarith)
    ext i; fin_cases i <;> assumption
  · have hle := finrank_ker_le_one_of_coord_inj 2 fun v hv hv2 ↦ by
      obtain ⟨r0, _, r2, r3, r4⟩ := spider211_ker_row_eqs hA μ hv
      have hv0 : v 0 = 0 := hres ha03 (by rw [← h3, sub_self, zero_mul, add_zero] at r3; exact r3)
      have hv4 : v 4 = 0 := hres (sub_ne_zero.mpr (Ne.symm h4))
        (by rw [hv0, mul_zero, zero_add] at r4; exact r4)
      have hv1 : v 1 = 0 := hres ha12 (by rw [hv2, mul_zero, add_zero] at r2; exact r2)
      have hv3 : v 3 = 0 := hres ha03 (by rw [hv0, hv1, hv4] at r0; linarith)
      ext i; fin_cases i <;> assumption
    exact ⟨by omega, fun h2 ↦ by omega⟩
  · have hle := finrank_ker_le_one_of_coord_inj 2 fun v hv hv2 ↦ by
      obtain ⟨r0, _, r2, r3, r4⟩ := spider211_ker_row_eqs hA μ hv
      have hv0 : v 0 = 0 := hres ha04 (by rw [← h4, sub_self, zero_mul, add_zero] at r4; exact r4)
      have hv3 : v 3 = 0 := hres (sub_ne_zero.mpr (Ne.symm h3))
        (by rw [hv0, mul_zero, zero_add] at r3; exact r3)
      have hv1 : v 1 = 0 := hres ha12 (by rw [hv2, mul_zero, add_zero] at r2; exact r2)
      have hv4 : v 4 = 0 := hres ha04 (by rw [hv0, hv1, hv3] at r0; linarith)
      ext i; fin_cases i <;> assumption
    exact ⟨by omega, fun h2 ↦ by omega⟩
  · have hle := finrank_ker_le_one_of_coord_inj 0 fun v hv hv0 ↦ by
      obtain ⟨r0, r1, _, r3, r4⟩ := spider211_ker_row_eqs hA μ hv
      have hv3 : v 3 = 0 := hres (sub_ne_zero.mpr (Ne.symm h3))
        (by rw [hv0, mul_zero, zero_add] at r3; exact r3)
      have hv4 : v 4 = 0 := hres (sub_ne_zero.mpr (Ne.symm h4))
        (by rw [hv0, mul_zero, zero_add] at r4; exact r4)
      have hv1 : v 1 = 0 := hres ha01 (by rw [hv0, hv3, hv4] at r0; linarith)
      have hv2 : v 2 = 0 := hres ha12 (by rw [hv0, hv1] at r1; linarith)
      ext i; fin_cases i <;> assumption
    exact ⟨by omega, fun h2 ↦ by omega⟩

private lemma mult_two_not_head_not_last_spider211 {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A ∈ spider211.symmPattern ℝ) {μ : ℝ} (hmult : eigenvalueMultiplicity A μ = 2) :
    (distinctEigenvalues A).head? ≠ some μ ∧ (distinctEigenvalues A).getLast? ≠ some μ := by
  have ha01 : A 0 1 ≠ 0 := (hA.2 0 1 (by decide)).mpr (by simp [spider211_adj])
  have ha12 : A 1 2 ≠ 0 := (hA.2 1 2 (by decide)).mpr (by simp [spider211_adj])
  have ha03 : A 0 3 ≠ 0 := (hA.2 0 3 (by decide)).mpr (by simp [spider211_adj])
  have h02 : A 0 2 = 0 := not_ne_iff.mp ((hA.2 0 2 (by decide)).not.mpr (by simp [spider211_adj]))
  have hsym := hA.1
  have hμ34 := (spider211_mult_le_and_eq_two_imp hA μ).2 hmult
  let M := A - μ • (1 : Matrix (Fin 5) (Fin 5) ℝ)
  let K := LinearMap.ker M.mulVecLin
  have hK_dim : Module.finrank ℝ K = 2 := by
    rw [← eigenvalueMultiplicity_eq_finrank_ker hA.1 μ]; exact hmult
  have hv0_eq (v : Fin 5 → ℝ) (hv : v ∈ K) : v 0 = 0 := by
    obtain ⟨_, _, _, r3, _⟩ := spider211_ker_row_eqs hA μ hv
    rw [← hμ34.1, sub_self, zero_mul, add_zero] at r3
    exact (mul_eq_zero.mp r3).resolve_left ha03
  have hex_u : ∃ u ∈ K, u 1 ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hle := finrank_ker_le_one_of_coord_inj 4 fun v hv hv4 ↦ by
      have hv0 := hv0_eq v hv; have hv1 := hnone v hv
      obtain ⟨r0, r1, _, _, _⟩ := spider211_ker_row_eqs hA μ hv
      have hv2 : v 2 = 0 := (mul_eq_zero.mp (by rw [hv0, hv1] at r1; linarith)).resolve_left ha12
      have hv3 : v 3 = 0 :=
        (mul_eq_zero.mp (by rw [hv0, hv1, hv4] at r0; linarith)).resolve_left ha03
      ext i; fin_cases i <;> assumption
    omega
  obtain ⟨u, huK, hu1⟩ := hex_u
  have hu0 := hv0_eq u huK
  obtain ⟨_, hu_r1, hu_r2, _, _⟩ := spider211_ker_row_eqs hA μ huK
  rw [hu0, mul_zero, zero_add] at hu_r1
  let u' : Fin 5 → ℝ := ![0, u 1, u 2, 0, 0]
  let e₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  have hu'_quad : u' ⬝ᵥ (M *ᵥ u') = 0 := by
    simp [dotProduct, Matrix.mulVec, M, Fin.sum_univ_five, u', hsym.apply 1 2]
    linear_combination u 1 * hu_r1 + u 2 * hu_r2
  have he₀u' : e₀ ⬝ᵥ (M *ᵥ u') = A 0 1 * u 1 := by
    simp [dotProduct, Matrix.mulVec, M, e₀, u', Fin.sum_univ_five, h02]
  have hu'e₀ : u' ⬝ᵥ (M *ᵥ e₀) = A 0 1 * u 1 := by
    simp [dotProduct, Matrix.mulVec, M, e₀, u', Fin.sum_univ_five, hsym.apply 0 1, hsym.apply 0 2,
      h02, mul_comm]
  have he₀_quad : e₀ ⬝ᵥ (M *ᵥ e₀) = A 0 0 - μ := by
    simp [dotProduct, Matrix.mulVec, M, e₀, Fin.sum_univ_five]
  let q : ℝ → ℝ := fun t ↦ (u' + t • e₀) ⬝ᵥ (M *ᵥ (u' + t • e₀))
  have hq_eq (t : ℝ) : q t = 2 * (A 0 1 * u 1) * t + (A 0 0 - μ) * t ^ 2 := by
    dsimp [q]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hu'_quad, he₀u', hu'e₀, he₀_quad]; ring
  let s : ℝ := A 0 1 * u 1
  let k : ℝ := |A 0 0 - μ| + 1
  have hs : s ≠ 0 := mul_ne_zero ha01 hu1
  have hk : 0 < k := by positivity
  have hnot_psd : ¬ M.PosSemidef := fun hpsd ↦ by
    have hid : 2 * s * (-s / k) + (A 0 0 - μ) * (-s / k) ^ 2 =
        (s ^ 2 / k ^ 2) * ((A 0 0 - μ) - 2 * k) := by rw [div_pow]; field_simp [hk.ne']; ring
    have hneg : q (-s / k) < 0 := by
      rw [hq_eq, hid]
      exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos hk))
        (by linarith [le_abs_self (A 0 0 - μ)])
    have hnn : 0 ≤ q (-s / k) := by
      simpa [q, star_trivial] using hpsd.dotProduct_mulVec_nonneg (u' + (-s / k) • e₀)
    linarith
  have hnot_nsd : ¬ (-M).PosSemidef := fun hpsd ↦ by
    have hid : 2 * s * (s / k) + (A 0 0 - μ) * (s / k) ^ 2 =
        (s ^ 2 / k ^ 2) * (2 * k + (A 0 0 - μ)) := by rw [div_pow]; field_simp [hk.ne']
    have hpos : 0 < q (s / k) := by
      rw [hq_eq, hid]
      exact mul_pos (div_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos hk))
        (by linarith [neg_abs_le (A 0 0 - μ)])
    have hnn : 0 ≤ -q (s / k) := by
      simpa [q, star_trivial, Matrix.neg_mulVec, dotProduct_neg] using
        hpsd.dotProduct_mulVec_nonneg (u' + (s / k) • e₀)
    linarith
  have hM_sym : M.IsSymm := hA.1.sub (isSymm_one.smul μ)
  constructor
  · intro hhead; apply hnot_psd
    rw [(isHermitian_of_isSymm hM_sym).posSemidef_iff_eigenvalues_nonneg]
    intro i; simp only [Pi.zero_apply]
    have hi_mem : (isHermitian_of_isSymm hM_sym).eigenvalues i ∈ symmSpectrum M :=
      symmSpectrum_eq_map_eigenvalues hM_sym ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [symmSpectrum_sub_smul_one hA.1 μ] at hi_mem
    obtain ⟨ν, hν, hνeq⟩ := Multiset.mem_map.mp hi_mem
    rw [← mem_distinctEigenvalues_iff] at hν
    rcases hdist : distinctEigenvalues A with _ | ⟨d₀, ds⟩
    · simp [hdist] at hhead
    · have hd₀ : d₀ = μ := by simpa [hdist] using hhead
      subst hd₀; rw [hdist] at hν
      rcases List.mem_cons.mp hν with rfl | hds
      · linarith
      · have hlt := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1 ν hds
        linarith
  · intro hlast; apply hnot_nsd
    rw [(isHermitian_of_isSymm hM_sym.neg).posSemidef_iff_eigenvalues_nonneg]
    intro i; simp only [Pi.zero_apply]
    have hi_mem : (isHermitian_of_isSymm hM_sym.neg).eigenvalues i ∈ symmSpectrum (-M) :=
      symmSpectrum_eq_map_eigenvalues hM_sym.neg ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [symmSpectrum_neg hM_sym, symmSpectrum_sub_smul_one hA.1 μ] at hi_mem
    obtain ⟨y, hy, hyeq⟩ := Multiset.mem_map.mp hi_mem
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy
    rw [← mem_distinctEigenvalues_iff] at hν
    have hle : ν ≤ μ := by
      rcases eq_or_ne ν μ with rfl | hne
      · exact le_rfl
      · obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
        have hpair := hpre ▸ pairwise_lt_distinctEigenvalues A
        rcases List.mem_append.mp (hpre ▸ hν) with hpre_mem | hsing
        · exact (List.pairwise_append.mp hpair).2.2 ν hpre_mem μ (by simp) |>.le
        · exact absurd (List.mem_singleton.mp hsing) hne
    linarith

private lemma list_length_le_sum : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := list_length_le_sum fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.sum_cons]; omega

private lemma orderedMultiplicityList_mem_of_mem_symmPattern_spider211
    {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : A ∈ spider211.symmPattern ℝ) :
    orderedMultiplicityList A ∈ ({[1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1]} : Set (List ℕ)) := by
  set m := orderedMultiplicityList A with hm_eq
  have hsum : m.sum = 5 := by simpa [hm_eq] using sum_orderedMultiplicityList hA.1
  have hpos : ∀ x ∈ m, 1 ≤ x := fun x hx ↦ pos_of_mem_orderedMultiplicityList hx
  have hle2 : ∀ x ∈ m, x ≤ 2 := fun x hx ↦ by
    rw [hm_eq, orderedMultiplicityList_def, List.mem_map] at hx
    obtain ⟨μ, _, rfl⟩ := hx; exact (spider211_mult_le_and_eq_two_imp hA μ).1
  have huniq : m.count 2 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.count 2 := by omega
    rw [hm_eq, orderedMultiplicityList_def, List.count, List.countP_map] at h2
    have hcard : 2 ≤ ((distinctEigenvalues A).filter
        fun μ ↦ eigenvalueMultiplicity A μ == 2).length := by
      rw [← List.countP_eq_length_filter]; simpa [Function.comp_def, beq_iff_eq] using h2
    obtain ⟨μ₁, μ₂, tail, hf⟩ : ∃ μ₁ μ₂ tail,
        (distinctEigenvalues A).filter (fun μ ↦ eigenvalueMultiplicity A μ == 2) =
          μ₁ :: μ₂ :: tail := by
      rcases hf : (distinctEigenvalues A).filter (fun μ ↦ eigenvalueMultiplicity A μ == 2) with
        _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [hf] at hcard
      · simp [hf] at hcard
      · exact ⟨_, _, _, rfl⟩
    have hm₁ : μ₁ ∈ (distinctEigenvalues A).filter (fun μ ↦ eigenvalueMultiplicity A μ == 2) :=
      hf ▸ by simp
    have hm₂ : μ₂ ∈ (distinctEigenvalues A).filter (fun μ ↦ eigenvalueMultiplicity A μ == 2) :=
      hf ▸ by simp
    have heq1 : μ₁ = A 3 3 := ((spider211_mult_le_and_eq_two_imp hA μ₁).2
      (by simpa using (List.mem_filter.mp hm₁).2)).1
    have heq2 : μ₂ = A 3 3 := ((spider211_mult_le_and_eq_two_imp hA μ₂).2
      (by simpa using (List.mem_filter.mp hm₂).2)).1
    have hnodup := (nodup_distinctEigenvalues A).filter (fun μ ↦ eigenvalueMultiplicity A μ == 2)
    rw [hf] at hnodup; exact (List.nodup_cons.mp hnodup).1 (by simp [heq1, heq2])
  have hnot_head : m.head? ≠ some 2 := fun hh ↦ by
    rw [hm_eq, orderedMultiplicityList_def, List.head?_map] at hh
    rcases hd : (distinctEigenvalues A).head? with _ | μ
    · simp [hd] at hh
    · simp only [hd, Option.map_some, Option.some.injEq] at hh
      exact (mult_two_not_head_not_last_spider211 hA hh).1 hd
  have hnot_last : m.getLast? ≠ some 2 := fun hl ↦ by
    rw [hm_eq, orderedMultiplicityList_def, List.getLast?_map] at hl
    rcases gl : (distinctEigenvalues A).getLast? with _ | μ
    · simp [gl] at hl
    · simp only [gl, Option.map_some, Option.some.injEq] at hl
      exact (mult_two_not_head_not_last_spider211 hA hl).2 gl
  have hlen : m.length ≤ 5 := (list_length_le_sum hpos).trans hsum.le
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | l⟩⟩⟩⟩⟩
  · simp at hsum
  · have := hle2 a (by simp); simp at hsum; omega
  · have := hle2 a (by simp); have := hle2 b (by simp); simp at hsum; omega
  · have := hle2 a (by simp); have := hle2 b (by simp); have := hle2 c (by simp)
    have : a ≠ 2 := fun h ↦ hnot_head (by simp [h])
    have : c ≠ 2 := fun h ↦ hnot_last (by simp [h])
    simp at hsum; omega
  · have := hpos a (by simp); have := hpos b (by simp)
    have := hpos c (by simp); have := hpos d (by simp)
    have := hle2 a (by simp); have := hle2 b (by simp)
    have := hle2 c (by simp); have := hle2 d (by simp)
    have : a ≠ 2 := fun h ↦ hnot_head (by simp [h])
    have : d ≠ 2 := fun h ↦ hnot_last (by simp [h])
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1 ∨ a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 1) with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
    have := hpos d (by simp); have := hpos e (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
  · simp only [List.length_cons] at hlen; omega

private lemma countP_lt_zero_le_one_of_one_le {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A.IsSymm) (h1 : 0 ≤ (isHermitian_of_isSymm hA).eigenvaluesInc 1) :
    (symmSpectrum A).countP (· < 0) ≤ 1 := by
  rw [symmSpectrum_eq_map_eigenvaluesInc hA, Multiset.countP_map, ← Finset.filter_val,
    ← Finset.card_def]
  refine (Finset.card_le_card (t := {0}) fun i hi ↦ ?_).trans (by decide)
  have hlt := (Finset.mem_filter.mp hi).2
  have hi0 : i = 0 := by
    by_contra hne
    have h1i : (1 : Fin (Fintype.card (Fin 5))) ≤ i := by
      change (1 : ℕ) ≤ i.1
      have : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    linarith [h1, (isHermitian_of_isSymm hA).eigenvaluesInc_mono h1i]
  simp [hi0]

private lemma one_two_one_one_mem_orderedMultiplicityLists_spider211 :
    [1, 2, 1, 1] ∈ orderedMultiplicityLists spider211 := by
  let A₁ : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 1, 1; 1, 1, 1, 0, 0; 0, 1, 1, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0]
  have hA₁_mem : A₁ ∈ spider211.symmPattern ℝ := by
    rw [mem_symmPattern_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [A₁, spider211_adj]
  let u₁ : Fin 5 → ℝ := ![0, 0, 0, -1, 1]
  let u₂ : Fin 5 → ℝ := ![0, -1, 1, 1, 0]
  have hu₁ : u₁ ∈ LinearMap.ker A₁.mulVecLin := LinearMap.mem_ker.mpr <| by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, A₁, u₁]
  have hu₂ : u₂ ∈ LinearMap.ker A₁.mulVecLin := LinearMap.mem_ker.mpr <| by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, A₁, u₂]
  have hli : LinearIndependent ℝ ![(⟨u₁, hu₁⟩ : LinearMap.ker A₁.mulVecLin), ⟨u₂, hu₂⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun (congrArg Subtype.val hc)
    have hc₁ : c 0 = 0 := by simpa [Fin.sum_univ_two, u₁, u₂] using h0 4
    have hc₂ : c 1 = 0 := by simpa [Fin.sum_univ_two, u₁, u₂] using h0 1
    fin_cases i <;> assumption
  have h2_le_ker : 2 ≤ Module.finrank ℝ (LinearMap.ker A₁.mulVecLin) := by
    simpa using hli.fintype_card_le_finrank
  have hmult0 : eigenvalueMultiplicity A₁ 0 = 2 := by
    have heq := eigenvalueMultiplicity_eq_finrank_ker hA₁_mem.1 0
    rw [zero_smul, sub_zero] at heq
    have := (spider211_mult_le_and_eq_two_imp hA₁_mem 0).1; omega
  have hmem0 : 2 ∈ orderedMultiplicityList A₁ := orderedMultiplicityList_def A₁ ▸
    List.mem_map.mpr ⟨0, mem_distinctEigenvalues_iff.mpr
      (eigenvalueMultiplicity_pos_iff.mp (by omega)), hmult0⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ := A₁.submatrix Fin.succ Fin.succ
  have hB_sym : B.IsSymm := hA₁_mem.1.submatrix Fin.succ
  have hB_psd : B.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm hB_sym) fun x ↦ by
      have heq : star x ⬝ᵥ (B *ᵥ x) = (x 0 + x 1) ^ 2 := by
        simp [B, A₁, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [heq]; exact sq_nonneg _
  let hA₁_h := isHermitian_of_isSymm hA₁_mem.1
  let hB_h := isHermitian_of_isSymm hB_sym
  let emb : Fin 4 ↪ Fin 5 := ⟨Fin.succ, fun _ _ h ↦ Fin.succ_inj.mp h⟩
  have hinter := Interlaces.submatrix hA₁_h emb
  have hB_eq := congrFun (IsHermitian.eigenvaluesInc_congr rfl hB_h (hA₁_h.submatrix emb)) 0
  have h0_le_lam1 : 0 ≤ hA₁_h.eigenvaluesInc 1 := by
    have h0_le_B : 0 ≤ hB_h.eigenvaluesInc 0 := by
      rw [IsHermitian.eigenvaluesInc_congr rfl hB_h hB_psd.isHermitian]
      exact hB_psd.eigenvaluesInc_nonneg 0
    exact (h0_le_B.trans_eq hB_eq).trans (hinter.eigenvaluesInc_le 0)
  have homl : orderedMultiplicityList A₁ = [1, 2, 1, 1] := by
    rcases orderedMultiplicityList_mem_of_mem_symmPattern_spider211 hA₁_mem with h | h | h
    · exact h
    · exfalso
      have hlen_d : (distinctEigenvalues A₁).length = 4 := by
        rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, h]; rfl
      obtain ⟨μ₀, μ₁, μ₂, μ₃, hdist⟩ :
          ∃ μ₀ μ₁ μ₂ μ₃, distinctEigenvalues A₁ = [μ₀, μ₁, μ₂, μ₃] := by
        rcases hd : distinctEigenvalues A₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
          first | exact ⟨_, _, _, _, rfl⟩ |
            (simp only [hd, List.length_nil, List.length_cons] at hlen_d; omega)
      have hpair := hdist ▸ pairwise_lt_distinctEigenvalues A₁
      have h01 : μ₀ < μ₁ := (List.pairwise_cons.mp hpair).1 μ₁ (by simp)
      have h12 : μ₁ < μ₂ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 μ₂ (by simp)
      have hμ₂ : μ₂ = 0 := by
        have hm0 := orderedMultiplicityList_def A₁ ▸ h
        rw [hdist] at hm0; simp only [List.map_cons, List.cons.injEq] at hm0
        have h0_mem : (0 : ℝ) ∈ distinctEigenvalues A₁ :=
          mem_distinctEigenvalues_iff.mpr (eigenvalueMultiplicity_pos_iff.mp (by omega))
        rw [hdist] at h0_mem
        rcases by simpa using h0_mem with rfl | rfl | rfl | rfl
        · linarith [hm0.1]
        · linarith [hm0.2.1]
        · rfl
        · linarith [hm0.2.2.2.1]
      have hspec : symmSpectrum A₁ = (([μ₀, μ₁, μ₂, μ₂, μ₃] : List ℝ) : Multiset ℝ) := by
        rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A₁, h, hdist]; rfl
      have hneg_ge2 : 2 ≤ (symmSpectrum A₁).countP (· < 0) := by
        have h0_neg : μ₀ < 0 := by linarith
        have h1_neg : μ₁ < 0 := by linarith
        rw [hspec, Multiset.coe_countP]
        simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
        split_ifs <;> omega
      have hneg_le1 := countP_lt_zero_le_one_of_one_le hA₁_mem.1 h0_le_lam1
      omega
    · exfalso; rw [Set.mem_singleton_iff] at h; simp [h] at hmem0
  exact mem_orderedMultiplicityLists_iff.mpr ⟨A₁, hA₁_mem, homl⟩

private lemma one_two_one_one_notMem_hollowOrderedMultiplicityLists_spider211 :
    [1, 2, 1, 1] ∉ hollowOrderedMultiplicityLists spider211 := fun hmem ↦ by
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  have hrev := orderedMultiplicityList_reverse_of_isBipartite isBipartite_spider211 hA
  rw [homl] at hrev; simp at hrev

private lemma one_one_two_one_notMem_hollowOrderedMultiplicityLists_spider211 :
    [1, 1, 2, 1] ∉ hollowOrderedMultiplicityLists spider211 := fun hmem ↦ by
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  have hrev := orderedMultiplicityList_reverse_of_isBipartite isBipartite_spider211 hA
  rw [homl] at hrev; simp at hrev

private lemma hollowOrderedMultiplicityLists_spider211_fin :
    hollowOrderedMultiplicityLists spider211 = {[1, 1, 1, 1, 1]} := by
  have heq_all : ∀ {A : Matrix (Fin 5) (Fin 5) ℝ}, A ∈ hollowSymmPattern spider211 ℝ →
      orderedMultiplicityList A = [1, 1, 1, 1, 1] := fun hA ↦ by
    have hmem := orderedMultiplicityList_mem_of_mem_symmPattern_spider211
      (mem_hollowSymmPattern_iff.mp hA).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · exact absurd (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨_, hA, h⟩)
        one_two_one_one_notMem_hollowOrderedMultiplicityLists_spider211
    · exact absurd (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨_, hA, h⟩)
        one_one_two_one_notMem_hollowOrderedMultiplicityLists_spider211
    · exact h
  ext m; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
    exact Set.mem_singleton_iff.mpr (heq_all hA)
  · rw [Set.mem_singleton_iff] at hm; subst hm
    obtain ⟨m₀, hm₀⟩ := nonempty_hollowOrderedMultiplicityLists spider211
    obtain ⟨A, hA, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm₀
    exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, heq_all hA⟩

private lemma orderedMultiplicityLists_spider211_fin :
    orderedMultiplicityLists spider211 = {[1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1]} := by
  ext m; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_orderedMultiplicityLists_iff.mp hm
    exact orderedMultiplicityList_mem_of_mem_symmPattern_spider211 hA
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl
    · exact one_two_one_one_mem_orderedMultiplicityLists_spider211
    · simpa using reverse_mem_orderedMultiplicityLists
        one_two_one_one_mem_orderedMultiplicityLists_spider211
    · exact hollowOrderedMultiplicityLists_subset_orderedMultiplicityLists spider211
        (hollowOrderedMultiplicityLists_spider211_fin ▸ Set.mem_singleton _)

private def spider211IsoSpiderGraph :
    spider211 ≃g SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ) where
  toEquiv :=
    { toFun := fun i ↦ match i with
        | 0 => none | 1 => some ⟨0, ⟨0, by decide⟩⟩ | 2 => some ⟨0, ⟨1, by decide⟩⟩
        | 3 => some ⟨1, ⟨0, by decide⟩⟩ | 4 => some ⟨2, ⟨0, by decide⟩⟩
      invFun := fun v ↦ match v with
        | none => 0
        | some ⟨i, k⟩ => match i.1, k.1 with
          | 0, 0 => 1 | 0, _ => 2 | 1, _ => 3 | _, _ => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (_ | ⟨i, ⟨k, hk⟩⟩)
        · rfl
        · fin_cases i <;> dsimp at hk ⊢ <;> simp at hk
          · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
          · obtain rfl : k = 0 := by omega
            rfl
          · obtain rfl : k = 0 := by omega
            rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [spider211_adj, spiderGraph_adj_none_some, spiderGraph_adj_some_none,
        spiderGraph_adj_some_some]

/-- **Example 3.14 (`main.tex:587`)**:
`hollowOrderedMultiplicityLists (SimpleGraph.spiderGraph ![2, 1, 1]) = {[1, 1, 1, 1, 1]}`. -/
theorem hollowOrderedMultiplicityLists_spider211 :
    hollowOrderedMultiplicityLists (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) =
      {[1, 1, 1, 1, 1]} := by
  rw [← hollowOrderedMultiplicityLists_iso_eq spider211IsoSpiderGraph]
  exact hollowOrderedMultiplicityLists_spider211_fin

/-- **Example 3.14 (`main.tex:587`)**:
`orderedMultiplicityLists (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ))` equals
`{[1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1]}`. -/
theorem orderedMultiplicityLists_spider211 :
    orderedMultiplicityLists (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) =
      {[1, 2, 1, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1]} := by
  rw [← orderedMultiplicityLists_iso_eq spider211IsoSpiderGraph]
  exact orderedMultiplicityLists_spider211_fin

/-- **Example 3.14 (`main.tex:587`)**:
`minDistinctEigenvalues (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) = 4`. -/
theorem minDistinctEigenvalues_spider211 :
    minDistinctEigenvalues (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) = 4 := by
  rw [← minDistinctEigenvalues_iso_eq spider211IsoSpiderGraph]
  obtain ⟨A₁, hA₁, homl₁⟩ :=
    mem_orderedMultiplicityLists_iff.mp one_two_one_one_mem_orderedMultiplicityLists_spider211
  have hhi : minDistinctEigenvalues spider211 ≤ 4 :=
    (minDistinctEigenvalues_le hA₁).trans_eq
      (by rw [← length_orderedMultiplicityList, homl₁]; rfl)
  have hlo : 4 ≤ minDistinctEigenvalues spider211 := by
    rw [le_minDistinctEigenvalues_iff]; intro A hA
    have hmem := orderedMultiplicityList_mem_of_mem_symmPattern_spider211 hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [← length_orderedMultiplicityList]; rcases hmem with h | h | h <;> simp [h]
  omega

/-- **Example 3.14 (`main.tex:587`)**:
`minHollowDistinctEigenvalues (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) = 5`. -/
theorem minHollowDistinctEigenvalues_spider211 :
    minHollowDistinctEigenvalues (SimpleGraph.spiderGraph (![2, 1, 1] : Fin 3 → ℕ)) = 5 := by
  rw [← minHollowDistinctEigenvalues_iso_eq spider211IsoSpiderGraph]
  refine le_antisymm (minHollowDistinctEigenvalues_le_card spider211 |>.trans_eq (by simp)) ?_
  rw [le_minHollowDistinctEigenvalues_iff]; intro A hA
  have homl : orderedMultiplicityList A = [1, 1, 1, 1, 1] := by
    have hmem : orderedMultiplicityList A ∈ hollowOrderedMultiplicityLists spider211 :=
      mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, rfl⟩
    rw [hollowOrderedMultiplicityLists_spider211_fin] at hmem; exact Set.mem_singleton_iff.mp hmem
  rw [← length_orderedMultiplicityList, homl]; simp

end Spider211

/-! ### Section 4: Theorem 3.15 — Superpatterns of the Upper Hessenberg Pattern -/

section UpperHessenberg

/-- The $n \times n$ **upper Hessenberg nonzero pattern** $\mathcal{H}_n$, having `true` on and
above the subdiagonal (`i.1 ≤ j.1 + 1`). -/
def upperHessenbergPattern (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j ↦ decide (i.1 ≤ j.1 + 1)

theorem upperHessenbergPattern_def (n : ℕ) :
    upperHessenbergPattern n = fun i j ↦ decide (i.1 ≤ j.1 + 1) := by
  rfl

@[simp, grind =]
theorem upperHessenbergPattern_apply (n : ℕ) (i j : Fin n) :
    upperHessenbergPattern n i j = true ↔ i.1 ≤ j.1 + 1 := by
  rw [upperHessenbergPattern_def, decide_eq_true_eq]

/-- A pattern `Q` is a **superpattern** of `P` (equivalently `P` is a subpattern of `Q`) if
every nonzero entry of `P` is a nonzero entry of `Q`. -/
def IsSuperpattern {m n : Type*} (P Q : m → n → Bool) : Prop :=
  ∀ i j, P i j = true → Q i j = true

theorem isSuperpattern_def {m n : Type*} (P Q : m → n → Bool) :
    IsSuperpattern P Q ↔ ∀ i j, P i j = true → Q i j = true := by
  rfl

@[simp, grind =]
theorem isSuperpattern_iff {m n : Type*} {P Q : m → n → Bool} :
    IsSuperpattern P Q ↔ ∀ i j, P i j = true → Q i j = true := by
  rfl

theorem isUpperHessenberg_of_mem_qualitativeClass_upperHessenbergPattern {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ qualitativeClass (upperHessenbergPattern n)) :
    B.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  by_contra hnz
  have htrue := (mem_qualitativeClass_iff.mp hB i j).mp hnz
  rw [upperHessenbergPattern_apply] at htrue
  omega

theorem isUpperHessenberg_iff_isSuperpattern_matrixPattern {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) :
    B.IsUpperHessenberg ↔ IsSuperpattern (matrixPattern B) (upperHessenbergPattern n) := by
  rw [Matrix.isUpperHessenberg_fin_iff, isSuperpattern_iff]
  simp only [matrixPattern_apply, upperHessenbergPattern_apply]
  exact ⟨fun h i j hne ↦ by by_contra hle; exact hne (h i j (by omega)),
    fun h i j hlt ↦ by by_contra hne; exact absurd (h i j hne) (by omega)⟩

private noncomputable def coordVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private lemma coordVec_ofLp {n : ℕ} (i k : Fin n) :
    (coordVec i).ofLp k = if k = i then 1 else 0 := by simp [coordVec]

private lemma coordVec_ne_zero {n : ℕ} (i : Fin n) : coordVec i ≠ 0 := fun h0 ↦ by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) h0; simp [coordVec_ofLp] at this

private lemma inner_coordVec_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪coordVec i, x⟫_ℝ = x.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.sum_eq_single i (fun k _ hk ↦ by simp [coordVec_ofLp, hk])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [coordVec_ofLp]

private def coordSubmodule {n : ℕ} (s : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := { x | ∀ i : Fin n, i ∉ s → x.ofLp i = 0 }
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi]

private lemma coordVec_mem_coordSubmodule {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    coordVec i ∈ coordSubmodule s := fun k hk ↦ by
  rw [coordVec_ofLp, ite_eq_right_iff]; exact fun heq ↦ absurd (heq ▸ hi) hk

private lemma finrank_coordSubmodule {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank ℝ (coordSubmodule s) = s.card := by
  let e : coordSubmodule s ≃ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x i ↦ x.1.ofLp i.1
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0),
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ Subtype.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by
        dsimp; split_ifs with hi <;> [rfl; exact (x.2 i hi).symm]))
      right_inv := fun f ↦ funext fun i ↦ by simp [i.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private def projFinset {n : ℕ} (s : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ if i ∈ s then x.ofLp i else 0)
  map_add' x y := WithLp.ofLp_injective 2 (funext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi])
  map_smul' c x := WithLp.ofLp_injective 2 (funext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi])

private lemma projFinset_ofLp {n : ℕ} (s : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (projFinset s x).ofLp i = if i ∈ s then x.ofLp i else 0 := rfl

private lemma projFinset_mem_coordSubmodule {n : ℕ} (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : projFinset s x ∈ coordSubmodule s := fun i hi ↦ by
  simp [projFinset_ofLp, hi]

private lemma projFinset_eq_self_of_mem {n : ℕ} {s : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ coordSubmodule s) : projFinset s x = x :=
  WithLp.ofLp_injective 2 (funext fun i ↦ by
    dsimp [projFinset_ofLp]; split_ifs with hi <;> [rfl; exact (hx i hi).symm])

private lemma inner_projFinset_right_eq {n : ℕ} {s : Finset (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ coordSubmodule s) :
    ⟪x, projFinset s y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [projFinset_ofLp, hi, hx i]

private lemma inner_projFinset_left_eq {n : ℕ} {s : Finset (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ coordSubmodule s) :
    ⟪projFinset s x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_comm, inner_projFinset_right_eq hy, real_inner_comm]

private lemma projFinset_comp_of_subset {n : ℕ} {s t : Finset (Fin n)} (hst : s ⊆ t)
    (x : EuclideanSpace ℝ (Fin n)) : projFinset s (projFinset t x) = projFinset s x :=
  WithLp.ofLp_injective 2 (funext fun i ↦ by
    by_cases hs : i ∈ s <;> simp [projFinset_ofLp, hs, fun h ↦ hst h])

private lemma finrank_add_orthogonal_inf {n : ℕ} {Q U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hQU : Q ≤ U) : Module.finrank ℝ Q + Module.finrank ℝ ↥(Qᗮ ⊓ U) = Module.finrank ℝ U := by
  have hsup : Q ⊔ (Qᗮ ⊓ U) = U := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hQU
  have hinf : Q ⊓ (Qᗮ ⊓ U) = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left Q inf_le_left) (Submodule.inf_orthogonal_eq_bot Q).le)
  have h := Submodule.finrank_sup_add_finrank_inf_eq Q (Qᗮ ⊓ U)
  rw [hsup, hinf, finrank_bot, add_zero] at h; exact h.symm

/-- **Theorem 3.15 (`[JMN08]`, `main.tex:601--602`)**: Every superpattern `Q` of
`upperHessenbergPattern n` is potentially orthogonal (`IsPotentiallyOrthogonalPattern Q`). -/
theorem isPotentiallyOrthogonalPattern_of_isSuperpattern_upperHessenbergPattern
    {n : ℕ} {Q : Fin n → Fin n → Bool}
    (hQ : IsSuperpattern (upperHessenbergPattern n) Q) :
    IsPotentiallyOrthogonalPattern Q := by
  let S : Fin n → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i ↦ Q i j = true
  have hS_sup (j : Fin n) {i : Fin n} (hi : i.1 ≤ j.1 + 1) : i ∈ S j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hQ i j ((upperHessenbergPattern_apply n i j).mpr hi)⟩
  have hS_card (j : Fin n) : j.1 + 1 ≤ (S j).card := by
    have hsub : Finset.univ.map (Fin.castLEEmb (j.2 : j.1 + 1 ≤ n)) ⊆ S j := fun i hi ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
      exact hS_sup j (by simp)
    simpa using Finset.card_le_card hsub
  have hS_inter_card (k : ℕ) (hk1 : k + 1 < n) {j : Fin n} (hkj : k < j.1) :
      k + 2 ≤ (S ⟨k, by omega⟩ ∩ S j).card := by
    have hsub : Finset.univ.map (Fin.castLEEmb (show k + 2 ≤ n by omega)) ⊆
        S ⟨k, by omega⟩ ∩ S j := fun i hi ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_inter.mpr ⟨hS_sup _ (by simp; omega), hS_sup _ (by simp; omega)⟩
    simpa using Finset.card_le_card hsub
  have hind : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ v : Fin k → EuclideanSpace ℝ (Fin n),
        Orthonormal ℝ v ∧
        (∀ (r : Fin k) (i : Fin n), (v r).ofLp i ≠ 0 ↔ i ∈ S ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩) ∧
        (∀ (j : Fin n), k ≤ j.1 → ∀ i ∈ S j,
          coordVec i ∉ Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset (S j) (v r))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, orthonormal_iff_ite.mpr fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
        fun j _ i _ hmem ↦ ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact coordVec_ne_zero i hmem
    | succ k ih =>
      obtain ⟨v, hv_ortho, hv_supp, hv_avoid⟩ := ih (by omega)
      let kIdx : Fin n := ⟨k, hk⟩
      let Sk := S kIdx
      let Vk := coordSubmodule Sk
      let Pk : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset Sk (v r))
      let Wk : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Pkᗮ ⊓ Vk
      have hPk_le : Pk ≤ Vk := Submodule.span_le.mpr (by
        rintro _ ⟨r, rfl⟩; exact projFinset_mem_coordSubmodule Sk (v r))
      have hPk_dim : Module.finrank ℝ Pk ≤ k := (finrank_range_le_card _).trans (by simp)
      have hWk_add := finrank_add_orthogonal_inf hPk_le
      have hVk_dim : Module.finrank ℝ Vk = Sk.card := finrank_coordSubmodule Sk
      have hWk_ge1 : 1 ≤ Module.finrank ℝ Wk := by
        have hsc := hS_card kIdx; dsimp only [Sk, kIdx] at hVk_dim hsc
        change 1 ≤ Module.finrank ℝ ↥(Pkᗮ ⊓ Vk); omega
      let Bad := Option ({ i : Fin n // i ∈ Sk } ⊕
        Σ j : { j : Fin n // k + 1 ≤ j.1 }, { i : Fin n // i ∈ S j.1 })
      let P : Bad → Submodule ℝ Wk
        | none => ⊥
        | some (.inl ⟨i, _⟩) =>
            (LinearMap.ker (innerSL ℝ (coordVec i)).toLinearMap).comap Wk.subtype
        | some (.inr ⟨⟨j, _⟩, ⟨i, _⟩⟩) =>
            (Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset (S j) (v r)) ⊔
              ℝ ∙ coordVec i).comap ((projFinset (S j)).comp Wk.subtype)
      have hP_ne_top : ∀ idx : Bad, P idx ≠ ⊤ := by
        rintro (_ | (⟨i, hi⟩ | ⟨⟨j, hj⟩, ⟨i, hi⟩⟩))
        · intro htop
          have h0 := congrArg (fun S : Submodule ℝ Wk ↦ Module.finrank ℝ S) htop
          dsimp [P] at h0; rw [finrank_bot, finrank_top] at h0; omega
        · intro htop
          have horth : ∀ w ∈ Wk, ⟪coordVec i, w⟫_ℝ = 0 := fun w hw ↦ by
            have hmem : (⟨w, hw⟩ : Wk) ∈ P (some (.inl ⟨i, hi⟩)) := by rw [htop]; trivial
            simpa [P] using hmem
          obtain ⟨p, hp, q, hq, hsum⟩ := Pk.exists_add_mem_mem_orthogonal (coordVec i)
          have hq_Wk : q ∈ Wk :=
            ⟨hq, (eq_sub_of_add_eq' hsum.symm) ▸ Vk.sub_mem (coordVec_mem_coordSubmodule hi)
              (hPk_le hp)⟩
          have hq0 : ⟪q, q⟫_ℝ = 0 := by
            have h1 := horth q hq_Wk; rw [hsum, inner_add_left, hq p hp, zero_add] at h1; exact h1
          exact hv_avoid kIdx (le_refl k) i hi
            (by rw [hsum, inner_self_eq_zero.mp hq0, add_zero]; exact hp)
        · intro htop
          have hk1 : k + 1 < n := lt_of_le_of_lt hj j.2
          let I := Sk ∩ S j
          let U := coordSubmodule I
          let Q₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
            Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset I (v r))
          have hQ₀_le : Q₀ ≤ U := Submodule.span_le.mpr (by
            rintro _ ⟨r, rfl⟩; exact projFinset_mem_coordSubmodule I (v r))
          have hU_dim : Module.finrank ℝ U = I.card := finrank_coordSubmodule I
          have hI_card : k + 2 ≤ I.card := hS_inter_card k hk1 (by omega)
          have hQ₀_dim : Module.finrank ℝ Q₀ ≤ k := (finrank_range_le_card _).trans (by simp)
          have hUQ_add := finrank_add_orthogonal_inf hQ₀_le
          have hUQ_ge2 : 2 ≤ Module.finrank ℝ ↥(Q₀ᗮ ⊓ U) := by omega
          let Pkj : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
            Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset (S j) (v r))
          have hsub_Wk : Q₀ᗮ ⊓ U ≤ Wk := fun z ⟨hzQ, hzU⟩ ↦ by
            refine ⟨?_, fun l hl ↦ hzU l fun hmem ↦ hl (Finset.mem_inter.mp hmem).1⟩
            intro y hy
            refine Submodule.span_induction (p := fun y _ ↦ ⟪y, z⟫_ℝ = 0) ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨r, rfl⟩
              have hzVk : z ∈ Vk := fun l hl ↦ hzU l fun hmem ↦ hl (Finset.mem_inter.mp hmem).1
              rw [inner_projFinset_left_eq hzVk, ← inner_projFinset_left_eq hzU]
              exact hzQ _ (Submodule.subset_span ⟨r, rfl⟩)
            · simp
            · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
            · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
          have hsub_M : Q₀ᗮ ⊓ U ≤ Q₀ᗮ ⊓ (Q₀ ⊔ ℝ ∙ projFinset I (coordVec i)) := by
            intro z ⟨hzQ, hzU⟩; refine ⟨hzQ, ?_⟩
            have hmem_P : (⟨z, hsub_Wk ⟨hzQ, hzU⟩⟩ : Wk) ∈
                P (some (.inr ⟨⟨j, hj⟩, ⟨i, hi⟩⟩)) := by rw [htop]; trivial
            have hz_Sj : z ∈ coordSubmodule (S j) := fun l hl ↦
              hzU l fun hmem ↦ hl (Finset.mem_inter.mp hmem).2
            have hz_in : z ∈ Pkj ⊔ ℝ ∙ coordVec i := by
              simpa [P, Pkj, projFinset_eq_self_of_mem hz_Sj] using hmem_P
            obtain ⟨p, hp, w', hw', hsum⟩ := Submodule.mem_sup.mp hz_in
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
            have hp_proj : projFinset I p ∈ Q₀ := by
              refine Submodule.span_induction (p := fun p _ ↦ projFinset I p ∈ Q₀) ?_ ?_ ?_ ?_ hp
              · rintro _ ⟨r, rfl⟩
                rw [projFinset_comp_of_subset Finset.inter_subset_right]
                exact Submodule.subset_span ⟨r, rfl⟩
              · simp
              · intro a b _ _ ha hb; rw [map_add]; exact Q₀.add_mem ha hb
              · intro a x _ hx; rw [map_smul]; exact Q₀.smul_mem a hx
            rw [← projFinset_eq_self_of_mem hzU, ← hsum, map_add, map_smul]
            exact Submodule.add_mem _ (Submodule.mem_sup_left hp_proj)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
          have hM_dim : Module.finrank ℝ ↥(Q₀ ⊔ ℝ ∙ projFinset I (coordVec i)) ≤
              Module.finrank ℝ Q₀ + 1 := by
            have h1 := Submodule.finrank_add_le_finrank_add_finrank Q₀
              (ℝ ∙ projFinset I (coordVec i))
            have h2 : Module.finrank ℝ (ℝ ∙ projFinset I (coordVec i)) ≤ 1 :=
              (finrank_span_le_card {projFinset I (coordVec i)}).trans (by simp)
            omega
          have hMQ_top : (Q₀ ⊔ ℝ ∙ projFinset I (coordVec i)) ⊔ Q₀ᗮ = ⊤ := by
            rw [eq_top_iff, ← Q₀.sup_orthogonal_of_hasOrthogonalProjection]
            exact sup_le (le_trans le_sup_left le_sup_left) le_sup_right
          have hMQ_inf : Module.finrank ℝ ↥(Q₀ᗮ ⊓ (Q₀ ⊔ ℝ ∙ projFinset I (coordVec i))) ≤ 1 := by
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq
              (Q₀ ⊔ ℝ ∙ projFinset I (coordVec i)) Q₀ᗮ
            have hQ₀_orth : Module.finrank ℝ Q₀ + Module.finrank ℝ ↥Q₀ᗮ = n := by
              simpa using Q₀.finrank_add_finrank_orthogonal
            rw [hMQ_top, finrank_top] at hadd
            have hE_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
            rw [inf_comm] at hadd; omega
          have hle_M := Submodule.finrank_mono hsub_M; omega
      obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP_ne_top
      have hw_ne : (w : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦
        hw none (by dsimp only [P]; rw [Submodule.mem_bot]; exact Subtype.ext h0)
      have hnorm_ne : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
      let vk : EuclideanSpace ℝ (Fin n) := ‖(w : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        (w : EuclideanSpace ℝ (Fin n))
      have hvk_Vk : vk ∈ Vk := Vk.smul_mem _ w.2.2
      have hvk_Pk : vk ∈ Pkᗮ := Pkᗮ.smul_mem _ w.2.1
      have hvk_norm : ‖vk‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
      refine ⟨(Fin.snoc v vk : Fin (k + 1) → EuclideanSpace ℝ (Fin n)), ?_, ?_, ?_⟩
      · rw [orthonormal_iff_ite]; intro r₁ r₂
        refine Fin.lastCases ?_ (fun r₁' ↦ ?_) r₁ <;> refine Fin.lastCases ?_ (fun r₂' ↦ ?_) r₂
        · simp [hvk_norm]
        · have hne : (Fin.last k : Fin (k + 1)) ≠ r₂'.castSucc := (Fin.castSucc_lt_last r₂').ne'
          have hzero : ⟪vk, v r₂'⟫_ℝ = 0 := by
            rw [← inner_projFinset_right_eq hvk_Vk, real_inner_comm]
            exact hvk_Pk _ (Submodule.subset_span ⟨r₂', rfl⟩)
          simpa [hne] using hzero
        · have hne : r₁'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last r₁').ne
          have hzero : ⟪v r₁', vk⟫_ℝ = 0 := by
            rw [← inner_projFinset_left_eq hvk_Vk]
            exact hvk_Pk _ (Submodule.subset_span ⟨r₁', rfl⟩)
          simpa [hne] using hzero
        · simpa [Fin.castSucc_inj] using (orthonormal_iff_ite.mp hv_ortho) r₁' r₂'
      · intro r i; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp only [Fin.snoc_last, Fin.val_last]
          refine ⟨fun hne ↦ by by_contra hni; exact hne (hvk_Vk i hni), fun hi ↦ ?_⟩
          have hdot : ⟪coordVec i, (w : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 := fun h0 ↦
            hw (some (.inl ⟨i, hi⟩)) (by simpa [P] using h0)
          rw [← inner_coordVec_left i vk, real_inner_smul_right]
          exact mul_ne_zero (inv_ne_zero hnorm_ne) hdot
        · simpa using hv_supp r' i
      · intro j hj i hi hmem
        have hrange : Set.range (fun r : Fin (k + 1) ↦
            projFinset (S j) ((Fin.snoc v vk : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) r)) =
            Set.range (fun r : Fin k ↦ projFinset (S j) (v r)) ∪ {projFinset (S j) vk} := by
          ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨fun ⟨r, hr⟩ ↦ ?_,
            fun h ↦ h.elim (fun ⟨r', hr'⟩ ↦ ⟨r'.castSucc, by simpa using hr'⟩)
              fun hr ↦ ⟨Fin.last k, by simpa using hr.symm⟩⟩
          revert hr; refine Fin.lastCases (fun hr ↦ Or.inr (by simpa using hr.symm))
            (fun r' hr ↦ Or.inl ⟨r', by simpa using hr⟩) r
        rw [hrange, Submodule.span_union, Submodule.mem_sup] at hmem
        obtain ⟨p, hp, z, hz, hsum⟩ := hmem
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [zero_smul, add_zero] at hsum; exact hv_avoid j (by omega) i hi (hsum ▸ hp)
        · have hw_in : projFinset (S j) (w : EuclideanSpace ℝ (Fin n)) ∈
              Submodule.span ℝ (Set.range fun r : Fin k ↦ projFinset (S j) (v r)) ⊔
                ℝ ∙ coordVec i := by
            have hvk_proj : projFinset (S j) vk = c⁻¹ • coordVec i + (-c⁻¹) • p := by
              rw [← hsum, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_smul]; abel
            have hw_eq : projFinset (S j) (w : EuclideanSpace ℝ (Fin n)) =
                ‖(w : EuclideanSpace ℝ (Fin n))‖ • projFinset (S j) vk := by
              dsimp [vk]; rw [map_smul, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
            rw [hw_eq, hvk_proj, smul_add, smul_smul, smul_smul]
            exact Submodule.add_mem _
              (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
              (Submodule.mem_sup_left (Submodule.smul_mem _ _ hp))
          exact hw (some (.inr ⟨⟨j, hj⟩, ⟨i, hi⟩⟩)) hw_in
  obtain ⟨v, hv_ortho, hv_supp, _⟩ := hind n (le_refl n)
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (v j).ofLp i
  refine isPotentiallyOrthogonalPattern_square_iff.mpr ⟨U, fun i j ↦ ?_, ?_⟩
  · simpa [U, S] using hv_supp j i
  · ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := (orthonormal_iff_ite.mp hv_ortho) j₁ j₂
    have heq : (∑ i : Fin n, Uᵀ j₁ i * U i j₂) = ⟪v j₁, v j₂⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [U, mul_comm]
    rw [heq, hinner]

end UpperHessenberg

end Papers.arxiv_2202_02633
