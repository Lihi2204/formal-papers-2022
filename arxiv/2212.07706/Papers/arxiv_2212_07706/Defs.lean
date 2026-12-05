/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.GaleRyser.Switching
public import Mathlib.Data.Set.Card

/-!
# Binary Matrix Switching Digraphs, Nested Matrices, Zebras, and Anti-Zebras

Foundational definitions and theorems for the oriented checkerboard-switching digraph $G(R, C)$ on
the class $\mathcal{M}(R, C)$ of $p \times q$ binary matrices with prescribed row sums $R$ and
column sums $C$, formalizing Section 1 and Section 2.1 (definitions and Propositions 1–2 /
Corollary 1) of Ellison, Jouve, and Stone, *Switching Checkerboards* (`arXiv:2212.07706`):

1. **Binary matrix class $\mathcal{M}(R, C)$, checkerboards, and Ryser's theorem**:
   `binaryMatrixSet`, `HasPosCheckerboard`, `HasNegCheckerboard`, `HasCheckerboard`, permutation
   invariance, zero-sum differences, and `ryser_switching`.
2. **Oriented switching digraph $G(R, C)$ and weighted index $I(\mathbf{A})$**:
   `orientedMatrixDigraph`, inclusive simple-graph bridge to `Matrix.AdjCheckerboardSwitch`,
   source/sink characterizations, `weightedIndexSum`, acyclicity, connectedness, and reachable
   sources and sinks.
3. **Nested and anti-nested matrices and singleton characterizations**:
   `IsNested`, `IsAntiNested`, `isNested_iff_not_hasCheckerboard`, and singleton characterizations
   of $\mathcal{M}(R, C)$ via row/column degree sorting.
4. **Complement, vertical reflection, zebras, split zebras, and anti-zebras**:
   `binaryComplement`, `verticalReflection`, `IsZebra`, `IsHorizSplitZebra`, `IsVertSplitZebra`,
   `IsSplitZebra`, `IsAntiZebra`, `IsHorizSplitAntiZebra`, `IsVertSplitAntiZebra`, and
   `IsSplitAntiZebra` (the $6 \times 6$ Example 1 matrices live in
   `Papers.arxiv_2212_07706.Zebra`).

## Main declarations

* `Papers.arxiv_2212_07706.binaryMatrixSet`,
  `Papers.arxiv_2212_07706.mem_binaryMatrixSet_iff`,
  `Papers.arxiv_2212_07706.ryser_switching`
* `Papers.arxiv_2212_07706.HasPosCheckerboard`,
  `Papers.arxiv_2212_07706.HasNegCheckerboard`,
  `Papers.arxiv_2212_07706.HasCheckerboard`,
  `Papers.arxiv_2212_07706.hasCheckerboard_submatrix_equiv_iff`,
  `Papers.arxiv_2212_07706.hasCheckerboard_submatrix_perm_iff`
* `Papers.arxiv_2212_07706.orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.toSimpleGraphInclusive_orientedMatrixDigraph_adj`,
  `Papers.arxiv_2212_07706.isSource_orientedMatrixDigraph_iff`,
  `Papers.arxiv_2212_07706.isSink_orientedMatrixDigraph_iff`
* `Papers.arxiv_2212_07706.weightedIndexSum`,
  `Papers.arxiv_2212_07706.weightedIndexSum_posSwitch`,
  `Papers.arxiv_2212_07706.isAcyclic_orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.connected_orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.connected_and_isAcyclic_orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.exists_isSource_orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.exists_isSink_orientedMatrixDigraph`
* `Papers.arxiv_2212_07706.IsNested`, `Papers.arxiv_2212_07706.IsAntiNested`,
  `Papers.arxiv_2212_07706.isNested_iff_not_hasCheckerboard`,
  `Papers.arxiv_2212_07706.existsUnique_mem_binaryMatrixSet_iff_perm`,
  `Papers.arxiv_2212_07706.existsUnique_mem_binaryMatrixSet_iff`,
  `Papers.arxiv_2212_07706.ncard_binaryMatrixSet_eq_one_iff`,
  `Papers.arxiv_2212_07706.subsingleton_binaryMatrixSet_iff`
* `Papers.arxiv_2212_07706.binaryComplement`,
  `Papers.arxiv_2212_07706.verticalReflection`, `Papers.arxiv_2212_07706.IsZebra`,
  `Papers.arxiv_2212_07706.IsHorizSplitZebra`,
  `Papers.arxiv_2212_07706.isHorizSplitZebra_iff_exists_split`,
  `Papers.arxiv_2212_07706.isHorizSplitZebra_iff_exists_threshold`,
  `Papers.arxiv_2212_07706.IsVertSplitZebra`,
  `Papers.arxiv_2212_07706.isVertSplitZebra_iff_transpose`,
  `Papers.arxiv_2212_07706.IsSplitZebra`
* `Papers.arxiv_2212_07706.IsAntiZebra`,
  `Papers.arxiv_2212_07706.IsHorizSplitAntiZebra`,
  `Papers.arxiv_2212_07706.IsVertSplitAntiZebra`,
  `Papers.arxiv_2212_07706.IsSplitAntiZebra`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Sections 1 and 2.1 (lines 150–232):

* `\label{sec:Pos-Neg}` (lines 150–175): `HasPosCheckerboard`, `HasNegCheckerboard`,
  `HasCheckerboard`, `sub_mem_zeroRowColSumSubmodule_of_mem_binaryMatrixSet`, together with
  `Matrix.switchingMatrix`, `Matrix.unitarySwitchingMatrix`,
  `Matrix.switchingMatrix_eq_sum_unitarySwitchingMatrix`,
  `Matrix.linearIndependent_unitarySwitchingMatrix`, and `Matrix.basisZeroRowColSumSubmodule` from
  `PaperLib.Combinatorics.GaleRyser.Switching`.
* `\label{ryser}` (Theorem 1, lines 162–164): `ryser_switching`.
* `\label{sec:OGM}` (lines 184–204): `binaryMatrixSet`, `orientedMatrixDigraph`,
  `toSimpleGraphInclusive_orientedMatrixDigraph_adj`, `isSource_orientedMatrixDigraph_iff`,
  `isSink_orientedMatrixDigraph_iff`, `weightedIndexSum`, `weightedIndexSum_posSwitch`.
* `\label{acyclic}` (Proposition 1, lines 189–197): `isAcyclic_orientedMatrixDigraph`,
  `connected_orientedMatrixDigraph`, `connected_and_isAcyclic_orientedMatrixDigraph`,
  `exists_isSource_orientedMatrixDigraph`, `exists_isSink_orientedMatrixDigraph`.
* `\label{nested}` (Proposition 2, lines 206–216): `IsNested`, `IsAntiNested`,
  `isNested_iff_not_hasCheckerboard`.
* `\label{singleton}` (Corollary 1, lines 218–224): `existsUnique_mem_binaryMatrixSet_iff_perm`,
  `existsUnique_mem_binaryMatrixSet_iff`, `ncard_binaryMatrixSet_eq_one_iff`,
  `subsingleton_binaryMatrixSet_iff`.
* Zebras, split zebras, and anti-zebras (lines 230–232): `binaryComplement`, `verticalReflection`,
  `IsZebra`, `IsHorizSplitZebra`, `isHorizSplitZebra_iff_exists_split`,
  `isHorizSplitZebra_iff_exists_threshold`, `IsVertSplitZebra`, `IsSplitZebra`, `IsAntiZebra`,
  `IsHorizSplitAntiZebra`, `IsVertSplitAntiZebra`, `IsSplitAntiZebra`.

## Formalization Notes

None (in line 230, the informal formula $b_{ij} = 1 - a_{n-i,j}$ reflects rows from top to bottom
as confirmed by the explicit $6 \times 6$ matrices in Example 1, formalized on $0$-indexed `Fin p`
via `Fin.rev` as `1 - A i.rev j`).
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation Matrix

/-! ### 1. Binary matrix class `ℳ(R, C)`, checkerboards, and Ryser's theorem -/

section BinaryMatrixSet
variable {p q : ℕ}

/-- The set `ℳ(R, C)` of `p × q` `{0, 1}`-valued matrices with prescribed row sums `R` and column
sums `C`. -/
def binaryMatrixSet (R : Fin p → ℕ) (C : Fin q → ℕ) : Set (Matrix (Fin p) (Fin q) ℕ) :=
  {A | A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = C}
lemma binaryMatrixSet_def (R : Fin p → ℕ) (C : Fin q → ℕ) :
    binaryMatrixSet R C = {A | A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = C} := rfl
@[simp, grind =] theorem mem_binaryMatrixSet_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} :
    A ∈ binaryMatrixSet R C ↔ A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = C := Iff.rfl

/-- `binaryMatrixSet R C` is always finite, since every member has `{0, 1}` entries. -/
instance finite_binaryMatrixSet (R : Fin p → ℕ) (C : Fin q → ℕ) :
    Finite (binaryMatrixSet R C) := by
  refine Finite.of_injective
    (fun (A : binaryMatrixSet R C) (i : Fin p) (j : Fin q) ↦
      (⟨A.1 i j, Nat.lt_succ_of_le ((isZeroOneValued_nat_iff_le_one A.1).mp A.2.1 i j)⟩ : Fin 2))
    fun A B h ↦ Subtype.ext <| Matrix.ext fun i j ↦ congrArg Fin.val (congr_fun (congr_fun h i) j)

/-- `binaryMatrixSet R C` is a finite set in `Matrix (Fin p) (Fin q) ℕ`. -/
theorem setFinite_binaryMatrixSet (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (binaryMatrixSet R C).Finite := Set.toFinite (binaryMatrixSet R C)

theorem transpose_mem_binaryMatrixSet_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} :
    Aᵀ ∈ binaryMatrixSet C R ↔ A ∈ binaryMatrixSet R C := by
  simp only [mem_binaryMatrixSet_iff, rowSum_transpose, colSum_transpose]
  exact and_congr ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩ and_comm

/-- Permuting rows by `σ` and columns by `τ` maps `binaryMatrixSet R C` bijectively onto
`binaryMatrixSet (R ∘ σ) (C ∘ τ)`. -/
theorem submatrix_mem_binaryMatrixSet_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    A.submatrix σ τ ∈ binaryMatrixSet (R ∘ σ) (C ∘ τ) ↔ A ∈ binaryMatrixSet R C := by
  simp only [mem_binaryMatrixSet_iff, isZeroOneValued_submatrix_equiv_iff]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact ⟨fun h ↦ funext fun i ↦ by simpa [rowSum_submatrix_equiv] using congr_fun h (σ.symm i),
      fun h ↦ funext fun i ↦ by simp [rowSum_submatrix_equiv, h]⟩
  · exact ⟨fun h ↦ funext fun j ↦ by simpa [colSum_submatrix_equiv] using congr_fun h (τ.symm j),
      fun h ↦ funext fun j ↦ by simp [colSum_submatrix_equiv, h]⟩

lemma PosSwitchStep.mem_binaryMatrixSet {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C) (h : PosSwitchStep A A') :
    A' ∈ binaryMatrixSet R C :=
  ⟨h.isZeroOneValued hA.1, h.rowSum_eq.trans hA.2.1, h.colSum_eq.trans hA.2.2⟩
lemma AdjCheckerboardSwitch.mem_binaryMatrixSet {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (h : AdjCheckerboardSwitch A A') : A' ∈ binaryMatrixSet R C :=
  ⟨h.isZeroOneValued hA.1, h.rowSum_eq.trans hA.2.1, h.colSum_eq.trans hA.2.2⟩
lemma reflTransGen_posSwitchStep_mem_binaryMatrixSet {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (h : ReflTransGen PosSwitchStep A A') : A' ∈ binaryMatrixSet R C := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact PosSwitchStep.mem_binaryMatrixSet ih hstep
lemma reflTransGen_adjCheckerboardSwitch_mem_binaryMatrixSet {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C)
    (h : ReflTransGen AdjCheckerboardSwitch A A') : A' ∈ binaryMatrixSet R C := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact AdjCheckerboardSwitch.mem_binaryMatrixSet ih hstep

/-- For any two matrices `A, A' ∈ binaryMatrixSet R C`, their integer difference `A' - A` has
identically zero row sums and column sums, hence belongs to `zeroRowColSumSubmodule p q ℤ`. -/
theorem sub_mem_zeroRowColSumSubmodule_of_mem_binaryMatrixSet {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A ∈ binaryMatrixSet R C) (hA' : A' ∈ binaryMatrixSet R C) :
    A'.map Int.ofNat - A.map Int.ofNat ∈ zeroRowColSumSubmodule p q ℤ := by
  rw [mem_zeroRowColSumSubmodule_iff]
  have hrow : A'.rowSum = A.rowSum := hA'.2.1.trans hA.2.1.symm
  have hcol : A'.colSum = A.colSum := hA'.2.2.trans hA.2.2.symm
  constructor
  · ext i; rw [rowSum_apply, Pi.zero_apply]
    simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast, sum_sub_distrib]
    have hi : (∑ j, (A' i j : ℤ)) = ∑ j, (A i j : ℤ) := by
      exact_mod_cast (by simpa only [rowSum_apply] using congr_fun hrow i)
    omega
  · ext j; rw [colSum_apply, Pi.zero_apply]
    simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast, sum_sub_distrib]
    have hj : (∑ i, (A' i j : ℤ)) = ∑ i, (A i j : ℤ) := by
      exact_mod_cast (by simpa only [colSum_apply] using congr_fun hcol j)
    omega

/-- **Ryser's Switching Theorem**: given any two matrices `A` and `A'` in `binaryMatrixSet R C`,
one can pass from `A` to `A'` by a finite sequence of checkerboard switches. -/
theorem ryser_switching {R : Fin p → ℕ} {C : Fin q → ℕ} {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A ∈ binaryMatrixSet R C) (hA' : A' ∈ binaryMatrixSet R C) :
    ReflTransGen AdjCheckerboardSwitch A A' :=
  reflTransGen_adjCheckerboardSwitch_of_rowSum_eq_colSum_eq hA.1 hA'.1
    (hA.2.1.trans hA'.2.1.symm) (hA.2.2.trans hA'.2.2.symm)

end BinaryMatrixSet

section CheckerboardExistence
section General
variable {α β : Type*} [LT α] [LT β]

/-- `A` contains at least one positive checkerboard `((1, 0), (0, 1))`. -/
def HasPosCheckerboard (A : Matrix α β ℕ) : Prop := ∃ i j k l, IsPosCheckerboardAt A i j k l
/-- `A` contains at least one negative checkerboard `((0, 1), (1, 0))`. -/
def HasNegCheckerboard (A : Matrix α β ℕ) : Prop := ∃ i j k l, IsNegCheckerboardAt A i j k l
/-- `A` contains at least one (positive or negative) checkerboard. -/
def HasCheckerboard (A : Matrix α β ℕ) : Prop :=
  ∃ i j k l, IsPosCheckerboardAt A i j k l ∨ IsNegCheckerboardAt A i j k l

lemma hasPosCheckerboard_def (A : Matrix α β ℕ) :
    HasPosCheckerboard A ↔ ∃ i j k l, IsPosCheckerboardAt A i j k l := Iff.rfl
lemma hasNegCheckerboard_def (A : Matrix α β ℕ) :
    HasNegCheckerboard A ↔ ∃ i j k l, IsNegCheckerboardAt A i j k l := Iff.rfl
lemma hasCheckerboard_def (A : Matrix α β ℕ) :
    HasCheckerboard A ↔
      ∃ i j k l, IsPosCheckerboardAt A i j k l ∨ IsNegCheckerboardAt A i j k l := Iff.rfl
@[simp, grind =] lemma hasPosCheckerboard_iff {A : Matrix α β ℕ} :
    HasPosCheckerboard A ↔ ∃ i j k l, IsPosCheckerboardAt A i j k l := Iff.rfl
@[simp, grind =] lemma hasNegCheckerboard_iff {A : Matrix α β ℕ} :
    HasNegCheckerboard A ↔ ∃ i j k l, IsNegCheckerboardAt A i j k l := Iff.rfl
@[simp, grind =] lemma hasCheckerboard_iff {A : Matrix α β ℕ} :
    HasCheckerboard A ↔
      ∃ i j k l, IsPosCheckerboardAt A i j k l ∨ IsNegCheckerboardAt A i j k l := Iff.rfl

/-- `A` has a checkerboard if and only if it has a positive or a negative checkerboard. -/
theorem hasCheckerboard_iff_hasPos_or_hasNeg {A : Matrix α β ℕ} :
    HasCheckerboard A ↔ HasPosCheckerboard A ∨ HasNegCheckerboard A := by
  simp only [hasCheckerboard_iff, hasPosCheckerboard_iff, hasNegCheckerboard_iff]
  exact ⟨fun ⟨i, j, k, l, h⟩ ↦ h.elim (fun hp ↦ .inl ⟨i, j, k, l, hp⟩)
      (fun hn ↦ .inr ⟨i, j, k, l, hn⟩),
    fun h ↦ h.elim (fun ⟨i, j, k, l, hp⟩ ↦ ⟨i, j, k, l, .inl hp⟩)
      (fun ⟨i, j, k, l, hn⟩ ↦ ⟨i, j, k, l, .inr hn⟩)⟩

lemma HasPosCheckerboard.hasCheckerboard {A : Matrix α β ℕ} (h : HasPosCheckerboard A) :
    HasCheckerboard A := hasCheckerboard_iff_hasPos_or_hasNeg.mpr (.inl h)
lemma HasNegCheckerboard.hasCheckerboard {A : Matrix α β ℕ} (h : HasNegCheckerboard A) :
    HasCheckerboard A := hasCheckerboard_iff_hasPos_or_hasNeg.mpr (.inr h)
theorem not_hasCheckerboard_iff {A : Matrix α β ℕ} :
    ¬ HasCheckerboard A ↔ ¬ HasPosCheckerboard A ∧ ¬ HasNegCheckerboard A := by
  rw [hasCheckerboard_iff_hasPos_or_hasNeg, not_or]

@[grind =] theorem hasPosCheckerboard_transpose_iff (A : Matrix α β ℕ) :
    HasPosCheckerboard Aᵀ ↔ HasPosCheckerboard A := by
  simp only [hasPosCheckerboard_iff, isPosCheckerboardAt_transpose_iff]
  exact ⟨fun ⟨k, l, i, j, h⟩ ↦ ⟨i, j, k, l, h⟩, fun ⟨i, j, k, l, h⟩ ↦ ⟨k, l, i, j, h⟩⟩
@[grind =] theorem hasNegCheckerboard_transpose_iff (A : Matrix α β ℕ) :
    HasNegCheckerboard Aᵀ ↔ HasNegCheckerboard A := by
  simp only [hasNegCheckerboard_iff, isNegCheckerboardAt_transpose_iff]
  exact ⟨fun ⟨k, l, i, j, h⟩ ↦ ⟨i, j, k, l, h⟩, fun ⟨i, j, k, l, h⟩ ↦ ⟨k, l, i, j, h⟩⟩
@[grind =] theorem hasCheckerboard_transpose_iff (A : Matrix α β ℕ) :
    HasCheckerboard Aᵀ ↔ HasCheckerboard A := by
  simp only [hasCheckerboard_iff_hasPos_or_hasNeg, hasPosCheckerboard_transpose_iff,
    hasNegCheckerboard_transpose_iff]

end General

section PermInvariance

private lemma hasCheckerboard_of_unordered {α β : Type*} [LinearOrder α] [LinearOrder β]
    {A : Matrix α β ℕ} {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l)
    (hpat : (A i k = 1 ∧ A j l = 1 ∧ A i l = 0 ∧ A j k = 0) ∨
      (A i k = 0 ∧ A j l = 0 ∧ A i l = 1 ∧ A j k = 1)) : HasCheckerboard A := by
  have hrow : ∀ {a b : α}, a < b →
      ((A a k = 1 ∧ A b l = 1 ∧ A a l = 0 ∧ A b k = 0) ∨
        (A a k = 0 ∧ A b l = 0 ∧ A a l = 1 ∧ A b k = 1)) → HasCheckerboard A := by
    intro a b hab hp
    rcases lt_or_gt_of_ne hkl with hkl_lt | hlk_lt <;>
      rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨a, b, k, l, .inl (isPosCheckerboardAt_iff.mpr ⟨hab, hkl_lt, h1, h2, h3, h4⟩)⟩
    · exact ⟨a, b, k, l, .inr (isNegCheckerboardAt_iff.mpr ⟨hab, hkl_lt, h1, h2, h3, h4⟩)⟩
    · exact ⟨a, b, l, k, .inr (isNegCheckerboardAt_iff.mpr ⟨hab, hlk_lt, h3, h4, h1, h2⟩)⟩
    · exact ⟨a, b, l, k, .inl (isPosCheckerboardAt_iff.mpr ⟨hab, hlk_lt, h3, h4, h1, h2⟩)⟩
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hrow hij_lt hpat
  · exact hrow hji_lt (by tauto)

private lemma hasCheckerboard_of_submatrix_equiv {α β α' β' : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder α'] [LinearOrder β']
    {A : Matrix α β ℕ} (σ : α' ≃ α) (τ : β' ≃ β) (h : HasCheckerboard (A.submatrix σ τ)) :
    HasCheckerboard A := by
  obtain ⟨i, j, k, l, hchb⟩ := h
  have hij : σ i ≠ σ j := σ.injective.ne (ne_of_lt (hchb.elim (·.1) (·.1)))
  have hkl : τ k ≠ τ l := τ.injective.ne (ne_of_lt (hchb.elim (·.2.1) (·.2.1)))
  refine hasCheckerboard_of_unordered hij hkl ?_
  rcases hchb with hp | hn
  · rw [isPosCheckerboardAt_iff] at hp
    exact .inl ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · rw [isNegCheckerboardAt_iff] at hn
    exact .inr ⟨hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩

/-- Reindexing rows and columns by arbitrary bijections between linearly ordered index types
preserves the existence of a checkerboard. -/
theorem hasCheckerboard_submatrix_equiv_iff {α β α' β' : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder α'] [LinearOrder β']
    (A : Matrix α β ℕ) (σ : α' ≃ α) (τ : β' ≃ β) :
    HasCheckerboard (A.submatrix σ τ) ↔ HasCheckerboard A := by
  refine ⟨hasCheckerboard_of_submatrix_equiv σ τ, fun h ↦ ?_⟩
  have hsub : (A.submatrix σ τ).submatrix σ.symm τ.symm = A := by ext i j; simp
  exact hasCheckerboard_of_submatrix_equiv σ.symm τ.symm (hsub.symm ▸ h)

/-- `HasCheckerboard` is invariant under row and column permutations on `Fin p × Fin q`. -/
@[grind =] theorem hasCheckerboard_submatrix_perm_iff {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) ℕ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    HasCheckerboard (A.submatrix σ τ) ↔ HasCheckerboard A :=
  hasCheckerboard_submatrix_equiv_iff A σ τ

/-- Sorting the rows and columns of `A` into non-increasing line-sum order preserves
`HasCheckerboard`. -/
@[grind =] theorem hasCheckerboard_monotoneSubmatrix_iff {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) ℕ) :
    HasCheckerboard A.monotoneSubmatrix ↔ HasCheckerboard A := by
  rw [monotoneSubmatrix_def, hasCheckerboard_submatrix_perm_iff]

end PermInvariance
end CheckerboardExistence

/-! ### 2. Oriented graph `G(R, C)`, weighted index `I(A)`, acyclicity, and connectedness -/

section OrientedMatrixDigraph
variable {p q : ℕ}

/-- The oriented graph of matrices `G(R, C)` with vertex set `binaryMatrixSet R C`, having a
directed arc from `A` to `A'` whenever `A'` is obtained from `A` by a positive checkerboard
switch. -/
def orientedMatrixDigraph (R : Fin p → ℕ) (C : Fin q → ℕ) : Digraph (binaryMatrixSet R C) where
  Adj A A' := PosSwitchStep A.1 A'.1
lemma orientedMatrixDigraph_def (R : Fin p → ℕ) (C : Fin q → ℕ) :
    orientedMatrixDigraph R C = ⟨fun A A' ↦ PosSwitchStep A.1 A'.1⟩ := rfl
@[simp, grind =] theorem orientedMatrixDigraph_adj {R : Fin p → ℕ} {C : Fin q → ℕ}
    (A A' : binaryMatrixSet R C) :
    (orientedMatrixDigraph R C).Adj A A' ↔ PosSwitchStep A.1 A'.1 := Iff.rfl

/-- Directed reachability in `orientedMatrixDigraph R C` coincides with `ReflTransGen PosSwitchStep`
on the underlying matrices. -/
theorem reflTransGen_orientedMatrixDigraph_adj_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : binaryMatrixSet R C} :
    ReflTransGen (orientedMatrixDigraph R C).Adj A A' ↔ ReflTransGen PosSwitchStep A.1 A'.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with | refl => exact .refl | tail _ hadj ih => exact ih.tail hadj
  · have hlift : ∀ {X Y : Matrix (Fin p) (Fin q) ℕ}, ReflTransGen PosSwitchStep X Y →
        ∀ (hX : X ∈ binaryMatrixSet R C) (hY : Y ∈ binaryMatrixSet R C),
          ReflTransGen (orientedMatrixDigraph R C).Adj ⟨X, hX⟩ ⟨Y, hY⟩ := by
      intro X Y hXY
      induction hXY with
      | refl => intro hX _; exact .refl
      | @tail U V hUV hstep ih =>
        exact fun hX _ ↦ (ih hX (reflTransGen_posSwitchStep_mem_binaryMatrixSet hX hUV)).tail hstep
    exact hlift h A.2 A'.2

/-- Positive-length reachability in `orientedMatrixDigraph R C` coincides with
`TransGen PosSwitchStep` on the underlying matrices. -/
theorem transGen_orientedMatrixDigraph_adj_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : binaryMatrixSet R C} :
    TransGen (orientedMatrixDigraph R C).Adj A A' ↔ TransGen PosSwitchStep A.1 A'.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with | single hadj => exact .single hadj | tail _ hadj ih => exact ih.tail hadj
  · obtain ⟨B, hAB, hBA'⟩ := TransGen.tail'_iff.mp h
    have hB : B ∈ binaryMatrixSet R C := reflTransGen_posSwitchStep_mem_binaryMatrixSet A.2 hAB
    exact TransGen.tail'
      ((reflTransGen_orientedMatrixDigraph_adj_iff (A := A) (A' := ⟨B, hB⟩)).mpr hAB) hBA'

/-- Adjacency in the underlying undirected interchange graph of `orientedMatrixDigraph R C` is
exact checkerboard switch adjacency `AdjCheckerboardSwitch`. -/
@[grind =] theorem toSimpleGraphInclusive_orientedMatrixDigraph_adj {R : Fin p → ℕ} {C : Fin q → ℕ}
    (A A' : binaryMatrixSet R C) :
    (orientedMatrixDigraph R C).toSimpleGraphInclusive.Adj A A' ↔
      AdjCheckerboardSwitch A.1 A'.1 := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientedMatrixDigraph_adj,
    orientedMatrixDigraph_adj, ← adjCheckerboardSwitch_iff_posSwitchStep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases adjCheckerboardSwitch_iff_posSwitchStep.mp h with hstep | hstep <;>
    exact lt_irrefl _ hstep.indexSum_lt

/-- A matrix `A ∈ binaryMatrixSet R C` is a source in `G(R, C)` if and only if `A` has no
positive checkerboards. -/
@[simp, grind =] theorem isSource_orientedMatrixDigraph_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : binaryMatrixSet R C} :
    (orientedMatrixDigraph R C).IsSource A ↔ ¬ HasPosCheckerboard A.1 := by
  rw [Digraph.isSource_iff]
  constructor
  · intro hsrc ⟨i, j, k, l, hp⟩
    rw [isPosCheckerboardAt_iff] at hp; rcases hp with ⟨hij, hkl, hik, hjl, hil, hjk⟩
    let B₀ : Matrix (Fin p) (Fin q) ℕ := negSwitch A.1 i j k l
    have hB₀ : B₀ ∈ binaryMatrixSet R C :=
      ⟨A.2.1.negSwitch i j k l,
        (rowSum_negSwitch (ne_of_lt hij) (ne_of_lt hkl) hik hjl hil hjk).trans A.2.2.1,
        (colSum_negSwitch (ne_of_lt hij) (ne_of_lt hkl) hik hjl hil hjk).trans A.2.2.2⟩
    exact hsrc ⟨B₀, hB₀⟩ ⟨i, j, k, l, isNegCheckerboardAt_negSwitch hij hkl,
      (posSwitch_negSwitch (ne_of_lt hij) (ne_of_lt hkl) hik hjl hil hjk).symm⟩
  · exact fun hno _ ⟨i, j, k, l, hneg, hEq⟩ ↦
      hno ⟨i, j, k, l, hEq ▸ isPosCheckerboardAt_posSwitch hneg.1 hneg.2.1⟩

/-- A matrix `A ∈ binaryMatrixSet R C` is a sink in `G(R, C)` if and only if `A` has no negative
checkerboards. -/
@[simp, grind =] theorem isSink_orientedMatrixDigraph_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : binaryMatrixSet R C} :
    (orientedMatrixDigraph R C).IsSink A ↔ ¬ HasNegCheckerboard A.1 := by
  rw [Digraph.isSink_iff]
  refine ⟨fun hsnk ⟨i, j, k, l, hn⟩ ↦ ?_, fun hno _ ⟨i, j, k, l, hn, _⟩ ↦ hno ⟨i, j, k, l, hn⟩⟩
  have hstep : PosSwitchStep A.1 (posSwitch A.1 i j k l) := ⟨i, j, k, l, hn, rfl⟩
  exact hsnk ⟨posSwitch A.1 i j k l, PosSwitchStep.mem_binaryMatrixSet A.2 hstep⟩ hstep

/-- A matrix `A ∈ binaryMatrixSet R C` is simultaneously a source and a sink in `G(R, C)` if and
only if it has no checkerboards at all. -/
theorem isSource_and_isSink_orientedMatrixDigraph_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : binaryMatrixSet R C} :
    (orientedMatrixDigraph R C).IsSource A ∧ (orientedMatrixDigraph R C).IsSink A ↔
      ¬ HasCheckerboard A.1 := by
  rw [isSource_orientedMatrixDigraph_iff, isSink_orientedMatrixDigraph_iff, not_hasCheckerboard_iff]

/-- The weighted index functional `I(A) = ∑ i, ∑ j, (i + 1)(j + 1) A_{i,j}` on `p × q` matrices,
using `1`-indexed row and column weights. -/
def weightedIndexSum (A : Matrix (Fin p) (Fin q) ℕ) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin q, (i.1 + 1) * (j.1 + 1) * A i j
lemma weightedIndexSum_def (A : Matrix (Fin p) (Fin q) ℕ) :
    weightedIndexSum A = ∑ i : Fin p, ∑ j : Fin q, (i.1 + 1) * (j.1 + 1) * A i j := rfl
@[simp, grind =] theorem weightedIndexSum_zero :
    weightedIndexSum (0 : Matrix (Fin p) (Fin q) ℕ) = 0 := by simp [weightedIndexSum_def]
@[simp, grind =] theorem weightedIndexSum_add (A B : Matrix (Fin p) (Fin q) ℕ) :
    weightedIndexSum (A + B) = weightedIndexSum A + weightedIndexSum B := by
  simp only [weightedIndexSum_def, Matrix.add_apply, mul_add, sum_add_distrib]
@[simp, grind =] theorem weightedIndexSum_transpose (A : Matrix (Fin p) (Fin q) ℕ) :
    weightedIndexSum Aᵀ = weightedIndexSum A := by
  rw [weightedIndexSum_def, weightedIndexSum_def, Finset.sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
    rw [transpose_apply, mul_comm (j.1 + 1) (i.1 + 1)]

/-- Exact variation formula for `weightedIndexSum` under a positive checkerboard switch:
switching a negative checkerboard at `(i, j, k, l)` increases `I(A)` by `(j - i)(l - k) > 0`. -/
theorem weightedIndexSum_posSwitch {A : Matrix (Fin p) (Fin q) ℕ} {i j : Fin p} {k l : Fin q}
    (h : IsNegCheckerboardAt A i j k l) :
    weightedIndexSum (posSwitch A i j k l) =
      weightedIndexSum A + (j.1 - i.1) * (l.1 - k.1) := by
  refine Int.ofNat_inj.mp ?_
  let u : Fin p → ℤ := fun r ↦ (r.1 : ℤ) + 1
  let v : Fin q → ℤ := fun c ↦ (c.1 : ℤ) + 1
  have hdot := dotProduct_switchingMatrix_mulVec i j k l u v
  rw [← map_intCast_posSwitch_sub h] at hdot
  have hcast :
      ((weightedIndexSum (posSwitch A i j k l) : ℕ) : ℤ) - ((weightedIndexSum A : ℕ) : ℤ) =
        u ⬝ᵥ (((posSwitch A i j k l).map Int.ofNat - A.map Int.ofNat) *ᵥ v) := by
    simp only [weightedIndexSum_def, dotProduct, mulVec, Matrix.sub_apply, Matrix.map_apply,
      Int.ofNat_eq_natCast, u, v]
    push_cast; simp_rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun c _ ↦ by ring
  have hdiff : (u i - u j) * (v k - v l) =
      ((j.1 - i.1 : ℕ) : ℤ) * ((l.1 - k.1 : ℕ) : ℤ) := by
    simp only [u, v, Nat.cast_sub (le_of_lt h.1), Nat.cast_sub (le_of_lt h.2.1)]; ring
  push_cast; linarith [hdot, hcast, hdiff]

/-- Every positive checkerboard switch strictly increases `weightedIndexSum`. -/
theorem PosSwitchStep.weightedIndexSum_lt {A A' : Matrix (Fin p) (Fin q) ℕ}
    (h : PosSwitchStep A A') : weightedIndexSum A < weightedIndexSum A' := by
  rcases h with ⟨i, j, k, l, hneg, rfl⟩; rw [weightedIndexSum_posSwitch hneg]
  exact Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.sub_pos_of_lt hneg.1) (Nat.sub_pos_of_lt hneg.2.1))

/-- Every directed arc in `G(R, C)` strictly increases `weightedIndexSum`. -/
theorem weightedIndexSum_lt_of_orientedMatrixDigraph_adj {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A A' : binaryMatrixSet R C} (h : (orientedMatrixDigraph R C).Adj A A') :
    weightedIndexSum A.1 < weightedIndexSum A'.1 := PosSwitchStep.weightedIndexSum_lt h

/-- The oriented graph of matrices `G(R, C)` is always a directed acyclic graph. -/
theorem isAcyclic_orientedMatrixDigraph (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (orientedMatrixDigraph R C).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  exact fun A hcycle ↦ PosSwitchStep.irrefl_transGen A.1
    (transGen_orientedMatrixDigraph_adj_iff.mp hcycle)

/-- The underlying undirected interchange graph of `G(R, C)` is always preconnected. -/
theorem preconnected_orientedMatrixDigraph (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (orientedMatrixDigraph R C).toSimpleGraphInclusive.Preconnected := by
  intro A A'
  have hlift : ∀ {X Y : Matrix (Fin p) (Fin q) ℕ}, ReflTransGen AdjCheckerboardSwitch X Y →
      ∀ (hX : X ∈ binaryMatrixSet R C) (hY : Y ∈ binaryMatrixSet R C),
        (orientedMatrixDigraph R C).toSimpleGraphInclusive.Reachable ⟨X, hX⟩ ⟨Y, hY⟩ := by
    intro X Y hXY
    induction hXY with
    | refl => intro hX _; exact .refl _
    | @tail U V hUV hstep ih =>
      intro hX hV
      have hU : U ∈ binaryMatrixSet R C :=
        reflTransGen_adjCheckerboardSwitch_mem_binaryMatrixSet hX hUV
      exact (ih hX hU).trans (SimpleGraph.Adj.reachable
        ((toSimpleGraphInclusive_orientedMatrixDigraph_adj ⟨U, hU⟩ ⟨V, hV⟩).mpr hstep))
  exact hlift (ryser_switching A.2 A'.2) A.2 A'.2

/-- When `binaryMatrixSet R C` is nonempty, the underlying undirected interchange graph of
`G(R, C)` is connected. -/
theorem connected_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (hRC : (binaryMatrixSet R C).Nonempty) :
    (orientedMatrixDigraph R C).toSimpleGraphInclusive.Connected :=
  { preconnected := preconnected_orientedMatrixDigraph R C, nonempty := hRC.to_subtype }

/-- When `binaryMatrixSet R C` is nonempty, `G(R, C)` is both connected (as an undirected
interchange graph) and acyclic as a directed graph. -/
theorem connected_and_isAcyclic_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (hRC : (binaryMatrixSet R C).Nonempty) :
    (orientedMatrixDigraph R C).toSimpleGraphInclusive.Connected ∧
      (orientedMatrixDigraph R C).IsAcyclic :=
  ⟨connected_orientedMatrixDigraph hRC, isAcyclic_orientedMatrixDigraph R C⟩

/-- Every nonempty `binaryMatrixSet R C` admits at least one source in `G(R, C)`. -/
theorem exists_isSource_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (hRC : (binaryMatrixSet R C).Nonempty) :
    ∃ A : binaryMatrixSet R C, (orientedMatrixDigraph R C).IsSource A := by
  have : Nonempty (binaryMatrixSet R C) := hRC.to_subtype
  exact (isAcyclic_orientedMatrixDigraph R C).exists_isSource

/-- Every nonempty `binaryMatrixSet R C` admits at least one sink in `G(R, C)`. -/
theorem exists_isSink_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (hRC : (binaryMatrixSet R C).Nonempty) :
    ∃ A : binaryMatrixSet R C, (orientedMatrixDigraph R C).IsSink A := by
  have : Nonempty (binaryMatrixSet R C) := hRC.to_subtype
  exact (isAcyclic_orientedMatrixDigraph R C).exists_isSink

private lemma exists_isSink_reflTransGen_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) : ∃ s : V, D.IsSink s ∧ ReflTransGen D.Adj v s := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨hD⟩
  obtain ⟨s, hvs, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {w | ReflTransGen D.Adj v w} ⟨v, .refl⟩
  exact ⟨s, fun w hsw ↦ hmin w (hvs.tail hsw) (.single hsw), hvs⟩

/-- Every matrix `A` in `G(R, C)` can reach at least one sink via a directed path of positive
switches. -/
theorem exists_isSink_reflTransGen_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (A : binaryMatrixSet R C) :
    ∃ S : binaryMatrixSet R C,
      (orientedMatrixDigraph R C).IsSink S ∧
        ReflTransGen (orientedMatrixDigraph R C).Adj A S :=
  exists_isSink_reflTransGen_of_isAcyclic (isAcyclic_orientedMatrixDigraph R C) A

/-- Every matrix `A` in `G(R, C)` is reachable from at least one source via a directed path of
positive switches. -/
theorem exists_isSource_reflTransGen_orientedMatrixDigraph {R : Fin p → ℕ} {C : Fin q → ℕ}
    (A : binaryMatrixSet R C) :
    ∃ S : binaryMatrixSet R C,
      (orientedMatrixDigraph R C).IsSource S ∧
        ReflTransGen (orientedMatrixDigraph R C).Adj S A := by
  obtain ⟨S, hS, hAS⟩ :=
    exists_isSink_reflTransGen_of_isAcyclic (isAcyclic_orientedMatrixDigraph R C).reverse A
  exact ⟨S, Digraph.isSink_reverse_iff.mp hS, Digraph.reflTransGen_reverse_iff.mp hAS⟩

end OrientedMatrixDigraph

/-! ### 3. Nested and anti-nested matrices and singleton characterizations -/

section NestedMatrices
variable {p q : ℕ}

/-- A matrix `A : Matrix (Fin p) (Fin q) ℕ` is *nested* if it is `{0, 1}`-valued and the pattern
`0 ... 1` never occurs along any row or column (`1`s precede `0`s in every row and column). -/
def IsNested (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  A.IsZeroOneValued ∧
    (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 0 ∧ A i l = 1)) ∧
    (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 0 ∧ A j k = 1))

/-- A matrix `A : Matrix (Fin p) (Fin q) ℕ` is *anti-nested* if it is `{0, 1}`-valued and the
pattern `1 ... 0` never occurs along any row or column (`0`s precede `1`s in every row and
column). -/
def IsAntiNested (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  A.IsZeroOneValued ∧
    (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 1 ∧ A i l = 0)) ∧
    (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 1 ∧ A j k = 0))

lemma isNested_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsNested A ↔ A.IsZeroOneValued ∧
      (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 0 ∧ A i l = 1)) ∧
      (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 0 ∧ A j k = 1)) := Iff.rfl
lemma isAntiNested_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsAntiNested A ↔ A.IsZeroOneValued ∧
      (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 1 ∧ A i l = 0)) ∧
      (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 1 ∧ A j k = 0)) := Iff.rfl
@[simp, grind =] lemma isNested_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsNested A ↔ A.IsZeroOneValued ∧
      (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 0 ∧ A i l = 1)) ∧
      (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 0 ∧ A j k = 1)) := Iff.rfl
@[simp, grind =] lemma isAntiNested_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsAntiNested A ↔ A.IsZeroOneValued ∧
      (∀ (i : Fin p) (k l : Fin q), k < l → ¬ (A i k = 1 ∧ A i l = 0)) ∧
      (∀ (i j : Fin p) (k : Fin q), i < j → ¬ (A i k = 1 ∧ A j k = 0)) := Iff.rfl
lemma IsNested.isZeroOneValued {A : Matrix (Fin p) (Fin q) ℕ} (h : IsNested A) :
    A.IsZeroOneValued := h.1
lemma IsAntiNested.isZeroOneValued {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiNested A) :
    A.IsZeroOneValued := h.1

private lemma antitone_iff_no_zero_one {m : ℕ} {f : Fin m → ℕ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∀ x y : Fin m, x < y → ¬ (f x = 0 ∧ f y = 1)) ↔ Antitone f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ⟨h0, h1⟩ ↦ by have hle := h (le_of_lt hxy); omega⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
    [omega; exact (h x y hlt ⟨hx, hy⟩).elim; omega; omega]

private lemma monotone_iff_no_one_zero {m : ℕ} {f : Fin m → ℕ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∀ x y : Fin m, x < y → ¬ (f x = 1 ∧ f y = 0)) ↔ Monotone f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ⟨h1, h0⟩ ↦ by have hle := h (le_of_lt hxy); omega⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
    [omega; omega; exact (h x y hlt ⟨hx, hy⟩).elim; omega]

/-- A matrix is nested if and only if it is `{0, 1}`-valued and antitone along every row and
every column. -/
theorem isNested_iff_antitone {A : Matrix (Fin p) (Fin q) ℕ} :
    IsNested A ↔
      A.IsZeroOneValued ∧ (∀ i : Fin p, Antitone (A i)) ∧
        (∀ k : Fin q, Antitone (fun i ↦ A i k)) := by
  rw [isNested_iff]
  refine and_congr_right fun h01 ↦ and_congr
    (forall_congr' fun i ↦ antitone_iff_no_zero_one (h01 i)) ?_
  exact ⟨fun h k ↦ (antitone_iff_no_zero_one (fun i ↦ h01 i k)).mp fun i j ↦ h i j k,
    fun h i j k ↦ (antitone_iff_no_zero_one (fun r ↦ h01 r k)).mpr (h k) i j⟩

/-- A matrix is anti-nested if and only if it is `{0, 1}`-valued and monotone along every row and
every column. -/
theorem isAntiNested_iff_monotone {A : Matrix (Fin p) (Fin q) ℕ} :
    IsAntiNested A ↔
      A.IsZeroOneValued ∧ (∀ i : Fin p, Monotone (A i)) ∧
        (∀ k : Fin q, Monotone (fun i ↦ A i k)) := by
  rw [isAntiNested_iff]
  refine and_congr_right fun h01 ↦ and_congr
    (forall_congr' fun i ↦ monotone_iff_no_one_zero (h01 i)) ?_
  exact ⟨fun h k ↦ (monotone_iff_no_one_zero (fun i ↦ h01 i k)).mp fun i j ↦ h i j k,
    fun h i j k ↦ (monotone_iff_no_one_zero (fun r ↦ h01 r k)).mpr (h k) i j⟩

theorem isNested_zero : IsNested (0 : Matrix (Fin p) (Fin q) ℕ) :=
  ⟨fun _ _ ↦ .inl rfl, fun _ _ _ _ ⟨_, h⟩ ↦ by simp at h, fun _ _ _ _ ⟨_, h⟩ ↦ by simp at h⟩
theorem isAntiNested_zero : IsAntiNested (0 : Matrix (Fin p) (Fin q) ℕ) :=
  ⟨fun _ _ ↦ .inl rfl, fun _ _ _ _ ⟨h, _⟩ ↦ by simp at h, fun _ _ _ _ ⟨h, _⟩ ↦ by simp at h⟩

@[grind =] theorem isNested_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    IsNested Aᵀ ↔ IsNested A := by
  simp only [isNested_iff, transpose_apply]
  refine and_congr ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩ ?_
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i k l hkl ↦ h₂ k l i hkl, fun i j k hij ↦ h₁ k i j hij⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun k i j hij ↦ h₂ i j k hij, fun k l i hkl ↦ h₁ i k l hkl⟩⟩

@[grind =] theorem isAntiNested_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    IsAntiNested Aᵀ ↔ IsAntiNested A := by
  simp only [isAntiNested_iff, transpose_apply]
  refine and_congr ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩ ?_
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i k l hkl ↦ h₂ k l i hkl, fun i j k hij ↦ h₁ k i j hij⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun k i j hij ↦ h₂ i j k hij, fun k l i hkl ↦ h₁ i k l hkl⟩⟩

/-- Every nested matrix is free of both positive and negative checkerboards. -/
theorem IsNested.not_hasCheckerboard {A : Matrix (Fin p) (Fin q) ℕ} (h : IsNested A) :
    ¬ HasCheckerboard A := by
  rintro ⟨i, j, k, l, hp | hn⟩
  · rw [isPosCheckerboardAt_iff] at hp; exact h.2.2 i j l hp.1 ⟨hp.2.2.2.2.1, hp.2.2.2.1⟩
  · rw [isNegCheckerboardAt_iff] at hn; exact h.2.1 i k l hn.2.1 ⟨hn.2.2.1, hn.2.2.2.2.1⟩

/-- Every anti-nested matrix is free of both positive and negative checkerboards. -/
theorem IsAntiNested.not_hasCheckerboard {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiNested A) :
    ¬ HasCheckerboard A := by
  rintro ⟨i, j, k, l, hp | hn⟩
  · rw [isPosCheckerboardAt_iff] at hp; exact h.2.1 i k l hp.2.1 ⟨hp.2.2.1, hp.2.2.2.2.1⟩
  · rw [isNegCheckerboardAt_iff] at hn; exact h.2.2 i j l hn.1 ⟨hn.2.2.2.2.1, hn.2.2.2.1⟩

private lemma hasCheckerboard_of_row_zero_one_antitone_colSum {A : Matrix (Fin p) (Fin q) ℕ}
    (h01 : A.IsZeroOneValued) (hC : Antitone A.colSum)
    {i : Fin p} {k l : Fin q} (hkl : k < l) (hik : A i k = 0) (hil : A i l = 1) :
    HasCheckerboard A := by
  have hcol_le : ∑ r : Fin p, A r l ≤ ∑ r : Fin p, A r k := by
    simpa only [colSum_apply] using hC (le_of_lt hkl)
  have hex : ∃ j : Fin p, j ≠ i ∧ A j l < A j k := by
    by_contra hall; push Not at hall
    have hsum_le : ∑ r ∈ univ.erase i, A r k ≤ ∑ r ∈ univ.erase i, A r l :=
      sum_le_sum fun r hr ↦ hall r (mem_erase.mp hr).1
    have hk_eq := add_sum_erase (univ : Finset (Fin p)) (fun r ↦ A r k) (mem_univ i)
    have hl_eq := add_sum_erase (univ : Finset (Fin p)) (fun r ↦ A r l) (mem_univ i)
    omega
  obtain ⟨j, hji, hlt⟩ := hex
  have hjl : A j l = 0 := by rcases h01 j l with h | h <;> rcases h01 j k with h' | h' <;> omega
  have hjk : A j k = 1 := by rcases h01 j l with h | h <;> rcases h01 j k with h' | h' <;> omega
  rcases lt_or_gt_of_ne hji with hji_lt | hij_lt
  · exact ⟨j, i, k, l, .inl (isPosCheckerboardAt_iff.mpr ⟨hji_lt, hkl, hjk, hil, hjl, hik⟩)⟩
  · exact ⟨i, j, k, l, .inr (isNegCheckerboardAt_iff.mpr ⟨hij_lt, hkl, hik, hjl, hil, hjk⟩)⟩

/-- When `R` and `C` are non-increasing, a matrix `A ∈ binaryMatrixSet R C` is nested if and only
if it has no checkerboards. -/
theorem isNested_iff_not_hasCheckerboard {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (hR : Antitone R) (hC : Antitone C)
    (hA : A ∈ binaryMatrixSet R C) : IsNested A ↔ ¬ HasCheckerboard A := by
  refine ⟨IsNested.not_hasCheckerboard, fun hno ↦ isNested_iff.mpr ⟨hA.1,
    fun i k l hkl ⟨hik, hil⟩ ↦
      hno (hasCheckerboard_of_row_zero_one_antitone_colSum hA.1 (hA.2.2.symm ▸ hC) hkl hik hil),
    fun i j k hij ⟨hik, hjk⟩ ↦ ?_⟩⟩
  have hAT : Aᵀ.IsZeroOneValued := fun c r ↦ hA.1 r c
  have hAT_col : Antitone Aᵀ.colSum := by simpa only [colSum_transpose, hA.2.1] using hR
  exact hno ((hasCheckerboard_transpose_iff A).mp
    (hasCheckerboard_of_row_zero_one_antitone_colSum hAT hAT_col hij hik hjk))

/-- A matrix `A ∈ binaryMatrixSet R C` is the unique member of `binaryMatrixSet R C` if and only
if `A` has no checkerboards. -/
theorem binaryMatrixSet_eq_singleton_iff_not_hasCheckerboard {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C) :
    (∀ A' ∈ binaryMatrixSet R C, A' = A) ↔ ¬ HasCheckerboard A := by
  constructor
  · rintro huniq ⟨i, j, k, l, hp | hn⟩
    · have hadj : AdjCheckerboardSwitch A (negSwitch A i j k l) := .inr ⟨i, j, k, l, hp, rfl⟩
      have h01 := congr_fun
        (congr_fun (huniq _ (AdjCheckerboardSwitch.mem_binaryMatrixSet hA hadj)) i) k
      rw [isPosCheckerboardAt_iff] at hp; simp [hp.2.2.1] at h01
    · have hadj : AdjCheckerboardSwitch A (posSwitch A i j k l) := .inl ⟨i, j, k, l, hn, rfl⟩
      have h01 := congr_fun
        (congr_fun (huniq _ (AdjCheckerboardSwitch.mem_binaryMatrixSet hA hadj)) i) k
      rw [isNegCheckerboardAt_iff] at hn; simp [hn.2.2.1] at h01
  · intro hno A' hA'
    rcases ReflTransGen.cases_head (ryser_switching hA hA') with rfl | ⟨_, hadj, _⟩
    · rfl
    · rcases hadj with ⟨i, j, k, l, hn, _⟩ | ⟨i, j, k, l, hp, _⟩
      · exact (hno ⟨i, j, k, l, .inr hn⟩).elim
      · exact (hno ⟨i, j, k, l, .inl hp⟩).elim

/-- `binaryMatrixSet R C` is a singleton if and only if it contains a matrix whose canonical
degree-sorted submatrix `A.monotoneSubmatrix` is nested. -/
theorem existsUnique_mem_binaryMatrixSet_iff (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (∃! A, A ∈ binaryMatrixSet R C) ↔
      ∃ A ∈ binaryMatrixSet R C, IsNested A.monotoneSubmatrix := by
  constructor
  · rintro ⟨A, hA, huniq⟩
    have hno : ¬ HasCheckerboard A.monotoneSubmatrix := by
      rw [hasCheckerboard_monotoneSubmatrix_iff]
      exact (binaryMatrixSet_eq_singleton_iff_not_hasCheckerboard hA).mp huniq
    have hmono := isMonotoneLineSum_monotoneSubmatrix A
    rw [isMonotoneLineSum_iff, rowSum_monotoneSubmatrix, colSum_monotoneSubmatrix,
      hA.2.1, hA.2.2] at hmono
    have hsub_mem : A.monotoneSubmatrix ∈
        binaryMatrixSet (R ∘ A.monotonePermRows) (C ∘ A.monotonePermCols) := by
      rw [monotoneSubmatrix_def]; exact (submatrix_mem_binaryMatrixSet_iff _ _).mpr hA
    exact ⟨A, hA, (isNested_iff_not_hasCheckerboard hmono.1 hmono.2 hsub_mem).mpr hno⟩
  · rintro ⟨A, hA, hnest⟩
    have hno : ¬ HasCheckerboard A := by
      rw [← hasCheckerboard_monotoneSubmatrix_iff]; exact hnest.not_hasCheckerboard
    exact ⟨A, hA, (binaryMatrixSet_eq_singleton_iff_not_hasCheckerboard hA).mpr hno⟩

/-- `binaryMatrixSet R C` is a singleton if and only if it contains a matrix `A` and row/column
permutations `σ, τ` sorting `R` and `C` into non-increasing order such that `A.submatrix σ τ` is
nested. -/
theorem existsUnique_mem_binaryMatrixSet_iff_perm (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (∃! A, A ∈ binaryMatrixSet R C) ↔
      ∃ A ∈ binaryMatrixSet R C,
        ∃ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
          Antitone (R ∘ σ) ∧ Antitone (C ∘ τ) ∧ IsNested (A.submatrix σ τ) := by
  rw [existsUnique_mem_binaryMatrixSet_iff]
  constructor
  · rintro ⟨A, hA, hnest⟩
    have hmono := isMonotoneLineSum_monotoneSubmatrix A
    rw [isMonotoneLineSum_iff, rowSum_monotoneSubmatrix, colSum_monotoneSubmatrix,
      hA.2.1, hA.2.2] at hmono
    rw [monotoneSubmatrix_def] at hnest
    exact ⟨A, hA, A.monotonePermRows, A.monotonePermCols, hmono.1, hmono.2, hnest⟩
  · rintro ⟨A, hA, σ, τ, _, _, hnest⟩
    refine (existsUnique_mem_binaryMatrixSet_iff R C).mp ⟨A, hA, ?_⟩
    have hno : ¬ HasCheckerboard A :=
      fun hc ↦ hnest.not_hasCheckerboard ((hasCheckerboard_submatrix_perm_iff A σ τ).mpr hc)
    exact (binaryMatrixSet_eq_singleton_iff_not_hasCheckerboard hA).mpr hno

/-- `binaryMatrixSet R C` has cardinality `1` if and only if it contains a matrix whose canonical
degree-sorted submatrix `A.monotoneSubmatrix` is nested. -/
theorem ncard_binaryMatrixSet_eq_one_iff (R : Fin p → ℕ) (C : Fin q → ℕ) :
    (binaryMatrixSet R C).ncard = 1 ↔
      ∃ A ∈ binaryMatrixSet R C, IsNested A.monotoneSubmatrix := by
  rw [Set.ncard_eq_one, ← existsUnique_mem_binaryMatrixSet_iff]
  refine ⟨fun ⟨A, hEq⟩ ↦ ⟨A, ?_, fun A' hA' ↦ ?_⟩, fun ⟨A, hA, huniq⟩ ↦ ⟨A, ?_⟩⟩
  · rw [hEq]; exact Set.mem_singleton A
  · rw [hEq] at hA'; exact Set.mem_singleton_iff.mp hA'
  · ext A'; exact ⟨huniq A', fun h ↦ h.symm ▸ hA⟩

/-- When `binaryMatrixSet R C` is nonempty, it is a subsingleton if and only if it contains a
matrix whose canonical degree-sorted submatrix `A.monotoneSubmatrix` is nested. -/
theorem subsingleton_binaryMatrixSet_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    (hRC : (binaryMatrixSet R C).Nonempty) :
    (binaryMatrixSet R C).Subsingleton ↔
      ∃ A ∈ binaryMatrixSet R C, IsNested A.monotoneSubmatrix := by
  rw [← existsUnique_mem_binaryMatrixSet_iff]
  obtain ⟨A₀, hA₀⟩ := hRC
  exact ⟨fun hsub ↦ ⟨A₀, hA₀, fun A' hA' ↦ hsub hA' hA₀⟩,
    fun ⟨_, _, huniq⟩ B₁ hB₁ B₂ hB₂ ↦ (huniq B₁ hB₁).trans (huniq B₂ hB₂).symm⟩

end NestedMatrices

/-! ### 4. Complement, vertical reflection, zebras, split zebras, and anti-zebras -/

section ComplementAndReflection
variable {p q : ℕ}

/-- Entrywise `{0, 1}` complement `Matrix.of fun i j ↦ 1 - A i j` of a `p × q` matrix `A`. -/
def binaryComplement (A : Matrix (Fin p) (Fin q) ℕ) : Matrix (Fin p) (Fin q) ℕ :=
  Matrix.of fun i j ↦ 1 - A i j
/-- Vertical reflection `Matrix.of fun i j ↦ A i.rev j` of a `p × q` matrix `A`, reversing the
order of its rows (`i ↦ p - 1 - i`). -/
def verticalReflection (A : Matrix (Fin p) (Fin q) ℕ) : Matrix (Fin p) (Fin q) ℕ :=
  Matrix.of fun i j ↦ A i.rev j

lemma binaryComplement_def (A : Matrix (Fin p) (Fin q) ℕ) :
    binaryComplement A = Matrix.of fun i j ↦ 1 - A i j := rfl
lemma verticalReflection_def (A : Matrix (Fin p) (Fin q) ℕ) :
    verticalReflection A = Matrix.of fun i j ↦ A i.rev j := rfl
@[simp, grind =] lemma binaryComplement_apply (A : Matrix (Fin p) (Fin q) ℕ)
    (i : Fin p) (j : Fin q) : binaryComplement A i j = 1 - A i j := rfl
@[simp, grind =] lemma verticalReflection_apply (A : Matrix (Fin p) (Fin q) ℕ)
    (i : Fin p) (j : Fin q) : verticalReflection A i j = A i.rev j := rfl

/-- `binaryComplement A` is `{0, 1}`-valued for every `ℕ`-matrix `A`. -/
theorem isZeroOneValued_binaryComplement (A : Matrix (Fin p) (Fin q) ℕ) :
    (binaryComplement A).IsZeroOneValued := fun i j ↦ by rw [binaryComplement_apply]; omega

/-- `binaryComplement` is involutive on `{0, 1}`-valued matrices. -/
theorem IsZeroOneValued.binaryComplement_binaryComplement {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : binaryComplement (binaryComplement A) = A := by
  ext i j; rw [binaryComplement_apply, binaryComplement_apply]
  rcases hA i j with h | h <;> omega

@[simp, grind =] theorem verticalReflection_verticalReflection (A : Matrix (Fin p) (Fin q) ℕ) :
    verticalReflection (verticalReflection A) = A := by ext i j; simp [Fin.rev_rev]
/-- `{0, 1}` complementation commutes with vertical reflection. -/
theorem binaryComplement_verticalReflection (A : Matrix (Fin p) (Fin q) ℕ) :
    binaryComplement (verticalReflection A) = verticalReflection (binaryComplement A) := by
  ext i j; rfl
@[grind =] theorem isZeroOneValued_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    (verticalReflection A).IsZeroOneValued ↔ A.IsZeroOneValued :=
  ⟨fun h i j ↦ by simpa [Fin.rev_rev] using h i.rev j, fun h i j ↦ h i.rev j⟩
@[simp, grind =] theorem binaryComplement_transpose (A : Matrix (Fin p) (Fin q) ℕ) :
    (binaryComplement A)ᵀ = binaryComplement Aᵀ := rfl

/-- Row sums of `binaryComplement A` on a `{0, 1}`-valued `p × q` matrix `A`. -/
theorem IsZeroOneValued.rowSum_binaryComplement {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (i : Fin p) :
    (binaryComplement A).rowSum i = q - A.rowSum i := by
  have hsum : (binaryComplement A).rowSum i + A.rowSum i = q := by
    rw [rowSum_apply, rowSum_apply, ← sum_add_distrib]
    have hterm : ∀ j : Fin q, binaryComplement A i j + A i j = 1 := fun j ↦ by
      rw [binaryComplement_apply]; rcases hA i j with h | h <;> omega
    simp_rw [hterm]; simp
  omega

/-- Column sums of `binaryComplement A` on a `{0, 1}`-valued `p × q` matrix `A`. -/
theorem IsZeroOneValued.colSum_binaryComplement {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (j : Fin q) :
    (binaryComplement A).colSum j = p - A.colSum j := by
  have hAT : Aᵀ.IsZeroOneValued := fun c r ↦ hA r c
  rw [← rowSum_transpose, binaryComplement_transpose]
  exact IsZeroOneValued.rowSum_binaryComplement hAT j

/-- Complementation sends `binaryMatrixSet R C` into
`binaryMatrixSet (fun i ↦ q - R i) (fun j ↦ p - C j)`. -/
theorem binaryComplement_mem_binaryMatrixSet_of_mem {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A ∈ binaryMatrixSet R C) :
    binaryComplement A ∈ binaryMatrixSet (fun i ↦ q - R i) (fun j ↦ p - C j) := by
  refine ⟨isZeroOneValued_binaryComplement A, ?_, ?_⟩
  · ext i; rw [IsZeroOneValued.rowSum_binaryComplement hA.1 i, hA.2.1]
  · ext j; rw [IsZeroOneValued.colSum_binaryComplement hA.1 j, hA.2.2]

@[simp, grind =] theorem rowSum_verticalReflection (A : Matrix (Fin p) (Fin q) ℕ) (i : Fin p) :
    (verticalReflection A).rowSum i = A.rowSum i.rev := rfl
@[simp, grind =] theorem colSum_verticalReflection (A : Matrix (Fin p) (Fin q) ℕ) :
    (verticalReflection A).colSum = A.colSum := by
  ext j; rw [colSum_apply, colSum_apply]; exact Equiv.sum_comp Fin.revPerm (fun i ↦ A i j)

theorem verticalReflection_mem_binaryMatrixSet_iff {R : Fin p → ℕ} {C : Fin q → ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} :
    verticalReflection A ∈ binaryMatrixSet (fun i ↦ R i.rev) C ↔ A ∈ binaryMatrixSet R C := by
  simp only [mem_binaryMatrixSet_iff, isZeroOneValued_verticalReflection_iff,
    colSum_verticalReflection]
  refine and_congr_right' (and_congr ?_ Iff.rfl)
  exact ⟨fun h ↦ funext fun i ↦ by simpa [Fin.rev_rev] using congr_fun h i.rev,
    fun h ↦ funext fun i ↦ by simp [h]⟩

/-- Taking `binaryComplement` on a `{0, 1}`-valued matrix exchanges positive and negative
checkerboards at the same coordinates. -/
theorem IsZeroOneValued.isPosCheckerboard_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (i j : Fin p) (k l : Fin q) :
    IsPosCheckerboardAt (binaryComplement A) i j k l ↔ IsNegCheckerboardAt A i j k l := by
  simp only [isPosCheckerboardAt_iff, isNegCheckerboardAt_iff, binaryComplement_apply]
  rcases hA i k with hik | hik <;> rcases hA j l with hjl | hjl <;>
    rcases hA i l with hil | hil <;> rcases hA j k with hjk | hjk <;>
    simp [hik, hjl, hil, hjk]

/-- Taking `binaryComplement` on a `{0, 1}`-valued matrix exchanges negative and positive
checkerboards at the same coordinates. -/
theorem IsZeroOneValued.isNegCheckerboard_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (i j : Fin p) (k l : Fin q) :
    IsNegCheckerboardAt (binaryComplement A) i j k l ↔ IsPosCheckerboardAt A i j k l := by
  rw [← IsZeroOneValued.isPosCheckerboard_binaryComplement_iff (isZeroOneValued_binaryComplement A),
    IsZeroOneValued.binaryComplement_binaryComplement hA]

theorem IsZeroOneValued.hasPosCheckerboard_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasPosCheckerboard (binaryComplement A) ↔ HasNegCheckerboard A := by
  simp only [hasPosCheckerboard_iff, hasNegCheckerboard_iff,
    IsZeroOneValued.isPosCheckerboard_binaryComplement_iff hA]
theorem IsZeroOneValued.hasNegCheckerboard_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasNegCheckerboard (binaryComplement A) ↔ HasPosCheckerboard A := by
  simp only [hasPosCheckerboard_iff, hasNegCheckerboard_iff,
    IsZeroOneValued.isNegCheckerboard_binaryComplement_iff hA]
theorem IsZeroOneValued.hasCheckerboard_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : HasCheckerboard (binaryComplement A) ↔ HasCheckerboard A := by
  rw [hasCheckerboard_iff_hasPos_or_hasNeg, hasCheckerboard_iff_hasPos_or_hasNeg,
    IsZeroOneValued.hasPosCheckerboard_binaryComplement_iff hA,
    IsZeroOneValued.hasNegCheckerboard_binaryComplement_iff hA, or_comm]

/-- Vertical reflection exchanges positive checkerboards at `(i, j, k, l)` with negative
checkerboards at `(j.rev, i.rev, k, l)`. -/
theorem isPosCheckerboard_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ)
    (i j : Fin p) (k l : Fin q) :
    IsPosCheckerboardAt (verticalReflection A) i j k l ↔
      IsNegCheckerboardAt A j.rev i.rev k l := by
  simp only [isPosCheckerboardAt_iff, isNegCheckerboardAt_iff, verticalReflection_apply,
    Fin.rev_lt_rev]; tauto

/-- Vertical reflection exchanges negative checkerboards at `(i, j, k, l)` with positive
checkerboards at `(j.rev, i.rev, k, l)`. -/
theorem isNegCheckerboard_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ)
    (i j : Fin p) (k l : Fin q) :
    IsNegCheckerboardAt (verticalReflection A) i j k l ↔
      IsPosCheckerboardAt A j.rev i.rev k l := by
  simp only [isPosCheckerboardAt_iff, isNegCheckerboardAt_iff, verticalReflection_apply,
    Fin.rev_lt_rev]; tauto

@[grind =] theorem hasPosCheckerboard_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasPosCheckerboard (verticalReflection A) ↔ HasNegCheckerboard A := by
  simp only [hasPosCheckerboard_iff, hasNegCheckerboard_iff,
    isPosCheckerboard_verticalReflection_iff]
  exact ⟨fun ⟨i, j, k, l, h⟩ ↦ ⟨j.rev, i.rev, k, l, h⟩,
    fun ⟨i, j, k, l, h⟩ ↦ ⟨j.rev, i.rev, k, l, by simpa [Fin.rev_rev] using h⟩⟩
@[grind =] theorem hasNegCheckerboard_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasNegCheckerboard (verticalReflection A) ↔ HasPosCheckerboard A := by
  simp only [hasPosCheckerboard_iff, hasNegCheckerboard_iff,
    isNegCheckerboard_verticalReflection_iff]
  exact ⟨fun ⟨i, j, k, l, h⟩ ↦ ⟨j.rev, i.rev, k, l, h⟩,
    fun ⟨i, j, k, l, h⟩ ↦ ⟨j.rev, i.rev, k, l, by simpa [Fin.rev_rev] using h⟩⟩
@[grind =] theorem hasCheckerboard_verticalReflection_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    HasCheckerboard (verticalReflection A) ↔ HasCheckerboard A := by
  rw [hasCheckerboard_iff_hasPos_or_hasNeg, hasCheckerboard_iff_hasPos_or_hasNeg,
    hasPosCheckerboard_verticalReflection_iff, hasNegCheckerboard_verticalReflection_iff, or_comm]

/-- Applying both vertical reflection and `{0, 1}` complementation preserves
`HasPosCheckerboard`. -/
theorem IsZeroOneValued.hasPosCheckerboard_binaryComplement_verticalReflection_iff
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) :
    HasPosCheckerboard (binaryComplement (verticalReflection A)) ↔ HasPosCheckerboard A := by
  rw [IsZeroOneValued.hasPosCheckerboard_binaryComplement_iff
      ((isZeroOneValued_verticalReflection_iff A).mpr hA),
    hasNegCheckerboard_verticalReflection_iff]

/-- Applying both vertical reflection and `{0, 1}` complementation preserves
`HasNegCheckerboard`. -/
theorem IsZeroOneValued.hasNegCheckerboard_binaryComplement_verticalReflection_iff
    {A : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) :
    HasNegCheckerboard (binaryComplement (verticalReflection A)) ↔ HasNegCheckerboard A := by
  rw [IsZeroOneValued.hasNegCheckerboard_binaryComplement_iff
      ((isZeroOneValued_verticalReflection_iff A).mpr hA),
    hasPosCheckerboard_verticalReflection_iff]

/-- Complementation exchanges nested and anti-nested `{0, 1}`-valued matrices. -/
theorem IsZeroOneValued.isAntiNested_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : IsAntiNested (binaryComplement A) ↔ IsNested A := by
  simp only [isAntiNested_iff, isNested_iff, isZeroOneValued_binaryComplement, true_and, hA]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun k ↦ forall_congr' fun l ↦
      imp_congr_right fun _ ↦ ?_)
    (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦
      imp_congr_right fun _ ↦ ?_)
  · simp only [binaryComplement_apply]
    rcases hA i k with hk | hk <;> rcases hA i l with hl | hl <;> simp [hk, hl]
  · simp only [binaryComplement_apply]
    rcases hA i k with hi | hi <;> rcases hA j k with hj | hj <;> simp [hi, hj]

/-- Complementation exchanges anti-nested and nested `{0, 1}`-valued matrices. -/
theorem IsZeroOneValued.isNested_binaryComplement_iff {A : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) : IsNested (binaryComplement A) ↔ IsAntiNested A := by
  rw [← IsZeroOneValued.isAntiNested_binaryComplement_iff (isZeroOneValued_binaryComplement A),
    IsZeroOneValued.binaryComplement_binaryComplement hA]

end ComplementAndReflection

section ZebrasAndAntiZebras
variable {p q : ℕ}

/-- A `{0, 1}`-valued matrix `A` is a *zebra* if it is the sum `N + M` of a nested matrix `N` and
an anti-nested matrix `M`. -/
def IsZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ, IsNested N ∧ IsAntiNested M ∧ A = N + M
/-- A `{0, 1}`-valued matrix `A` is a *horizontally split zebra* if `A = N + M` with `N` nested,
`M` anti-nested, and no row having `1`-entries from both `N` and `M`. -/
def IsHorizSplitZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
    IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
      ∀ i : Fin p, (∀ k : Fin q, N i k = 0) ∨ (∀ k : Fin q, M i k = 0)
/-- A `{0, 1}`-valued matrix `A` is a *vertically split zebra* if `A = N + M` with `N` nested,
`M` anti-nested, and no column having `1`-entries from both `N` and `M`. -/
def IsVertSplitZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
    IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
      ∀ k : Fin q, (∀ i : Fin p, N i k = 0) ∨ (∀ i : Fin p, M i k = 0)
/-- A matrix `A` is a *split zebra* if it is either horizontally split or vertically split. -/
def IsSplitZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  IsHorizSplitZebra A ∨ IsVertSplitZebra A
/-- A matrix `A` is an *anti-zebra* if it is the `{0, 1}` complement of the vertical reflection
of a zebra `Z`. -/
def IsAntiZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ Z : Matrix (Fin p) (Fin q) ℕ, IsZebra Z ∧ A = binaryComplement (verticalReflection Z)
/-- A matrix `A` is a *horizontally split anti-zebra* if it is the `{0, 1}` complement of the
vertical reflection of a horizontally split zebra `Z`. -/
def IsHorizSplitAntiZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ Z : Matrix (Fin p) (Fin q) ℕ, IsHorizSplitZebra Z ∧ A = binaryComplement (verticalReflection Z)
/-- A matrix `A` is a *vertically split anti-zebra* if it is the `{0, 1}` complement of the
vertical reflection of a vertically split zebra `Z`. -/
def IsVertSplitAntiZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ Z : Matrix (Fin p) (Fin q) ℕ, IsVertSplitZebra Z ∧ A = binaryComplement (verticalReflection Z)
/-- A matrix `A` is a *split anti-zebra* if it is either a horizontally split anti-zebra or a
vertically split anti-zebra. -/
def IsSplitAntiZebra (A : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  IsHorizSplitAntiZebra A ∨ IsVertSplitAntiZebra A

lemma isZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsZebra A ↔ A.IsZeroOneValued ∧
      ∃ N M : Matrix (Fin p) (Fin q) ℕ, IsNested N ∧ IsAntiNested M ∧ A = N + M := Iff.rfl
lemma isHorizSplitZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsHorizSplitZebra A ↔ A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
      IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
        ∀ i : Fin p, (∀ k : Fin q, N i k = 0) ∨ (∀ k : Fin q, M i k = 0) := Iff.rfl
lemma isVertSplitZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsVertSplitZebra A ↔ A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
      IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
        ∀ k : Fin q, (∀ i : Fin p, N i k = 0) ∨ (∀ i : Fin p, M i k = 0) := Iff.rfl
lemma isSplitZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsSplitZebra A ↔ IsHorizSplitZebra A ∨ IsVertSplitZebra A := Iff.rfl
lemma isAntiZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsAntiZebra A ↔
      ∃ Z : Matrix (Fin p) (Fin q) ℕ, IsZebra Z ∧ A = binaryComplement (verticalReflection Z) :=
  Iff.rfl
lemma isHorizSplitAntiZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsHorizSplitAntiZebra A ↔ ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      IsHorizSplitZebra Z ∧ A = binaryComplement (verticalReflection Z) := Iff.rfl
lemma isVertSplitAntiZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsVertSplitAntiZebra A ↔ ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      IsVertSplitZebra Z ∧ A = binaryComplement (verticalReflection Z) := Iff.rfl
lemma isSplitAntiZebra_def (A : Matrix (Fin p) (Fin q) ℕ) :
    IsSplitAntiZebra A ↔ IsHorizSplitAntiZebra A ∨ IsVertSplitAntiZebra A := Iff.rfl

@[simp, grind =] lemma isZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsZebra A ↔ A.IsZeroOneValued ∧
      ∃ N M : Matrix (Fin p) (Fin q) ℕ, IsNested N ∧ IsAntiNested M ∧ A = N + M := Iff.rfl
@[simp, grind =] lemma isHorizSplitZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsHorizSplitZebra A ↔ A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
      IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
        ∀ i : Fin p, (∀ k : Fin q, N i k = 0) ∨ (∀ k : Fin q, M i k = 0) := Iff.rfl
@[simp, grind =] lemma isVertSplitZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsVertSplitZebra A ↔ A.IsZeroOneValued ∧ ∃ N M : Matrix (Fin p) (Fin q) ℕ,
      IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
        ∀ k : Fin q, (∀ i : Fin p, N i k = 0) ∨ (∀ i : Fin p, M i k = 0) := Iff.rfl
@[simp, grind =] lemma isSplitZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsSplitZebra A ↔ IsHorizSplitZebra A ∨ IsVertSplitZebra A := Iff.rfl
@[simp, grind =] lemma isAntiZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsAntiZebra A ↔
      ∃ Z : Matrix (Fin p) (Fin q) ℕ, IsZebra Z ∧ A = binaryComplement (verticalReflection Z) :=
  Iff.rfl
@[simp, grind =] lemma isHorizSplitAntiZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsHorizSplitAntiZebra A ↔ ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      IsHorizSplitZebra Z ∧ A = binaryComplement (verticalReflection Z) := Iff.rfl
@[simp, grind =] lemma isVertSplitAntiZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsVertSplitAntiZebra A ↔ ∃ Z : Matrix (Fin p) (Fin q) ℕ,
      IsVertSplitZebra Z ∧ A = binaryComplement (verticalReflection Z) := Iff.rfl
@[simp, grind =] lemma isSplitAntiZebra_iff {A : Matrix (Fin p) (Fin q) ℕ} :
    IsSplitAntiZebra A ↔ IsHorizSplitAntiZebra A ∨ IsVertSplitAntiZebra A := Iff.rfl

lemma IsZebra.isZeroOneValued {A : Matrix (Fin p) (Fin q) ℕ} (h : IsZebra A) :
    A.IsZeroOneValued := h.1
lemma IsHorizSplitZebra.isZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsHorizSplitZebra A) :
    IsZebra A := let ⟨h01, N, M, hN, hM, hEq, _⟩ := h; ⟨h01, N, M, hN, hM, hEq⟩
lemma IsVertSplitZebra.isZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsVertSplitZebra A) :
    IsZebra A := let ⟨h01, N, M, hN, hM, hEq, _⟩ := h; ⟨h01, N, M, hN, hM, hEq⟩
lemma IsHorizSplitZebra.isSplitZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsHorizSplitZebra A) :
    IsSplitZebra A := .inl h
lemma IsVertSplitZebra.isSplitZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsVertSplitZebra A) :
    IsSplitZebra A := .inr h
lemma IsSplitZebra.isZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsSplitZebra A) :
    IsZebra A := h.elim (·.isZebra) (·.isZebra)
lemma IsNested.isHorizSplitZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsNested A) :
    IsHorizSplitZebra A :=
  ⟨h.1, A, 0, h, isAntiNested_zero, (add_zero A).symm, fun _ ↦ .inr fun _ ↦ rfl⟩
lemma IsAntiNested.isHorizSplitZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiNested A) :
    IsHorizSplitZebra A :=
  ⟨h.1, 0, A, isNested_zero, h, (zero_add A).symm, fun _ ↦ .inl fun _ ↦ rfl⟩
lemma IsNested.isZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsNested A) : IsZebra A :=
  h.isHorizSplitZebra.isZebra
lemma IsAntiNested.isZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiNested A) : IsZebra A :=
  h.isHorizSplitZebra.isZebra

/-- In any `{0, 1}`-valued decomposition `A = N + M` over `ℕ`, `N` and `M` have disjoint
`1`-supports (`AreDisjointBinary N M`). -/
theorem areDisjointBinary_of_isZeroOneValued_add {N M : Matrix (Fin p) (Fin q) ℕ}
    (h : (N + M).IsZeroOneValued) : AreDisjointBinary N M := by
  rw [areDisjointBinary_iff]; intro i j ⟨hN, hM⟩
  have hij := h i j; simp [Matrix.add_apply, hN, hM] at hij

@[grind =] theorem isZebra_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    IsZebra Aᵀ ↔ IsZebra A := by
  refine ⟨fun ⟨h01, N, M, hN, hM, hEq⟩ ↦ ⟨fun i j ↦ h01 j i, Nᵀ, Mᵀ,
      (isNested_transpose_iff N).mpr hN, (isAntiNested_transpose_iff M).mpr hM, ?_⟩,
    fun ⟨h01, N, M, hN, hM, hEq⟩ ↦ ⟨fun i j ↦ h01 j i, Nᵀ, Mᵀ,
      (isNested_transpose_iff N).mpr hN, (isAntiNested_transpose_iff M).mpr hM,
      by rw [hEq, transpose_add]⟩⟩
  simpa [transpose_add] using congrArg transpose hEq

/-- A matrix `A` is a vertically split zebra if and only if its transpose `Aᵀ` is a horizontally
split zebra. -/
theorem isVertSplitZebra_iff_transpose (A : Matrix (Fin p) (Fin q) ℕ) :
    IsVertSplitZebra A ↔ IsHorizSplitZebra Aᵀ := by
  refine ⟨fun ⟨h01, N, M, hN, hM, hEq, hsplit⟩ ↦ ⟨fun k i ↦ h01 i k, Nᵀ, Mᵀ,
      (isNested_transpose_iff N).mpr hN, (isAntiNested_transpose_iff M).mpr hM,
      by rw [hEq, transpose_add], hsplit⟩,
    fun ⟨h01, N, M, hN, hM, hEq, hsplit⟩ ↦ ⟨fun i k ↦ h01 k i, Nᵀ, Mᵀ,
      (isNested_transpose_iff N).mpr hN, (isAntiNested_transpose_iff M).mpr hM, ?_, hsplit⟩⟩
  simpa [transpose_add] using congrArg transpose hEq

@[grind =] theorem isSplitZebra_transpose_iff (A : Matrix (Fin p) (Fin q) ℕ) :
    IsSplitZebra Aᵀ ↔ IsSplitZebra A := by
  rw [isSplitZebra_iff, isSplitZebra_iff, ← isVertSplitZebra_iff_transpose,
    isVertSplitZebra_iff_transpose Aᵀ, transpose_transpose, or_comm]

private lemma card_filter_fin_lt_eq_self {s : ℕ} (hs : s ≤ p) :
    (univ.filter fun i : Fin p ↦ i.1 < s).card = s := by
  have hbij : (univ.filter fun i : Fin p ↦ i.1 < s) = univ.map (Fin.castLEEmb hs) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, card_map, card_fin]

private lemma antitone_pred_iff_lt_card {P : Fin p → Prop} [DecidablePred P]
    (hanti : ∀ ⦃i j : Fin p⦄, i ≤ j → P j → P i) (i : Fin p) :
    P i ↔ i.1 < (univ.filter P).card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : (univ.filter fun r : Fin p ↦ r.1 < i.1 + 1) ⊆ univ.filter P := fun r hr ↦ by
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact hanti (Fin.le_def.mpr (by omega)) hi
    have hle := card_le_card hsub; rwa [card_filter_fin_lt_eq_self i.2] at hle
  · by_contra hni
    have hsub : univ.filter P ⊆ univ.filter fun r : Fin p ↦ r.1 < i.1 := fun r hr ↦ by
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      by_contra hge; exact hni (hanti (Fin.le_def.mpr (by omega)) hr)
    have hle := card_le_card hsub
    rw [card_filter_fin_lt_eq_self (le_of_lt i.2)] at hle; omega

/-- **Horizontal split-axis characterization (decomposition form)**: `A` is a horizontally split
zebra if and only if there exists a row threshold `s ≤ p` such that `A = N + M` with `N` nested
supported on the top `s` rows (`i < s`) and `M` anti-nested supported on the bottom `p - s` rows
(`s ≤ i`). -/
theorem isHorizSplitZebra_iff_exists_split {A : Matrix (Fin p) (Fin q) ℕ} :
    IsHorizSplitZebra A ↔
      A.IsZeroOneValued ∧ ∃ s ≤ p, ∃ N M : Matrix (Fin p) (Fin q) ℕ,
        IsNested N ∧ IsAntiNested M ∧ A = N + M ∧
          (∀ i : Fin p, s ≤ i.1 → ∀ k : Fin q, N i k = 0) ∧
          (∀ i : Fin p, i.1 < s → ∀ k : Fin q, M i k = 0) := by
  constructor
  · rintro ⟨h01, N, M, hN, hM, hEq, hsplit⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨h01, 0, Nat.zero_le p, N, M, hN, hM, hEq,
        fun _ _ k ↦ Fin.elim0 k, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    · let k₀ : Fin q := ⟨0, hq⟩
      have hN_anti : ∀ ⦃i j : Fin p⦄, i ≤ j → N j k₀ = 1 → N i k₀ = 1 := fun i j hij hj1 ↦ by
        have hle : N j k₀ ≤ N i k₀ := (isNested_iff_antitone.mp hN).2.2 k₀ hij
        rcases hN.1 i k₀ with h0 | h1 <;> omega
      let s : ℕ := (univ.filter fun i : Fin p ↦ N i k₀ = 1).card
      have hs_le : s ≤ p := by simpa [s] using card_le_univ (univ.filter fun i : Fin p ↦ N i k₀ = 1)
      have hs_iff : ∀ i : Fin p, N i k₀ = 1 ↔ i.1 < s := antitone_pred_iff_lt_card hN_anti
      refine ⟨h01, s, hs_le, N, M, hN, hM, hEq, fun i hi k ↦ ?_, fun i hi k ↦ ?_⟩
      · have hNk₀ : N i k₀ = 0 :=
          (hN.1 i k₀).resolve_right fun h1 ↦ absurd ((hs_iff i).mp h1) (by omega)
        have hle : N i k ≤ N i k₀ :=
          (isNested_iff_antitone.mp hN).2.1 i (Fin.le_def.mpr (Nat.zero_le k.1))
        omega
      · have hNk₀ : N i k₀ = 1 := (hs_iff i).mpr hi
        rcases hsplit i with hN0 | hM0 <;> [exact absurd (hN0 k₀) (by omega); exact hM0 k]
  · rintro ⟨h01, s, _, N, M, hN, hM, hEq, hN0, hM0⟩
    exact ⟨h01, N, M, hN, hM, hEq, fun i ↦
      (lt_or_ge i.1 s).elim (fun hi ↦ .inr (hM0 i hi)) (fun hi ↦ .inl (hN0 i hi))⟩

/-- **Horizontal split-axis characterization (entrywise form)**: `A` is a horizontally split zebra
if and only if `A` is `{0, 1}`-valued and admits a row threshold `s ≤ p` above which `A` is
nested (`i < s`) and below which `A` is anti-nested (`s ≤ i`). -/
theorem isHorizSplitZebra_iff_exists_threshold {A : Matrix (Fin p) (Fin q) ℕ} :
    IsHorizSplitZebra A ↔
      A.IsZeroOneValued ∧ ∃ s ≤ p,
        (∀ i : Fin p, i.1 < s → Antitone (A i)) ∧
        (∀ i j : Fin p, i ≤ j → j.1 < s → ∀ k : Fin q, A j k ≤ A i k) ∧
        (∀ i : Fin p, s ≤ i.1 → Monotone (A i)) ∧
        (∀ i j : Fin p, s ≤ i.1 → i ≤ j → ∀ k : Fin q, A i k ≤ A j k) := by
  rw [isHorizSplitZebra_iff_exists_split]
  refine and_congr_right fun h01 ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, N, M, hN, hM, rfl, hN0, hM0⟩
    obtain ⟨-, hN_row, hN_col⟩ := isNested_iff_antitone.mp hN
    obtain ⟨-, hM_row, hM_col⟩ := isAntiNested_iff_monotone.mp hM
    have htop : ∀ i : Fin p, i.1 < s → ∀ k : Fin q, (N + M) i k = N i k := fun i hi k ↦ by
      rw [Matrix.add_apply, hM0 i hi k, add_zero]
    have hbot : ∀ i : Fin p, s ≤ i.1 → ∀ k : Fin q, (N + M) i k = M i k := fun i hi k ↦ by
      rw [Matrix.add_apply, hN0 i hi k, zero_add]
    refine ⟨s, hs, fun i hi k l hkl ↦ ?_, fun i j hij hj k ↦ ?_,
      fun i hi k l hkl ↦ ?_, fun i j hi hij k ↦ ?_⟩
    · rw [htop i hi k, htop i hi l]; exact hN_row i hkl
    · rw [htop j hj k, htop i (lt_of_le_of_lt (Fin.le_def.mp hij) hj) k]; exact hN_col k hij
    · rw [hbot i hi k, hbot i hi l]; exact hM_row i hkl
    · rw [hbot i hi k, hbot j (le_trans hi (Fin.le_def.mp hij)) k]; exact hM_col k hij
  · rintro ⟨s, hs, htop_row, htop_col, hbot_row, hbot_col⟩
    let N : Matrix (Fin p) (Fin q) ℕ := Matrix.of fun i k ↦ if i.1 < s then A i k else 0
    let M : Matrix (Fin p) (Fin q) ℕ := Matrix.of fun i k ↦ if s ≤ i.1 then A i k else 0
    have hN : IsNested N := by
      rw [isNested_iff_antitone]
      refine ⟨fun i k ↦ by simp only [N, of_apply]; split_ifs <;> [exact h01 i k; exact .inl rfl],
        fun i k l hkl ↦ ?_, fun k i j hij ↦ ?_⟩
      · simp only [N, of_apply]; split_ifs with hi <;> [exact htop_row i hi hkl; exact le_rfl]
      · simp only [N, of_apply]
        by_cases hj : j.1 < s
        · simp only [hj, lt_of_le_of_lt (Fin.le_def.mp hij) hj, ↓reduceIte]
          exact htop_col i j hij hj k
        · simp [hj]
    have hM : IsAntiNested M := by
      rw [isAntiNested_iff_monotone]
      refine ⟨fun i k ↦ by simp only [M, of_apply]; split_ifs <;> [exact h01 i k; exact .inl rfl],
        fun i k l hkl ↦ ?_, fun k i j hij ↦ ?_⟩
      · simp only [M, of_apply]; split_ifs with hi <;> [exact hbot_row i hi hkl; exact le_rfl]
      · simp only [M, of_apply]
        by_cases hi : s ≤ i.1
        · simp only [hi, le_trans hi (Fin.le_def.mp hij), ↓reduceIte]
          exact hbot_col i j hi hij k
        · simp [hi]
    refine ⟨s, hs, N, M, hN, hM, ?_, fun i hi k ↦ by simp [N, not_lt_of_ge hi],
      fun i hi k ↦ by simp [M, not_le_of_gt hi]⟩
    ext i k; simp only [N, M, Matrix.add_apply, of_apply]
    rcases lt_or_ge i.1 s with hi | hi <;> simp [hi, not_le_of_gt, not_lt_of_ge]

/-- Every zebra has no negative checkerboards (and therefore forms a sink in `G(R, C)`). -/
theorem IsZebra.not_hasNegCheckerboard {A : Matrix (Fin p) (Fin q) ℕ} (h : IsZebra A) :
    ¬ HasNegCheckerboard A := by
  rcases h with ⟨_, N, M, hN, hM, rfl⟩; rintro ⟨i, j, k, l, hn⟩
  rw [isNegCheckerboardAt_iff] at hn; rcases hn with ⟨hij, hkl, hik, hjl, hil, _⟩
  rw [Matrix.add_apply] at hik hjl hil
  have hNil : N i l = 0 := (hN.1 i l).resolve_right fun h1 ↦ hN.2.1 i k l hkl ⟨by omega, h1⟩
  have hMil : M i l = 0 := (hM.1 i l).resolve_right fun h1 ↦ hM.2.2 i j l hij ⟨h1, by omega⟩
  omega

lemma IsAntiZebra.isZeroOneValued {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiZebra A) :
    A.IsZeroOneValued := by rcases h with ⟨_, _, rfl⟩; exact isZeroOneValued_binaryComplement _
lemma IsHorizSplitAntiZebra.isAntiZebra {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsHorizSplitAntiZebra A) : IsAntiZebra A := let ⟨Z, hZ, hEq⟩ := h; ⟨Z, hZ.isZebra, hEq⟩
lemma IsVertSplitAntiZebra.isAntiZebra {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsVertSplitAntiZebra A) : IsAntiZebra A := let ⟨Z, hZ, hEq⟩ := h; ⟨Z, hZ.isZebra, hEq⟩
lemma IsHorizSplitAntiZebra.isSplitAntiZebra {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsHorizSplitAntiZebra A) : IsSplitAntiZebra A := .inl h
lemma IsVertSplitAntiZebra.isSplitAntiZebra {A : Matrix (Fin p) (Fin q) ℕ}
    (h : IsVertSplitAntiZebra A) : IsSplitAntiZebra A := .inr h
lemma IsSplitAntiZebra.isAntiZebra {A : Matrix (Fin p) (Fin q) ℕ} (h : IsSplitAntiZebra A) :
    IsAntiZebra A := h.elim (·.isAntiZebra) (·.isAntiZebra)

/-- Every anti-zebra has no negative checkerboards (and therefore forms a sink in `G(R, C)`). -/
theorem IsAntiZebra.not_hasNegCheckerboard {A : Matrix (Fin p) (Fin q) ℕ} (h : IsAntiZebra A) :
    ¬ HasNegCheckerboard A := by
  rcases h with ⟨Z, hZ, rfl⟩
  rw [IsZeroOneValued.hasNegCheckerboard_binaryComplement_verticalReflection_iff hZ.1]
  exact hZ.not_hasNegCheckerboard

private lemma exists_binaryComplement_verticalReflection_iff
    {P : Matrix (Fin p) (Fin q) ℕ → Prop} (hP : ∀ {Z}, P Z → Z.IsZeroOneValued)
    {A : Matrix (Fin p) (Fin q) ℕ} :
    (∃ Z, P Z ∧ A = binaryComplement (verticalReflection Z)) ↔
      A.IsZeroOneValued ∧ P (verticalReflection (binaryComplement A)) := by
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hvZ : (verticalReflection Z).IsZeroOneValued :=
      (isZeroOneValued_verticalReflection_iff Z).mpr (hP hZ)
    rw [IsZeroOneValued.binaryComplement_binaryComplement hvZ,
      verticalReflection_verticalReflection]
    exact ⟨isZeroOneValued_binaryComplement _, hZ⟩
  · rintro ⟨h01, hZA⟩
    refine ⟨verticalReflection (binaryComplement A), hZA, ?_⟩
    rw [verticalReflection_verticalReflection,
      IsZeroOneValued.binaryComplement_binaryComplement h01]

private lemma pred_binaryComplement_verticalReflection_iff
    {P : Matrix (Fin p) (Fin q) ℕ → Prop} (hP : ∀ {Z}, P Z → Z.IsZeroOneValued)
    {Z : Matrix (Fin p) (Fin q) ℕ} (hZ : Z.IsZeroOneValued) :
    (∃ W, P W ∧ binaryComplement (verticalReflection Z) =
        binaryComplement (verticalReflection W)) ↔ P Z := by
  rw [exists_binaryComplement_verticalReflection_iff hP]
  have hvZ : (verticalReflection Z).IsZeroOneValued :=
    (isZeroOneValued_verticalReflection_iff Z).mpr hZ
  rw [IsZeroOneValued.binaryComplement_binaryComplement hvZ,
    verticalReflection_verticalReflection]
  exact and_iff_right (isZeroOneValued_binaryComplement _)

/-- Inversion characterization of `IsAntiZebra`: `A` is an anti-zebra if and only if `A` is
`{0, 1}`-valued and `verticalReflection (binaryComplement A)` is a zebra. -/
theorem isAntiZebra_iff_verticalReflection_binaryComplement {A : Matrix (Fin p) (Fin q) ℕ} :
    IsAntiZebra A ↔ A.IsZeroOneValued ∧ IsZebra (verticalReflection (binaryComplement A)) :=
  exists_binaryComplement_verticalReflection_iff (·.1)
/-- Inversion characterization of `IsHorizSplitAntiZebra`. -/
theorem isHorizSplitAntiZebra_iff_verticalReflection_binaryComplement
    {A : Matrix (Fin p) (Fin q) ℕ} :
    IsHorizSplitAntiZebra A ↔
      A.IsZeroOneValued ∧ IsHorizSplitZebra (verticalReflection (binaryComplement A)) :=
  exists_binaryComplement_verticalReflection_iff (·.1)
/-- Inversion characterization of `IsVertSplitAntiZebra`. -/
theorem isVertSplitAntiZebra_iff_verticalReflection_binaryComplement
    {A : Matrix (Fin p) (Fin q) ℕ} :
    IsVertSplitAntiZebra A ↔
      A.IsZeroOneValued ∧ IsVertSplitZebra (verticalReflection (binaryComplement A)) :=
  exists_binaryComplement_verticalReflection_iff (·.1)
/-- Inversion characterization of `IsSplitAntiZebra`. -/
theorem isSplitAntiZebra_iff_verticalReflection_binaryComplement {A : Matrix (Fin p) (Fin q) ℕ} :
    IsSplitAntiZebra A ↔
      A.IsZeroOneValued ∧ IsSplitZebra (verticalReflection (binaryComplement A)) := by
  rw [isSplitAntiZebra_iff, isHorizSplitAntiZebra_iff_verticalReflection_binaryComplement,
    isVertSplitAntiZebra_iff_verticalReflection_binaryComplement, isSplitZebra_iff, and_or_left]

theorem IsZeroOneValued.isAntiZebra_binaryComplement_verticalReflection_iff
    {Z : Matrix (Fin p) (Fin q) ℕ} (hZ : Z.IsZeroOneValued) :
    IsAntiZebra (binaryComplement (verticalReflection Z)) ↔ IsZebra Z :=
  pred_binaryComplement_verticalReflection_iff (·.1) hZ
theorem IsZeroOneValued.isHorizSplitAntiZebra_binaryComplement_verticalReflection_iff
    {Z : Matrix (Fin p) (Fin q) ℕ} (hZ : Z.IsZeroOneValued) :
    IsHorizSplitAntiZebra (binaryComplement (verticalReflection Z)) ↔ IsHorizSplitZebra Z :=
  pred_binaryComplement_verticalReflection_iff (·.1) hZ
theorem IsZeroOneValued.isVertSplitAntiZebra_binaryComplement_verticalReflection_iff
    {Z : Matrix (Fin p) (Fin q) ℕ} (hZ : Z.IsZeroOneValued) :
    IsVertSplitAntiZebra (binaryComplement (verticalReflection Z)) ↔ IsVertSplitZebra Z :=
  pred_binaryComplement_verticalReflection_iff (·.1) hZ
theorem IsZeroOneValued.isSplitAntiZebra_binaryComplement_verticalReflection_iff
    {Z : Matrix (Fin p) (Fin q) ℕ} (hZ : Z.IsZeroOneValued) :
    IsSplitAntiZebra (binaryComplement (verticalReflection Z)) ↔ IsSplitZebra Z := by
  rw [isSplitAntiZebra_iff, isSplitZebra_iff,
    IsZeroOneValued.isHorizSplitAntiZebra_binaryComplement_verticalReflection_iff hZ,
    IsZeroOneValued.isVertSplitAntiZebra_binaryComplement_verticalReflection_iff hZ]

end ZebrasAndAntiZebras

end Papers.arxiv_2212_07706
