module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2209_05114.MDSConstructible

import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Diagonal Matrix Code Construction for Ferrers Rank-Metric Spaces

This module formalizes the diagonal MDS matrix-code construction, its dimension and minimum-rank
guarantees via upper-triangular minors, and the resulting optimality theorem for MDS-constructible
Ferrers pairs from Gruica and Ravagnani's study on the rook theory of the Etzion–Silberstein
conjecture. All results are proved under standard Lean axioms:

1. **Active diagonals and diagonal matrix embedding (`activeDiags`, `diagEmbedLinearMap`,
   `diagCodeSpace`)**:
   - The active diagonal index set `activeDiags B d = {1 ≤ i ≤ m : d ≤ diagCard B i}` and the
     truncation identity summing `diagCard B i - (d - 1)` over `activeDiags B d` versus
     `Finset.Icc 1 m`.
   - The injective `F`-linear diagonal embedding `diagEmbedLinearMap F B d` placing a tuple of
     words on the pairwise-disjoint diagonal cell sets `diagCells B i.1` into
     `B.supportedMatrices F`, and the direct-sum subspace `diagCodeSpace F B d C` of dimension
     `∑ i : activeDiags B d, Module.finrank F (C i)`.
   - Upper-triangular minor bound (`isFerrersRankSpace_diagCodeSpace`): whenever every nonzero
     codeword of each `C i` has Hamming weight at least `d`, every nonzero matrix in
     `diagCodeSpace F B d C` contains a `d × d` upper-triangular submatrix with nonzero diagonal
     entries on the highest active nonzero diagonal, hence has rank at least `d`.
2. **Existence of Ferrers rank-metric spaces from MDS codes
   (`exists_isFerrersRankSpace_finrank_sum_diag`,
   `exists_isFerrersRankSpace_of_sup_diagCard_sub_one_le`,
   `etzionSilbersteinConjectureAt_of_isMDSConstructible`)**:
   - Over any finite field `F` satisfying `diagCard B i ≤ Fintype.card F + 1` for `1 ≤ i ≤ m`
     (equivalently `max_{1 ≤ i ≤ m} |D_i ∩ B| - 1 ≤ |F|` when `1 ≤ m`), singly extended
     Reed–Solomon MDS codes yield a `[B, d]`-space of dimension
     `∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))`, establishing Etzion–Silberstein optimality
     for all MDS-constructible pairs `(B, d)` with `n ≤ m`.

## Main declarations

- `Papers.«arxiv-2209.05114».activeDiags`, `Papers.«arxiv-2209.05114».activeDiags_def`,
  `Papers.«arxiv-2209.05114».mem_activeDiags`, `Papers.«arxiv-2209.05114».activeDiags_subset_Icc`,
  `Papers.«arxiv-2209.05114».sum_activeDiags_diagCard_sub`,
  `Papers.«arxiv-2209.05114».sum_coe_activeDiags_diagCard_sub`.
- `Papers.«arxiv-2209.05114».diagEmbedLinearMap`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_def`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_apply`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_apply_coe`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_apply_of_mem`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_apply_of_forall_notMem`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_injective`,
  `Papers.«arxiv-2209.05114».diagEmbedLinearMap_mem_supportedMatrices`.
- `Papers.«arxiv-2209.05114».diagCodeSpace`, `Papers.«arxiv-2209.05114».diagCodeSpace_def`,
  `Papers.«arxiv-2209.05114».mem_diagCodeSpace`,
  `Papers.«arxiv-2209.05114».diagCodeSpace_le_supportedMatrices`,
  `Papers.«arxiv-2209.05114».diagCodeSpace_injective`,
  `Papers.«arxiv-2209.05114».finrank_diagCodeSpace`,
  `Papers.«arxiv-2209.05114».isFerrersRankSpace_diagCodeSpace`.
- `Papers.«arxiv-2209.05114».exists_isMDS_of_card_le_add_one`,
  `Papers.«arxiv-2209.05114».exists_isFerrersRankSpace_finrank_sum_diag`,
  `Papers.«arxiv-2209.05114».exists_isFerrersRankSpace_of_sup_diagCard_sub_one_le`,
  `Papers.«arxiv-2209.05114».etzionSilbersteinConjectureAt_of_isMDSConstructibleOrig`,
  `Papers.«arxiv-2209.05114».etzionSilbersteinConjectureAt_of_isMDSConstructible`,
  `Papers.«arxiv-2209.05114».etzionSilbersteinConjectureAt_zmod_two_staircaseThreeBoard_two`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:2}`):

- `\label{rem:constr}` (`main.tex:580–587`): `activeDiags`, `diagEmbedLinearMap`,
  `diagEmbedLinearMap_injective`, `diagEmbedLinearMap_mem_supportedMatrices`, `diagCodeSpace`,
  `diagCodeSpace_injective`, `finrank_diagCodeSpace`, `isFerrersRankSpace_diagCodeSpace`.
- `\label{construc}` (`main.tex:559–562`) and `\label{def:mdsconstr}` (`main.tex:572–578`):
  `exists_isFerrersRankSpace_finrank_sum_diag`,
  `exists_isFerrersRankSpace_of_sup_diagCard_sub_one_le`,
  `etzionSilbersteinConjectureAt_of_isMDSConstructibleOrig`,
  `etzionSilbersteinConjectureAt_of_isMDSConstructible`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric
open scoped Matrix

/-! ### Active diagonals of a Ferrers board -/

section ActiveDiags

variable {n m : ℕ}

/-- The finite set `I = {1 ≤ i ≤ m : d ≤ diagCard B i}` of active diagonal indices among the first
`m` diagonals of a Ferrers board `B` at minimum-rank parameter `d`. -/
def activeDiags (B : FerrersBoard n m) (d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun i ↦ d ≤ diagCard B i

/-- Definitional unfolding of `activeDiags`. -/
theorem activeDiags_def (B : FerrersBoard n m) (d : ℕ) :
    activeDiags B d = (Finset.Icc 1 m).filter fun i ↦ d ≤ diagCard B i := by rfl

@[simp, grind =]
theorem mem_activeDiags {B : FerrersBoard n m} {d i : ℕ} :
    i ∈ activeDiags B d ↔ (1 ≤ i ∧ i ≤ m) ∧ d ≤ diagCard B i := by
  simp [activeDiags_def]

/-- Every active diagonal index in `activeDiags B d` belongs to `Finset.Icc 1 m`. -/
theorem activeDiags_subset_Icc (B : FerrersBoard n m) (d : ℕ) :
    activeDiags B d ⊆ Finset.Icc 1 m :=
  Finset.filter_subset _ _

/-- Summing `diagCard B i - (d - 1)` over `activeDiags B d` equals the full sum over
`Finset.Icc 1 m`, since inactive diagonals satisfy `diagCard B i < d` and contribute `0`. -/
theorem sum_activeDiags_diagCard_sub (B : FerrersBoard n m) (d : ℕ) :
    ∑ i ∈ activeDiags B d, (diagCard B i - (d - 1)) =
      ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := by
  refine Finset.sum_subset (activeDiags_subset_Icc B d) fun i hi hnot ↦ ?_
  rw [mem_activeDiags] at hnot
  rw [Finset.mem_Icc] at hi
  omega

/-- Subtype-indexed form of `sum_activeDiags_diagCard_sub`. -/
theorem sum_coe_activeDiags_diagCard_sub (B : FerrersBoard n m) (d : ℕ) :
    ∑ i : activeDiags B d, (diagCard B i.1 - (d - 1)) =
      ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := by
  rw [Finset.sum_coe_sort (activeDiags B d) (fun i ↦ diagCard B i - (d - 1)),
    sum_activeDiags_diagCard_sub B d]

end ActiveDiags

/-! ### Diagonal matrix embedding and diagonal code subspaces -/

section DiagEmbedSemiring

/-- The `F`-linear diagonal-embedding map placing a family of words indexed by
`i : activeDiags B d` onto the pairwise-disjoint diagonal cell sets `diagCells B i.1` inside
`Matrix (Fin n) (Fin m) F`, with zeros outside the union of active diagonal cells. -/
def diagEmbedLinearMap (F : Type*) [Semiring F] {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    (∀ i : activeDiags B d, diagCells B i.1 → F) →ₗ[F] Matrix (Fin n) (Fin m) F where
  toFun x := Matrix.of fun a b ↦
    ∑ i : activeDiags B d, if h : (a, b) ∈ diagCells B i.1 then x i ⟨(a, b), h⟩ else 0
  map_add' x y := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' r x := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `diagEmbedLinearMap`. -/
theorem diagEmbedLinearMap_def (F : Type*) [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) :
    diagEmbedLinearMap F B d =
      { toFun := fun x ↦ Matrix.of fun a b ↦
          ∑ i : activeDiags B d, if h : (a, b) ∈ diagCells B i.1 then x i ⟨(a, b), h⟩ else 0
        map_add' := fun x y ↦ by
          ext a b
          simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        map_smul' := fun r x ↦ by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp } := by rfl

/-- Entrywise sum formula for `diagEmbedLinearMap`. -/
theorem diagEmbedLinearMap_apply {F : Type*} [Semiring F] {n m : ℕ}
    {B : FerrersBoard n m} {d : ℕ}
    (x : ∀ i : activeDiags B d, diagCells B i.1 → F) (a : Fin n) (b : Fin m) :
    diagEmbedLinearMap F B d x a b =
      ∑ i : activeDiags B d,
        if h : (a, b) ∈ diagCells B i.1 then x i ⟨(a, b), h⟩ else 0 := by rfl

/-- Evaluating `diagEmbedLinearMap F B d x` at a cell `(a, b) ∈ diagCells B i.1` for an active
diagonal `i : activeDiags B d` recovers `x i ⟨(a, b), h⟩`. -/
theorem diagEmbedLinearMap_apply_of_mem {F : Type*} [Semiring F] {n m : ℕ}
    {B : FerrersBoard n m} {d : ℕ}
    (x : ∀ i : activeDiags B d, diagCells B i.1 → F) {i : activeDiags B d}
    {a : Fin n} {b : Fin m} (h : (a, b) ∈ diagCells B i.1) :
    diagEmbedLinearMap F B d x a b = x i ⟨(a, b), h⟩ := by
  rw [diagEmbedLinearMap_apply, Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hji
    have hne : j.1 ≠ i.1 := fun heq ↦ hji (Subtype.ext heq)
    have hdisj := pairwiseDisjoint_boardDiag n m (Set.mem_univ j.1) (Set.mem_univ i.1) hne
    have hnot : (a, b) ∉ diagCells B j.1 := fun hj ↦
      Finset.disjoint_left.mp hdisj (mem_diagCells.mp hj).1 (mem_diagCells.mp h).1
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem diagEmbedLinearMap_apply_coe {F : Type*} [Semiring F] {n m : ℕ}
    {B : FerrersBoard n m} {d : ℕ}
    (x : ∀ i : activeDiags B d, diagCells B i.1 → F) (i : activeDiags B d)
    (c : diagCells B i.1) :
    diagEmbedLinearMap F B d x c.1.1 c.1.2 = x i c :=
  diagEmbedLinearMap_apply_of_mem x c.2

/-- Evaluating `diagEmbedLinearMap F B d x` at a cell `(a, b)` outside all active diagonal cell
sets yields `0`. -/
theorem diagEmbedLinearMap_apply_of_forall_notMem {F : Type*} [Semiring F] {n m : ℕ}
    {B : FerrersBoard n m} {d : ℕ}
    (x : ∀ i : activeDiags B d, diagCells B i.1 → F) {a : Fin n} {b : Fin m}
    (h : ∀ i : activeDiags B d, (a, b) ∉ diagCells B i.1) :
    diagEmbedLinearMap F B d x a b = 0 := by
  rw [diagEmbedLinearMap_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [h i]

/-- `diagEmbedLinearMap` is injective over any semiring `F`. -/
theorem diagEmbedLinearMap_injective (F : Type*) [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) :
    Function.Injective (diagEmbedLinearMap F B d) := by
  intro x y hxy
  funext i c
  have h := congr_fun (congr_fun hxy c.1.1) c.1.2
  rwa [diagEmbedLinearMap_apply_coe, diagEmbedLinearMap_apply_coe] at h

/-- Every matrix in the image of `diagEmbedLinearMap` is supported on `B`. -/
theorem diagEmbedLinearMap_mem_supportedMatrices {F : Type*} [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) (x : ∀ i : activeDiags B d, diagCells B i.1 → F) :
    diagEmbedLinearMap F B d x ∈ B.supportedMatrices F := by
  rw [FerrersBoard.mem_supportedMatrices]
  intro a b hab
  exact diagEmbedLinearMap_apply_of_forall_notMem x fun i hi ↦ hab (mem_diagCells.mp hi).2

/-- The `F`-submodule of `n × m` matrices obtained by embedding a family of diagonal codes
`C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)` via `diagEmbedLinearMap F B d`. -/
def diagCodeSpace (F : Type*) [Semiring F] {n m : ℕ} (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)) :
    Submodule F (Matrix (Fin n) (Fin m) F) :=
  (Submodule.pi Set.univ fun i ↦ C i).map (diagEmbedLinearMap F B d)

/-- Definitional unfolding of `diagCodeSpace`. -/
theorem diagCodeSpace_def (F : Type*) [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)) :
    diagCodeSpace F B d C =
      (Submodule.pi Set.univ fun i ↦ C i).map (diagEmbedLinearMap F B d) := by rfl

@[simp, grind =]
theorem mem_diagCodeSpace {F : Type*} [Semiring F] {n m : ℕ}
    {B : FerrersBoard n m} {d : ℕ}
    {C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ diagCodeSpace F B d C ↔
      ∃ x : ∀ i : activeDiags B d, diagCells B i.1 → F,
        (∀ i, x i ∈ C i) ∧ diagEmbedLinearMap F B d x = M := by
  simp [diagCodeSpace_def, Submodule.mem_pi]

/-- Every `diagCodeSpace` is contained in `B.supportedMatrices F`. -/
theorem diagCodeSpace_le_supportedMatrices {F : Type*} [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)) :
    diagCodeSpace F B d C ≤ B.supportedMatrices F := by
  intro M hM
  obtain ⟨x, -, rfl⟩ := mem_diagCodeSpace.mp hM
  exact diagEmbedLinearMap_mem_supportedMatrices B d x

/-- Distinct families of diagonal submodules `C₁, C₂` produce distinct matrix subspaces
`diagCodeSpace F B d C₁` and `diagCodeSpace F B d C₂`. -/
theorem diagCodeSpace_injective (F : Type*) [Semiring F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) :
    Function.Injective (diagCodeSpace F B d) := by
  classical
  intro C₁ C₂ hEq
  funext i
  ext v
  constructor
  · intro hv
    have hxmem : Pi.single i v ∈ Submodule.pi Set.univ fun j ↦ C₁ j := by
      intro j _
      rcases eq_or_ne j i with rfl | hji
      · simpa using hv
      · simp [Pi.single_eq_of_ne hji, (C₁ j).zero_mem]
    have hM : diagEmbedLinearMap F B d (Pi.single i v) ∈ diagCodeSpace F B d C₂ := by
      rw [← hEq, diagCodeSpace_def]
      exact Submodule.mem_map_of_mem hxmem
    obtain ⟨y, hy, hyEq⟩ := mem_diagCodeSpace.mp hM
    have hyx : y = Pi.single i v := diagEmbedLinearMap_injective F B d hyEq
    simpa [hyx] using hy i
  · intro hv
    have hxmem : Pi.single i v ∈ Submodule.pi Set.univ fun j ↦ C₂ j := by
      intro j _
      rcases eq_or_ne j i with rfl | hji
      · simpa using hv
      · simp [Pi.single_eq_of_ne hji, (C₂ j).zero_mem]
    have hM : diagEmbedLinearMap F B d (Pi.single i v) ∈ diagCodeSpace F B d C₁ := by
      rw [hEq, diagCodeSpace_def]
      exact Submodule.mem_map_of_mem hxmem
    obtain ⟨y, hy, hyEq⟩ := mem_diagCodeSpace.mp hM
    have hyx : y = Pi.single i v := diagEmbedLinearMap_injective F B d hyEq
    simpa [hyx] using hy i

end DiagEmbedSemiring

section DiagCodeSpaceField

variable {n m : ℕ}

/-- Over any field `F`, the `F`-dimension of `diagCodeSpace F B d C` equals the sum of the
`F`-dimensions of the component diagonal codes `C i`. -/
theorem finrank_diagCodeSpace {F : Type*} [Field F] (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F)) :
    Module.finrank F (diagCodeSpace F B d C) =
      ∑ i : activeDiags B d, Module.finrank F (C i) := by
  let ePi : (Submodule.pi Set.univ fun i ↦ C i) ≃ₗ[F] ∀ i : activeDiags B d, C i :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [diagCodeSpace_def,
    ← (Submodule.equivMapOfInjective (diagEmbedLinearMap F B d)
      (diagEmbedLinearMap_injective F B d) _).finrank_eq,
    ePi.finrank_eq, Module.finrank_pi_fintype F]

private theorem diagEmbedLinearMap_eq_zero_of_boardDiag_gt {F : Type*} [Semiring F]
    {B : FerrersBoard n m} {d r : ℕ}
    (x : ∀ i : activeDiags B d, diagCells B i.1 → F)
    {a : Fin n} {b : Fin m} (hab : (a, b) ∈ boardDiag n m r)
    (hzero : ∀ j : activeDiags B d, r = j.1 → x j = 0) :
    diagEmbedLinearMap F B d x a b = 0 := by
  rw [diagEmbedLinearMap_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj
  · have hbj : (a, b) ∈ boardDiag n m j.1 := (mem_diagCells.mp hj).1
    have hrj : r = j.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_boardDiag n m (Set.mem_univ r) (Set.mem_univ j.1) hne) hab hbj
    simp [hzero j hrj]
  · rfl

/-- If every nonzero codeword in each component code `C i` (`i : activeDiags B d`) has Hamming
weight at least `d`, then `diagCodeSpace F B d C` is a `[B, d]`-space over `F`. -/
theorem isFerrersRankSpace_diagCodeSpace {F : Type*} [Field F] [DecidableEq F]
    (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule F (diagCells B i.1 → F))
    (hdist : ∀ (i : activeDiags B d), ∀ v ∈ C i, v ≠ 0 → d ≤ hammingNorm v) :
    IsFerrersRankSpace F B d (diagCodeSpace F B d C) := by
  rw [isFerrersRankSpace_iff]
  refine ⟨diagCodeSpace_le_supportedMatrices B d C, fun M hM hM0 ↦ ?_⟩
  obtain ⟨x, hxC, rfl⟩ := mem_diagCodeSpace.mp hM
  have hx0 : x ≠ 0 := fun h0 ↦ hM0 (by simp [h0])
  let Sne : Finset (activeDiags B d) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hSne : Sne.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hx0 (funext fun i ↦ ?_)
    by_contra hxi
    have hi : i ∈ Sne := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  let iStar : activeDiags B d := Sne.max' hSne
  have hxiStar_ne : x iStar ≠ 0 := (Finset.mem_filter.mp (Sne.max'_mem hSne)).2
  have hgt_zero : ∀ j : activeDiags B d, iStar.1 < j.1 → x j = 0 := by
    intro j hjlt
    by_contra hxj
    have hj_mem : j ∈ Sne := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    have hle : j ≤ iStar := Sne.le_max' j hj_mem
    exact Nat.not_lt_of_ge hle hjlt
  let supp : Finset (diagCells B iStar.1) := Finset.univ.filter fun c ↦ x iStar c ≠ 0
  have hsupp_card : d ≤ supp.card := hdist iStar (x iStar) (hxC iStar) hxiStar_ne
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsupp_card
  let rowFn : diagCells B iStar.1 → Fin n := fun c ↦ c.1.1
  have hrow_inj : Function.Injective rowFn := by
    intro c₁ c₂ hrow
    by_contra hne
    have hne_val : c₁.1 ≠ c₂.1 := fun heq ↦ hne (Subtype.ext heq)
    exact (isNonAttacking_boardDiag n m iStar.1
      c₁.1 (mem_diagCells.mp c₁.2).1 c₂.1 (mem_diagCells.mp c₂.2).1 hne_val).1 hrow
  let R : Finset (Fin n) := T.image rowFn
  have hRcard : R.card = d := by
    rw [Finset.card_image_of_injective T hrow_inj, hTcard]
  let eRow : Fin d ↪o Fin n := R.orderEmbOfFin hRcard
  have heRow_mem : ∀ u : Fin d, ∃ c ∈ T, rowFn c = eRow u :=
    fun u ↦ Finset.mem_image.mp (R.orderEmbOfFin_mem hRcard u)
  let p : Fin d → diagCells B iStar.1 := fun u ↦ Classical.choose (heRow_mem u)
  have hp_mem : ∀ u : Fin d, p u ∈ T := fun u ↦ (Classical.choose_spec (heRow_mem u)).1
  have hp_row : ∀ u : Fin d, (p u).1.1 = eRow u :=
    fun u ↦ (Classical.choose_spec (heRow_mem u)).2
  let N : Matrix (Fin d) (Fin d) F :=
    (diagEmbedLinearMap F B d x).submatrix (fun u ↦ (p u).1.1) (fun v ↦ (p v).1.2)
  have hUpper : N.IsUpperTriangular := by
    intro u v hvu
    have hrow_lt : (p v).1.1 < (p u).1.1 := by
      rw [hp_row v, hp_row u]
      exact eRow.strictMono hvu
    have hpv_diag : (p v).1 ∈ boardDiag n m iStar.1 := (mem_diagCells.mp (p v).2).1
    have hpv_eq := mem_boardDiag.mp hpv_diag
    let r : ℕ := m + (p u).1.1.1 - (p v).1.2.1
    have hpu_pv_diag : ((p u).1.1, (p v).1.2) ∈ boardDiag n m r := by
      rw [mem_boardDiag]
      have hb_lt := (p v).1.2.2
      dsimp only [r]
      omega
    have hr_gt : iStar.1 < r := by
      have hb_lt := (p v).1.2.2
      have hrow_lt' : (p v).1.1.1 < (p u).1.1.1 := hrow_lt
      dsimp only [r]
      omega
    exact diagEmbedLinearMap_eq_zero_of_boardDiag_gt x hpu_pv_diag
      fun j hrj ↦ hgt_zero j (hrj ▸ hr_gt)
  have hdiag_ne : ∀ u : Fin d, N.diag u ≠ 0 := by
    intro u
    change diagEmbedLinearMap F B d x (p u).1.1 (p u).1.2 ≠ 0
    rw [diagEmbedLinearMap_apply_coe]
    exact (Finset.mem_filter.mp (hTsub (hp_mem u))).2
  have hdet_ne : N.det ≠ 0 := hUpper.det_ne_zero_iff.mpr hdiag_ne
  have hNrank : N.rank = d := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_ne
  calc d
      = N.rank := hNrank.symm
    _ ≤ (diagEmbedLinearMap F B d x).rank :=
        Matrix.rank_submatrix_le (diagEmbedLinearMap F B d x)
          (fun u ↦ (p u).1.1) (fun v ↦ (p v).1.2)

end DiagCodeSpaceField

/-! ### Existence of `[B, d]`-spaces from MDS codes and optimality -/

section ExistenceAndOptimality

variable {n m : ℕ}

/-- Existence of a `k`-dimensional MDS linear code over `F` on any finite index type `ι` of
cardinality `1 ≤ k ≤ Fintype.card ι ≤ Fintype.card F + 1`, via `TauCeti.reedSolomonCode`
when `Fintype.card ι ≤ Fintype.card F` and `TauCeti.extendedReedSolomonCode` at length
`Fintype.card F + 1`. -/
theorem exists_isMDS_of_card_le_add_one {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hn : Fintype.card ι ≤ Fintype.card F + 1) :
    ∃ C : TauCeti.LinearCode F ι,
      Module.finrank F C = k ∧
        (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 ∧ TauCeti.IsMDS C := by
  classical
  by_cases hle : Fintype.card ι ≤ Fintype.card F
  · let α : ι → F := (Fintype.equivFin F).symm ∘ Fin.castLE hle ∘ Fintype.equivFin ι
    have hα : Function.Injective α :=
      (Fintype.equivFin F).symm.injective.comp
        ((Fin.castLE_injective hle).comp (Fintype.equivFin ι).injective)
    exact ⟨TauCeti.reedSolomonCode α k,
      TauCeti.finrank_reedSolomonCode hα hk,
      TauCeti.hammingMinDist_reedSolomonCode hα hk1 hk,
      TauCeti.isMDS_reedSolomonCode hα hk1 hk⟩
  · have hcard : Fintype.card ι = Fintype.card (Option F) := by
      rw [Fintype.card_option]
      omega
    have hk' : k ≤ Fintype.card F + 1 := by omega
    let e : ι ≃ Option F := Fintype.equivOfCardEq hcard
    let C₀ := TauCeti.extendedReedSolomonCode (id : F → F) k
    refine ⟨TauCeti.reindex C₀ e, ?_, ?_, ?_⟩
    · rw [TauCeti.finrank_reindex,
        TauCeti.finrank_extendedReedSolomonCode Function.injective_id hk']
    · rw [TauCeti.hammingMinDist_reindex,
        TauCeti.hammingMinDist_extendedReedSolomonCode Function.injective_id hk1 hk', hcard]
    · rw [TauCeti.isMDS_reindex_iff]
      exact TauCeti.isMDS_extendedReedSolomonCode Function.injective_id hk1 hk'

/-- **Diagonal MDS Construction of Ferrers Rank-Metric Spaces**: over any finite field `F`, for
every Ferrers board `B` and integer `1 ≤ d`, if `diagCard B i ≤ Fintype.card F + 1` for all
`1 ≤ i ≤ m`, then there exists a `[B, d]`-space over `F` of dimension
`∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))`. -/
theorem exists_isFerrersRankSpace_finrank_sum_diag {F : Type*} [Field F] [Fintype F]
    (B : FerrersBoard n m) {d : ℕ} (hd1 : 1 ≤ d)
    (hq : ∀ i ∈ Finset.Icc 1 m, diagCard B i ≤ Fintype.card F + 1) :
    ∃ C : Submodule F (Matrix (Fin n) (Fin m) F),
      IsFerrersRankSpace F B d C ∧
        Module.finrank F C = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := by
  classical
  have hex : ∀ i : activeDiags B d,
      ∃ U : TauCeti.LinearCode F (diagCells B i.1),
        Module.finrank F U = diagCard B i.1 - (d - 1) ∧
          (U : Set (diagCells B i.1 → F)).hammingMinDist = d ∧ TauCeti.IsMDS U := by
    intro i
    have hi_mem := mem_activeDiags.mp i.2
    have hd_le : d ≤ diagCard B i.1 := hi_mem.2
    have hcard_eq : Fintype.card (diagCells B i.1) = diagCard B i.1 := by
      rw [Fintype.card_coe, diagCard_def]
    have hk1 : 1 ≤ diagCard B i.1 - (d - 1) := by omega
    have hk_le : diagCard B i.1 - (d - 1) ≤ Fintype.card (diagCells B i.1) := by
      rw [hcard_eq]
      omega
    have hn_le : Fintype.card (diagCells B i.1) ≤ Fintype.card F + 1 := by
      rw [hcard_eq]
      exact hq i.1 (Finset.mem_Icc.mpr hi_mem.1)
    obtain ⟨U, hdim, hdist, hmds⟩ := exists_isMDS_of_card_le_add_one hk1 hk_le hn_le
    refine ⟨U, hdim, ?_, hmds⟩
    rw [hdist, hcard_eq]
    omega
  choose C hdim hdist _ using hex
  refine ⟨diagCodeSpace F B d C, isFerrersRankSpace_diagCodeSpace B d C fun i v hv hv0 ↦ ?_, ?_⟩
  · exact (hdist i).symm.trans_le (Set.hammingMinDist_le_hammingNorm (C i).zero_mem hv hv0)
  · rw [finrank_diagCodeSpace, Finset.sum_congr rfl fun i _ ↦ hdim i,
      sum_coe_activeDiags_diagCard_sub B d]

/-- Supremum formulation of `exists_isFerrersRankSpace_finrank_sum_diag`: when `1 ≤ m`, `1 ≤ d`,
and `((Finset.Icc 1 m).sup' _ (diagCard B)) - 1 ≤ Fintype.card F`, there exists a `[B, d]`-space
over `F` of dimension `∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))`. -/
theorem exists_isFerrersRankSpace_of_sup_diagCard_sub_one_le {F : Type*} [Field F] [Fintype F]
    (B : FerrersBoard n m) (hm : 1 ≤ m) {d : ℕ} (hd1 : 1 ≤ d)
    (hq : (Finset.Icc 1 m).sup' (Finset.nonempty_Icc.mpr hm) (diagCard B) - 1 ≤ Fintype.card F) :
    ∃ C : Submodule F (Matrix (Fin n) (Fin m) F),
      IsFerrersRankSpace F B d C ∧
        Module.finrank F C = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := by
  refine exists_isFerrersRankSpace_finrank_sum_diag B hd1 fun i hi ↦ ?_
  have hle : diagCard B i ≤ (Finset.Icc 1 m).sup' (Finset.nonempty_Icc.mpr hm) (diagCard B) :=
    Finset.le_sup' (diagCard B) hi
  omega

/-- If `(B, d)` satisfies `IsMDSConstructibleOrig B d` and every diagonal among the first `m` has
at most `Fintype.card F + 1` cells, then an optimal `[B, d]`-space exists over `F`. -/
theorem etzionSilbersteinConjectureAt_of_isMDSConstructibleOrig {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {B : FerrersBoard n m} (horig : IsMDSConstructibleOrig B d)
    (hq : ∀ i ∈ Finset.Icc 1 m, diagCard B i ≤ Fintype.card F + 1) :
    EtzionSilbersteinConjectureAt F B d := by
  rcases isMDSConstructibleOrig_iff.mp horig with ⟨_, hd1, _, hbound⟩
  obtain ⟨C, hC, hdim⟩ := exists_isFerrersRankSpace_finrank_sum_diag B hd1 hq
  exact ⟨C, hC, hdim.trans hbound.symm⟩

/-- **Optimality of MDS-Constructible Ferrers Pairs**: over any finite field `F`, if `n ≤ m`,
`IsMDSConstructible B d`, and `diagCard B i ≤ Fintype.card F + 1` for all `1 ≤ i ≤ m`, then
`EtzionSilbersteinConjectureAt F B d` holds. -/
theorem etzionSilbersteinConjectureAt_of_isMDSConstructible {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {B : FerrersBoard n m} (hmn : n ≤ m) (hmds : IsMDSConstructible B d)
    (hq : ∀ i ∈ Finset.Icc 1 m, diagCard B i ≤ Fintype.card F + 1) :
    EtzionSilbersteinConjectureAt F B d := by
  rcases isMDSConstructible_iff.mp hmds with ⟨hd1, _, hbound⟩
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · exact etzionSilbersteinConjectureAt_one F B
  · have hcol := (etzionSilbersteinBound_eq_sum_Icc_col_iff_all B hmn hd2).mpr hbound
    obtain ⟨C, hC, hdim⟩ := exists_isFerrersRankSpace_finrank_sum_diag B hd1 hq
    exact ⟨C, hC, hdim.trans hcol.symm⟩

/-- Concrete witness for `etzionSilbersteinConjectureAt_of_isMDSConstructible` on the
non-rectangular `3 × 3` staircase diagram `[1, 2, 3]` at `d = 2` over `ZMod 2` (attaining the
sharp singly extended Reed–Solomon length bound
`diagCard staircaseThreeBoard 3 = 3 = |ZMod 2| + 1`). -/
theorem etzionSilbersteinConjectureAt_zmod_two_staircaseThreeBoard_two :
    EtzionSilbersteinConjectureAt (ZMod 2) staircaseThreeBoard 2 := by
  refine etzionSilbersteinConjectureAt_of_isMDSConstructible (le_rfl : 3 ≤ 3)
    isMDSConstructible_staircaseThreeBoard_two.1 ?_
  intro i hi
  have hle := diagCard_le_min staircaseThreeBoard i
  rw [ZMod.card 2]
  omega

end ExistenceAndOptimality

end Papers.arxiv_2209_05114
