module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni, "Hypergraphs with Polynomial
Representation: Introducing r-splits", arXiv:2212.13822 (v3), https://arxiv.org/abs/2212.13822.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.CutRank
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# $r$-Splits, Trivial Cuts, and $r$-Rank Connectivity in Finite Graphs

This module formalizes Section 1.1 of Pitois, Haddad, Seba, and Togni,
*Hypergraphs with Polynomial Representation: Introducing $r$-splits* (`arXiv:2212.13822v3`),
using `SimpleGraph.cutRank` (`PaperLib.Combinatorics.StructuralDecomposition.CutRank`).

## Main declarations

* `Papers.arxiv_2212_13822.IsRSplit`: a cut $(X, \overline{X})$ with binary cut-rank
  $\rho(X) \le r$.
* `Papers.arxiv_2212_13822.IsTrivialCut`: a cut $(X, \overline{X})$ of full binary cut-rank
  $\rho(X) = \min(|X|, |\overline{X}|)$.
* `Papers.arxiv_2212_13822.IsRankConnected`: $r$-rank connectivity (every $k$-split with $k < r$
  is trivial).
* `Papers.arxiv_2212_13822.cutRank_le_ncard_and_compl_eq`,
  `Papers.arxiv_2212_13822.cutRank_union_add_inter_le_splits`: row bound, complement symmetry,
  and submodularity of $\rho$.
* `Papers.arxiv_2212_13822.ncard_le_or_compl_ncard_le_of_isTrivialCut_of_isRSplit`,
  `Papers.arxiv_2212_13822.isTrivialCut_and_isRSplit_iff_of_isRankConnected`,
  `Papers.arxiv_2212_13822.le_cutRank_of_isRankConnected`,
  `Papers.arxiv_2212_13822.IsRankConnected.isRSplit_union`: characterizations of trivial
  $r$-splits, rank lower bounds on balanced cuts, and closure of $r$-splits under unions with
  $|X \cap Y| \ge r$.
* `Papers.arxiv_2212_13822.exampleSplitGraph`,
  `Papers.arxiv_2212_13822.exampleSplitGraph_cutRank_eq_two`,
  `Papers.arxiv_2212_13822.exampleSplitGraph_isRSplit_two`,
  `Papers.arxiv_2212_13822.cycleGraph_five_isRankConnected_two`: concrete 9-vertex non-trivial
  $2$-split witness and $2$-rank-connected $C_5$ witness.

## Source correspondence

*  (`introducing-r-splits.tex`):
  `Papers.arxiv_2212_13822.IsRSplit`, `Papers.arxiv_2212_13822.isRSplit_def`,
  `Papers.arxiv_2212_13822.isRSplit_iff`.
* : `Papers.arxiv_2212_13822.IsTrivialCut`,
  `Papers.arxiv_2212_13822.isTrivialCut_def`, `Papers.arxiv_2212_13822.isTrivialCut_iff`.
* Figures 2–3 and Example 1 (lines 228–325): `Papers.arxiv_2212_13822.exampleSplitGraph`,
  `Papers.arxiv_2212_13822.exampleSplitGraph_cutRank_eq_two`,
  `Papers.arxiv_2212_13822.exampleSplitGraph_isRSplit_two`,
  `Papers.arxiv_2212_13822.not_isTrivialCut_exampleSplitGraph`.
*  (Lemma 1): `Papers.arxiv_2212_13822.cutRank_le_ncard_and_compl_eq`.
*  (Lemma 2): `Papers.arxiv_2212_13822.cutRank_union_add_inter_le_splits`.
*  (Definition 3): `Papers.arxiv_2212_13822.IsRankConnected`,
  `Papers.arxiv_2212_13822.isRankConnected_def`,
  `Papers.arxiv_2212_13822.isRankConnected_iff_cutRank_lt`.
* Unnumbered Lemma (lines 358–362):
  `Papers.arxiv_2212_13822.ncard_le_or_compl_ncard_le_of_isTrivialCut_of_isRSplit`,
  `Papers.arxiv_2212_13822.isTrivialCut_and_isRSplit_iff_of_isRankConnected`.
* Unnumbered Lemma (lines 366–370): `Papers.arxiv_2212_13822.le_cutRank_of_isRankConnected`,
  `Papers.arxiv_2212_13822.le_cutRank_of_isRankConnected_of_ncard_le`.
*  (Lemma 3): `Papers.arxiv_2212_13822.IsRankConnected.isRSplit_union`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13822

open SimpleGraph

section Definitions

variable {V : Type*}

/-- A vertex subset `X : Set V` (identifying the cut `(X, Xᶜ)`) is an *`r`-split* of `G` if
its binary cut-rank `G.cutRank X` over `ZMod 2` is at most `r`. -/
def IsRSplit (G : SimpleGraph V) (r : ℕ) (X : Set V) : Prop :=
  G.cutRank X ≤ r

/-- Definitional unfolding of `IsRSplit`. -/
lemma isRSplit_def (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    IsRSplit G r X ↔ G.cutRank X ≤ r := Iff.rfl

/-- Characterization of `IsRSplit` via `SimpleGraph.cutRank`. -/
@[simp, grind =]
theorem isRSplit_iff {G : SimpleGraph V} {r : ℕ} {X : Set V} :
    IsRSplit G r X ↔ G.cutRank X ≤ r := Iff.rfl

/-- A cut `(X, Xᶜ)` in `G` is *trivial* if `G.cutRank X = min X.ncard Xᶜ.ncard`, i.e., the
cross-adjacency matrix over `ZMod 2` has full rank. -/
def IsTrivialCut (G : SimpleGraph V) (X : Set V) : Prop :=
  G.cutRank X = min X.ncard Xᶜ.ncard

/-- Definitional unfolding of `IsTrivialCut`. -/
lemma isTrivialCut_def (G : SimpleGraph V) (X : Set V) :
    IsTrivialCut G X ↔ G.cutRank X = min X.ncard Xᶜ.ncard := Iff.rfl

/-- Characterization of `IsTrivialCut` via `SimpleGraph.cutRank`. -/
@[simp, grind =]
theorem isTrivialCut_iff {G : SimpleGraph V} {X : Set V} :
    IsTrivialCut G X ↔ G.cutRank X = min X.ncard Xᶜ.ncard := Iff.rfl

/-- A graph `G` is *`r`-rank connected* if every `k`-split of `G` with `k < r` is trivial. -/
def IsRankConnected (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ k < r, ∀ X : Set V, IsRSplit G k X → IsTrivialCut G X

/-- Definitional unfolding of `IsRankConnected`. -/
lemma isRankConnected_def (G : SimpleGraph V) (r : ℕ) :
    IsRankConnected G r ↔ ∀ k < r, ∀ X : Set V, IsRSplit G k X → IsTrivialCut G X := Iff.rfl

/-- Characterization of `r`-rank connectivity: every cut of binary cut-rank `< r` is trivial. -/
theorem isRankConnected_iff_cutRank_lt {G : SimpleGraph V} {r : ℕ} :
    IsRankConnected G r ↔ ∀ X : Set V, G.cutRank X < r → IsTrivialCut G X := by
  simp only [isRankConnected_def, isRSplit_iff]
  exact ⟨fun h X hlt ↦ h (G.cutRank X) hlt X le_rfl,
    fun h k hk X hle ↦ h X (lt_of_le_of_lt hle hk)⟩

/-- If `(X, Xᶜ)` is a trivial `r`-split of `G`, then `X.ncard ≤ r` or `Xᶜ.ncard ≤ r`. -/
theorem ncard_le_or_compl_ncard_le_of_isTrivialCut_of_isRSplit {G : SimpleGraph V} {r : ℕ}
    {X : Set V} (htriv : IsTrivialCut G X) (hsplit : IsRSplit G r X) :
    X.ncard ≤ r ∨ Xᶜ.ncard ≤ r := by
  rw [isTrivialCut_def] at htriv
  rw [isRSplit_def, htriv, min_le_iff] at hsplit
  exact hsplit

/-- In an `r`-rank connected graph `G`, any cut `(X, Xᶜ)` with `r ≤ X.ncard` and
`r ≤ Xᶜ.ncard` satisfies `r ≤ G.cutRank X`. -/
theorem le_cutRank_of_isRankConnected_of_ncard_le {G : SimpleGraph V} {r : ℕ}
    (hG : IsRankConnected G r) {X : Set V} (hX : r ≤ X.ncard) (hXc : r ≤ Xᶜ.ncard) :
    r ≤ G.cutRank X := by
  by_contra! hlt
  have htriv := (isRankConnected_iff_cutRank_lt.mp hG) X hlt
  rw [isTrivialCut_def] at htriv
  have hmin : r ≤ min X.ncard Xᶜ.ncard := le_min hX hXc
  omega

end Definitions

section FiniteProperties

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- Every vertex subset `X` with `X.ncard ≤ r` is an `r`-split of `G`. -/
theorem isRSplit_of_ncard_le {r : ℕ} {X : Set V} (hX : X.ncard ≤ r) : IsRSplit G r X := by
  rw [isRSplit_def]
  exact (G.cutRank_le_ncard X).trans hX

/-- Every vertex subset `X` with `Xᶜ.ncard ≤ r` is an `r`-split of `G`. -/
theorem isRSplit_of_compl_ncard_le {r : ℕ} {X : Set V} (hX : Xᶜ.ncard ≤ r) : IsRSplit G r X := by
  rw [isRSplit_def]
  exact (G.cutRank_le_ncard_compl X).trans hX

/-- Complement invariance of being an `r`-split: `Xᶜ` is an `r`-split iff `X` is. -/
theorem isRSplit_compl (r : ℕ) (X : Set V) : IsRSplit G r Xᶜ ↔ IsRSplit G r X := by
  simp [isRSplit_iff]

/-- Complement invariance of trivial cuts: `(Xᶜ, (Xᶜ)ᶜ)` is trivial iff `(X, Xᶜ)` is. -/
theorem isTrivialCut_compl (X : Set V) : IsTrivialCut G Xᶜ ↔ IsTrivialCut G X := by
  simp [isTrivialCut_iff, compl_compl, min_comm]

/-- Basic properties of cut-rank: for all `X : Set V`, `G.cutRank X ≤ X.ncard` and
`G.cutRank X = G.cutRank (Set.univ \ X)`. -/
theorem cutRank_le_ncard_and_compl_eq (X : Set V) :
    G.cutRank X ≤ X.ncard ∧ G.cutRank X = G.cutRank (Set.univ \ X) := by
  rw [← Set.compl_eq_univ_sdiff, G.cutRank_compl_set X]
  exact ⟨G.cutRank_le_ncard X, rfl⟩

/-- Submodularity of binary cut-rank: for all `X, Y : Set V`,
`G.cutRank (X ∪ Y) + G.cutRank (X ∩ Y) ≤ G.cutRank X + G.cutRank Y`. -/
theorem cutRank_union_add_inter_le_splits (X Y : Set V) :
    G.cutRank (X ∪ Y) + G.cutRank (X ∩ Y) ≤ G.cutRank X + G.cutRank Y :=
  G.cutRank_union_add_inter_le X Y

variable {G} in
/-- In an `r`-rank connected graph `G`, `X` is a trivial `r`-split if and only if
`X.ncard ≤ r` or `Xᶜ.ncard ≤ r`. -/
theorem isTrivialCut_and_isRSplit_iff_of_isRankConnected {r : ℕ} (hG : IsRankConnected G r)
    (X : Set V) :
    (IsTrivialCut G X ∧ IsRSplit G r X) ↔ X.ncard ≤ r ∨ Xᶜ.ncard ≤ r := by
  refine ⟨fun ⟨htriv, hsplit⟩ ↦ ncard_le_or_compl_ncard_le_of_isTrivialCut_of_isRSplit htriv hsplit,
    fun hle ↦ ?_⟩
  have hmin : min X.ncard Xᶜ.ncard ≤ r := min_le_iff.mpr hle
  have hcr : G.cutRank X ≤ min X.ncard Xᶜ.ncard := G.cutRank_le_min_ncard X
  have hsplit : IsRSplit G r X := by
    rw [isRSplit_def]
    exact hcr.trans hmin
  refine ⟨?_, hsplit⟩
  rcases lt_or_eq_of_le (hcr.trans hmin) with hlt | heq
  · exact (isRankConnected_iff_cutRank_lt.mp hG) X hlt
  · rw [isTrivialCut_def]
    omega

/-- In an `r`-rank connected finite graph `G` with `Fintype V`, any vertex subset `X` satisfying
`r ≤ X.ncard ≤ Fintype.card V - r` has binary cut-rank at least `r`. -/
theorem le_cutRank_of_isRankConnected {W : Type*} [Fintype W] {H : SimpleGraph W} {r : ℕ}
    (hH : IsRankConnected H r) {X : Set W} (hlo : r ≤ X.ncard)
    (hhi : X.ncard ≤ Fintype.card W - r) : r ≤ H.cutRank X := by
  have hleV : X.ncard ≤ Fintype.card W := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ X)
  have hXc : r ≤ Xᶜ.ncard := by
    have hsum : X.ncard + Xᶜ.ncard = Fintype.card W := by
      simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl X
    omega
  exact le_cutRank_of_isRankConnected_of_ncard_le hH hlo hXc

variable {G} in
/-- In an `r`-rank connected graph `G`, the union `X ∪ Y` of two `r`-splits with
`r ≤ (X ∩ Y).ncard` is also an `r`-split. -/
theorem IsRankConnected.isRSplit_union {r : ℕ} (hG : IsRankConnected G r) {X Y : Set V}
    (hX : IsRSplit G r X) (hY : IsRSplit G r Y) (hinter : r ≤ (X ∩ Y).ncard) :
    IsRSplit G r (X ∪ Y) := by
  by_cases hu : (X ∪ Y).ncard ≤ r
  · exact isRSplit_of_ncard_le G hu
  by_cases huc : (X ∪ Y)ᶜ.ncard ≤ r
  · exact isRSplit_of_compl_ncard_le G huc
  push Not at hu huc
  have hic : r ≤ (X ∩ Y)ᶜ.ncard := by
    have hsub : (X ∪ Y)ᶜ ⊆ (X ∩ Y)ᶜ :=
      compl_le_compl (Set.inter_subset_left.trans Set.subset_union_left)
    exact huc.le.trans (Set.ncard_le_ncard hsub)
  have hru : r ≤ G.cutRank (X ∪ Y) :=
    le_cutRank_of_isRankConnected_of_ncard_le hG hu.le huc.le
  have hri : r ≤ G.cutRank (X ∩ Y) :=
    le_cutRank_of_isRankConnected_of_ncard_le hG hinter hic
  have hsubmod := G.cutRank_union_add_inter_le X Y
  rw [isRSplit_def] at hX hY ⊢
  omega

end FiniteProperties

section Examples

private def exampleSplitEdges : List (Fin 9 × Fin 9) :=
  [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 7),
   (0, 1), (1, 3), (2, 4), (1, 4), (6, 8)]

private def exampleSplitAdj (u v : Fin 9) : Bool :=
  (u, v) ∈ exampleSplitEdges || (v, u) ∈ exampleSplitEdges

private lemma exampleSplitAdj_symm {u v : Fin 9} :
    exampleSplitAdj u v = true → exampleSplitAdj v u = true := by
  revert u v
  decide

private lemma exampleSplitAdj_loopless (u : Fin 9) : ¬ exampleSplitAdj u u = true := by
  revert u
  decide

/-- Concrete 9-vertex graph (`a = 0, ..., i = 8`) illustrating a non-trivial `2`-split. -/
def exampleSplitGraph : SimpleGraph (Fin 9) where
  Adj u v := exampleSplitAdj u v = true
  symm := ⟨fun _ _ ↦ exampleSplitAdj_symm⟩
  loopless := ⟨fun u ↦ exampleSplitAdj_loopless u⟩

private lemma exampleSplitGraph_adj_iff (u v : Fin 9) :
    exampleSplitGraph.Adj u v ↔ exampleSplitAdj u v = true := Iff.rfl

private instance : DecidableRel exampleSplitGraph.Adj :=
  fun u v ↦ decidable_of_iff (exampleSplitAdj u v = true) (exampleSplitGraph_adj_iff u v).symm

private lemma exampleSplitGraph_cutMatrix_apply (X : Set (Fin 9)) (u : X)
    (v : (Xᶜ : Set (Fin 9))) :
    exampleSplitGraph.cutMatrix (ZMod 2) X u v = if exampleSplitAdj u.1 v.1 then 1 else 0 := by
  rw [cutMatrix_apply]
  split_ifs <;> first | rfl | contradiction

private lemma exampleSplit_factor_entry (u v : Fin 9) (hu : u < 5) (hv : 5 ≤ v) :
    (if exampleSplitAdj u v then (1 : ZMod 2) else 0) =
      (if u = 0 ∨ u = 2 then 1 else 0) * (if exampleSplitAdj 0 v then 1 else 0) +
      (if u = 1 ∨ u = 2 then 1 else 0) * (if exampleSplitAdj 1 v then 1 else 0) := by
  fin_cases u <;> fin_cases v <;> simp at hu hv <;> decide

/-- The 5-vertex subset `{a, b, c, d, e} = {0, 1, 2, 3, 4}` has binary cut-rank `2` in
`exampleSplitGraph`. -/
theorem exampleSplitGraph_cutRank_eq_two :
    exampleSplitGraph.cutRank ({0, 1, 2, 3, 4} : Set (Fin 9)) = 2 := by
  let X : Set (Fin 9) := ({0, 1, 2, 3, 4} : Finset (Fin 9))
  have hXeq : ({0, 1, 2, 3, 4} : Set (Fin 9)) = X := by
    simp [X, Finset.coe_insert, Finset.coe_singleton]
  rw [hXeq]
  have hle : exampleSplitGraph.cutRank X ≤ 2 := by
    let _ : Fintype X := Fintype.ofFinite X
    let _ : Fintype (Xᶜ : Set (Fin 9)) := Fintype.ofFinite _
    rw [cutRank_def, cutRankOver_eq_matrix_rank]
    let rMap : Fin 2 → X := ![⟨0, by decide⟩, ⟨1, by decide⟩]
    let B : Matrix (Fin 2) (Xᶜ : Set (Fin 9)) (ZMod 2) :=
      (exampleSplitGraph.cutMatrix (ZMod 2) X).submatrix rMap id
    have hfactor : exampleSplitGraph.cutMatrix (ZMod 2) X =
        Matrix.of (fun u : X ↦ ![
          if u.1 = 0 ∨ u.1 = 2 then (1 : ZMod 2) else 0,
          if u.1 = 1 ∨ u.1 = 2 then (1 : ZMod 2) else 0]) * B := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u < 5 := by
        have hmem : u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := hu
        fin_cases u <;> simp_all
      have hv' : 5 ≤ v := by
        have hmem : v ∉ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := hv
        fin_cases v <;> simp_all
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, B, Matrix.submatrix_apply, id_eq, rMap,
        exampleSplitGraph_cutMatrix_apply]
      exact exampleSplit_factor_entry u v hu' hv'
    have hle1 : (exampleSplitGraph.cutMatrix (ZMod 2) X).rank ≤ B.rank := by
      rw [hfactor]
      exact Matrix.rank_mul_le_right _ B
    exact hle1.trans ((Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin 2))
  have hge : 2 ≤ exampleSplitGraph.cutRank X := by
    let _ : Fintype (Xᶜ : Set (Fin 9)) := Fintype.ofFinite _
    rw [cutRank_def, cutRankOver_eq_matrix_rank]
    let r : Fin 2 → X := ![⟨0, by decide⟩, ⟨1, by decide⟩]
    let c : Fin 2 → (Xᶜ : Set (Fin 9)) := ![⟨5, by decide⟩, ⟨6, by decide⟩]
    have hdet : ((exampleSplitGraph.cutMatrix (ZMod 2) X).submatrix r c).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Fin.isValue, r, c, Matrix.cons_val_zero,
        Matrix.cons_val_one, exampleSplitGraph_cutMatrix_apply]
      decide
    have hrk : ((exampleSplitGraph.cutMatrix (ZMod 2) X).submatrix r c).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
    calc
      2 = ((exampleSplitGraph.cutMatrix (ZMod 2) X).submatrix r c).rank := hrk.symm
      _ ≤ (exampleSplitGraph.cutMatrix (ZMod 2) X).rank := Matrix.rank_submatrix_le _ r c
  exact le_antisymm hle hge

/-- The cut `({0, 1, 2, 3, 4}, {5, 6, 7, 8})` is a `2`-split of `exampleSplitGraph`. -/
theorem exampleSplitGraph_isRSplit_two :
    IsRSplit exampleSplitGraph 2 ({0, 1, 2, 3, 4} : Set (Fin 9)) := by
  rw [isRSplit_def]
  exact exampleSplitGraph_cutRank_eq_two.le

/-- The `2`-split `{0, 1, 2, 3, 4}` of `exampleSplitGraph` is non-trivial (`cutRank = 2 < 4`). -/
theorem not_isTrivialCut_exampleSplitGraph :
    ¬ IsTrivialCut exampleSplitGraph ({0, 1, 2, 3, 4} : Set (Fin 9)) := by
  rw [isTrivialCut_def, exampleSplitGraph_cutRank_eq_two]
  have h5 : ({0, 1, 2, 3, 4} : Set (Fin 9)).ncard = 5 := by
    have hcoe : ({0, 1, 2, 3, 4} : Set (Fin 9)) =
        (({0, 1, 2, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [hcoe, Set.ncard_coe_finset]
    decide
  have h4 : (({0, 1, 2, 3, 4} : Set (Fin 9))ᶜ).ncard = 4 := by
    have hsum : ({0, 1, 2, 3, 4} : Set (Fin 9)).ncard +
        (({0, 1, 2, 3, 4} : Set (Fin 9))ᶜ).ncard = 9 := by
      simp
    omega
  omega

/-- The 5-cycle `cycleGraph 5` is `2`-rank connected, providing a non-degenerate intended-domain
graph witness for `r = 2`. -/
theorem cycleGraph_five_isRankConnected_two : IsRankConnected (cycleGraph 5) 2 := by
  rw [isRankConnected_iff_cutRank_lt]
  intro X hlt
  have hne2 : X.ncard ≠ 2 := fun h2 ↦ by
    rw [cutRank_cycleGraph_five_of_ncard_eq_two h2] at hlt
    omega
  have hcne2 : Xᶜ.ncard ≠ 2 := fun h2 ↦ by
    have hcr : (cycleGraph 5).cutRank X = 2 := by
      rw [← (cycleGraph 5).cutRank_compl_set X]
      exact cutRank_cycleGraph_five_of_ncard_eq_two h2
    omega
  have hsum : X.ncard + Xᶜ.ncard = 5 := by
    simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl X
  have hmin : min X.ncard Xᶜ.ncard = 0 ∨ min X.ncard Xᶜ.ncard = 1 := by omega
  rcases hmin with h0 | h1
  · have hle := ((cycleGraph 5).cutRank_le_min_ncard X).trans_eq h0
    rw [isTrivialCut_def, h0]
    omega
  · have hpos : 0 < (cycleGraph 5).cutRank X := by
      by_contra! hzero
      have h0 : (cycleGraph 5).cutRank X = 0 := Nat.eq_zero_of_le_zero hzero
      rw [(cycleGraph 5).cutRank_eq_zero_iff] at h0
      have hcases : (∃ a : Fin 5, X = {a}) ∨ (∃ a : Fin 5, Xᶜ = {a}) := by
        rcases eq_or_ne (min X.ncard Xᶜ.ncard) X.ncard with hmx | hmx
        · left
          exact Set.ncard_eq_one.mp (hmx ▸ h1)
        · right
          have hmc : min X.ncard Xᶜ.ncard = Xᶜ.ncard := by omega
          exact Set.ncard_eq_one.mp (hmc ▸ h1)
      rcases hcases with ⟨a, rfl⟩ | ⟨a, ha⟩
      · exact h0 a rfl (a + 1) (by fin_cases a <;> decide) (by fin_cases a <;> decide)
      · have ha' : a ∈ Xᶜ := ha ▸ rfl
        have ha1 : a + 1 ∈ X := by
          by_contra hnot
          have hmem : a + 1 ∈ ({a} : Set (Fin 5)) := ha ▸ hnot
          fin_cases a <;> simp at hmem
        exact h0 (a + 1) ha1 a ha'
          ((cycleGraph 5).symm.symm a (a + 1) (by fin_cases a <;> decide))
    rw [isTrivialCut_def, h1]
    omega

end Examples

end Papers.arxiv_2212_13822

end
