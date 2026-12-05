module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.BipartiteUndirected

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collapsibility, Head-Tail Collapsing, and the Extremal Family `M(x, n)`

This module formalizes Section 3.1 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:

1. **Collapsibility (`IsUncollapsible`, `IsCollapsible`)**:
   definition of uncollapsible and collapsible mixed graphs, invariance under reversal and
   isomorphism, pullback along weak homomorphisms and subgraph containment, blowup invariance, and
   blowup characterization via `singleArcClique r`.
2. **Head-tail collapsing (`CollapseVert`, `headTailCollapse`, `collapseMap`)**:
   contraction of all tail and head vertices into a single arc (reducing isomorphically to `F` when
   `F` has no directed arcs), chromatic-number bound `χ(F^▷) ≤ χ(F) + 2`, equivalence of
   `χ(F^▷) ≤ 2` with monochromatic-head `2`-coloring, and complete-host blowup embeddings.
3. **Extremal family `M(x, n)` and uncollapsible graphs**:
   `cliqueIndepDir`, `mxnGraph`, the `M(x, n)` density criterion (`θ = 1`), and the proof that
   every uncollapsible mixed graph satisfies `θ(F) = 1`.

## Main declarations

- `Papers.arxiv_2210_12888.IsUncollapsible`, `Papers.arxiv_2210_12888.IsCollapsible`,
  `Papers.arxiv_2210_12888.isCollapsible_iff_exists_isContained_blowup_singleArcClique`
- `Papers.arxiv_2210_12888.CollapseVert`, `Papers.arxiv_2210_12888.headTailCollapse`,
  `Papers.arxiv_2210_12888.collapseMap`,
  `Papers.arxiv_2210_12888.chromaticNumber_headTailCollapse_le`,
  `Papers.arxiv_2210_12888.chromaticNumber_headTailCollapse_le_two_iff`,
  `Papers.arxiv_2210_12888.exists_isWeakHom_singleArcClique_of_dirEdgeCount_le_one`,
  `Papers.arxiv_2210_12888.isContained_blowup_of_complete_of_chromaticNumber_headTailCollapse_le`
- `Papers.arxiv_2210_12888.cliqueIndepDir`, `Papers.arxiv_2210_12888.mxnGraph`,
  `Papers.arxiv_2210_12888.familyTuranDensityCoeff_eq_one_of_free_mxn`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_one_of_free_mxn`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_one_of_isUncollapsible`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{def.uncollapsible}`: `IsUncollapsible`, `IsCollapsible`,
    `isCollapsible_iff_exists_isContained_blowup_singleArcClique`.
  - `\label{def.collapsion}`: `CollapseVert`, `headTailCollapse`, `collapseMap`,
    `headTailCollapseIsoSelf`, `dirEdgeCount_headTailCollapse_eq_one`,
    `isContained_blowup_headTailCollapse`, `chromaticNumber_headTailCollapse_le`,
    `chromaticNumber_headTailCollapse_le_two_iff`,
    `isContained_blowup_of_complete_of_chromaticNumber_headTailCollapse_le`.
  - `\label{def.graph-mxn}`, `\label{prop.uncollapsible}`:
    `cliqueIndepDir`, `mxnGraph`, `familyTuranDensityCoeff_eq_one_of_free_mxn`,
    `turanDensityCoeff_eq_one_of_free_mxn`, `turanDensityCoeff_eq_one_of_isUncollapsible`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for global errata documentation).
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

section Collapsibility
variable {U V W : Type*}

/-- A mixed graph is *uncollapsible* if some two head vertices or some two tail vertices are
adjacent. -/
def IsUncollapsible (F : MixedGraph V) : Prop :=
  (∃ u v, F.IsHead u ∧ F.IsHead v ∧ F.Adj u v) ∨ (∃ u v, F.IsTail u ∧ F.IsTail v ∧ F.Adj u v)

lemma isUncollapsible_def (F : MixedGraph V) :
    IsUncollapsible F = ((∃ u v, F.IsHead u ∧ F.IsHead v ∧ F.Adj u v) ∨
      (∃ u v, F.IsTail u ∧ F.IsTail v ∧ F.Adj u v)) := rfl

@[grind =] theorem isUncollapsible_iff {F : MixedGraph V} :
    IsUncollapsible F ↔ (∃ u v, F.IsHead u ∧ F.IsHead v ∧ F.Adj u v) ∨
      (∃ u v, F.IsTail u ∧ F.IsTail v ∧ F.Adj u v) := .rfl

/-- A mixed graph is *collapsible* if it is not uncollapsible. -/
def IsCollapsible (F : MixedGraph V) : Prop := ¬ IsUncollapsible F

lemma isCollapsible_def (F : MixedGraph V) : IsCollapsible F = ¬ IsUncollapsible F := rfl

@[grind =] theorem isCollapsible_iff {F : MixedGraph V} :
    IsCollapsible F ↔ (∀ u v, F.IsHead u → F.IsHead v → ¬ F.Adj u v) ∧
      (∀ u v, F.IsTail u → F.IsTail v → ¬ F.Adj u v) := by
  simp only [IsCollapsible, IsUncollapsible, not_or, not_exists, not_and]

@[simp] theorem isUncollapsible_reverse_iff (F : MixedGraph V) :
    IsUncollapsible F.reverse ↔ IsUncollapsible F := by simp [IsUncollapsible, or_comm]

@[simp] theorem isCollapsible_reverse_iff (F : MixedGraph V) :
    IsCollapsible F.reverse ↔ IsCollapsible F := by simp [IsCollapsible]

/-- Uncollapsibility pushes forward along weak homomorphisms. -/
theorem IsWeakHom.isUncollapsible {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) (hF : IsUncollapsible F) : IsUncollapsible G :=
  hF.elim
    (fun ⟨u, v, hu, hv, h⟩ ↦
      .inl ⟨f u, f v, hf.map_isHead hu, hf.map_isHead hv, hf.map_adj h⟩)
    (fun ⟨u, v, hu, hv, h⟩ ↦
      .inr ⟨f u, f v, hf.map_isTail hu, hf.map_isTail hv, hf.map_adj h⟩)

/-- Collapsibility pulls back along weak homomorphisms. -/
theorem IsWeakHom.isCollapsible {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) (hG : IsCollapsible G) : IsCollapsible F :=
  fun hF ↦ hG (IsWeakHom.isUncollapsible hf hF)

/-- Collapsibility is downward closed under subgraph containment. -/
theorem IsContained.isCollapsible {F : MixedGraph U} {G : MixedGraph V}
    (hsub : F ⊑ₘ G) (hG : IsCollapsible G) : IsCollapsible F :=
  hsub.elim fun φ ↦ IsWeakHom.isCollapsible φ.isWeakHom hG

theorem Iso.isUncollapsible_iff {F : MixedGraph U} {G : MixedGraph V} (e : F ≃ₘ G) :
    IsUncollapsible F ↔ IsUncollapsible G :=
  ⟨IsWeakHom.isUncollapsible e.toWeakHom.isWeakHom,
    IsWeakHom.isUncollapsible e.symm.toWeakHom.isWeakHom⟩

theorem Iso.isCollapsible_iff {F : MixedGraph U} {G : MixedGraph V} (e : F ≃ₘ G) :
    IsCollapsible F ↔ IsCollapsible G := (Iso.isUncollapsible_iff e).not

/-- In a collapsible mixed graph, no two head vertices are adjacent. -/
theorem IsCollapsible.not_adj_of_isHead {F : MixedGraph V} (hF : IsCollapsible F)
    {u v : V} (hu : F.IsHead u) (hv : F.IsHead v) : ¬ F.Adj u v :=
  (isCollapsible_iff.mp hF).1 u v hu hv

/-- In a collapsible mixed graph, no two tail vertices are adjacent. -/
theorem IsCollapsible.not_adj_of_isTail {F : MixedGraph V} (hF : IsCollapsible F)
    {u v : V} (hu : F.IsTail u) (hv : F.IsTail v) : ¬ F.Adj u v :=
  (isCollapsible_iff.mp hF).2 u v hu hv

/-- In a collapsible mixed graph, head vertices and tail vertices are disjoint. -/
theorem IsCollapsible.not_isTail_of_isHead {F : MixedGraph V} (hF : IsCollapsible F)
    {v : V} (hh : F.IsHead v) : ¬ F.IsTail v := fun ht ↦
  let ⟨_, huv⟩ := F.isHead_iff.mp hh; hF.not_adj_of_isTail (.of_dir_adj huv) ht (.of_dir huv)

@[simp] theorem isCollapsible_blowup_iff (F : MixedGraph V) {t : ℕ} (ht : 1 ≤ t) :
    IsCollapsible (F.blowup t) ↔ IsCollapsible F :=
  ⟨IsContained.isCollapsible (isContained_blowup_self ht),
    IsWeakHom.isCollapsible (isWeakHom_blowup_fst F t)⟩

/-- Every finite mixed graph with at most one directed arc is collapsible. -/
theorem isCollapsible_of_dirEdgeCount_le_one [Fintype V] {F : MixedGraph V}
    (h : F.dirEdgeCount ≤ 1) : IsCollapsible F := by
  classical
  have huniq : ∀ {a b c d : V}, F.dir.Adj a b → F.dir.Adj c d → a = c ∧ b = d := fun hab hcd ↦ by
    rw [dirEdgeCount_eq_card_filter] at h
    exact Prod.mk.inj (Finset.card_le_one.mp h _ (mem_filter.mpr ⟨mem_univ _, hab⟩) _
      (mem_filter.mpr ⟨mem_univ _, hcd⟩))
  rw [isCollapsible_iff]
  refine ⟨fun u v ⟨_, ha⟩ ⟨_, hb⟩ hadj ↦ ?_, fun u v ⟨_, ha⟩ ⟨_, hb⟩ hadj ↦ ?_⟩
  · rw [(huniq ha hb).2] at hadj; exact F.adj_loopless v hadj
  · rw [(huniq ha hb).1] at hadj; exact F.adj_loopless v hadj

/-- Every single-arc complete mixed graph `singleArcClique r` is collapsible. -/
theorem isCollapsible_singleArcClique (r : ℕ) : IsCollapsible (singleArcClique r) := by
  rw [isCollapsible_iff]
  exact ⟨fun u v ⟨_, _, hu⟩ ⟨_, _, hv⟩ h ↦
      (singleArcClique_adj r u v).mp h (Fin.ext (hu.trans hv.symm)),
    fun u v ⟨_, hu, _⟩ ⟨_, hv, _⟩ h ↦
      (singleArcClique_adj r u v).mp h (Fin.ext (hu.trans hv.symm))⟩

/-- Non-vacuity witness: `dirPathTwoFinThree` (`0 → 1 → 2`) is uncollapsible. -/
theorem isUncollapsible_dirPathTwoFinThree : IsUncollapsible dirPathTwoFinThree :=
  .inr ⟨0, 1, ⟨1, .inl ⟨rfl, rfl⟩⟩, isTail_one_dirPathTwoFinThree, .of_dir (.inl ⟨rfl, rfl⟩)⟩

/-- Non-vacuity witness: `mixedStarFinThree` is collapsible. -/
theorem isCollapsible_mixedStarFinThree : IsCollapsible mixedStarFinThree := by
  rw [isCollapsible_iff]
  refine ⟨fun u v ⟨_, _, hu⟩ ⟨_, _, hv⟩ hadj ↦ ?_, fun u v ⟨_, hu, _⟩ ⟨_, hv, _⟩ hadj ↦ ?_⟩
  · subst hu hv; exact mixedStarFinThree.adj_loopless 2 hadj
  · subst hu hv; exact mixedStarFinThree.adj_loopless 0 hadj

end Collapsibility

section HeadTailCollapse
variable {U V W : Type*}

/-- The vertex type of the head-tail collapsing `headTailCollapse F` ($F^{\rhd}$) of `F`:
non-head non-tail vertices remain `.plain`, while all tail and head vertices contract to `.tail`
and `.head` whenever `F` has at least one directed arc. -/
inductive CollapseVert (F : MixedGraph V) : Type _
  | plain (v : V) (hnhead : ¬ F.IsHead v) (hntail : ¬ F.IsTail v)
  | tail (hdir : ∃ u w, F.dir.Adj u w)
  | head (hdir : ∃ u w, F.dir.Adj u w)

/-- Explicit equivalence identifying `CollapseVert F` with a sum of subtypes. -/
def collapseVertEquiv (F : MixedGraph V) :
    CollapseVert F ≃
      {v : V // ¬ F.IsHead v ∧ ¬ F.IsTail v} ⊕ (Bool × PLift (∃ u w, F.dir.Adj u w)) where
  toFun
    | .plain v hh ht => .inl ⟨v, hh, ht⟩
    | .tail h => .inr (false, ⟨h⟩)
    | .head h => .inr (true, ⟨h⟩)
  invFun
    | .inl ⟨v, hh, ht⟩ => .plain v hh ht
    | .inr (false, ⟨h⟩) => .tail h
    | .inr (true, ⟨h⟩) => .head h
  left_inv | .plain _ _ _ => rfl | .tail _ => rfl | .head _ => rfl
  right_inv | .inl ⟨_, _, _⟩ => rfl | .inr (false, ⟨_⟩) => rfl | .inr (true, ⟨_⟩) => rfl

/-- Finiteness of `CollapseVert F` for a finite vertex type. -/
instance instFiniteCollapseVert [Finite V] (F : MixedGraph V) : Finite (CollapseVert F) :=
  Finite.of_equiv _ (collapseVertEquiv F).symm

/-- `Fintype` instance on `CollapseVert F` for a `Fintype` vertex type. -/
noncomputable instance instFintypeCollapseVert [Fintype V] (F : MixedGraph V) :
    Fintype (CollapseVert F) := by
  classical exact Fintype.ofEquiv _ (collapseVertEquiv F).symm

/-- The **head-tail collapsing** `headTailCollapse F` ($F^{\rhd}$) of `F`: contracts all tail
vertices into `.tail` and all head vertices into `.head` joined by `.tail → .head` when `F` has a
directed arc, and reduces isomorphically to `F` when `F` has no directed arcs. -/
def headTailCollapse (F : MixedGraph V) : MixedGraph (CollapseVert F) where
  undir :=
    { Adj := fun x y ↦ match x, y with
        | .plain u _ _, .plain v _ _ => F.undir.Adj u v
        | .plain u _ _, .tail _ => ∃ t, F.IsTail t ∧ F.Adj u t
        | .tail _, .plain v _ _ => ∃ t, F.IsTail t ∧ F.Adj v t
        | .plain u _ _, .head _ => ∃ h, F.IsHead h ∧ F.Adj u h
        | .head _, .plain v _ _ => ∃ h, F.IsHead h ∧ F.Adj v h
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y; · exact h.symm
                              all_goals exact h⟩
      loopless := ⟨fun x h ↦ by cases x; · exact F.undir_loopless _ h
                                all_goals exact h⟩ }
  dir := ⟨fun x y ↦ match x, y with | .tail _, .head _ => True | _, _ => False⟩
  isOriented_dir := fun x y h₁ h₂ ↦ by cases x <;> cases y <;> simp at h₁ h₂
  disjoint_undir_dir := fun x y hu hd ↦ by cases x <;> cases y <;> simp at hu hd

@[simp] theorem headTailCollapse_dir_adj_tail_head (F : MixedGraph V)
    (hdir : ∃ u w, F.dir.Adj u w) :
    (headTailCollapse F).dir.Adj (.tail hdir) (.head hdir) := trivial

@[simp] theorem headTailCollapse_undir_adj_plain_plain (F : MixedGraph V)
    (u v : V) (hu₁ : ¬ F.IsHead u) (hu₂ : ¬ F.IsTail u)
    (hv₁ : ¬ F.IsHead v) (hv₂ : ¬ F.IsTail v) :
    (headTailCollapse F).undir.Adj (.plain u hu₁ hu₂) (.plain v hv₁ hv₂) ↔ F.undir.Adj u v := .rfl

@[simp] theorem headTailCollapse_undir_adj_plain_tail (F : MixedGraph V)
    (u : V) (hu₁ : ¬ F.IsHead u) (hu₂ : ¬ F.IsTail u) (hdir : ∃ a b, F.dir.Adj a b) :
    (headTailCollapse F).undir.Adj (.plain u hu₁ hu₂) (.tail hdir) ↔
      ∃ t, F.IsTail t ∧ F.Adj u t := .rfl

@[simp] theorem headTailCollapse_undir_adj_plain_head (F : MixedGraph V)
    (u : V) (hu₁ : ¬ F.IsHead u) (hu₂ : ¬ F.IsTail u) (hdir : ∃ a b, F.dir.Adj a b) :
    (headTailCollapse F).undir.Adj (.plain u hu₁ hu₂) (.head hdir) ↔
      ∃ h, F.IsHead h ∧ F.Adj u h := .rfl

/-- When `F` has no directed arcs, `headTailCollapse F` is canonically isomorphic to `F`. -/
def headTailCollapseIsoSelf (F : MixedGraph V) (hno : ¬ ∃ u w, F.dir.Adj u w) :
    headTailCollapse F ≃ₘ F where
  toEquiv :=
    { toFun := fun | .plain v _ _ => v | .tail h => (hno h).elim | .head h => (hno h).elim
      invFun := fun v ↦ .plain v (fun ⟨u, huv⟩ ↦ hno ⟨u, v, huv⟩) (fun ⟨w, hvw⟩ ↦ hno ⟨v, w, hvw⟩)
      left_inv := fun | .plain _ _ _ => rfl | .tail h => (hno h).elim | .head h => (hno h).elim
      right_inv := fun _ ↦ rfl }
  map_undir_iff' {x y} := by
    cases x <;> first | exact (hno ‹_›).elim | (cases y <;> first | rfl | exact (hno ‹_›).elim)
  map_dir_iff' {x y} := by
    cases x with
    | plain u _ _ =>
      cases y with
      | plain v _ _ => exact ⟨fun h ↦ (hno ⟨u, v, h⟩).elim, False.elim⟩
      | tail h => exact (hno h).elim
      | head h => exact (hno h).elim
    | tail h => exact (hno h).elim
    | head h => exact (hno h).elim

/-- When `F` has at least one directed arc, `headTailCollapse F` has directed arc count `1`. -/
theorem dirEdgeCount_headTailCollapse_eq_one [Fintype V] (F : MixedGraph V)
    (hdir : ∃ u w, F.dir.Adj u w) : (headTailCollapse F).dirEdgeCount = 1 := by
  classical
  rw [dirEdgeCount_eq_card_filter]
  have hsing :
      ({p : CollapseVert F × CollapseVert F | (headTailCollapse F).dir.Adj p.1 p.2} :
        Finset (CollapseVert F × CollapseVert F)) = {(.tail hdir, .head hdir)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    cases x <;> cases y <;> simp [headTailCollapse]
  rw [hsing, card_singleton]

/-- Every finite mixed graph `F` satisfies `(headTailCollapse F).dirEdgeCount ≤ 1`. -/
theorem dirEdgeCount_headTailCollapse_le_one [Fintype V] (F : MixedGraph V) :
    (headTailCollapse F).dirEdgeCount ≤ 1 := by
  by_cases hdir : ∃ u w, F.dir.Adj u w
  · exact (dirEdgeCount_headTailCollapse_eq_one F hdir).le
  · rw [(headTailCollapseIsoSelf F hdir).dirEdgeCount_eq]
    have h0 : F.dirEdgeCount = 0 := by
      by_contra hne; exact hdir (dirEdgeCount_pos_iff.mp (Nat.pos_of_ne_zero hne))
    omega

/-- The canonical collapsing vertex map `V → CollapseVert F`. -/
noncomputable def collapseMap (F : MixedGraph V) (v : V) : CollapseVert F := by
  classical
  exact if hh : F.IsHead v then .head (let ⟨u, huv⟩ := hh; ⟨u, v, huv⟩)
    else if ht : F.IsTail v then .tail (let ⟨w, hvw⟩ := ht; ⟨v, w, hvw⟩)
    else .plain v hh ht

lemma collapseMap_of_isHead (F : MixedGraph V) {v : V} (hh : F.IsHead v)
    (hdir : ∃ u w, F.dir.Adj u w) : collapseMap F v = .head hdir := by
  classical simp [collapseMap, hh]

lemma collapseMap_of_isTail (F : MixedGraph V) {v : V} (hnh : ¬ F.IsHead v) (ht : F.IsTail v)
    (hdir : ∃ u w, F.dir.Adj u w) : collapseMap F v = .tail hdir := by
  classical simp [collapseMap, hnh, ht]

lemma collapseMap_of_plain (F : MixedGraph V) {v : V} (hnh : ¬ F.IsHead v) (hnt : ¬ F.IsTail v) :
    collapseMap F v = .plain v hnh hnt := by
  classical simp [collapseMap, hnh, hnt]

/-- For every collapsible mixed graph `F`, `collapseMap F` is a weak homomorphism from `F` to
`headTailCollapse F`. -/
theorem isWeakHom_collapseMap {F : MixedGraph V} (hF : IsCollapsible F) :
    F.IsWeakHom (headTailCollapse F) (collapseMap F) := by
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hu_h : F.IsHead u
    · obtain ⟨a, ha⟩ := hu_h; have hd : ∃ a b, F.dir.Adj a b := ⟨a, u, ha⟩
      rw [collapseMap_of_isHead F ⟨a, ha⟩ hd]
      by_cases hv_h : F.IsHead v
      · exact (hF.not_adj_of_isHead ⟨a, ha⟩ hv_h (.of_undir huv)).elim
      · by_cases hv_t : F.IsTail v
        · rw [collapseMap_of_isTail F hv_h hv_t hd]
          exact .of_dir_symm (headTailCollapse_dir_adj_tail_head F hd)
        · rw [collapseMap_of_plain F hv_h hv_t]
          exact .of_undir ((headTailCollapse_undir_adj_plain_head F v hv_h hv_t hd).mpr
            ⟨u, ⟨a, ha⟩, .of_undir huv.symm⟩).symm
    · by_cases hu_t : F.IsTail u
      · obtain ⟨b, hb⟩ := hu_t; have hd : ∃ a b, F.dir.Adj a b := ⟨u, b, hb⟩
        rw [collapseMap_of_isTail F hu_h ⟨b, hb⟩ hd]
        by_cases hv_h : F.IsHead v
        · rw [collapseMap_of_isHead F hv_h hd]
          exact .of_dir (headTailCollapse_dir_adj_tail_head F hd)
        · by_cases hv_t : F.IsTail v
          · exact (hF.not_adj_of_isTail ⟨b, hb⟩ hv_t (.of_undir huv)).elim
          · rw [collapseMap_of_plain F hv_h hv_t]
            exact .of_undir ((headTailCollapse_undir_adj_plain_tail F v hv_h hv_t hd).mpr
              ⟨u, ⟨b, hb⟩, .of_undir huv.symm⟩).symm
      · rw [collapseMap_of_plain F hu_h hu_t]
        by_cases hv_h : F.IsHead v
        · obtain ⟨a, ha⟩ := hv_h; have hd : ∃ a b, F.dir.Adj a b := ⟨a, v, ha⟩
          rw [collapseMap_of_isHead F ⟨a, ha⟩ hd]
          exact .of_undir ((headTailCollapse_undir_adj_plain_head F u hu_h hu_t hd).mpr
            ⟨v, ⟨a, ha⟩, .of_undir huv⟩)
        · by_cases hv_t : F.IsTail v
          · obtain ⟨b, hb⟩ := hv_t; have hd : ∃ a b, F.dir.Adj a b := ⟨v, b, hb⟩
            rw [collapseMap_of_isTail F hv_h ⟨b, hb⟩ hd]
            exact .of_undir ((headTailCollapse_undir_adj_plain_tail F u hu_h hu_t hd).mpr
              ⟨v, ⟨b, hb⟩, .of_undir huv⟩)
          · rw [collapseMap_of_plain F hv_h hv_t]; exact .of_undir huv
  · have hd : ∃ a b, F.dir.Adj a b := ⟨u, v, huv⟩
    have hu_nh : ¬ F.IsHead u := fun hh ↦ hF.not_isTail_of_isHead hh (.of_dir_adj huv)
    rw [collapseMap_of_isTail F hu_nh (.of_dir_adj huv) hd,
      collapseMap_of_isHead F (.of_dir_adj huv) hd]
    exact headTailCollapse_dir_adj_tail_head F hd

/-- Every finite collapsible mixed graph embeds into a balanced blowup of its head-tail collapsing.
-/
theorem isContained_blowup_headTailCollapse [Fintype V] {F : MixedGraph V} (hF : IsCollapsible F)
    {t : ℕ} (ht : Fintype.card V ≤ t) : F ⊑ₘ (headTailCollapse F).blowup t :=
  (isWeakHom_collapseMap hF).isContained_blowup ht

/-- Head-tail collapsing increases chromatic number by at most `2`:
`(headTailCollapse F).chromaticNumber ≤ F.chromaticNumber + 2`. -/
theorem chromaticNumber_headTailCollapse_le (F : MixedGraph V) :
    (headTailCollapse F).chromaticNumber ≤ F.chromaticNumber + 2 := by
  by_cases htop : F.chromaticNumber = ⊤
  · simp [htop]
  · lift F.chromaticNumber to ℕ using htop with k hk
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (show F.underlying.chromaticNumber ≤ (k : ℕ∞) by rw [← chromaticNumber_def, hk])
    let c' : (headTailCollapse F).underlying.Coloring (Fin (k + 2)) :=
      SimpleGraph.Coloring.mk
        (fun | .plain v _ _ => ⟨(c v).val, by omega⟩ | .tail _ => ⟨k, by omega⟩
             | .head _ => ⟨k + 1, by omega⟩)
        fun {x y} hxy ↦ by
          rw [underlying_adj] at hxy
          cases x <;> cases y
          · rcases hxy with hu | h | h
            · intro hEq; have hv := congrArg Fin.val hEq; dsimp only at hv
              exact c.valid ((F.underlying_adj _ _).mpr (.inl hu)) (Fin.ext hv)
            · exact h.elim
            · exact h.elim
          all_goals first
            | (intro hEq; have hv := congrArg Fin.val hEq; dsimp only at hv; omega)
            | (rcases hxy with h | h | h <;> exact h.elim)
    simpa [chromaticNumber_def, Fintype.card_fin] using c'.colorable.chromaticNumber_le

/-- For a collapsible mixed graph `F`, `(headTailCollapse F).chromaticNumber ≤ 2` holds if and only
if `F.underlying` admits a proper `2`-coloring making all head vertices monochromatic. -/
theorem chromaticNumber_headTailCollapse_le_two_iff {F : MixedGraph V} (hF : IsCollapsible F) :
    (headTailCollapse F).chromaticNumber ≤ 2 ↔
      ∃ c : F.underlying.Coloring (Fin 2), ∀ v, F.IsHead v → c v = 1 := by
  constructor
  · intro hchi
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (show (headTailCollapse F).underlying.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) by
        simpa [chromaticNumber_def] using hchi)
    by_cases hdir : ∃ u w, F.dir.Adj u w
    · refine exists_coloring_forall_isHead_eq_iff.mp
        ⟨SimpleGraph.Coloring.mk (c ∘ collapseMap F) fun {u v} huv ↦
          c.valid ((isWeakHom_collapseMap hF).toSimpleGraphHom.map_adj huv),
          c (.head hdir), fun v hv ↦ ?_⟩
      change c (collapseMap F v) = c (.head hdir); rw [collapseMap_of_isHead F hv hdir]
    · let e := headTailCollapseIsoSelf F hdir
      exact ⟨SimpleGraph.Coloring.mk (c ∘ e.symm) fun {u v} huv ↦
        c.valid (e.symm.toSimpleGraphIso.map_rel_iff.mpr huv),
        fun v ⟨u, huv⟩ ↦ (hdir ⟨u, v, huv⟩).elim⟩
  · rintro ⟨c, hc⟩
    have htail : ∀ u, F.IsTail u → c u = 0 := fun u hu ↦
      coloring_eq_zero_of_forall_isHead_eq_one c hc hu
    let c' : (headTailCollapse F).underlying.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (fun | .plain v _ _ => c v | .tail _ => 0 | .head _ => 1)
        fun {x y} hxy ↦ by
          rw [underlying_adj] at hxy
          cases x <;> cases y
          · rcases hxy with hu | h | h
            exacts [c.valid ((F.underlying_adj _ _).mpr (.inl hu)), h.elim, h.elim]
          · rcases hxy with ⟨t, ht, hadj⟩ | h | h
            exacts [htail t ht ▸ c.valid hadj, h.elim, h.elim]
          · rcases hxy with ⟨h, hh, hadj⟩ | h | h
            exacts [hc h hh ▸ c.valid hadj, h.elim, h.elim]
          · rcases hxy with ⟨t, ht, hadj⟩ | h | h
            exacts [htail t ht ▸ (c.valid hadj).symm, h.elim, h.elim]
          · rcases hxy with h | h | h <;> exact h.elim
          · exact Fin.zero_ne_one
          · rcases hxy with ⟨h, hh, hadj⟩ | h | h
            exacts [hc h hh ▸ (c.valid hadj).symm, h.elim, h.elim]
          · exact Fin.zero_ne_one.symm
          · rcases hxy with h | h | h <;> exact h.elim
    simpa [chromaticNumber_def, Fintype.card_fin] using c'.colorable.chromaticNumber_le

/-- If `H` is a finite mixed graph with at most one directed arc and `H.chromaticNumber ≤ r`, then
`H` admits a weak homomorphism to `singleArcClique r`. -/
theorem exists_isWeakHom_singleArcClique_of_dirEdgeCount_le_one [Fintype U]
    {H : MixedGraph U} (hdir : H.dirEdgeCount ≤ 1) {r : ℕ} (hchi : H.chromaticNumber ≤ r) :
    ∃ f : U → Fin r, H.IsWeakHom (singleArcClique r) f := by
  classical
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp
    (show H.underlying.chromaticNumber ≤ (r : ℕ∞) by simpa [chromaticNumber_def] using hchi)
  by_cases harc : ∃ a b, H.dir.Adj a b
  · obtain ⟨a, b, hab⟩ := harc
    have huniq : ∀ {u v : U}, H.dir.Adj u v → u = a ∧ v = b := fun {u v} huv ↦ by
      rw [dirEdgeCount_eq_card_filter] at hdir
      exact Prod.mk.inj (Finset.card_le_one.mp hdir (u, v)
        (mem_filter.mpr ⟨mem_univ (u, v), huv⟩) (a, b) (mem_filter.mpr ⟨mem_univ (a, b), hab⟩))
    have hcab : c a ≠ c b := c.valid ((H.underlying_adj a b).mpr (.inr (.inl hab)))
    have hr2 : 2 ≤ r := by
      have hcard : 2 ≤ Fintype.card (Fin r) := Fintype.one_lt_card_iff.mpr ⟨c a, c b, hcab⟩
      simpa using hcard
    let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    let σ₁ := Equiv.swap (c a) i0
    have hb'_ne : σ₁ (c b) ≠ i0 := fun h ↦ hcab (σ₁.injective (by simp [h, σ₁]))
    let σ : Equiv.Perm (Fin r) := σ₁.trans (Equiv.swap (σ₁ (c b)) i1)
    have hσa : σ (c a) = i0 := by
      change Equiv.swap (σ₁ (c b)) i1 (σ₁ (c a)) = i0
      rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne hb'_ne.symm hi01
    have hσb : σ (c b) = i1 := Equiv.swap_apply_left _ _
    refine ⟨σ ∘ c, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [singleArcClique_adj]
      exact σ.injective.ne (c.valid ((H.underlying_adj u v).mpr (.inl huv)))
    · obtain ⟨hu, hv⟩ := huniq huv
      rw [hu, hv, singleArcClique_dir_adj]
      change (σ (c a)).val = 0 ∧ (σ (c b)).val = 1; rw [hσa, hσb]; exact ⟨rfl, rfl⟩
  · exact ⟨c, fun u v huv ↦ by
      rw [singleArcClique_adj]; exact c.valid ((H.underlying_adj u v).mpr (.inl huv)),
      fun u v huv ↦ (harc ⟨u, v, huv⟩).elim⟩

/-- **Complete-host blowup embedding**: if `F` is a finite collapsible mixed graph, `G` is a
complete mixed graph on a finite vertex type `W` with at least one directed arc, and
`(headTailCollapse F).chromaticNumber ≤ Fintype.card W`, then `F ⊑ₘ G.blowup t` for `t ≥ |V|`. -/
theorem isContained_blowup_of_complete_of_chromaticNumber_headTailCollapse_le
    [Fintype V] [Fintype W] {F : MixedGraph V} (hF : IsCollapsible F)
    {G : MixedGraph W} (hcomp : ∀ x y : W, x ≠ y → G.Adj x y)
    (hGdir : ∃ x y : W, G.dir.Adj x y)
    (hchi : (headTailCollapse F).chromaticNumber ≤ Fintype.card W)
    {t : ℕ} (ht : Fintype.card V ≤ t) : F ⊑ₘ G.blowup t := by
  classical
  obtain ⟨_, hf⟩ := exists_isWeakHom_singleArcClique_of_dirEdgeCount_le_one
    (dirEdgeCount_headTailCollapse_le_one F) hchi
  obtain ⟨x₀, y₀, hxy₀⟩ := hGdir
  have hne₀ : x₀ ≠ y₀ := G.ne_of_dir_adj hxy₀
  have hr2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨x₀, y₀, hne₀⟩
  let eW := Fintype.equivFin W
  let i0 : Fin (Fintype.card W) := ⟨0, by omega⟩; let i1 : Fin (Fintype.card W) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let σ₁ := Equiv.swap (eW x₀) i0
  have hy'_ne : σ₁ (eW y₀) ≠ i0 := fun h ↦ hne₀ (eW.injective (σ₁.injective (by simp [h, σ₁])))
  let e : Fin (Fintype.card W) ≃ W := (eW.trans (σ₁.trans (Equiv.swap (σ₁ (eW y₀)) i1))).symm
  have he0 : e i0 = x₀ := e.symm.injective <| by
    rw [e.symm_apply_apply]; symm; change Equiv.swap (σ₁ (eW y₀)) i1 (σ₁ (eW x₀)) = i0
    rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne hy'_ne.symm hi01
  have he1 : e i1 = y₀ := e.symm.injective <| by
    rw [e.symm_apply_apply]; symm; exact Equiv.swap_apply_left _ _
  have he_hom : (singleArcClique (Fintype.card W)).IsWeakHom G e :=
    ⟨fun a b hab ↦ hcomp (e a) (e b) (e.injective.ne hab.1), fun a b hab ↦ by
      have ha : a = i0 := Fin.ext hab.1; have hb : b = i1 := Fin.ext hab.2
      rw [ha, hb, he0, he1]; exact hxy₀⟩
  exact (he_hom.comp (hf.comp (isWeakHom_collapseMap hF))).isContained_blowup ht

/-- **Blowup characterization of collapsibility**: a finite mixed graph `F` is collapsible if and
only if `F` embeds into a positive balanced blowup of some `singleArcClique r`. -/
theorem isCollapsible_iff_exists_isContained_blowup_singleArcClique [Finite V]
    {F : MixedGraph V} :
    IsCollapsible F ↔ ∃ r t, 1 ≤ t ∧ F ⊑ₘ (singleArcClique r).blowup t := by
  cases nonempty_fintype V
  refine ⟨fun hF ↦ ?_, fun ⟨r, t, ht, hsub⟩ ↦
    IsContained.isCollapsible hsub
      ((isCollapsible_blowup_iff _ ht).mpr (isCollapsible_singleArcClique r))⟩
  let r : ℕ := max (Fintype.card (CollapseVert F)) 2
  have hchi : (headTailCollapse F).chromaticNumber ≤ r :=
    (headTailCollapse F).underlying.chromaticNumber_le_card.trans
      (by exact_mod_cast le_max_left (Fintype.card (CollapseVert F)) 2)
  obtain ⟨_, hf⟩ := exists_isWeakHom_singleArcClique_of_dirEdgeCount_le_one
    (dirEdgeCount_headTailCollapse_le_one F) hchi
  exact ⟨r, max (Fintype.card V) 1, le_max_right _ _,
    (hf.comp (isWeakHom_collapseMap hF)).isContained_blowup (le_max_left _ _)⟩

end HeadTailCollapse

section MxnAndUncollapsible

/-- The mixed graph `cliqueIndepDir a b` on `Fin a ⊕ Fin b`: an undirected clique on `Fin a`, an
independent set on `Fin b`, and all directed arcs from `Fin a` to `Fin b`. -/
def cliqueIndepDir (a b : ℕ) : MixedGraph (Fin a ⊕ Fin b) where
  undir :=
    { Adj := fun x y ↦ ∃ i₁ i₂, i₁ ≠ i₂ ∧ x = .inl i₁ ∧ y = .inl i₂
      symm := ⟨by rintro _ _ ⟨i₁, i₂, hne, rfl, rfl⟩; exact ⟨i₂, i₁, hne.symm, rfl, rfl⟩⟩
      loopless := ⟨by rintro _ ⟨i₁, i₂, hne, h1, h2⟩; exact hne (Sum.inl.inj (h1.symm.trans h2))⟩ }
  dir := ⟨fun x y ↦ ∃ i j, x = .inl i ∧ y = .inr j⟩
  isOriented_dir := by rintro _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, h, _⟩; cases h
  disjoint_undir_dir := by rintro _ _ ⟨_, _, _, rfl, rfl⟩ ⟨_, _, _, h⟩; cases h

lemma cliqueIndepDir_def (a b : ℕ) :
    cliqueIndepDir a b =
      ⟨⟨fun x y ↦ ∃ i₁ i₂, i₁ ≠ i₂ ∧ x = .inl i₁ ∧ y = .inl i₂,
          ⟨by rintro _ _ ⟨i₁, i₂, hne, rfl, rfl⟩; exact ⟨i₂, i₁, hne.symm, rfl, rfl⟩⟩,
          ⟨by rintro _ ⟨i₁, i₂, hne, h1, h2⟩; exact hne (Sum.inl.inj (h1.symm.trans h2))⟩⟩,
        ⟨fun x y ↦ ∃ i j, x = .inl i ∧ y = .inr j⟩,
        (by rintro _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, h, _⟩; cases h),
        (by rintro _ _ ⟨_, _, _, rfl, rfl⟩ ⟨_, _, _, h⟩; cases h)⟩ := rfl

@[simp, grind =] theorem cliqueIndepDir_undir_adj (a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (cliqueIndepDir a b).undir.Adj x y ↔ ∃ i₁ i₂, i₁ ≠ i₂ ∧ x = .inl i₁ ∧ y = .inl i₂ := .rfl

@[simp, grind =] theorem cliqueIndepDir_dir_adj (a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (cliqueIndepDir a b).dir.Adj x y ↔ ∃ i j, x = .inl i ∧ y = .inr j := .rfl

/-- No two head vertices of `cliqueIndepDir a b` are adjacent. -/
theorem not_adj_of_isHead_cliqueIndepDir (a b : ℕ) {x y : Fin a ⊕ Fin b}
    (hx : (cliqueIndepDir a b).IsHead x) (hy : (cliqueIndepDir a b).IsHead y) :
    ¬ (cliqueIndepDir a b).Adj x y := by
  obtain ⟨_, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, rfl⟩ := hy; simp [adj_iff]

@[simp] theorem undirEdgeCount_cliqueIndepDir (a b : ℕ) :
    (cliqueIndepDir a b).undirEdgeCount = a.choose 2 := by
  classical
  have hdeg_l : ∀ i : Fin a, (cliqueIndepDir a b).undirDegree (.inl i) = a - 1 := fun i ↦ by
    rw [undirDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (cliqueIndepDir a b).undir.neighborFinset (.inl i) =
        (univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x with | inl _ => simp [ne_comm] | inr _ => simp
    rw [hnb, card_map, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hdeg_r : ∀ j : Fin b, (cliqueIndepDir a b).undirDegree (.inr j) = 0 := fun j ↦ by
    rw [undirDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx; rcases hx with ⟨_, _, _, h, _⟩; cases h
  have hhand := (cliqueIndepDir a b).sum_undirDegree
  rw [Fintype.sum_sum_type] at hhand
  simp only [hdeg_l, hdeg_r, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero,
    add_zero] at hhand
  have hch : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  omega

@[simp] theorem dirEdgeCount_cliqueIndepDir (a b : ℕ) :
    (cliqueIndepDir a b).dirEdgeCount = a * b := by
  have hdir_eq : (cliqueIndepDir a b).dir = (dirCompleteBipartite a b).dir := rfl
  rw [dirEdgeCount_def, hdir_eq, ← dirEdgeCount_def, dirEdgeCount_dirCompleteBipartite]

/-- For `n : ℕ` and `x ∈ (0, 1)`, `⌊n * x⌋₊ + ⌈n * (1 - x)⌉₊ = n`. -/
theorem floor_add_ceil_sub_eq {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ⌊(n : ℝ) * x⌋₊ + ⌈(n : ℝ) * (1 - x)⌉₊ = n := by
  have hfl : (⌊(n : ℝ) * x⌋₊ : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (by positivity)
  have hfl_lt : (n : ℝ) * x < (⌊(n : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfl_le_n : ⌊(n : ℝ) * x⌋₊ ≤ n := by
    have : (⌊(n : ℝ) * x⌋₊ : ℝ) ≤ (n : ℝ) := hfl.trans (by nlinarith)
    exact_mod_cast this
  have hceil_le : ⌈(n : ℝ) * (1 - x)⌉₊ ≤ n - ⌊(n : ℝ) * x⌋₊ := by
    rw [Nat.ceil_le, Nat.cast_sub hfl_le_n]; linarith
  have hceil_ge : (n : ℝ) * (1 - x) ≤ (⌈(n : ℝ) * (1 - x)⌉₊ : ℝ) := Nat.le_ceil _
  have hsum_lt : n < ⌊(n : ℝ) * x⌋₊ + ⌈(n : ℝ) * (1 - x)⌉₊ + 1 := by exact_mod_cast (by linarith :
    (n : ℝ) < (⌊(n : ℝ) * x⌋₊ : ℝ) + (⌈(n : ℝ) * (1 - x)⌉₊ : ℝ) + 1)
  omega

/-- The `n`-vertex mixed graph `M(x, n)` (`cliqueIndepDir ⌊n * x⌋₊ ⌈n * (1 - x)⌉₊`). -/
noncomputable def mxnGraph (x : ℝ) (n : ℕ) :
    MixedGraph (Fin ⌊(n : ℝ) * x⌋₊ ⊕ Fin ⌈(n : ℝ) * (1 - x)⌉₊) :=
  cliqueIndepDir ⌊(n : ℝ) * x⌋₊ ⌈(n : ℝ) * (1 - x)⌉₊

lemma mxnGraph_def (x : ℝ) (n : ℕ) :
    mxnGraph x n = cliqueIndepDir ⌊(n : ℝ) * x⌋₊ ⌈(n : ℝ) * (1 - x)⌉₊ := rfl

private lemma card_mxnGraph {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    Fintype.card (Fin ⌊(n : ℝ) * x⌋₊ ⊕ Fin ⌈(n : ℝ) * (1 - x)⌉₊) = n := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, floor_add_ceil_sub_eq hx0 hx1]

private lemma mxnGraph_weightedDensity_ge {x ρ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hρ : 0 ≤ ρ)
    {n : ℕ} (hn2 : 2 ≤ n) (hnx2 : 2 ≤ (n : ℝ) * x) :
    x ^ 2 + 2 * ρ * x * (1 - x) - (3 + 2 * ρ) / (n : ℝ) ≤
      undirDensity (mxnGraph x n) + ρ * dirDensity (mxnGraph x n) := by
  set a : ℕ := ⌊(n : ℝ) * x⌋₊; set b : ℕ := ⌈(n : ℝ) * (1 - x)⌉₊
  have hcard : Fintype.card (Fin a ⊕ Fin b) = n := card_mxnGraph hx0 hx1 n
  have ha_ge : (n : ℝ) * x - 1 ≤ (a : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
  have ha1 : 1 ≤ a := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (a : ℝ))
  have hb_ge : (n : ℝ) * (1 - x) ≤ (b : ℝ) := Nat.le_ceil _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    linarith [show (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast hnat]
  have ha_choose : (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
    have hnat : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
    have hreal : (2 : ℝ) * (a.choose 2 : ℝ) = ((a * (a - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one] at hreal; linarith
  have hnum_lb :
      ((n : ℝ) * x - 1) * ((n : ℝ) * x - 2) +
        2 * ρ * ((n : ℝ) * x - 1) * ((n : ℝ) * (1 - x)) ≤
      2 * ((a.choose 2 : ℝ) + ρ * ((a * b : ℕ) : ℝ)) := by
    rw [ha_choose, Nat.cast_mul]
    nlinarith [show ((n : ℝ) * x - 1) * ((n : ℝ) * x - 2) ≤ (a : ℝ) * ((a : ℝ) - 1) by nlinarith,
      show ((n : ℝ) * x - 1) * ((n : ℝ) * (1 - x)) ≤ (a : ℝ) * (b : ℝ) by nlinarith]
  have herr :
      (n : ℝ) ^ 2 * (x ^ 2 + 2 * ρ * x * (1 - x)) - (3 + 2 * ρ) * (n : ℝ) ≤
        ((n : ℝ) * x - 1) * ((n : ℝ) * x - 2) +
          2 * ρ * ((n : ℝ) * x - 1) * ((n : ℝ) * (1 - x)) := by
    nlinarith [show (n : ℝ) * x ≤ (n : ℝ) by nlinarith,
      show 2 * ρ * ((n : ℝ) * (1 - x)) ≤ 2 * ρ * (n : ℝ) by nlinarith]
  have hdens_eq : undirDensity (mxnGraph x n) + ρ * dirDensity (mxnGraph x n) =
      ((a.choose 2 : ℝ) + ρ * ((a * b : ℕ) : ℝ)) / (n.choose 2 : ℝ) := by
    rw [undirDensity_def, dirDensity_def, hcard, mxnGraph_def, undirEdgeCount_cliqueIndepDir,
      dirEdgeCount_cliqueIndepDir]
    change (a.choose 2 : ℝ) / (n.choose 2 : ℝ) +
        ρ * (((a * b : ℕ) : ℝ) / (n.choose 2 : ℝ)) = _
    rw [← mul_div_assoc, ← add_div]
  by_cases hfac : 0 ≤ x ^ 2 + 2 * ρ * x * (1 - x) - (3 + 2 * ρ) / (n : ℝ)
  · rw [hdens_eq, le_div_iff₀ hchoose_pos]
    have hmul_lhs :
        (x ^ 2 + 2 * ρ * x * (1 - x) - (3 + 2 * ρ) / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) =
          ((n : ℝ) ^ 2 * (x ^ 2 + 2 * ρ * x * (1 - x)) - (3 + 2 * ρ) * (n : ℝ)) / 2 := by
      field_simp [hn_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hchoose_le hfac]
  · linarith [add_nonneg (undirDensity_nonneg (mxnGraph x n))
      (mul_nonneg hρ (dirDensity_nonneg (mxnGraph x n)))]

/-- **Family density criterion via `M(x, n)`**: if every `mxnGraph x n` (`n ≥ 1`, `x ∈ (0, 1)`) is
`ℱ`-free, then `familyTuranDensityCoeff ℱ = 1`. -/
theorem familyTuranDensityCoeff_eq_one_of_free_mxn {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)}
    (h : ∀ n ≥ 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1, IsFamilyFree ℱ (mxnGraph x n)) :
    familyTuranDensityCoeff ℱ = 1 := by
  apply le_antisymm _ (one_le_familyTuranDensityCoeff ℱ)
  rw [familyTuranDensityCoeff_def]
  refine iSup₂_le fun ρ hρ ↦ ?_
  by_contra hgt; push Not at hgt
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast hgt
  set x : ℝ := 2 / ((ρ : ℝ) + 1)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by dsimp only [x]; rw [div_lt_one (by linarith)]; linarith
  have hquad : 1 < x ^ 2 + 2 * (ρ : ℝ) * x * (1 - x) := by
    have hdiff : x ^ 2 + 2 * (ρ : ℝ) * x * (1 - x) - 1 =
        3 * ((ρ : ℝ) - 1) ^ 2 / ((ρ : ℝ) + 1) ^ 2 := by
      dsimp only [x]; field_simp [show (ρ : ℝ) + 1 ≠ 0 by linarith]; ring
    have hpos : 0 < 3 * ((ρ : ℝ) - 1) ^ 2 / ((ρ : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith
      positivity
    linarith
  set δ : ℝ := (x ^ 2 + 2 * (ρ : ℝ) * x * (1 - x) - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hquad_eq : x ^ 2 + 2 * (ρ : ℝ) * x * (1 - x) = 1 + 2 * δ := by dsimp only [δ]; ring
  clear_value x δ
  obtain ⟨N₁, hN₁⟩ := hρ.eventually_fintype (ε := δ / 2) (by positivity)
  let C : ℝ := 3 + 2 * (ρ : ℝ)
  let N₂ : ℕ := max (⌈C / (δ / 2)⌉₊ + 2) (⌈2 / x⌉₊ + 2)
  let n : ℕ := max N₁ N₂
  have hnN₂ : N₂ ≤ n := le_max_right _ _
  have hn2 : 2 ≤ n := le_trans (le_trans (by omega) (le_max_left _ _)) hnN₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnx2 : 2 ≤ (n : ℝ) * x := by
    have h2 : ((⌈2 / x⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hnN₂
    push_cast at h2
    linarith [(div_le_iff₀ hx0).mp (show 2 / x ≤ (n : ℝ) by linarith [Nat.le_ceil (2 / x)])]
  have hbound := hN₁ _ (by rw [card_mxnGraph hx0 hx1 n]; exact le_max_left _ _)
    (mxnGraph x n) (h n (by omega) x ⟨hx0, hx1⟩)
  have hlb := mxnGraph_weightedDensity_ge hx0 hx1 ρ.coe_nonneg hn2 hnx2
  have hdiv_le : (3 + 2 * (ρ : ℝ)) / (n : ℝ) ≤ δ / 2 := by
    have h2 : ((⌈C / (δ / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans hnN₂
    push_cast at h2
    have h4 := (div_le_iff₀ (show (0 : ℝ) < δ / 2 by positivity)).mp
      (show C / (δ / 2) ≤ (n : ℝ) by linarith [Nat.le_ceil (C / (δ / 2))])
    rw [div_le_iff₀ hn_pos]; dsimp only [C] at h4; linarith
  linarith

/-- **Single-graph density criterion via `M(x, n)`**: if `F.Free (mxnGraph x n)` for all `n ≥ 1`
and `x ∈ (0, 1)`, then `turanDensityCoeff F = 1`. -/
theorem turanDensityCoeff_eq_one_of_free_mxn {W : Type*} {F : MixedGraph W}
    (h : ∀ n ≥ 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1, F.Free (mxnGraph x n)) :
    turanDensityCoeff F = 1 := by
  simpa using familyTuranDensityCoeff_eq_one_of_free_mxn (ℱ := fun _ : Unit ↦ F)
    fun n hn x hx ↦ isFamilyFree_unit.mpr (h n hn x hx)

/-- **Uncollapsible mixed graphs have `θ(F) = 1`**: if `F` is uncollapsible, then
`turanDensityCoeff F = 1`. -/
theorem turanDensityCoeff_eq_one_of_isUncollapsible {W : Type*} {F : MixedGraph W}
    (hF : IsUncollapsible F) : turanDensityCoeff F = 1 := by
  have hhead : ∀ (H : MixedGraph W),
      (∃ u v, H.IsHead u ∧ H.IsHead v ∧ H.Adj u v) → turanDensityCoeff H = 1 :=
    fun H ⟨_, _, hu, hv, hadj⟩ ↦ turanDensityCoeff_eq_one_of_free_mxn fun _ _ _ _ ⟨φ⟩ ↦
      not_adj_of_isHead_cliqueIndepDir _ _ (φ.isWeakHom.map_isHead hu)
        (φ.isWeakHom.map_isHead hv) (φ.map_adj hadj)
  rcases hF with hheads | ⟨u, v, hu, hv, hadj⟩
  · exact hhead F hheads
  · rw [← turanDensityCoeff_reverse]
    exact hhead F.reverse ⟨u, v, (F.isHead_reverse u).mpr hu, (F.isHead_reverse v).mpr hv,
      (F.adj_reverse u v).mpr hadj⟩

end MxnAndUncollapsible

end Papers.arxiv_2210_12888
