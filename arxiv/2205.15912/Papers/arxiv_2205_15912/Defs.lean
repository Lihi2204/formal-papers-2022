module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Sorting in Trees (`arXiv:2205.15912`)

This module formalizes Section 2 (Preliminaries) of Jishnu Roychoudhury and Jatin Yadav,
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`):

- Tree posets `IsTreePoset`, induced subsets `H : Finset T`, ancestors `ancestors`,
  descendants `descendants`, subtrees `subtree`, maximal/minimal elements (`maximalElements`,
  `minimalElements`), single-rooted trees (`SingleRooted`), children/parent relations
  (`IsChildIn`, `children`), edges (`treeEdges`), degree (`treeDeg`, `maxTreeDeg`),
  and poset width (`posetWidth`).
- Key structural identities: `card_treeEdges_eq_sub_one` (`|E_τ| = |T| - 1` for single-rooted
  trees), `posetWidth_eq_card_minimalElements` (`w(τ) = |minimalElements|`), order-convexity
  heredity of edges and maximum degree on subtrees and complements of subtrees.
- The comparison oracle (`CompResult`, `CompQuery`, `TimedCompQuery`, `compOracle`,
  `timedCompOracle`) and the randomized query-and-time program model (`RandProg`, `evalDist`,
  `expectedQueries`, `expectedTime`) used throughout the upper- and lower-bound modules.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal
open Cslib

/-! ## 1. Tree Posets and Structural Definitions (Section 2, L74–L118) -/

section TreePoset

/-- **Definition (tree), Section 2 (L79–L81)**: a poset `(T, ≻)` (with `a ≻ b` represented as
`b < a` on a `PartialOrder T`) is a *tree poset* if for every `t : T`, the set of strict
ancestors `Anc_t = {s : T | t < s}` is well-ordered by `≻` (`fun a b ↦ b.1 < a.1`). -/
@[expose] def IsTreePoset (T : Type*) [PartialOrder T] : Prop :=
  ∀ t : T, IsWellOrder {s : T // t < s} (fun a b ↦ b.1 < a.1)

variable {T : Type*} [PartialOrder T]

/-- In a tree poset, any two strict ancestors of `t` are comparable. -/
theorem IsTreePoset.ancestors_comparable (hT : IsTreePoset T) {t x y : T}
    (hx : t < x) (hy : t < y) : x ≤ y ∨ y ≤ x := by
  have := hT t
  rcases trichotomous_of (fun a b : {s : T // t < s} ↦ b.1 < a.1) ⟨x, hx⟩ ⟨y, hy⟩ with
    h | h | h
  · exact Or.inr (le_of_lt h)
  · exact Or.inl (le_of_eq (congrArg Subtype.val h))
  · exact Or.inl (le_of_lt h)

/-- In a tree poset, any two elements dominating `t` (`t ≤ x` and `t ≤ y`) are comparable. -/
theorem IsTreePoset.le_ancestors_comparable (hT : IsTreePoset T) {t x y : T}
    (hx : t ≤ x) (hy : t ≤ y) : x ≤ y ∨ y ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | htx
  · exact Or.inl hy
  · rcases eq_or_lt_of_le hy with rfl | hty
    · exact Or.inr (le_of_lt htx)
    · exact hT.ancestors_comparable htx hty

/-- Characterization of `IsTreePoset` on finite partial orders: every element's ancestors are
pairwise comparable. -/
theorem isTreePoset_iff_ancestors_comparable [Finite T] :
    IsTreePoset T ↔ ∀ t x y : T, t < x → t < y → x ≤ y ∨ y ≤ x := by
  refine ⟨fun hT t x y hx hy ↦ hT.ancestors_comparable hx hy, fun hcomp t ↦ ?_⟩
  have htrans : IsTrans {s : T // t < s} (fun a b ↦ b.1 < a.1) :=
    ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩
  have hirrefl : Std.Irrefl (fun a b : {s : T // t < s} ↦ b.1 < a.1) :=
    ⟨fun a h ↦ lt_irrefl a.1 h⟩
  have htrich : Std.Trichotomous (fun a b : {s : T // t < s} ↦ b.1 < a.1) :=
    ⟨fun a b h1 h2 ↦ by
      rcases hcomp t a.1 b.1 a.2 b.2 with h | h
      · rcases eq_or_lt_of_le h with heq | hlt
        · exact Subtype.ext heq
        · exact absurd hlt h2
      · rcases eq_or_lt_of_le h with heq | hlt
        · exact Subtype.ext heq.symm
        · exact absurd hlt h1⟩
  exact { wf := Finite.wellFounded_of_trans_of_irrefl _ }

/-- **Definition (maximal element), Section 2 (L83–L86)**: `x` is maximal in `H ⊆ T` if `x ∈ H`
and no `y ∈ H` strictly dominates `x`. -/
@[expose] def IsMaximalIn (H : Finset T) (x : T) : Prop :=
  x ∈ H ∧ ∀ y ∈ H, ¬ (x < y)

/-- `x` is minimal in `H ⊆ T` if `x ∈ H` and no `y ∈ H` is strictly dominated by `x`. -/
@[expose] def IsMinimalIn (H : Finset T) (x : T) : Prop :=
  x ∈ H ∧ ∀ y ∈ H, ¬ (y < x)

/-- Standing assumption (Section 2, L108): `H` has a unique maximal element (root). -/
@[expose] def SingleRooted (H : Finset T) : Prop :=
  ∃! r, IsMaximalIn H r

/-- **Definition (child / parent), Section 2 (L88–L91)**: `y` is a child of `x` in `H`
(`y ∈ ch_x`) if `x, y ∈ H`, `x ≻ y` (`y < x`), and `{z ∈ H | x ≻ z ≻ y}` is empty. -/
@[expose] def IsChildIn (H : Finset T) (x y : T) : Prop :=
  x ∈ H ∧ y ∈ H ∧ y < x ∧ ∀ z ∈ H, ¬ (y < z ∧ z < x)

/-- A subset `S ⊆ H` is order-convex in `H` if every element of `H` between two elements of `S`
lies in `S`. Both subtrees `Sub_w` and complements `H \ Sub_c` are order-convex. -/
@[expose] def IsConvexIn (H S : Finset T) : Prop :=
  S ⊆ H ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ H, a ≤ z → z ≤ b → z ∈ S

/-- A subset `S ⊆ H` is downward-closed (an order ideal) in `H`. -/
@[expose] def IsDownwardClosedIn (H S : Finset T) : Prop :=
  S ⊆ H ∧ ∀ a ∈ S, ∀ z ∈ H, z ≤ a → z ∈ S

/-- A subset `S ⊆ H` is upward-closed (an order filter) in `H`. -/
@[expose] def IsUpwardClosedIn (H S : Finset T) : Prop :=
  S ⊆ H ∧ ∀ a ∈ S, ∀ z ∈ H, a ≤ z → z ∈ S

theorem IsDownwardClosedIn.isConvexIn {H S : Finset T} (h : IsDownwardClosedIn H S) :
    IsConvexIn H S :=
  ⟨h.1, fun _ _ b hb z hz _ hzb ↦ h.2 b hb z hz hzb⟩

theorem IsUpwardClosedIn.isConvexIn {H S : Finset T} (h : IsUpwardClosedIn H S) :
    IsConvexIn H S :=
  ⟨h.1, fun a ha _ _ z hz haz _ ↦ h.2 a ha z hz haz⟩

/-- On an order-convex subset `S ⊆ H`, the child relation agrees with the ambient child relation
restricted to `S`. -/
theorem isChildIn_of_isConvexIn {H S : Finset T} (hS : IsConvexIn H S) {x y : T} :
    IsChildIn S x y ↔ x ∈ S ∧ y ∈ S ∧ IsChildIn H x y := by
  constructor
  · rintro ⟨hx, hy, hyx, hno⟩
    refine ⟨hx, hy, hS.1 hx, hS.1 hy, hyx, fun z hz ⟨hyz, hzx⟩ ↦ ?_⟩
    exact hno z (hS.2 y hy x hx z hz (le_of_lt hyz) (le_of_lt hzx)) ⟨hyz, hzx⟩
  · rintro ⟨hx, hy, _, _, hyx, hno⟩
    exact ⟨hx, hy, hyx, fun z hz ↦ hno z (hS.1 hz)⟩

/-- Ancestors of `t` inside `H`: `Anc_t = {s ∈ H | s ≻ t}`. -/
noncomputable def ancestors (H : Finset T) (t : T) : Finset T := by
  classical exact H.filter (fun s ↦ t < s)

/-- Descendants of `t` inside `H`: `Desc_t = {s ∈ H | t ≻ s}`. -/
noncomputable def descendants (H : Finset T) (t : T) : Finset T := by
  classical exact H.filter (fun s ↦ s < t)

/-- Subtree of `t` inside `H`: `Sub_t = {t} ∪ Desc_t = {s ∈ H | s ≤ t}`. -/
noncomputable def subtree (H : Finset T) (t : T) : Finset T := by
  classical exact H.filter (fun s ↦ s ≤ t)

/-- Set of maximal elements (roots) of `H`: `M_H`. -/
noncomputable def maximalElements (H : Finset T) : Finset T := by
  classical exact H.filter (fun x ↦ ∀ y ∈ H, ¬ (x < y))

/-- Set of minimal elements (leaves) of `H`. -/
noncomputable def minimalElements (H : Finset T) : Finset T := by
  classical exact H.filter (fun x ↦ ∀ y ∈ H, ¬ (y < x))

/-- Set of children of `t` in `H`: `ch_t`. -/
noncomputable def children (H : Finset T) (t : T) : Finset T := by
  classical
  exact if t ∈ H then H.filter (fun y ↦ y < t ∧ ∀ z ∈ H, ¬ (y < z ∧ z < t)) else ∅

/-- **Definition (edge), Section 2 (L98–L101)**: `E_H = {(a, b) ∈ H × H | b ∈ ch_a}`. -/
noncomputable def treeEdges (H : Finset T) : Finset (T × T) := by
  classical
  exact (H ×ˢ H).filter (fun e ↦ e.2 < e.1 ∧ ∀ z ∈ H, ¬ (e.2 < z ∧ z < e.1))

/-- **Definition (degree), Section 2 (L103–L105)**: `deg_t = |ch_t|`. -/
noncomputable def treeDeg (H : Finset T) (t : T) : ℕ :=
  (children H t).card

/-- **Definition (maximum degree), Section 2 (L103–L105)**:
`d(H) = max(|M_H|, max_{t ∈ H} deg_t)`. -/
noncomputable def maxTreeDeg (H : Finset T) : ℕ :=
  max (maximalElements H).card (H.sup (treeDeg H))

/-- **Definition (poset width), Section 2 (L114–L116)**: maximum cardinality of an antichain
in `H`. -/
noncomputable def posetWidth (H : Finset T) : ℕ := by
  classical
  exact (H.powerset.filter (fun A : Finset T ↦ IsAntichain (· ≤ ·) (A : Set T))).sup Finset.card

@[simp] theorem mem_ancestors {H : Finset T} {t s : T} :
    s ∈ ancestors H t ↔ s ∈ H ∧ t < s := by
  classical
  simp [ancestors]

@[simp] theorem mem_descendants {H : Finset T} {t s : T} :
    s ∈ descendants H t ↔ s ∈ H ∧ s < t := by
  classical
  simp [descendants]

@[simp] theorem mem_subtree {H : Finset T} {t s : T} :
    s ∈ subtree H t ↔ s ∈ H ∧ s ≤ t := by
  classical
  simp [subtree]

theorem subtree_eq_insert_descendants [DecidableEq T] {H : Finset T} {t : T} (ht : t ∈ H) :
    subtree H t = insert t (descendants H t) := by
  ext s
  simp only [mem_subtree, Finset.mem_insert, mem_descendants]
  constructor
  · rintro ⟨hs, hst⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hs, hlt⟩
  · rintro (rfl | ⟨hs, hlt⟩)
    · exact ⟨ht, le_refl _⟩
    · exact ⟨hs, le_of_lt hlt⟩

theorem self_mem_subtree {H : Finset T} {t : T} (ht : t ∈ H) : t ∈ subtree H t :=
  mem_subtree.mpr ⟨ht, le_refl _⟩

theorem subtree_subset {H : Finset T} {t : T} : subtree H t ⊆ H :=
  fun _ hx ↦ (mem_subtree.mp hx).1

theorem subtree_mono {H : Finset T} {u v : T} (huv : u ≤ v) : subtree H u ⊆ subtree H v :=
  fun _ hx ↦ mem_subtree.mpr ⟨(mem_subtree.mp hx).1, le_trans (mem_subtree.mp hx).2 huv⟩

theorem subtree_ssubset {H : Finset T} {u v : T} (hv : v ∈ H) (huv : u < v) :
    subtree H u ⊂ subtree H v := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨subtree_mono (le_of_lt huv), fun h ↦ ?_⟩
  have hvmem : v ∈ subtree H u := h ▸ self_mem_subtree hv
  exact not_le_of_gt huv (mem_subtree.mp hvmem).2

theorem card_subtree_lt_of_lt {H : Finset T} {u v : T} (hv : v ∈ H) (huv : u < v) :
    (subtree H u).card < (subtree H v).card :=
  Finset.card_lt_card (subtree_ssubset hv huv)

theorem mem_maximalElements_iff {H : Finset T} {x : T} :
    x ∈ maximalElements H ↔ IsMaximalIn H x := by
  classical
  simp [maximalElements, IsMaximalIn]

theorem mem_minimalElements_iff {H : Finset T} {x : T} :
    x ∈ minimalElements H ↔ IsMinimalIn H x := by
  classical
  simp [minimalElements, IsMinimalIn]

theorem mem_children_iff {H : Finset T} {x y : T} :
    y ∈ children H x ↔ IsChildIn H x y := by
  classical
  unfold children IsChildIn
  split_ifs with hx
  · simp [hx]
  · simp [hx]

theorem mem_treeEdges_iff {H : Finset T} {e : T × T} :
    e ∈ treeEdges H ↔ IsChildIn H e.1 e.2 := by
  classical
  simp [treeEdges, IsChildIn, and_assoc]

@[simp] theorem treeEdges_empty : treeEdges (∅ : Finset T) = ∅ := by
  ext e; simp [mem_treeEdges_iff, IsChildIn]

theorem subtree_isDownwardClosedIn (H : Finset T) (t : T) :
    IsDownwardClosedIn H (subtree H t) :=
  ⟨subtree_subset, fun _ ha _ hz hza ↦
    mem_subtree.mpr ⟨hz, le_trans hza (mem_subtree.mp ha).2⟩⟩

theorem sdiff_subtree_isUpwardClosedIn [DecidableEq T] (H : Finset T) (t : T) :
    IsUpwardClosedIn H (H \ subtree H t) := by
  refine ⟨Finset.sdiff_subset, fun a ha z hz haz ↦ Finset.mem_sdiff.mpr ⟨hz, fun hzt ↦ ?_⟩⟩
  have hat : a ≤ t := le_trans haz (mem_subtree.mp hzt).2
  exact (Finset.mem_sdiff.mp ha).2 (mem_subtree.mpr ⟨(Finset.mem_sdiff.mp ha).1, hat⟩)

/-- Every element in a finite poset is dominated by some maximal element of `H`. -/
theorem exists_maximal_ge {H : Finset T} {x : T} (hx : x ∈ H) :
    ∃ m, IsMaximalIn H m ∧ x ≤ m := by
  classical
  have hne : (H.filter (fun y ↦ x ≤ y)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨hx, le_refl _⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hne
  obtain ⟨hmH, hxm⟩ := Finset.mem_filter.mp hm
  refine ⟨m, ⟨hmH, fun y hy hmy ↦ ?_⟩, hxm⟩
  have hyf : y ∈ H.filter (fun z ↦ x ≤ z) := Finset.mem_filter.mpr ⟨hy, le_trans hxm (le_of_lt hmy)⟩
  exact not_le_of_gt hmy (hmax hyf (le_of_lt hmy))

/-- Every element in a finite poset dominates some minimal element of `H`. -/
theorem exists_minimal_le {H : Finset T} {x : T} (hx : x ∈ H) :
    ∃ m, IsMinimalIn H m ∧ m ≤ x := by
  classical
  have hne : (H.filter (fun y ↦ y ≤ x)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨hx, le_refl _⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_minimal hne
  obtain ⟨hmH, hmx⟩ := Finset.mem_filter.mp hm
  refine ⟨m, ⟨hmH, fun y hy hym ↦ ?_⟩, hmx⟩
  have hyf : y ∈ H.filter (fun z ↦ z ≤ x) := Finset.mem_filter.mpr ⟨hy, le_trans (le_of_lt hym) hmx⟩
  exact not_le_of_gt hym (hmin hyf (le_of_lt hym))

/-- A finite subset `H` is `SingleRooted` iff there is `r ∈ H` dominating all of `H`. -/
theorem singleRooted_iff_exists_top {H : Finset T} :
    SingleRooted H ↔ ∃ r ∈ H, ∀ x ∈ H, x ≤ r := by
  constructor
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, hr.1, fun x hx ↦ ?_⟩
    obtain ⟨m, hm, hxm⟩ := exists_maximal_ge hx
    exact huniq m hm ▸ hxm
  · rintro ⟨r, hrH, htop⟩
    refine ⟨r, ⟨hrH, fun y hy hry ↦ not_le_of_gt hry (htop y hy)⟩, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le (htop m hm.1) with heq | hlt
    · exact heq
    · exact absurd hlt (hm.2 r hrH)

theorem SingleRooted.nonempty {H : Finset T} (h : SingleRooted H) : H.Nonempty := by
  obtain ⟨r, hr, _⟩ := h
  exact ⟨r, hr.1⟩

theorem SingleRooted.card_maximalElements {H : Finset T} (h : SingleRooted H) :
    (maximalElements H).card = 1 := by
  obtain ⟨r, hr, huniq⟩ := h
  have hEq : maximalElements H = {r} := by
    ext x
    simp only [mem_maximalElements_iff, Finset.mem_singleton]
    exact ⟨huniq x, fun hx ↦ hx ▸ hr⟩
  rw [hEq, Finset.card_singleton]

theorem SingleRooted.maxTreeDeg_pos {H : Finset T} (h : SingleRooted H) :
    0 < maxTreeDeg H := by
  have hc := h.card_maximalElements
  unfold maxTreeDeg
  omega

/-- Every nonempty `subtree H w` (`w ∈ H`) is single-rooted with root `w`. -/
theorem singleRooted_subtree {H : Finset T} {w : T} (hw : w ∈ H) :
    SingleRooted (subtree H w) :=
  singleRooted_iff_exists_top.mpr ⟨w, self_mem_subtree hw, fun _ hx ↦ (mem_subtree.mp hx).2⟩

/-- If `H` is single-rooted and `H \ subtree H c` is nonempty, it is single-rooted with the
same root. -/
theorem singleRooted_sdiff_subtree [DecidableEq T] {H : Finset T} (hH : SingleRooted H) {c : T}
    (hne : (H \ subtree H c).Nonempty) : SingleRooted (H \ subtree H c) := by
  obtain ⟨r, hrH, htop⟩ := singleRooted_iff_exists_top.mp hH
  refine singleRooted_iff_exists_top.mpr ⟨r, ?_, fun x hx ↦ htop x (Finset.mem_sdiff.mp hx).1⟩
  refine Finset.mem_sdiff.mpr ⟨hrH, fun hrc ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxH, hxc⟩ := Finset.mem_sdiff.mp hx
  exact hxc (mem_subtree.mpr ⟨hxH, le_trans (htop x hxH) (mem_subtree.mp hrc).2⟩)

/-- The number of children of any `u ∈ H` is at most `maxTreeDeg H`. -/
theorem card_children_le_maxTreeDeg {H : Finset T} {u : T} (hu : u ∈ H) :
    (children H u).card ≤ maxTreeDeg H :=
  le_trans (Finset.le_sup (f := treeDeg H) hu) (le_max_right _ _)

/-- The number of maximal elements of `H` is at most `maxTreeDeg H`. -/
theorem card_maximalElements_le_maxTreeDeg (H : Finset T) :
    (maximalElements H).card ≤ maxTreeDeg H :=
  le_max_left _ _

/-- Characterization of `maxTreeDeg H ≤ d`. -/
theorem maxTreeDeg_le_iff {H : Finset T} {d : ℕ} :
    maxTreeDeg H ≤ d ↔ (maximalElements H).card ≤ d ∧ ∀ u ∈ H, (children H u).card ≤ d := by
  unfold maxTreeDeg treeDeg
  simp only [max_le_iff, Finset.sup_le_iff]

/-- For any single-rooted order-convex subset `S ⊆ H` of a single-rooted `H`,
`maxTreeDeg S ≤ maxTreeDeg H`. -/
theorem maxTreeDeg_le_of_isConvexIn {H S : Finset T} (hH : SingleRooted H) (hS : SingleRooted S)
    (hconv : IsConvexIn H S) : maxTreeDeg S ≤ maxTreeDeg H := by
  unfold maxTreeDeg
  rw [hH.card_maximalElements, hS.card_maximalElements]
  refine max_le_max le_rfl ?_
  refine Finset.sup_le fun u hu ↦ ?_
  have hsub : children S u ⊆ children H u := fun y hy ↦
    mem_children_iff.mpr ((isChildIn_of_isConvexIn hconv).mp (mem_children_iff.mp hy)).2.2
  exact le_trans (Finset.card_le_card hsub) (Finset.le_sup (f := treeDeg H) (hconv.1 hu))

/-- In a tree poset, if `y < x` in `H`, there is a unique child `w` of `x` in `H` with `y ≤ w`. -/
theorem IsTreePoset.existsUnique_child_ge (hT : IsTreePoset T) {H : Finset T} {x y : T}
    (hx : x ∈ H) (hy : y ∈ H) (hyx : y < x) :
    ∃! w, IsChildIn H x w ∧ y ≤ w := by
  classical
  let S := H.filter (fun z ↦ y ≤ z ∧ z < x)
  have hSne : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, le_refl _, hyx⟩⟩
  obtain ⟨w, hwS, hmax⟩ := Finset.exists_maximal hSne
  obtain ⟨hwH, hyw, hwx⟩ := Finset.mem_filter.mp hwS
  have hchild : IsChildIn H x w := by
    refine ⟨hx, hwH, hwx, fun z hz ⟨hwz, hzx⟩ ↦ ?_⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, le_trans hyw (le_of_lt hwz), hzx⟩
    exact not_le_of_gt hwz (hmax hzS (le_of_lt hwz))
  refine ⟨w, ⟨hchild, hyw⟩, fun w' ⟨hw'c, hyw'⟩ ↦ ?_⟩
  rcases hT.le_ancestors_comparable hyw hyw' with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd ⟨hlt, hw'c.2.2.1⟩ (hchild.2.2.2 w' hw'c.2.1)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd ⟨hlt, hwx⟩ (hw'c.2.2.2 w hwH)

/-- In a tree poset, every non-maximal element `x ∈ H` has a unique parent `p ∈ H`. -/
theorem IsTreePoset.existsUnique_parent (hT : IsTreePoset T) {H : Finset T} {x : T}
    (hx : x ∈ H) (hnm : ¬ IsMaximalIn H x) :
    ∃! p, IsChildIn H p x := by
  have hne : (ancestors H x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnm ⟨hx, fun y hy hxy ↦ ?_⟩
    have : y ∈ ancestors H x := mem_ancestors.mpr ⟨hy, hxy⟩
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  obtain ⟨p, hpA, hmin⟩ := Finset.exists_minimal hne
  obtain ⟨hpH, hxp⟩ := mem_ancestors.mp hpA
  have hchild : IsChildIn H p x := by
    refine ⟨hpH, hx, hxp, fun z hz ⟨hxz, hzp⟩ ↦ ?_⟩
    exact not_le_of_gt hzp (hmin (mem_ancestors.mpr ⟨hz, hxz⟩) (le_of_lt hzp))
  refine ⟨p, hchild, fun p' hp' ↦ ?_⟩
  rcases hT.ancestors_comparable hxp hp'.2.2.1 with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd ⟨hxp, hlt⟩ (hp'.2.2.2 p hpH)
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd ⟨hp'.2.2.1, hlt⟩ (hchild.2.2.2 p' hp'.1)

/-- Two distinct children of `x` have disjoint subtrees in a tree poset. -/
theorem IsTreePoset.disjoint_subtree_of_children (hT : IsTreePoset T) {H : Finset T} {x c₁ c₂ : T}
    (hc₁ : IsChildIn H x c₁) (hc₂ : IsChildIn H x c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subtree H c₁) (subtree H c₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases hT.le_ancestors_comparable (mem_subtree.mp hz₁).2 (mem_subtree.mp hz₂).2 with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hne rfl
    · exact hc₁.2.2.2 c₂ hc₂.2.1 ⟨hlt, hc₂.2.2.1⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hne rfl
    · exact hc₂.2.2.2 c₁ hc₁.2.1 ⟨hlt, hc₁.2.2.1⟩

/-- In a tree poset, two incomparable elements have disjoint subtrees. -/
theorem IsTreePoset.disjoint_subtree_of_incomparable (hT : IsTreePoset T) {H : Finset T} {a b : T}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) : Disjoint (subtree H a) (subtree H b) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  rcases hT.le_ancestors_comparable (mem_subtree.mp hza).2 (mem_subtree.mp hzb).2 with h | h
  · exact hab h
  · exact hba h

/-- In a tree poset, `descendants H x` is the disjoint union of `subtree H w` over
`w ∈ children H x`. -/
theorem IsTreePoset.descendants_eq_biUnion_children [DecidableEq T] (hT : IsTreePoset T)
    {H : Finset T} {x : T} (hx : x ∈ H) :
    descendants H x = (children H x).biUnion (subtree H) := by
  ext y
  simp only [mem_descendants, Finset.mem_biUnion, mem_children_iff, mem_subtree]
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨w, ⟨hwc, hyw⟩, _⟩ := hT.existsUnique_child_ge hx hy hyx
    exact ⟨w, hwc, hy, hyw⟩
  · rintro ⟨w, hwc, hy, hyw⟩
    exact ⟨hy, lt_of_le_of_lt hyw hwc.2.2.1⟩

/-- In a tree poset, `|Sub_x| = 1 + ∑_{w ∈ ch_x} |Sub_w|`. -/
theorem IsTreePoset.card_subtree_eq_one_add_sum_children (hT : IsTreePoset T) {H : Finset T} {x : T}
    (hx : x ∈ H) :
    (subtree H x).card = 1 + ∑ w ∈ children H x, (subtree H w).card := by
  classical
  rw [subtree_eq_insert_descendants hx, Finset.card_insert_of_notMem (by simp),
    hT.descendants_eq_biUnion_children hx, Finset.card_biUnion]
  · omega
  · intro c₁ hc₁ c₂ hc₂ hne
    exact hT.disjoint_subtree_of_children (mem_children_iff.mp hc₁)
      (mem_children_iff.mp hc₂) hne

/-- **Section 2 (L100)**: a single-rooted finite tree poset has `|H| - 1` edges. -/
theorem IsTreePoset.card_treeEdges_eq_sub_one (hT : IsTreePoset T) {H : Finset T}
    (hH : SingleRooted H) :
    (treeEdges H).card = H.card - 1 := by
  classical
  obtain ⟨r, hr, huniq⟩ := hH
  have hbij : (treeEdges H).card = (H.erase r).card := by
    refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
    · intro e he
      have hc := mem_treeEdges_iff.mp he
      refine Finset.mem_erase.mpr ⟨?_, hc.2.1⟩
      rintro rfl
      exact hr.2 e.1 hc.1 hc.2.2.1
    · intro e₁ he₁ e₂ he₂ heq
      have hc₁ := mem_treeEdges_iff.mp he₁
      have hc₂ := mem_treeEdges_iff.mp he₂
      have hnm : ¬ IsMaximalIn H e₁.2 := fun h ↦ h.2 e₁.1 hc₁.1 hc₁.2.2.1
      obtain ⟨p, _, hpuniq⟩ := hT.existsUnique_parent hc₁.2.1 hnm
      have h1 : e₁.1 = p := hpuniq e₁.1 hc₁
      have h2 : e₂.1 = p := hpuniq e₂.1 (heq ▸ hc₂)
      exact Prod.ext (h1.trans h2.symm) heq
    · intro y hy
      obtain ⟨hyr, hyH⟩ := Finset.mem_erase.mp hy
      have hnm : ¬ IsMaximalIn H y := fun h ↦ hyr (huniq y h)
      obtain ⟨p, hp, _⟩ := hT.existsUnique_parent hyH hnm
      exact ⟨(p, y), mem_treeEdges_iff.mpr hp, rfl⟩
  rw [hbij, Finset.card_erase_of_mem hr.1]

/-- **Section 2 (L115)**: in a finite tree poset, the width `w(H)` equals the number of minimal
elements (leaves) of `H`. -/
theorem IsTreePoset.posetWidth_eq_card_minimalElements (hT : IsTreePoset T) (H : Finset T) :
    posetWidth H = (minimalElements H).card := by
  classical
  unfold posetWidth
  apply le_antisymm
  · refine Finset.sup_le fun A hA ↦ ?_
    obtain ⟨hAsub, hAanti⟩ := Finset.mem_filter.mp hA
    rw [Finset.mem_powerset] at hAsub
    choose f hf using fun a (ha : a ∈ A) ↦ exists_minimal_le (hAsub ha)
    refine Finset.card_le_card_of_injOn (fun a ↦ if ha : a ∈ A then f a ha else a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe] at ha ⊢
      rw [dite_eq_left ha]
      exact mem_minimalElements_iff.mpr (hf a ha).1
    · intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      dsimp only at hab
      rw [dite_eq_left ha, dite_eq_left hb] at hab
      have hfa : f a ha ≤ a := (hf a ha).2
      have hfb : f a ha ≤ b := hab ▸ (hf b hb).2
      rcases hT.le_ancestors_comparable hfa hfb with hle | hle
      · exact hAanti.eq ha hb hle
      · exact (hAanti.eq hb ha hle).symm
  · have hmin_sub : minimalElements H ∈ H.powerset :=
      Finset.mem_powerset.mpr (fun _ hx ↦ (mem_minimalElements_iff.mp hx).1)
    have hmin_anti : IsAntichain (· ≤ ·) (minimalElements H : Set T) := by
      intro x hx y hy hne hxy
      exact (mem_minimalElements_iff.mp hy).2 x (mem_minimalElements_iff.mp hx).1
        (lt_of_le_of_ne hxy hne)
    have hmem : minimalElements H ∈
        H.powerset.filter (fun A : Finset T ↦ IsAntichain (· ≤ ·) (A : Set T)) :=
      Finset.mem_filter.mpr ⟨hmin_sub, hmin_anti⟩
    exact Finset.le_sup (f := Finset.card) hmem

end TreePoset

/-! ## 2. Comparison Oracle and Timed Query Model (Section 2, L121–L153) -/

/-- **Definition (comparison oracle), Section 2 (L121–L134)**: the three possible answers
`≻`, `≺`, `∥` to a poset comparison query. -/
inductive CompResult : Type where
  /-- `i ≻ j`: first argument strictly dominates second. -/
  | gt
  /-- `j ≻ i`: second argument strictly dominates first. -/
  | lt
  /-- `i ∥ j`: incomparable (or equal). -/
  | incomp
  deriving DecidableEq, Repr

instance : Fintype CompResult where
  elems := {.gt, .lt, .incomp}
  complete := fun x ↦ by cases x <;> simp

theorem card_compResult : Fintype.card CompResult = 3 := rfl

/-- Pure comparison query signature for lower bounds (non-query computation is uncharged). -/
inductive CompQuery (α : Type) : Type → Type where
  /-- Query the comparison oracle on `(a, b)`. -/
  | cmp (a b : α) : CompQuery α CompResult

/-- Timed comparison query signature for upper bounds: `.cmp` charges 1 query and 1 time step,
while `.tick` charges 0 queries and 1 elementary time step. -/
inductive TimedCompQuery (α : Type) : Type → Type where
  /-- Query the comparison oracle on `(a, b)` (1 query, 1 time step). -/
  | cmp (a b : α) : TimedCompQuery α CompResult
  /-- Charge 1 elementary non-query computational step (0 queries, 1 time step). -/
  | tick : TimedCompQuery α PUnit

/-- Comparison oracle function `Q_P(i, j)` of Section 2 (L124–L132) for a poset `PartialOrder α`. -/
@[expose] def compOracleFn {α : Type*} [PartialOrder α] [DecidableLT α] (a b : α) : CompResult :=
  if b < a then .gt else if a < b then .lt else .incomp

/-- `CompQuery` handler for a poset `PartialOrder α`. -/
@[expose] def compOracle {α : Type} [PartialOrder α] [DecidableLT α] :
    {ι : Type} → CompQuery α ι → ι
  | _, .cmp a b => compOracleFn a b

/-- `TimedCompQuery` handler for a poset `PartialOrder α`. -/
@[expose] def timedCompOracle {α : Type} [PartialOrder α] [DecidableLT α] :
    {ι : Type} → TimedCompQuery α ι → ι
  | _, .cmp a b => compOracleFn a b
  | _, .tick => PUnit.unit

/-- `CompQuery` handler from an arbitrary comparison function `O : α → α → CompResult`. -/
@[expose] def CompQuery.oracleOf {α : Type} (O : α → α → CompResult) :
    {ι : Type} → CompQuery α ι → ι
  | _, .cmp a b => O a b

/-- `TimedCompQuery` handler from an arbitrary comparison function `O : α → α → CompResult`. -/
@[expose] def TimedCompQuery.oracleOf {α : Type} (O : α → α → CompResult) :
    {ι : Type} → TimedCompQuery α ι → ι
  | _, .cmp a b => O a b
  | _, .tick => PUnit.unit

/-- Single comparison query in `FreeM (CompQuery α)`. -/
abbrev CompQuery.ask {α : Type} (a b : α) : FreeM (CompQuery α) CompResult :=
  FreeM.lift (.cmp a b)

/-- Single comparison query in `FreeM (TimedCompQuery α)`. -/
abbrev TimedCompQuery.ask {α : Type} (a b : α) : FreeM (TimedCompQuery α) CompResult :=
  FreeM.lift (.cmp a b)

/-- Single non-query elementary time step in `FreeM (TimedCompQuery α)`. -/
abbrev TimedCompQuery.step {α : Type} : FreeM (TimedCompQuery α) PUnit :=
  FreeM.lift .tick

/-- Charge `k` elementary non-query time steps in `FreeM (TimedCompQuery α)`. -/
@[expose] def TimedCompQuery.ticks {α : Type} : ℕ → FreeM (TimedCompQuery α) PUnit
  | 0 => pure PUnit.unit
  | k + 1 => TimedCompQuery.step >>= fun _ ↦ TimedCompQuery.ticks k

/-- Query weight on `TimedCompQuery`: `1` per `.cmp`, `0` per `.tick`. -/
@[expose] def timedQueryWeight {α : Type} : {ι : Type} → TimedCompQuery α ι → ℕ
  | _, .cmp _ _ => 1
  | _, .tick => 0

/-- Time weight on `TimedCompQuery`: `1` per `.cmp` and `1` per `.tick`. -/
@[expose] def timedTimeWeight {α : Type} : {ι : Type} → TimedCompQuery α ι → ℕ
  | _, .cmp _ _ => 1
  | _, .tick => 1

/-- Number of comparison queries performed by a timed deterministic program. -/
@[expose] def timedQueryCount {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) : ℕ :=
  p.cost (TimedCompQuery.oracleOf O) timedQueryWeight

/-- Total time steps (queries plus non-query steps) of a timed deterministic program. -/
@[expose] def timedTimeCost {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) : ℕ :=
  p.cost (TimedCompQuery.oracleOf O) timedTimeWeight

/-- Erase `.tick` operations from a `FreeM (TimedCompQuery α)` program to obtain a pure
`FreeM (CompQuery α)` query program. -/
@[expose] def eraseTicks {α β : Type} (p : FreeM (TimedCompQuery α) β) : FreeM (CompQuery α) β :=
  p.liftM (fun {_} op ↦ match op with
    | .cmp a b => FreeM.lift (.cmp a b)
    | .tick => pure PUnit.unit)

theorem compOracleFn_gt_iff {α : Type*} [PartialOrder α] [DecidableLT α] (a b : α) :
    compOracleFn a b = .gt ↔ b < a := by
  unfold compOracleFn
  split_ifs <;> simp_all

theorem compOracleFn_lt_iff {α : Type*} [PartialOrder α] [DecidableLT α] (a b : α) :
    compOracleFn a b = .lt ↔ a < b := by
  unfold compOracleFn
  split_ifs with h1 h2
  · simp [lt_asymm h1]
  · simp [h2]
  · simp [h2]

theorem compOracleFn_incomp_iff {α : Type*} [PartialOrder α] [DecidableLT α] (a b : α) :
    compOracleFn a b = .incomp ↔ ¬ b < a ∧ ¬ a < b := by
  unfold compOracleFn
  split_ifs <;> simp_all

@[simp] theorem compOracleFn_self {α : Type*} [PartialOrder α] [DecidableLT α] (a : α) :
    compOracleFn a a = .incomp := by
  simp [compOracleFn]

theorem compOracleFn_eq_ite_lt {α : Type*} [PartialOrder α] [DecidableLT α]
    {p q : Prop} [Decidable p] [Decidable q] (a b : α) (hp : p ↔ b < a) (hq : q ↔ a < b) :
    (if p then CompResult.gt else if q then .lt else .incomp) = compOracleFn a b := by
  unfold compOracleFn
  split_ifs <;> simp_all

theorem compOracleFn_eq_of_lt_iff {α : Type*} (P₁ P₂ : PartialOrder α)
    (inst1 : @DecidableLT α P₁.toLT) (inst2 : @DecidableLT α P₂.toLT) (a b : α)
    (hba : P₁.lt b a ↔ P₂.lt b a) (hab : P₁.lt a b ↔ P₂.lt a b) :
    @compOracleFn α P₁ inst1 a b = @compOracleFn α P₂ inst2 a b := by
  unfold compOracleFn
  split_ifs <;> simp_all

@[simp] theorem timedQueryCount_pure {α β : Type} (O : α → α → CompResult) (x : β) :
    timedQueryCount O (pure x : FreeM (TimedCompQuery α) β) = 0 := rfl

@[simp] theorem timedTimeCost_pure {α β : Type} (O : α → α → CompResult) (x : β) :
    timedTimeCost O (pure x : FreeM (TimedCompQuery α) β) = 0 := rfl

@[simp] theorem timedQueryCount_ask {α : Type} (O : α → α → CompResult) (a b : α) :
    timedQueryCount O (TimedCompQuery.ask a b) = 1 := by
  simp [timedQueryCount, timedQueryWeight]

@[simp] theorem timedTimeCost_ask {α : Type} (O : α → α → CompResult) (a b : α) :
    timedTimeCost O (TimedCompQuery.ask a b) = 1 := by
  simp [timedTimeCost, timedTimeWeight]

@[simp] theorem timedQueryCount_step {α : Type} (O : α → α → CompResult) :
    timedQueryCount O (TimedCompQuery.step : FreeM (TimedCompQuery α) PUnit) = 0 := by
  simp [timedQueryCount, timedQueryWeight]

@[simp] theorem timedTimeCost_step {α : Type} (O : α → α → CompResult) :
    timedTimeCost O (TimedCompQuery.step : FreeM (TimedCompQuery α) PUnit) = 1 := by
  simp [timedTimeCost, timedTimeWeight]

@[simp] theorem eval_ticks {α : Type} (O : α → α → CompResult) (k : ℕ) :
    (TimedCompQuery.ticks k).eval (TimedCompQuery.oracleOf O) = PUnit.unit := by
  induction k with
  | zero => rfl
  | succ k ih => simp [TimedCompQuery.ticks, ih]

@[simp] theorem timedQueryCount_ticks {α : Type} (O : α → α → CompResult) (k : ℕ) :
    timedQueryCount O (TimedCompQuery.ticks k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TimedCompQuery.ticks, timedQueryCount, FreeM.cost_bind, FreeM.cost_lift,
      timedQueryWeight, zero_add]
    exact ih

@[simp] theorem timedTimeCost_ticks {α : Type} (O : α → α → CompResult) (k : ℕ) :
    timedTimeCost O (TimedCompQuery.ticks k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TimedCompQuery.ticks, timedTimeCost, FreeM.cost_bind, FreeM.cost_lift,
      timedTimeWeight]
    change 1 + timedTimeCost O (TimedCompQuery.ticks k) = k + 1
    rw [ih]
    omega

@[simp] theorem timedQueryCount_bind {α β γ : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) (f : β → FreeM (TimedCompQuery α) γ) :
    timedQueryCount O (p >>= f) =
      timedQueryCount O p + timedQueryCount O (f (p.eval (TimedCompQuery.oracleOf O))) :=
  FreeM.cost_bind _ _ p f

@[simp] theorem timedTimeCost_bind {α β γ : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) (f : β → FreeM (TimedCompQuery α) γ) :
    timedTimeCost O (p >>= f) =
      timedTimeCost O p + timedTimeCost O (f (p.eval (TimedCompQuery.oracleOf O))) :=
  FreeM.cost_bind _ _ p f

@[simp] theorem timedQueryCount_map {α β γ : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) (f : β → γ) :
    timedQueryCount O (f <$> p) = timedQueryCount O p :=
  FreeM.cost_map _ _ p f

@[simp] theorem timedTimeCost_map {α β γ : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) (f : β → γ) :
    timedTimeCost O (f <$> p) = timedTimeCost O p :=
  FreeM.cost_map _ _ p f

/-- Time complexity always dominates query complexity (Section 3, L160). -/
theorem timedQueryCount_le_timedTimeCost {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) :
    timedQueryCount O p ≤ timedTimeCost O p := by
  induction p with
  | pure x => simp
  | lift_bind op cont ih =>
    cases op with
    | cmp a b =>
      simp only [FreeM.bind_eq_bind, timedQueryCount, timedTimeCost, FreeM.cost_liftBind,
        timedQueryWeight, timedTimeWeight]
      exact Nat.add_le_add_left (ih (O a b)) 1
    | tick =>
      simp only [FreeM.bind_eq_bind, timedQueryCount, timedTimeCost, FreeM.cost_liftBind,
        timedQueryWeight, timedTimeWeight, zero_add]
      exact Nat.le_trans (ih PUnit.unit) (Nat.le_add_left _ 1)

/-- Since `timedTimeWeight` assigns weight `1` to every `.cmp` and `.tick`, `timedTimeCost`
coincides with `FreeM.countQueries` on `TimedCompQuery α`. -/
theorem timedTimeCost_eq_countQueries {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) :
    timedTimeCost O p = p.countQueries (TimedCompQuery.oracleOf O) := by
  rw [timedTimeCost, FreeM.countQueries_eq_cost_one]
  congr 1; funext _ op; cases op <;> rfl

theorem timedTimeCost_le_of_cost_le {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) {k : ℕ}
    (h : p.cost (TimedCompQuery.oracleOf O) timedTimeWeight ≤ k) :
    timedTimeCost O p ≤ k := h

theorem eval_ask {α : Type} (O : α → α → CompResult) (a b : α) :
    (TimedCompQuery.ask a b).eval (TimedCompQuery.oracleOf O) = O a b := rfl

theorem eval_step {α : Type} (O : α → α → CompResult) :
    (TimedCompQuery.step (α := α)).eval (TimedCompQuery.oracleOf O) = PUnit.unit := rfl

/-- Erasing ticks preserves evaluation output. -/
theorem eval_eraseTicks {α β : Type} (O : α → α → CompResult) (p : FreeM (TimedCompQuery α) β) :
    (eraseTicks p).eval (CompQuery.oracleOf O) = p.eval (TimedCompQuery.oracleOf O) := by
  induction p with
  | pure x => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmp a b =>
      simpa [eraseTicks, FreeM.eval_bind, FreeM.eval_liftBind, CompQuery.oracleOf,
        TimedCompQuery.oracleOf] using ih (O a b)
    | tick =>
      simpa [eraseTicks, FreeM.eval_bind, FreeM.eval_liftBind, TimedCompQuery.oracleOf] using
        ih PUnit.unit

/-- Erasing ticks preserves exact query count. -/
theorem countQueries_eraseTicks {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) :
    (eraseTicks p).countQueries (CompQuery.oracleOf O) = timedQueryCount O p := by
  induction p with
  | pure x => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmp a b =>
      simpa [eraseTicks, timedQueryCount, timedQueryWeight, FreeM.countQueries_bind,
        FreeM.countQueries_liftBind, FreeM.cost_liftBind, CompQuery.oracleOf,
        TimedCompQuery.oracleOf] using ih (O a b)
    | tick =>
      simpa [eraseTicks, timedQueryCount, timedQueryWeight, FreeM.countQueries_bind,
        FreeM.countQueries_liftBind, FreeM.cost_liftBind, TimedCompQuery.oracleOf] using
        ih PUnit.unit

/-! ## 3. Randomized Query-and-Time Programs with Unbounded Loops -/

/-- A randomized query-and-time program interacting with an unknown poset strictly through
comparison queries `cmp a b`. Elementary operations (`tick`), random draws (`sample`), and
Las Vegas loops (`repeatUntil`) are first-class constructors. -/
inductive RandProg (α : Type) : Type → Type 1 where
  /-- Pure return value (0 queries, 0 time steps). -/
  | pure {β : Type} (x : β) : RandProg α β
  /-- Comparison oracle query on `(a, b)` (1 query, 1 time step). -/
  | cmp {β : Type} (a b : α) (k : CompResult → RandProg α β) : RandProg α β
  /-- Elementary non-query time step (0 queries, 1 time step). -/
  | tick {β : Type} (k : RandProg α β) : RandProg α β
  /-- Draw from a probability distribution `d : PMF γ` (0 queries, 1 time step). -/
  | sample {γ β : Type} (d : PMF γ) (k : γ → RandProg α β) : RandProg α β
  /-- Repeat `body` with independent fresh randomness until its `Bool` flag is `true`, then pass
  the accepted value to `k`. -/
  | repeatUntil {β γ : Type} (body : RandProg α (β × Bool)) (k : β → RandProg α γ) : RandProg α γ

/-- Monadic bind for `RandProg`. -/
@[expose] def RandProg.bind {α β γ : Type} : RandProg α β → (β → RandProg α γ) → RandProg α γ
  | .pure x, f => f x
  | .cmp a b k, f => .cmp a b (fun r ↦ (k r).bind f)
  | .tick k, f => .tick (k.bind f)
  | .sample d k, f => .sample d (fun r ↦ (k r).bind f)
  | .repeatUntil body k, f => .repeatUntil body (fun b ↦ (k b).bind f)

@[simp] theorem RandProg.bind_pure {α β γ : Type} (x : β) (f : β → RandProg α γ) :
    (RandProg.pure x).bind f = f x := rfl

@[simp] theorem RandProg.bind_cmp {α β γ : Type} (a b : α)
    (k : CompResult → RandProg α β) (f : β → RandProg α γ) :
    (RandProg.cmp a b k).bind f = .cmp a b (fun r ↦ (k r).bind f) := rfl

@[simp] theorem RandProg.bind_tick {α β γ : Type} (k : RandProg α β) (f : β → RandProg α γ) :
    (RandProg.tick k).bind f = .tick (k.bind f) := rfl

@[simp] theorem RandProg.bind_sample {α δ β γ : Type} (d : PMF δ) (k : δ → RandProg α β)
    (f : β → RandProg α γ) :
    (RandProg.sample d k).bind f = .sample d (fun r ↦ (k r).bind f) := rfl

@[simp] theorem RandProg.bind_repeatUntil {α β γ δ : Type} (body : RandProg α (β × Bool))
    (k : β → RandProg α γ) (f : γ → RandProg α δ) :
    (RandProg.repeatUntil body k).bind f = .repeatUntil body (fun b ↦ (k b).bind f) := rfl

/-- Functorial map for `RandProg`. -/
@[expose] def RandProg.map {α β γ : Type} (f : β → γ) (p : RandProg α β) : RandProg α γ :=
  p.bind (fun x ↦ .pure (f x))

/-- Lift a deterministic `FreeM (TimedCompQuery α) β` program into `RandProg α β`. -/
@[expose] def RandProg.ofFreeM {α β : Type} : FreeM (TimedCompQuery α) β → RandProg α β
  | .pure x => .pure x
  | .liftBind (.cmp a b) cont => .cmp a b (fun r ↦ RandProg.ofFreeM (cont r))
  | .liftBind .tick cont => .tick (RandProg.ofFreeM (cont PUnit.unit))

/-- Single comparison query in `RandProg`. -/
@[expose] def RandProg.ask {α : Type} (a b : α) : RandProg α CompResult :=
  .cmp a b .pure

/-- Single non-query time step in `RandProg`. -/
@[expose] def RandProg.step {α : Type} : RandProg α PUnit :=
  .tick (.pure PUnit.unit)

/-- Charge `k` elementary time steps in `RandProg`. -/
@[expose] def RandProg.ticks {α : Type} : ℕ → RandProg α PUnit
  | 0 => .pure PUnit.unit
  | k + 1 => .tick (RandProg.ticks k)

/-- Failure sub-probability weight at query/time `(q, t)` for one iteration `μ`. -/
@[expose] noncomputable def loopFailW {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) (q t : ℕ) : ℝ≥0∞ :=
  ∑' b : β, μ (some ((b, false), q, t))

/-- Success sub-probability weight at `(b, q, t)` for one iteration `μ`. -/
@[expose] noncomputable def loopSuccW {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) (b : β) (q t : ℕ) : ℝ≥0∞ :=
  μ (some ((b, true), q, t))

/-- Total failure probability of one iteration `μ`. -/
@[expose] noncomputable def loopFailProb {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) : ℝ≥0∞ :=
  ∑' q : ℕ, ∑' t : ℕ, loopFailW μ q t

/-- Total success probability of one iteration `μ`. -/
@[expose] noncomputable def loopSuccProb {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) : ℝ≥0∞ :=
  ∑' b : β, ∑' q : ℕ, ∑' t : ℕ, loopSuccW μ b q t

/-- `m`-fold convolution of failed-iteration `(queries, time)` weights. -/
@[expose] noncomputable def loopFailConv {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) : ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, q, t => if q = 0 ∧ t = 0 then 1 else 0
  | m + 1, q, t =>
    ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
      loopFailConv μ m q₁ t₁ * loopFailW μ (q - q₁) (t - t₁)

/-- Terminating probability mass at `(b, q, t)` for `repeatUntil` with iteration law `μ`. -/
@[expose] noncomputable def loopTermMass {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) (b : β) (q t : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
    loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)

private theorem tsum_shift_ite (k : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, if k ≤ n then g (n - k) else 0) = ∑' j : ℕ, g j := by
  refine (tsum_eq_tsum_of_ne_zero_bij (fun (j : Function.support g) ↦ k + j.1) ?_ ?_ ?_)
  · intro a b hab
    exact Subtype.ext (Nat.add_left_cancel hab)
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hkn : k ≤ n := by
      by_contra h
      exact hn (ite_eq_right h)
    refine ⟨⟨n - k, ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq]
      rwa [ite_eq_left hkn] at hn
    · dsimp only
      omega
  · intro j
    simp

private theorem tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [tsum_add, ih]

private theorem tsum_range_conv (f g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
      (∑' k : ℕ, f k) * (∑' j : ℕ, g j) := by
  have hsplit : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
        ∑' k : ℕ, if k ≤ n then f k * g (n - k) else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk
      refine ite_eq_right fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  simp_rw [hsplit]
  rw [tsum_comm]
  have hinner : ∀ k : ℕ,
      (∑' n : ℕ, if k ≤ n then f k * g (n - k) else 0) = f k * ∑' j : ℕ, g j := by
    intro k
    rw [← ENNReal.tsum_mul_left]
    exact tsum_shift_ite k (fun j ↦ f k * g j)
  simp_rw [hinner, ENNReal.tsum_mul_right]

private theorem tsum_range_conv_mul (f g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * (n : ℝ≥0∞)) =
      (∑' k : ℕ, f k * (k : ℝ≥0∞)) * (∑' j : ℕ, g j) +
      (∑' k : ℕ, f k) * (∑' j : ℕ, g j * (j : ℝ≥0∞)) := by
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * (n : ℝ≥0∞) =
        (∑ k ∈ Finset.range (n + 1), (f k * (k : ℝ≥0∞)) * g (n - k)) +
        (∑ k ∈ Finset.range (n + 1), f k * (g (n - k) * ((n - k : ℕ) : ℝ≥0∞))) := by
    intro n
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : (n : ℝ≥0∞) = (k : ℝ≥0∞) + ((n - k : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
    rw [hnat, mul_add]
    ring
  simp_rw [hterm]
  rw [tsum_add,
    tsum_range_conv (fun k ↦ f k * (k : ℝ≥0∞)) g,
    tsum_range_conv f (fun j ↦ g j * (j : ℝ≥0∞))]

private theorem tsum_range_conv2 (f g : ℕ → ℕ → ℝ≥0∞) :
    (∑' q : ℕ, ∑' t : ℕ, ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
      f q₁ t₁ * g (q - q₁) (t - t₁)) =
      (∑' q₁ : ℕ, ∑' t₁ : ℕ, f q₁ t₁) * (∑' q₂ : ℕ, ∑' t₂ : ℕ, g q₂ t₂) := by
  have hswap : ∀ q : ℕ,
      (∑' t : ℕ, ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
        f q₁ t₁ * g (q - q₁) (t - t₁)) =
      ∑ q₁ ∈ Finset.range (q + 1), (∑' t₁ : ℕ, f q₁ t₁) * (∑' t₂ : ℕ, g (q - q₁) t₂) := by
    intro q
    rw [tsum_finset_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ tsum_range_conv (f q₁) (g (q - q₁))
  simp_rw [hswap]
  exact tsum_range_conv (fun q₁ ↦ ∑' t₁, f q₁ t₁) (fun q₂ ↦ ∑' t₂, g q₂ t₂)

theorem tsum_range_conv2_mul_snd (f g : ℕ → ℕ → ℝ≥0∞) :
    (∑' q : ℕ, ∑' t : ℕ,
      (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
        f q₁ t₁ * g (q - q₁) (t - t₁)) * (t : ℝ≥0∞)) =
      (∑' q₁ : ℕ, ∑' t₁ : ℕ, f q₁ t₁ * (t₁ : ℝ≥0∞)) * (∑' q₂ : ℕ, ∑' t₂ : ℕ, g q₂ t₂) +
      (∑' q₁ : ℕ, ∑' t₁ : ℕ, f q₁ t₁) * (∑' q₂ : ℕ, ∑' t₂ : ℕ, g q₂ t₂ * (t₂ : ℝ≥0∞)) := by
  have hswap : ∀ q : ℕ,
      (∑' t : ℕ, (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
        f q₁ t₁ * g (q - q₁) (t - t₁)) * (t : ℝ≥0∞)) =
      (∑ q₁ ∈ Finset.range (q + 1),
        (∑' t₁ : ℕ, f q₁ t₁ * (t₁ : ℝ≥0∞)) * (∑' t₂ : ℕ, g (q - q₁) t₂)) +
      (∑ q₁ ∈ Finset.range (q + 1),
        (∑' t₁ : ℕ, f q₁ t₁) * (∑' t₂ : ℕ, g (q - q₁) t₂ * (t₂ : ℝ≥0∞))) := by
    intro q
    have hmul : ∀ t : ℕ,
        (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
          f q₁ t₁ * g (q - q₁) (t - t₁)) * (t : ℝ≥0∞) =
        ∑ q₁ ∈ Finset.range (q + 1),
          (∑ t₁ ∈ Finset.range (t + 1), f q₁ t₁ * g (q - q₁) (t - t₁)) * (t : ℝ≥0∞) :=
      fun t ↦ Finset.sum_mul _ _ _
    simp_rw [hmul]
    rw [tsum_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₁ _ ↦ tsum_range_conv_mul (f q₁) (g (q - q₁))
  simp_rw [hswap]
  rw [tsum_add,
    tsum_range_conv (fun q₁ ↦ ∑' t₁, f q₁ t₁ * (t₁ : ℝ≥0∞)) (fun q₂ ↦ ∑' t₂, g q₂ t₂),
    tsum_range_conv (fun q₁ ↦ ∑' t₁, f q₁ t₁) (fun q₂ ↦ ∑' t₂, g q₂ t₂ * (t₂ : ℝ≥0∞))]

theorem tsum_loopFailConv {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) (m : ℕ) :
    (∑' q : ℕ, ∑' t : ℕ, loopFailConv μ m q t) = loopFailProb μ ^ m := by
  induction m with
  | zero =>
    have h0 : (∑' q : ℕ, ∑' t : ℕ, loopFailConv μ 0 q t) = 1 := by
      rw [tsum_eq_single 0]
      · rw [tsum_eq_single 0]
        · simp [loopFailConv]
        · intro t ht; simp [loopFailConv, ht]
      · intro q hq
        refine tsum_eq_zero_iff.mpr fun t ↦ ?_
        simp [loopFailConv, hq]
    simp [h0]
  | succ m ih =>
    simp only [loopFailConv]
    rw [tsum_range_conv2, ih, pow_succ]
    rfl

theorem tsum_loopFailConv_mul_snd {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    (m : ℕ) :
    (∑' q : ℕ, ∑' t : ℕ, loopFailConv μ m q t * (t : ℝ≥0∞)) =
      match m with
      | 0 => 0
      | k + 1 => ((k + 1 : ℕ) : ℝ≥0∞) * loopFailProb μ ^ k *
          (∑' q : ℕ, ∑' t : ℕ, loopFailW μ q t * (t : ℝ≥0∞)) := by
  induction m with
  | zero =>
    refine tsum_eq_zero_iff.mpr fun q ↦ tsum_eq_zero_iff.mpr fun t ↦ ?_
    unfold loopFailConv
    split_ifs with h
    · simp [h.2]
    · simp
  | succ m ih =>
    simp only [loopFailConv]
    rw [tsum_range_conv2_mul_snd, tsum_loopFailConv, ih]
    cases m with
    | zero => simp [loopFailProb]
    | succ k =>
      have hcast : ((k + 1 + 1 : ℕ) : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) + 1 := by
        push_cast; rfl
      change ((k + 1 : ℕ) : ℝ≥0∞) * loopFailProb μ ^ k *
          (∑' q, ∑' t, loopFailW μ q t * (t : ℝ≥0∞)) * loopFailProb μ +
          loopFailProb μ ^ (k + 1) * (∑' q, ∑' t, loopFailW μ q t * (t : ℝ≥0∞)) =
        ((k + 1 + 1 : ℕ) : ℝ≥0∞) * loopFailProb μ ^ (k + 1) *
          (∑' q, ∑' t, loopFailW μ q t * (t : ℝ≥0∞))
      rw [hcast, pow_succ]
      ring

theorem loopFailProb_add_loopSuccProb_eq {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    μ none + loopFailProb μ + loopSuccProb μ = 1 := by
  have htot : (∑' x : Option ((β × Bool) × ℕ × ℕ), μ x) = 1 := μ.tsum_coe
  rw [Cslib.Probability.tsum_option_eq] at htot
  have hsome : (∑' p : (β × Bool) × ℕ × ℕ, μ (some p)) = loopFailProb μ + loopSuccProb μ := by
    rw [tsum_prod', tsum_prod']
    have hsplit : ∀ b : β,
        (∑' fl : Bool, ∑' p : ℕ × ℕ, μ (some ((b, fl), p))) =
          (∑' q : ℕ, ∑' t : ℕ, μ (some ((b, false), q, t))) +
          (∑' q : ℕ, ∑' t : ℕ, μ (some ((b, true), q, t))) := by
      intro b
      rw [tsum_bool]
      simp only [tsum_prod']
    simp_rw [hsplit]
    rw [tsum_add]
    congr 1
    rw [tsum_comm]
    refine tsum_congr fun q ↦ ?_
    rw [tsum_comm]
    rfl
  rw [hsome] at htot
  simpa [add_assoc] using htot

theorem loopFailProb_add_loopSuccProb_le_one {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    loopFailProb μ + loopSuccProb μ ≤ 1 := by
  have h := loopFailProb_add_loopSuccProb_eq μ
  calc loopFailProb μ + loopSuccProb μ
      ≤ μ none + (loopFailProb μ + loopSuccProb μ) := le_add_self
    _ = 1 := by simpa [add_assoc] using h

theorem tsum_loopTermMass_eq {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    (∑' x : β × ℕ × ℕ, loopTermMass μ x.1 x.2.1 x.2.2) =
      (∑' m : ℕ, loopFailProb μ ^ m) * loopSuccProb μ := by
  rw [tsum_prod', show (∑' a : β, ∑' b : ℕ × ℕ, loopTermMass μ a b.1 b.2) =
      ∑' a : β, ∑' q : ℕ, ∑' t : ℕ, loopTermMass μ a q t by
    refine tsum_congr fun a ↦ tsum_prod']
  simp only [loopTermMass]
  have hmain : (∑' a : β, ∑' q : ℕ, ∑' t : ℕ, ∑' m : ℕ,
        ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
          loopFailConv μ m q₁ t₁ * loopSuccW μ a (q - q₁) (t - t₁)) =
      ∑' a : β, ∑' m : ℕ, loopFailProb μ ^ m * (∑' q : ℕ, ∑' t : ℕ, loopSuccW μ a q t) := by
    refine tsum_congr fun a ↦ ?_
    calc (∑' q : ℕ, ∑' t : ℕ, ∑' m : ℕ,
          ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ a (q - q₁) (t - t₁))
        = ∑' q : ℕ, ∑' m : ℕ, ∑' t : ℕ,
          ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ a (q - q₁) (t - t₁) :=
          tsum_congr fun _ ↦ tsum_comm
      _ = ∑' m : ℕ, ∑' q : ℕ, ∑' t : ℕ,
          ∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ a (q - q₁) (t - t₁) :=
          tsum_comm
      _ = ∑' m : ℕ, loopFailProb μ ^ m * (∑' q : ℕ, ∑' t : ℕ, loopSuccW μ a q t) := by
          refine tsum_congr fun m ↦ by
            rw [tsum_range_conv2 (loopFailConv μ m) (loopSuccW μ a), tsum_loopFailConv]
  rw [hmain]
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rfl

theorem tsum_loopTermMass_le_one {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    (∑' x : β × ℕ × ℕ, loopTermMass μ x.1 x.2.1 x.2.2) ≤ 1 := by
  rw [tsum_loopTermMass_eq]
  by_cases hs : loopSuccProb μ = 0
  · simp [hs]
  · have hle : loopFailProb μ + loopSuccProb μ ≤ 1 := loopFailProb_add_loopSuccProb_le_one μ
    have hf_lt : loopFailProb μ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 + loopSuccProb μ ≤ 1 := le_trans (add_le_add_left hge _) hle
      have hlt : (1 : ℝ≥0∞) < 1 + loopSuccProb μ :=
        ENNReal.lt_add_right ENNReal.one_ne_top hs
      exact absurd h1 (not_le_of_gt hlt)
    have hgeom : (∑' m : ℕ, loopFailProb μ ^ m) = (1 - loopFailProb μ)⁻¹ :=
      ENNReal.tsum_geometric (loopFailProb μ)
    rw [hgeom,
      ENNReal.inv_mul_le_iff (tsub_pos_of_lt hf_lt).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top),
      mul_one]
    exact ENNReal.le_sub_of_add_le_left (ne_top_of_lt hf_lt) hle

theorem tsum_loopTermMass_eq_one {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    (hnone : μ none = 0) (hs : loopSuccProb μ ≠ 0) :
    (∑' x : β × ℕ × ℕ, loopTermMass μ x.1 x.2.1 x.2.2) = 1 := by
  rw [tsum_loopTermMass_eq]
  have heq : loopFailProb μ + loopSuccProb μ = 1 := by
    have h := loopFailProb_add_loopSuccProb_eq μ
    simpa [hnone] using h
  have hf_lt : loopFailProb μ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 + loopSuccProb μ ≤ 1 := by
      calc 1 + loopSuccProb μ ≤ loopFailProb μ + loopSuccProb μ := add_le_add_left hge _
        _ = 1 := heq
    have hlt : (1 : ℝ≥0∞) < 1 + loopSuccProb μ := ENNReal.lt_add_right ENNReal.one_ne_top hs
    exact absurd h1 (not_le_of_gt hlt)
  rw [ENNReal.tsum_geometric (loopFailProb μ)]
  have hsub : 1 - loopFailProb μ = loopSuccProb μ := by
    rw [← heq, add_comm, ENNReal.add_sub_cancel_right (ne_top_of_lt hf_lt)]
  rw [hsub]
  exact ENNReal.inv_mul_cancel hs (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_add_self heq.le))

private theorem hasSum_option_of_le {α : Type*} (f : α → ℝ≥0∞) (h : (∑' a, f a) ≤ 1) :
    HasSum (fun x : Option α ↦ Option.elim x (1 - ∑' a, f a) f) 1 := by
  have hts : (∑' x : Option α, Option.elim x (1 - ∑' a, f a) f) = 1 := by
    rw [Cslib.Probability.tsum_option_eq]
    exact tsub_add_cancel_of_le h
  have hs := (CompleteLattice.summable
    (f := fun x : Option α ↦ Option.elim x (1 - ∑' a, f a) f)).hasSum
  rwa [hts] at hs

/-- Exact `PMF` semantics of a Las Vegas `repeatUntil` loop given one iteration's distribution. -/
noncomputable def repeatUntilDist {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) : PMF (Option (β × ℕ × ℕ)) :=
  ⟨fun x ↦ Option.elim x (1 - ∑' a : β × ℕ × ℕ, loopTermMass μ a.1 a.2.1 a.2.2)
      (fun a ↦ loopTermMass μ a.1 a.2.1 a.2.2),
   hasSum_option_of_le (fun a : β × ℕ × ℕ ↦ loopTermMass μ a.1 a.2.1 a.2.2)
     (tsum_loopTermMass_le_one μ)⟩

@[simp] theorem repeatUntilDist_none {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    repeatUntilDist μ none = 1 - ∑' a : β × ℕ × ℕ, loopTermMass μ a.1 a.2.1 a.2.2 := by
  rw [repeatUntilDist]
  rfl

@[simp] theorem repeatUntilDist_some {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    (b : β) (q t : ℕ) :
    repeatUntilDist μ (some (b, q, t)) = loopTermMass μ b q t := by
  rw [repeatUntilDist]
  rfl

theorem repeatUntilDist_none_eq_zero {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    (hnone : μ none = 0) (hs : loopSuccProb μ ≠ 0) :
    repeatUntilDist μ none = 0 := by
  simp [tsum_loopTermMass_eq_one μ hnone hs]

theorem loopSuccProb_eq_tsum {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) :
    loopSuccProb μ = ∑' b : β, ∑' q : ℕ, ∑' t : ℕ, μ (some ((b, true), q, t)) := rfl

theorem exists_true_of_loopTermMass_ne_zero {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    {b : β} {q t : ℕ} (hne : loopTermMass μ b q t ≠ 0) :
    ∃ q₀ t₀ : ℕ, some ((b, true), q₀, t₀) ∈ μ.support := by
  unfold loopTermMass at hne
  rw [ne_eq, tsum_eq_zero_iff] at hne
  push Not at hne
  rcases hne with ⟨m, hm⟩
  rw [ne_eq, Finset.sum_eq_zero_iff] at hm
  push Not at hm
  rcases hm with ⟨qa, _, hsum⟩
  rw [ne_eq, Finset.sum_eq_zero_iff] at hsum
  push Not at hsum
  rcases hsum with ⟨ta, _, hmul⟩
  exact ⟨q - qa, t - ta, (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul hmul)⟩

theorem loopTermMass_mul_eq {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) (b : β)
    (q t : ℕ) (c : ℝ≥0∞) :
    loopTermMass μ b q t * c =
      ∑' m : ℕ, (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
        loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)) * c := by
  rw [loopTermMass, ENNReal.tsum_mul_right]

/-- Operational distribution semantics of `RandProg`: outputs `some (result, queries, time)` on
termination and `none` on non-termination. -/
noncomputable def evalDist {α : Type} (O : α → α → CompResult) :
    {β : Type} → RandProg α β → PMF (Option (β × ℕ × ℕ))
  | _, .pure x => PMF.pure (some (x, 0, 0))
  | _, .cmp a b k =>
    PMF.map (Option.map fun (p : _ × ℕ × ℕ) ↦ (p.1, p.2.1 + 1, p.2.2 + 1)) (evalDist O (k (O a b)))
  | _, .tick k =>
    PMF.map (Option.map fun (p : _ × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1)) (evalDist O k)
  | _, .sample d k =>
    PMF.bind d fun r ↦
      PMF.map (Option.map fun (p : _ × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1)) (evalDist O (k r))
  | _, .repeatUntil body k =>
    PMF.bind (repeatUntilDist (evalDist O body)) fun res ↦
      match res with
      | none => PMF.pure none
      | some (b, q, t) =>
        PMF.map (Option.map fun (p : _ × ℕ × ℕ) ↦ (p.1, q + p.2.1, t + p.2.2)) (evalDist O (k b))

@[simp] theorem evalDist_pure {α β : Type} (O : α → α → CompResult) (x : β) :
    evalDist O (.pure x) = PMF.pure (some (x, 0, 0)) := by
  rw [evalDist]

@[simp] theorem evalDist_cmp {α β : Type} (O : α → α → CompResult) (a b : α)
    (k : CompResult → RandProg α β) :
    evalDist O (.cmp a b k) =
      PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1 + 1, p.2.2 + 1))
        (evalDist O (k (O a b))) := by
  rw [evalDist]

@[simp] theorem evalDist_tick {α β : Type} (O : α → α → CompResult) (k : RandProg α β) :
    evalDist O (.tick k) =
      PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1)) (evalDist O k) := by
  rw [evalDist]

@[simp] theorem evalDist_sample {α γ β : Type} (O : α → α → CompResult) (d : PMF γ)
    (k : γ → RandProg α β) :
    evalDist O (.sample d k) =
      PMF.bind d fun r ↦
        PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1)) (evalDist O (k r)) := by
  rw [evalDist]

@[simp] theorem evalDist_repeatUntil {α β γ : Type} (O : α → α → CompResult)
    (body : RandProg α (β × Bool)) (k : β → RandProg α γ) :
    evalDist O (.repeatUntil body k) =
      PMF.bind (repeatUntilDist (evalDist O body)) fun res ↦
        match res with
        | none => PMF.pure none
        | some (b, q, t) =>
          PMF.map (Option.map fun (p : γ × ℕ × ℕ) ↦ (p.1, q + p.2.1, t + p.2.2))
            (evalDist O (k b)) := by
  rw [evalDist]
  rfl

/-- Expected query count of a randomized program (infinite `⊤` if non-termination has positive
probability). -/
@[expose] noncomputable def expectedQueries {α β : Type} (O : α → α → CompResult)
    (p : RandProg α β) : ℝ≥0∞ :=
  ∑' x : Option (β × ℕ × ℕ), evalDist O p x *
    match x with
    | none => ⊤
    | some (_, q, _) => (q : ℝ≥0∞)

/-- Expected time cost of a randomized program (infinite `⊤` if non-termination has positive
probability). -/
@[expose] noncomputable def expectedTime {α β : Type} (O : α → α → CompResult)
    (p : RandProg α β) : ℝ≥0∞ :=
  ∑' x : Option (β × ℕ × ℕ), evalDist O p x *
    match x with
    | none => ⊤
    | some (_, _, t) => (t : ℝ≥0∞)

/-- If a `RandProg` has nonzero non-termination probability, its expected time is `⊤`. -/
theorem expectedTime_eq_top_of_none_ne_zero {α β : Type} (O : α → α → CompResult)
    (p : RandProg α β) (h : evalDist O p none ≠ 0) :
    expectedTime O p = ⊤ := by
  unfold expectedTime
  refine top_unique ?_
  have hle := le_tsum (f := fun res : Option (β × ℕ × ℕ) ↦
    evalDist O p res * match res with | none => ⊤ | some (_, _, t) => (t : ℝ≥0∞)) none
  exact le_trans (by simp [ENNReal.mul_top h]) hle

/-- Every terminating outcome of a `RandProg` satisfies `queries ≤ time`. -/
theorem queries_le_time_of_mem_support_evalDist {α : Type} (O : α → α → CompResult) :
    ∀ {β : Type} (p : RandProg α β) {b : β} {q t : ℕ},
      some (b, q, t) ∈ (evalDist O p).support → q ≤ t
  | _, .pure x, b, q, t, h => by
    simp only [evalDist_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact le_rfl
  | _, .cmp a b' k, res, q, t, h => by
    simp only [evalDist_cmp, PMF.mem_support_map_iff] at h
    rcases h with ⟨none | ⟨b₀, q₀, t₀⟩, hx, hEq⟩
    · simp at hEq
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨_, rfl, rfl⟩
      have ih := queries_le_time_of_mem_support_evalDist O (k (O a b')) hx; omega
  | _, .tick k, res, q, t, h => by
    simp only [evalDist_tick, PMF.mem_support_map_iff] at h
    rcases h with ⟨none | ⟨b₀, q₀, t₀⟩, hx, hEq⟩
    · simp at hEq
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨_, rfl, rfl⟩
      have ih := queries_le_time_of_mem_support_evalDist O k hx; omega
  | _, .sample d k, res, q, t, h => by
    simp only [evalDist_sample, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    rcases h with ⟨r, _, none | ⟨b₀, q₀, t₀⟩, hx, hEq⟩
    · simp at hEq
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨_, rfl, rfl⟩
      have ih := queries_le_time_of_mem_support_evalDist O (k r) hx; omega
  | _, .repeatUntil body k, res, q, t, h => by
    simp only [evalDist_repeatUntil, PMF.mem_support_bind_iff] at h
    rcases h with ⟨none | ⟨b, q₁, t₁⟩, hx, hy⟩
    · simp at hy
    · simp only [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨none | ⟨b₂, q₂, t₂⟩, hy, hEq⟩
      · simp at hEq
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, rfl, rfl⟩
        have ih2 := queries_le_time_of_mem_support_evalDist O (k b) hy
        have hqt1 : q₁ ≤ t₁ := by
          have hne : loopTermMass (evalDist O body) b q₁ t₁ ≠ 0 := by
            simpa [PMF.mem_support_iff, repeatUntilDist_some] using hx
          unfold loopTermMass at hne
          rw [ne_eq, tsum_eq_zero_iff] at hne; push Not at hne
          rcases hne with ⟨m, hm⟩
          rw [ne_eq, Finset.sum_eq_zero_iff] at hm; push Not at hm
          rcases hm with ⟨qa, hqa, hsum⟩
          rw [ne_eq, Finset.sum_eq_zero_iff] at hsum; push Not at hsum
          rcases hsum with ⟨ta, hta, hmul⟩
          have hs_le := queries_le_time_of_mem_support_evalDist O body (right_ne_zero_of_mul hmul)
          have hf_le : ∀ m qa ta, loopFailConv (evalDist O body) m qa ta ≠ 0 → qa ≤ ta := by
            intro m
            induction m with
            | zero =>
              intro qa ta h0; unfold loopFailConv at h0
              split_ifs at h0 <;> [omega; exact absurd rfl h0]
            | succ m ihm =>
              intro qa ta h1; unfold loopFailConv at h1
              rw [ne_eq, Finset.sum_eq_zero_iff] at h1; push Not at h1
              rcases h1 with ⟨q0, hq0, hs1⟩
              rw [ne_eq, Finset.sum_eq_zero_iff] at hs1; push Not at hs1
              rcases hs1 with ⟨t0, ht0, hmul1⟩
              have hle0 := ihm q0 t0 (left_ne_zero_of_mul hmul1)
              have hw1 : loopFailW (evalDist O body) (qa - q0) (ta - t0) ≠ 0 :=
                right_ne_zero_of_mul hmul1
              unfold loopFailW at hw1; rw [ne_eq, tsum_eq_zero_iff] at hw1; push Not at hw1
              rcases hw1 with ⟨b0, hb0⟩
              have hle2 := queries_le_time_of_mem_support_evalDist O body hb0
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq0)
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht0)
              omega
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqa)
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hta)
          have := hf_le m qa ta (left_ne_zero_of_mul hmul)
          omega
        omega

/-- Expected query complexity never exceeds expected time complexity (Section 3, L160). -/
theorem expectedQueries_le_expectedTime {α β : Type} (O : α → α → CompResult)
    (p : RandProg α β) : expectedQueries O p ≤ expectedTime O p := by
  refine tsum_le_tsum fun x ↦ ?_
  cases x with
  | none => exact le_rfl
  | some val =>
    rcases val with ⟨b, q, t⟩
    by_cases h0 : evalDist O p (some (b, q, t)) = 0
    · simp [h0]
    · have hle : q ≤ t := queries_le_time_of_mem_support_evalDist O p h0
      exact mul_le_mul_right (Nat.cast_le.mpr hle) _

/-- **Definition (sorting data structure), Section 2 (L139–L148)**: a compact representation
of a poset on `α` answering comparison queries in `O(1)` time without accessing the oracle. -/
@[ext]
structure CompDataStructure (α : Type*) where
  /-- Comparison query function answered directly from the constructed representation. -/
  query : α → α → CompResult

/-- A `CompDataStructure` is valid for a poset on `H ⊆ α` if it agrees with `compOracleFn` on
every pair `(u, v) ∈ H × H`. -/
@[expose] def CompDataStructure.ValidOn {α : Type*} [PartialOrder α] [DecidableLT α]
    (ds : CompDataStructure α) (H : Finset α) : Prop :=
  ∀ u ∈ H, ∀ v ∈ H, ds.query u v = compOracleFn u v

/-- A Las Vegas randomized query algorithm in the pure comparison-query model (for Section 7
lower bounds): a probability distribution over deterministic `FreeM (CompQuery α) β` programs. -/
abbrev LasVegasQueryAlg (α β : Type) := PMF (FreeM (CompQuery α) β)

/-- Expected query count of a `LasVegasQueryAlg` against an oracle `O`. -/
@[expose] noncomputable def LasVegasQueryAlg.expectedQueries {α β : Type}
    (O : α → α → CompResult) (alg : LasVegasQueryAlg α β) : ℝ≥0∞ :=
  ∑' p : FreeM (CompQuery α) β, alg p * (p.countQueries (CompQuery.oracleOf O) : ℝ≥0∞)

theorem LasVegasQueryAlg.expectedQueries_pure {α β : Type} (O : α → α → CompResult)
    (p : FreeM (CompQuery α) β) :
    LasVegasQueryAlg.expectedQueries O (PMF.pure p) =
      (p.countQueries (CompQuery.oracleOf O) : ℝ≥0∞) := by
  unfold LasVegasQueryAlg.expectedQueries
  rw [tsum_eq_single p]
  · simp [PMF.pure_apply]
  · intro q hq; simp [PMF.pure_apply, hq]

theorem LasVegasQueryAlg.le_expectedQueries_of_forall {α β : Type} (O : α → α → CompResult)
    (alg : LasVegasQueryAlg α β) (c : ℝ≥0∞)
    (h : ∀ p ∈ alg.support, c ≤ (p.countQueries (CompQuery.oracleOf O) : ℝ≥0∞)) :
    c ≤ alg.expectedQueries O := by
  unfold LasVegasQueryAlg.expectedQueries
  calc c = ∑' p, alg p * c := by rw [ENNReal.tsum_mul_right, alg.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun p ↦ by
      by_cases hp : alg p = 0
      · simp [hp]
      · exact mul_le_mul_right (h p ((PMF.mem_support_iff _ _).mpr hp)) _

theorem LasVegasQueryAlg.sum_expectedQueries {α β : Type} {κ : Type*} (s : Finset κ)
    (O : κ → α → α → CompResult) (alg : LasVegasQueryAlg α β) :
    (∑ i ∈ s, alg.expectedQueries (O i)) =
      ∑' p : FreeM (CompQuery α) β,
        alg p * ∑ i ∈ s, (p.countQueries (CompQuery.oracleOf (O i)) : ℝ≥0∞) := by
  classical
  unfold LasVegasQueryAlg.expectedQueries
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk, mul_add]
    rw [tsum_add, ih]

end Papers.arxiv_2205_15912
