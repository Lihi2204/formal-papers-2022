module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Results on the small quasi-kernel conjecture",
   arXiv:2207.12157, https://arxiv.org/abs/2207.12157, DOI:
   https://doi.org/10.1016/j.disc.2023.113435. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.QuasiKernelConjecture

/-!
# Shared Definitions, Gadgets, Composition, and Matching Setup (`arxiv-2207.12157`)

This module establishes the standing definitions, forbidden induced subdigraphs, digraph
composition, and bipartite matching setup from Sections 1–5 of Ai–Gerke–Gutin–Yeo–Zhou,
*Results on the small quasi-kernel conjecture* (`arXiv:2207.12157v1`), strictly inside
`namespace Papers.arxiv_2207_12157`:

1. **Standing quasi-kernel and digraph classes**: `IsSmallQuasiKernel`, `HasSmallQK`,
   `IsGoodQuasiKernel` (with sink-freeness of any digraph having a good quasi-kernel),
   `IsSemicomplete`, `IsOneWaySplitPartition`, and `IsOneWaySplit`.
2. **Forbidden induced subdigraph gadgets and `D^*`**: `dirClawFinFour` ($\vec{K}_{1,3}$),
   `dirAntiClawFinFour` ($\vec{K}_{3,1}$), `dirK41FinFive` ($\vec{K}_{4,1}$),
   `dirK41PlusFinFive` ($\vec{K}_{4,1}^+$), and `digraphDStarFinSix` ($D^*$), with embedding
   characterizations and anti-claw inclusions.
3. **Digraph composition**: `digraphComp` ($T[H_1,\dots,H_t]$) on `Σ i : ι, W i` with
   looplessness, sink-freeness, and weak connectivity preservation.
4. **Maximal directed matching setup and Section 2 observations**: `IsDirectedMatching`,
   `IsMaximalDirectedMatching`, `matchingTailSet`, `matchingHeadSet`, existence of maximal
   matchings on finite types, `openInNeighborSet_matchingHeadSet_eq`,
   `isQuasiKernel_induce_sdiff_matchingHeadCompl` (Observation 1),
   `isSinkFree_induce_sdiff_subset_matchingHeadCompl` (Observation 2),
   `not_adj_of_isMinimalQuasiKernel_mem_sdiff` (Observation 3), and
   `isQuasiKernel_union_twoStep_sdiff` (Observation 4).

## Main declarations

- `IsSmallQuasiKernel`, `HasSmallQK`, `IsGoodQuasiKernel`, `IsSemicomplete`,
  `IsOneWaySplitPartition`, `IsOneWaySplit`
- `dirClawFinFour`, `dirAntiClawFinFour`, `dirK41FinFive`, `dirK41PlusFinFive`,
  `digraphDStarFinSix`
- `digraphComp`
- `IsDirectedMatching`, `IsMaximalDirectedMatching`, `matchingTailSet`, `matchingHeadSet`,
  `exists_isMaximalDirectedMatching`, `openInNeighborSet_matchingHeadSet_eq`,
  `isQuasiKernel_induce_sdiff_matchingHeadCompl`,
  `isSinkFree_induce_sdiff_subset_matchingHeadCompl`,
  `not_adj_of_isMinimalQuasiKernel_mem_sdiff`, `isQuasiKernel_union_twoStep_sdiff`

## Source correspondence

- `main.tex` (`arXiv:2207.12157v1`):
  - Section 1 (`main.tex:44-113`): small quasi-kernel, $\vec{K}_{1,3}$ (Figure 1),
    $\vec{K}_{3,1}$ (Figure 2), good quasi-kernel, semicomplete digraph, one-way split digraph.
  - Section 2 (`main.tex:117-252`): matching setup (Figure 3), Observation 1,
    Observation 2 (`main.tex:175-177`), Observation 3,
    Observation 4, $\vec{K}_{4,1}$ (Figure 4), $\vec{K}_{4,1}^+$ (Figure 5).
  - Section 4 (`main.tex:361-403`): digraph composition $T[D_1,\dots,D_t]$ and $D^*$ (Figure 6).
-/

public section

open Finset Function

namespace Papers.arxiv_2207_12157

/-! ### 1. Standing Notions: Small Quasi-Kernels, Good Quasi-Kernels, Semicomplete, Split -/

section StandingDefs
variable {V : Type*}

/-- A quasi-kernel `Q` of `D` is small if `2 * Q.ncard ≤ Nat.card V` (equivalently
`|Q| ≤ |V(D)| / 2`). -/
@[expose] def IsSmallQuasiKernel (D : Digraph V) (Q : Set V) : Prop :=
  D.IsQuasiKernel Q ∧ 2 * Q.ncard ≤ Nat.card V

/-- Definitional unfolding of `IsSmallQuasiKernel`. -/
lemma isSmallQuasiKernel_def (D : Digraph V) (Q : Set V) :
    IsSmallQuasiKernel D Q = (D.IsQuasiKernel Q ∧ 2 * Q.ncard ≤ Nat.card V) := rfl

/-- Characterization of `IsSmallQuasiKernel`. -/
@[simp] theorem isSmallQuasiKernel_iff {D : Digraph V} {Q : Set V} :
    IsSmallQuasiKernel D Q ↔ D.IsQuasiKernel Q ∧ 2 * Q.ncard ≤ Nat.card V := .rfl

/-- Real-valued equivalence for `IsSmallQuasiKernel`. -/
theorem isSmallQuasiKernel_iff_real {D : Digraph V} {Q : Set V} :
    IsSmallQuasiKernel D Q ↔ D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  rw [isSmallQuasiKernel_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hr : (2 : ℝ) * (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hr : (2 : ℝ) * (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by linarith
    exact_mod_cast hr

/-- A digraph `D` has a small quasi-kernel if there exists a quasi-kernel `Q` of `D` with
`2 * Q.ncard ≤ Nat.card V`. -/
@[expose] def HasSmallQK (D : Digraph V) : Prop :=
  ∃ Q : Set V, IsSmallQuasiKernel D Q

/-- Definitional unfolding of `HasSmallQK`. -/
lemma hasSmallQK_def (D : Digraph V) :
    HasSmallQK D = ∃ Q : Set V, IsSmallQuasiKernel D Q := rfl

/-- Characterization of `HasSmallQK`. -/
theorem hasSmallQK_iff {D : Digraph V} :
    HasSmallQK D ↔ ∃ Q : Set V, D.IsQuasiKernel Q ∧ 2 * Q.ncard ≤ Nat.card V := .rfl

/-- On sink-free digraphs, `HasSmallQK D` is equivalent to `D.HasSmallQuasiKernel (1 / 2)`. -/
theorem hasSmallQK_iff_hasSmallQuasiKernel {D : Digraph V} (hD : D.IsSinkFree) :
    HasSmallQK D ↔ D.HasSmallQuasiKernel (1 / 2) := by
  rw [hasSmallQK_iff, Digraph.hasSmallQuasiKernel_iff]
  constructor
  · rintro ⟨Q, hQ, hcard⟩ _
    refine ⟨Q, hQ, ?_⟩
    have hr : (2 : ℝ) * (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hcard
    linarith
  · intro h
    obtain ⟨Q, hQ, hcard⟩ := h hD
    refine ⟨Q, hQ, ?_⟩
    have hr : (2 : ℝ) * (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by linarith
    exact_mod_cast hr

/-- A quasi-kernel `Q` of `D` is good if every `u ∈ Q` has an arc to a vertex in
`D.openInNeighborSet Q`. -/
@[expose] def IsGoodQuasiKernel (D : Digraph V) (Q : Set V) : Prop :=
  D.IsQuasiKernel Q ∧ ∀ u ∈ Q, ∃ v ∈ D.openInNeighborSet Q, D.Adj u v

/-- Definitional unfolding of `IsGoodQuasiKernel`. -/
lemma isGoodQuasiKernel_def (D : Digraph V) (Q : Set V) :
    IsGoodQuasiKernel D Q =
      (D.IsQuasiKernel Q ∧ ∀ u ∈ Q, ∃ v ∈ D.openInNeighborSet Q, D.Adj u v) := rfl

/-- Characterization of `IsGoodQuasiKernel`. -/
theorem isGoodQuasiKernel_iff {D : Digraph V} {Q : Set V} :
    IsGoodQuasiKernel D Q ↔
      D.IsQuasiKernel Q ∧ ∀ u ∈ Q, ∃ v ∈ D.openInNeighborSet Q, D.Adj u v := .rfl

/-- Every vertex in a good quasi-kernel `Q` has a two-step directed path returning to `Q`. -/
theorem isGoodQuasiKernel_iff_exists_adj_adj {D : Digraph V} {Q : Set V} :
    IsGoodQuasiKernel D Q ↔
      D.IsQuasiKernel Q ∧ ∀ u ∈ Q, ∃ v : V, D.Adj u v ∧ ∃ w ∈ Q, D.Adj v w := by
  rw [isGoodQuasiKernel_iff]
  refine and_congr_right fun hQ ↦ forall₂_congr fun u hu ↦ ?_
  constructor
  · rintro ⟨v, hv, huv⟩
    exact ⟨v, huv, (Digraph.mem_openInNeighborSet_iff.mp hv).2⟩
  · rintro ⟨v, huv, w, hw, hvw⟩
    refine ⟨v, Digraph.mem_openInNeighborSet_iff.mpr ⟨fun hvQ ↦ ?_, w, hw, hvw⟩, huv⟩
    exact hQ.isIndepSet hu hvQ huv

/-- Any digraph possessing a good quasi-kernel is sink-free. -/
theorem IsGoodQuasiKernel.isSinkFree {D : Digraph V} {Q : Set V}
    (hQ : IsGoodQuasiKernel D Q) : D.IsSinkFree := by
  rw [Digraph.isSinkFree_iff]
  intro u
  rcases (Digraph.isQuasiKernel_iff_forall.mp hQ.1).2 u with
    huQ | ⟨v, _, huv⟩ | ⟨w, huw, _, _, _⟩
  · obtain ⟨v, _, huv⟩ := (isGoodQuasiKernel_iff.mp hQ).2 u huQ
    exact ⟨v, huv⟩
  · exact ⟨v, huv⟩
  · exact ⟨w, huw⟩

/-- Isomorphisms preserve and reflect good quasi-kernels. -/
theorem Iso.isGoodQuasiKernel_image_iff {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {Q : Set V} :
    IsGoodQuasiKernel E (φ '' Q) ↔ IsGoodQuasiKernel D Q := by
  rw [isGoodQuasiKernel_iff, isGoodQuasiKernel_iff, φ.isQuasiKernel_image_iff,
    φ.openInNeighborSet_image]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu
    obtain ⟨w, ⟨v, hv, rfl⟩, huv⟩ := h (φ u) ⟨u, hu, rfl⟩
    exact ⟨v, hv, φ.map_rel_iff.mp huv⟩
  · rintro h _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, huv⟩ := h u hu
    exact ⟨φ v, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr huv⟩

/-- A loopless digraph `D` is semicomplete if every pair of distinct vertices is joined by at
least one arc. -/
@[expose] def IsSemicomplete (D : Digraph V) : Prop :=
  D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `IsSemicomplete`. -/
lemma isSemicomplete_def (D : Digraph V) :
    IsSemicomplete D = (D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u) := rfl

/-- Characterization of `IsSemicomplete`. -/
theorem isSemicomplete_iff {D : Digraph V} :
    IsSemicomplete D ↔ D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u := .rfl

/-- Every tournament is semicomplete. -/
theorem IsTournament.isSemicomplete {D : Digraph V} (hD : D.IsTournament) :
    IsSemicomplete D :=
  ⟨hD.isLoopless, fun _ _ hne ↦ hD.adj_or_adj hne⟩

/-- Induced subdigraphs of semicomplete digraphs are semicomplete. -/
theorem IsSemicomplete.induce {D : Digraph V} (hD : IsSemicomplete D) (S : Set V) :
    IsSemicomplete (D.induce S) := by
  refine ⟨hD.1.induce S, fun u v hne ↦ ?_⟩
  simp only [Digraph.induce_adj]
  exact hD.2 (fun heq ↦ hne (Subtype.ext heq))

/-- A partition `(X, Y)` of `V` is a one-way split partition for `D` if `X` and `Y` partition `V`,
`X` is independent, `D[Y]` is semicomplete, and no arc goes from `Y` to `X`. -/
@[expose] def IsOneWaySplitPartition (D : Digraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧ D.IsIndepSet X ∧ IsSemicomplete (D.induce Y) ∧
    ∀ ⦃y : V⦄, y ∈ Y → ∀ ⦃x : V⦄, x ∈ X → ¬ D.Adj y x

/-- Definitional unfolding of `IsOneWaySplitPartition`. -/
lemma isOneWaySplitPartition_def (D : Digraph V) (X Y : Set V) :
    IsOneWaySplitPartition D X Y =
      (Disjoint X Y ∧ X ∪ Y = Set.univ ∧ D.IsIndepSet X ∧ IsSemicomplete (D.induce Y) ∧
        ∀ ⦃y : V⦄, y ∈ Y → ∀ ⦃x : V⦄, x ∈ X → ¬ D.Adj y x) := rfl

/-- Characterization of `IsOneWaySplitPartition`. -/
theorem isOneWaySplitPartition_iff {D : Digraph V} {X Y : Set V} :
    IsOneWaySplitPartition D X Y ↔
      Disjoint X Y ∧ X ∪ Y = Set.univ ∧ D.IsIndepSet X ∧ IsSemicomplete (D.induce Y) ∧
        ∀ ⦃y : V⦄, y ∈ Y → ∀ ⦃x : V⦄, x ∈ X → ¬ D.Adj y x := .rfl

/-- Every vertex in `X` in a one-way split partition is a source. -/
theorem IsOneWaySplitPartition.isSource {D : Digraph V} {X Y : Set V}
    (h : IsOneWaySplitPartition D X Y) {x : V} (hx : x ∈ X) : D.IsSource x := by
  intro u hux
  have hu : u ∈ X ∪ Y := h.2.1 ▸ Set.mem_univ u
  rcases hu with huX | huY
  · exact h.2.2.1 huX hx hux
  · exact h.2.2.2.2 huY hx hux

/-- Every digraph admitting a one-way split partition is loopless. -/
theorem IsOneWaySplitPartition.isLoopless {D : Digraph V} {X Y : Set V}
    (h : IsOneWaySplitPartition D X Y) : D.IsLoopless := by
  intro v hvv
  have hv : v ∈ X ∪ Y := h.2.1 ▸ Set.mem_univ v
  rcases hv with hvX | hvY
  · exact h.2.2.1 hvX hvX hvv
  · exact h.2.2.2.1.1 ⟨v, hvY⟩ (Digraph.induce_adj.mpr hvv)

/-- A digraph `D` is a one-way split digraph if its vertex set admits a one-way split partition
`(X, Y)`. -/
@[expose] def IsOneWaySplit (D : Digraph V) : Prop :=
  ∃ X Y : Set V, IsOneWaySplitPartition D X Y

/-- Definitional unfolding of `IsOneWaySplit`. -/
lemma isOneWaySplit_def (D : Digraph V) :
    IsOneWaySplit D = ∃ X Y : Set V, IsOneWaySplitPartition D X Y := rfl

/-- Every one-way split digraph is loopless. -/
theorem IsOneWaySplit.isLoopless {D : Digraph V} (h : IsOneWaySplit D) : D.IsLoopless :=
  let ⟨_, _, hp⟩ := h; hp.isLoopless

end StandingDefs

/-! ### 2. Forbidden Induced Subdigraph Gadgets and `D^*` -/

section Gadgets

/-- Directed claw $\vec{K}_{1,3}$ on `Fin 4` with center `0` and outgoing arcs to `1, 2, 3`. -/
@[expose] def dirClawFinFour : Digraph (Fin 4) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)

lemma dirClawFinFour_def :
    dirClawFinFour = ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)⟩ := rfl

@[simp] theorem dirClawFinFour_adj (u v : Fin 4) :
    dirClawFinFour.Adj u v ↔ u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3) := .rfl

instance instDecidableRelDirClawFinFourAdj : DecidableRel dirClawFinFour.Adj :=
  fun u v ↦ decidable_of_iff _ (dirClawFinFour_adj u v).symm

theorem isLoopless_dirClawFinFour : dirClawFinFour.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- Directed anti-claw $\vec{K}_{3,1}$ on `Fin 4` with sink `0` and incoming arcs from `1, 2, 3`. -/
@[expose] def dirAntiClawFinFour : Digraph (Fin 4) where
  Adj u v := (u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0

lemma dirAntiClawFinFour_def :
    dirAntiClawFinFour = ⟨fun u v ↦ (u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0⟩ := rfl

@[simp] theorem dirAntiClawFinFour_adj (u v : Fin 4) :
    dirAntiClawFinFour.Adj u v ↔ (u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0 := .rfl

instance instDecidableRelDirAntiClawFinFourAdj : DecidableRel dirAntiClawFinFour.Adj :=
  fun u v ↦ decidable_of_iff _ (dirAntiClawFinFour_adj u v).symm

theorem isLoopless_dirAntiClawFinFour : dirAntiClawFinFour.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- A digraph `D` contains an induced directed anti-claw $\vec{K}_{3,1}$ if and only if there is
a vertex `u` with three distinct in-neighbors `v₁, v₂, v₃` forming an independent set with no arcs
from `u` back to `{v₁, v₂, v₃}`. -/
theorem nonempty_embedding_dirAntiClawFinFour_iff {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) :
    Nonempty (dirAntiClawFinFour.Embedding D) ↔
      ∃ u v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        D.Adj v₁ u ∧ D.Adj v₂ u ∧ D.Adj v₃ u ∧
        ¬ D.Adj u v₁ ∧ ¬ D.Adj u v₂ ∧ ¬ D.Adj u v₃ ∧
        D.IsIndepSet {v₁, v₂, v₃} := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e 0, e 1, e 2, e 3,
      fun h ↦ absurd (e.inj' h) (by decide),
      fun h ↦ absurd (e.inj' h) (by decide),
      fun h ↦ absurd (e.inj' h) (by decide),
      e.map_rel_iff.mpr (by simp), e.map_rel_iff.mpr (by simp), e.map_rel_iff.mpr (by simp),
      fun h ↦ by simpa using e.map_rel_iff.mp h,
      fun h ↦ by simpa using e.map_rel_iff.mp h,
      fun h ↦ by simpa using e.map_rel_iff.mp h,
      fun x hx y hy hxy ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simpa using e.map_rel_iff.mp hxy
  · rintro ⟨u, v₁, v₂, v₃, h12, h13, h23, h1u, h2u, h3u, hu1, hu2, hu3, hind⟩
    have h01 : u ≠ v₁ := fun h ↦ hu1 (h ▸ h1u)
    have h02 : u ≠ v₂ := fun h ↦ hu2 (h ▸ h2u)
    have h03 : u ≠ v₃ := fun h ↦ hu3 (h ▸ h3u)
    let f : Fin 4 → V := fun i ↦ match i with
      | 0 => u
      | 1 => v₁
      | 2 => v₂
      | 3 => v₃
    have hinj : Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
    refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact iff_of_false (hD u) (by decide)
    · exact iff_of_false hu1 (by decide)
    · exact iff_of_false hu2 (by decide)
    · exact iff_of_false hu3 (by decide)
    · exact iff_of_true h1u (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_true h2u (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_true h3u (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)
    · exact iff_of_false (hind (by simp) (by simp)) (by decide)

/-- Directed $\vec{K}_{4,1}$ on `Fin 5`: sink `0` with four independent incoming arcs from
`1, 2, 3, 4`. -/
@[expose] def dirK41FinFive : Digraph (Fin 5) where
  Adj u v := u ≠ 0 ∧ v = 0

lemma dirK41FinFive_def :
    dirK41FinFive = ⟨fun u v ↦ u ≠ 0 ∧ v = 0⟩ := rfl

@[simp] theorem dirK41FinFive_adj (u v : Fin 5) :
    dirK41FinFive.Adj u v ↔ u ≠ 0 ∧ v = 0 := .rfl

instance instDecidableRelDirK41FinFiveAdj : DecidableRel dirK41FinFive.Adj :=
  fun u v ↦ decidable_of_iff _ (dirK41FinFive_adj u v).symm

theorem isLoopless_dirK41FinFive : dirK41FinFive.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- Directed $\vec{K}_{4,1}^+$ on `Fin 5`: $\vec{K}_{4,1}$ plus the single arc `3 → 4`. -/
@[expose] def dirK41PlusFinFive : Digraph (Fin 5) where
  Adj u v := (u ≠ 0 ∧ v = 0) ∨ (u = 3 ∧ v = 4)

lemma dirK41PlusFinFive_def :
    dirK41PlusFinFive = ⟨fun u v ↦ (u ≠ 0 ∧ v = 0) ∨ (u = 3 ∧ v = 4)⟩ := rfl

@[simp] theorem dirK41PlusFinFive_adj (u v : Fin 5) :
    dirK41PlusFinFive.Adj u v ↔ (u ≠ 0 ∧ v = 0) ∨ (u = 3 ∧ v = 4) := .rfl

instance instDecidableRelDirK41PlusFinFiveAdj : DecidableRel dirK41PlusFinFive.Adj :=
  fun u v ↦ decidable_of_iff _ (dirK41PlusFinFive_adj u v).symm

theorem isLoopless_dirK41PlusFinFive : dirK41PlusFinFive.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- Every digraph containing an induced $\vec{K}_{4,1}$ contains an induced anti-claw
$\vec{K}_{3,1}$. -/
theorem nonempty_embedding_dirAntiClawFinFour_of_dirK41FinFive {V : Type*} {D : Digraph V}
    (h : Nonempty (dirK41FinFive.Embedding D)) :
    Nonempty (dirAntiClawFinFour.Embedding D) := by
  obtain ⟨e⟩ := h
  let fFun : Fin 4 → Fin 5 := fun i ↦ match i with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  let f : Fin 4 ↪ Fin 5 := ⟨fFun, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fFun]⟩
  refine ⟨⟨f.trans e.toEmbedding, fun {i j} ↦ ?_⟩⟩
  change D.Adj (e (f i)) (e (f j)) ↔ dirAntiClawFinFour.Adj i j
  rw [e.map_rel_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Every digraph containing an induced $\vec{K}_{4,1}^+$ contains an induced anti-claw
$\vec{K}_{3,1}$. -/
theorem nonempty_embedding_dirAntiClawFinFour_of_dirK41PlusFinFive {V : Type*} {D : Digraph V}
    (h : Nonempty (dirK41PlusFinFive.Embedding D)) :
    Nonempty (dirAntiClawFinFour.Embedding D) := by
  obtain ⟨e⟩ := h
  let fFun : Fin 4 → Fin 5 := fun i ↦ match i with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  let f : Fin 4 ↪ Fin 5 := ⟨fFun, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fFun]⟩
  refine ⟨⟨f.trans e.toEmbedding, fun {i j} ↦ ?_⟩⟩
  change D.Adj (e (f i)) (e (f j)) ↔ dirAntiClawFinFour.Adj i j
  rw [e.map_rel_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Helper producing an induced $\vec{K}_{4,1}$ or $\vec{K}_{4,1}^+$ when a vertex `u` has four
distinct in-neighbors `v₁, v₂, v₃, v₄` with `{v₁, v₂, v₃}` independent and only `v₃ → v₄`
potentially present among the four in-neighbors. -/
theorem exists_embedding_dirK41_or_dirK41Plus {V : Type*} {D : Digraph V}
    {u v₁ v₂ v₃ v₄ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (h1u : D.Adj v₁ u) (h2u : D.Adj v₂ u) (h3u : D.Adj v₃ u) (h4u : D.Adj v₄ u)
    (hu1 : ¬ D.Adj u v₁) (hu2 : ¬ D.Adj u v₂) (hu3 : ¬ D.Adj u v₃) (hu4 : ¬ D.Adj u v₄)
    (hind : D.IsIndepSet {v₁, v₂, v₃})
    (h41 : ¬ D.Adj v₄ v₁) (h42 : ¬ D.Adj v₄ v₂) (h43 : ¬ D.Adj v₄ v₃)
    (h14a : ¬ D.Adj v₁ v₄) (h24a : ¬ D.Adj v₂ v₄) (h44 : ¬ D.Adj v₄ v₄)
    (huu : ¬ D.Adj u u) :
    Nonempty (dirK41FinFive.Embedding D) ∨ Nonempty (dirK41PlusFinFive.Embedding D) := by
  have h01 : u ≠ v₁ := fun h ↦ hu1 (h ▸ h1u)
  have h02 : u ≠ v₂ := fun h ↦ hu2 (h ▸ h2u)
  have h03 : u ≠ v₃ := fun h ↦ hu3 (h ▸ h3u)
  have h04 : u ≠ v₄ := fun h ↦ hu4 (h ▸ h4u)
  let f : Fin 5 → V := fun i ↦ match i with
    | 0 => u
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | 4 => v₄
  have hinj : Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hn11 : ¬ D.Adj v₁ v₁ := hind (by simp) (by simp)
  have hn12 : ¬ D.Adj v₁ v₂ := hind (by simp) (by simp)
  have hn13 : ¬ D.Adj v₁ v₃ := hind (by simp) (by simp)
  have hn21 : ¬ D.Adj v₂ v₁ := hind (by simp) (by simp)
  have hn22 : ¬ D.Adj v₂ v₂ := hind (by simp) (by simp)
  have hn23 : ¬ D.Adj v₂ v₃ := hind (by simp) (by simp)
  have hn31 : ¬ D.Adj v₃ v₁ := hind (by simp) (by simp)
  have hn32 : ¬ D.Adj v₃ v₂ := hind (by simp) (by simp)
  have hn33 : ¬ D.Adj v₃ v₃ := hind (by simp) (by simp)
  by_cases h34a : D.Adj v₃ v₄
  · refine .inr ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact iff_of_false huu (by decide)
    · exact iff_of_false hu1 (by decide)
    · exact iff_of_false hu2 (by decide)
    · exact iff_of_false hu3 (by decide)
    · exact iff_of_false hu4 (by decide)
    · exact iff_of_true h1u (by decide)
    · exact iff_of_false hn11 (by decide)
    · exact iff_of_false hn12 (by decide)
    · exact iff_of_false hn13 (by decide)
    · exact iff_of_false h14a (by decide)
    · exact iff_of_true h2u (by decide)
    · exact iff_of_false hn21 (by decide)
    · exact iff_of_false hn22 (by decide)
    · exact iff_of_false hn23 (by decide)
    · exact iff_of_false h24a (by decide)
    · exact iff_of_true h3u (by decide)
    · exact iff_of_false hn31 (by decide)
    · exact iff_of_false hn32 (by decide)
    · exact iff_of_false hn33 (by decide)
    · exact iff_of_true h34a (by decide)
    · exact iff_of_true h4u (by decide)
    · exact iff_of_false h41 (by decide)
    · exact iff_of_false h42 (by decide)
    · exact iff_of_false h43 (by decide)
    · exact iff_of_false h44 (by decide)
  · refine .inl ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact iff_of_false huu (by decide)
    · exact iff_of_false hu1 (by decide)
    · exact iff_of_false hu2 (by decide)
    · exact iff_of_false hu3 (by decide)
    · exact iff_of_false hu4 (by decide)
    · exact iff_of_true h1u (by decide)
    · exact iff_of_false hn11 (by decide)
    · exact iff_of_false hn12 (by decide)
    · exact iff_of_false hn13 (by decide)
    · exact iff_of_false h14a (by decide)
    · exact iff_of_true h2u (by decide)
    · exact iff_of_false hn21 (by decide)
    · exact iff_of_false hn22 (by decide)
    · exact iff_of_false hn23 (by decide)
    · exact iff_of_false h24a (by decide)
    · exact iff_of_true h3u (by decide)
    · exact iff_of_false hn31 (by decide)
    · exact iff_of_false hn32 (by decide)
    · exact iff_of_false hn33 (by decide)
    · exact iff_of_false h34a (by decide)
    · exact iff_of_true h4u (by decide)
    · exact iff_of_false h41 (by decide)
    · exact iff_of_false h42 (by decide)
    · exact iff_of_false h43 (by decide)
    · exact iff_of_false h44 (by decide)

/-- The 6-vertex digraph $D^*$ (zero-indexed `0..5` matching `1..6` in Figure `fig:D`): top cycle
`2 → 0 → 1 → 2`, bottom cycle `5 → 3 → 4 → 5`, and cross arcs `2 → 4`, `5 → 1`, `1 → 4`. -/
@[expose] def digraphDStarFinSix : Digraph (Fin 6) where
  Adj u v :=
    (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
    (u = 2 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 4)

lemma digraphDStarFinSix_def :
    digraphDStarFinSix =
      ⟨fun u v ↦
        (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
        (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
        (u = 2 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 4)⟩ := rfl

@[simp] theorem digraphDStarFinSix_adj (u v : Fin 6) :
    digraphDStarFinSix.Adj u v ↔
      (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
      (u = 2 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := .rfl

instance instDecidableRelDigraphDStarFinSixAdj : DecidableRel digraphDStarFinSix.Adj :=
  fun u v ↦ decidable_of_iff _ (digraphDStarFinSix_adj u v).symm

theorem isLoopless_digraphDStarFinSix : digraphDStarFinSix.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

end Gadgets

/-! ### 3. Digraph Composition `T[H₁, …, H_m]` -/

section Composition

/-- The digraph composition `T[H]` substituting each vertex `i : ι` of `T` with the digraph
`H i` on `W i`, with vertex type `Σ i : ι, W i`. -/
@[expose] def digraphComp {ι : Type*} {W : ι → Type*}
    (T : Digraph ι) (H : ∀ i : ι, Digraph (W i)) : Digraph (Σ i : ι, W i) where
  Adj p q := (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ T.Adj p.1 q.1)

lemma digraphComp_def {ι : Type*} {W : ι → Type*}
    (T : Digraph ι) (H : ∀ i : ι, Digraph (W i)) :
    digraphComp T H =
      ⟨fun p q ↦ (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨
        (p.1 ≠ q.1 ∧ T.Adj p.1 q.1)⟩ := rfl

@[simp] theorem digraphComp_adj_same {ι : Type*} {W : ι → Type*}
    (T : Digraph ι) (H : ∀ i : ι, Digraph (W i)) (i : ι) (x y : W i) :
    (digraphComp T H).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).Adj x y := by
  simp [digraphComp_def]

@[simp] theorem digraphComp_adj_ne {ι : Type*} {W : ι → Type*}
    (T : Digraph ι) (H : ∀ i : ι, Digraph (W i)) {i j : ι} (hne : i ≠ j) (x : W i) (y : W j) :
    (digraphComp T H).Adj ⟨i, x⟩ ⟨j, y⟩ ↔ T.Adj i j := by
  simp [digraphComp_def, hne]

theorem digraphComp_adj_iff {ι : Type*} {W : ι → Type*}
    {T : Digraph ι} {H : ∀ i : ι, Digraph (W i)} {p q : Σ i : ι, W i} :
    (digraphComp T H).Adj p q ↔
      (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ T.Adj p.1 q.1) := .rfl

/-- Composition of loopless digraphs is loopless. -/
theorem isLoopless_digraphComp {ι : Type*} {W : ι → Type*}
    {T : Digraph ι} {H : ∀ i : ι, Digraph (W i)} (hH : ∀ i, (H i).IsLoopless) :
    (digraphComp T H).IsLoopless := by
  rintro ⟨i, x⟩ h
  rw [digraphComp_adj_same] at h
  exact hH i x h

/-- If `T` is loopless and sink-free and each `W i` is nonempty, then `T[H]` is sink-free. -/
theorem isSinkFree_digraphComp {ι : Type*} {W : ι → Type*}
    {T : Digraph ι} (hT_loop : T.IsLoopless) (hT_sf : T.IsSinkFree)
    (H : ∀ i : ι, Digraph (W i)) [∀ i, Nonempty (W i)] :
    (digraphComp T H).IsSinkFree := by
  rw [Digraph.isSinkFree_iff]
  rintro ⟨i, _⟩
  obtain ⟨j, hij⟩ := (Digraph.isSinkFree_iff.mp hT_sf) i
  have hne : i ≠ j := hT_loop.ne_of_adj hij
  exact ⟨⟨j, Classical.arbitrary (W j)⟩, (digraphComp_adj_ne T H hne _ _).mpr hij⟩

/-- If `T` is weakly connected on a nontrivial vertex type `ι` and each `W i` is nonempty, then
the composition `T[H]` is weakly connected. -/
theorem connected_digraphComp {ι : Type*} [Nontrivial ι] {W : ι → Type*}
    {T : Digraph ι} (hT : T.toSimpleGraphInclusive.Connected)
    (H : ∀ i : ι, Digraph (W i)) [∀ i, Nonempty (W i)] :
    (digraphComp T H).toSimpleGraphInclusive.Connected := by
  let G := (digraphComp T H).toSimpleGraphInclusive
  have step_adj : ∀ {i j : ι} (x : W i) (y : W j),
      T.toSimpleGraphInclusive.Adj i j → G.Adj ⟨i, x⟩ ⟨j, y⟩ := by
    intro i j x y hij
    rcases hij with ⟨hne, hTij | hTji⟩
    · refine ⟨by simp [hne], .inl ((digraphComp_adj_ne T H hne x y).mpr hTij)⟩
    · refine ⟨by simp [hne], .inr ((digraphComp_adj_ne T H hne.symm y x).mpr hTji)⟩
  have reach_of_walk : ∀ {i j : ι} (w : T.toSimpleGraphInclusive.Walk i j)
      (x : W i) (y : W j), G.Reachable ⟨i, x⟩ ⟨j, y⟩ := by
    intro i j w
    induction w with
    | nil =>
      intro x y
      rename_i a
      obtain ⟨k, hka⟩ := exists_ne a
      obtain ⟨w'⟩ := hT.preconnected a k
      cases w' with
      | nil => exact (hka rfl).elim
      | @cons _ b _ hab _ =>
        let z := Classical.arbitrary (W b)
        exact (step_adj x z hab).reachable.trans (step_adj y z hab).reachable.symm
    | @cons a b c hab wbc ih =>
      intro x y
      exact (step_adj x (Classical.arbitrary (W b)) hab).reachable.trans
        (ih (Classical.arbitrary (W b)) y)
  have hnonempty : Nonempty (Σ i : ι, W i) :=
    ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  refine @SimpleGraph.Connected.mk _ G (fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_) hnonempty
  obtain ⟨w⟩ := hT.preconnected i j
  exact reach_of_walk w x y

end Composition

/-! ### 4. Maximal Directed Matchings and Section 2 Observations -/

section MatchingAndObservations
variable {V : Type*}

/-- A set `M` of ordered pairs is a directed matching from `U` to `W` in `D` if every `(u, w) ∈ M`
is a directed arc from `u ∈ U` to `w ∈ W` and no two distinct arcs share a tail or a head. -/
@[expose] def IsDirectedMatching (D : Digraph V) (U W : Set V) (M : Set (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2) ∧
    (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)

lemma isDirectedMatching_def (D : Digraph V) (U W : Set V) (M : Set (V × V)) :
    IsDirectedMatching D U W M =
      ((∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ W ∧ D.Adj p.1 p.2) ∧
        (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)) := rfl

/-- Inclusion-maximal directed matching from `U` to `W`. -/
@[expose] def IsMaximalDirectedMatching (D : Digraph V) (U W : Set V) (M : Set (V × V)) : Prop :=
  Maximal (IsDirectedMatching D U W) M

/-- The set `M₂ ⊆ U` of tail vertices covered by a matching `M`. -/
@[expose] def matchingTailSet (M : Set (V × V)) : Set V := Prod.fst '' M

/-- The set `M₁ ⊆ W` of head vertices covered by a matching `M`. -/
@[expose] def matchingHeadSet (M : Set (V × V)) : Set V := Prod.snd '' M

@[simp] theorem mem_matchingTailSet_iff {M : Set (V × V)} {u : V} :
    u ∈ matchingTailSet M ↔ ∃ w : V, (u, w) ∈ M := by
  simp only [matchingTailSet, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]

@[simp] theorem mem_matchingHeadSet_iff {M : Set (V × V)} {w : V} :
    w ∈ matchingHeadSet M ↔ ∃ u : V, (u, w) ∈ M := by
  simp only [matchingHeadSet, Set.mem_image, Prod.exists, exists_eq_right]

theorem matchingTailSet_subset {D : Digraph V} {U W : Set V} {M : Set (V × V)}
    (hM : IsDirectedMatching D U W M) : matchingTailSet M ⊆ U := by
  rintro u hu
  obtain ⟨w, hw⟩ := mem_matchingTailSet_iff.mp hu
  exact (hM.1 (u, w) hw).1

theorem matchingHeadSet_subset {D : Digraph V} {U W : Set V} {M : Set (V × V)}
    (hM : IsDirectedMatching D U W M) : matchingHeadSet M ⊆ W := by
  rintro w hw
  obtain ⟨u, hu⟩ := mem_matchingHeadSet_iff.mp hw
  exact (hM.1 (u, w) hu).2.1

theorem IsDirectedMatching.ncard_tail_eq {D : Digraph V} {U W : Set V}
    {M : Set (V × V)} (hM : IsDirectedMatching D U W M) :
    (matchingTailSet M).ncard = M.ncard := by
  refine Set.InjOn.ncard_image fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  by_contra hne
  exact (hM.2 p₁ hp₁ p₂ hp₂ hne).1 heq

theorem IsDirectedMatching.ncard_head_eq {D : Digraph V} {U W : Set V}
    {M : Set (V × V)} (hM : IsDirectedMatching D U W M) :
    (matchingHeadSet M).ncard = M.ncard := by
  refine Set.InjOn.ncard_image fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  by_contra hne
  exact (hM.2 p₁ hp₁ p₂ hp₂ hne).2 heq

theorem IsDirectedMatching.ncard_head_eq_tail {D : Digraph V} {U W : Set V}
    {M : Set (V × V)} (hM : IsDirectedMatching D U W M) :
    (matchingHeadSet M).ncard = (matchingTailSet M).ncard :=
  hM.ncard_head_eq.trans hM.ncard_tail_eq.symm

theorem IsDirectedMatching.isDirectedMatching_insert {D : Digraph V} {U W : Set V}
    {M : Set (V × V)} (hM : IsDirectedMatching D U W M) {u w : V}
    (huU : u ∈ U) (hwW : w ∈ W) (huw : D.Adj u w)
    (huM : u ∉ matchingTailSet M) (hwM : w ∉ matchingHeadSet M) :
    IsDirectedMatching D U W (insert (u, w) M) := by
  refine ⟨?_, ?_⟩
  · rintro p (rfl | hp)
    · exact ⟨huU, hwW, huw⟩
    · exact hM.1 p hp
  · rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) hne
    · exact (hne rfl).elim
    · refine ⟨fun h ↦ huM (mem_matchingTailSet_iff.mpr ⟨p₂.2,
          (Prod.ext h.symm rfl : p₂ = (u, p₂.2)) ▸ hp₂⟩),
        fun h ↦ hwM (mem_matchingHeadSet_iff.mpr ⟨p₂.1,
          (Prod.ext rfl h.symm : p₂ = (p₂.1, w)) ▸ hp₂⟩)⟩
    · refine ⟨fun h ↦ huM (mem_matchingTailSet_iff.mpr ⟨p₁.2,
          (Prod.ext h rfl : p₁ = (u, p₁.2)) ▸ hp₁⟩),
        fun h ↦ hwM (mem_matchingHeadSet_iff.mpr ⟨p₁.1,
          (Prod.ext rfl h : p₁ = (p₁.1, w)) ▸ hp₁⟩)⟩
    · exact hM.2 p₁ hp₁ p₂ hp₂ hne

/-- Every finite digraph has a maximal directed matching from `U` to `W`. -/
theorem exists_isMaximalDirectedMatching [Finite V] (D : Digraph V) (U W : Set V) :
    ∃ M : Set (V × V), IsMaximalDirectedMatching D U W M := by
  cases nonempty_fintype V
  classical
  let S : Finset (Finset (V × V)) := Finset.univ.filter fun F ↦ IsDirectedMatching D U W F
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [isDirectedMatching_def]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image S Finset.card hS
  rw [Finset.mem_filter] at hF
  refine ⟨F, hF.2, fun M' hM' hsub ↦ ?_⟩
  obtain ⟨F', hF'⟩ := M'.toFinite.exists_finset_coe
  have hF'S : F' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hM'⟩
  have hle : F'.card ≤ F.card := hmax F' hF'S
  have hsubF : F ⊆ F' := by
    rw [← Finset.coe_subset, hF']; exact hsub
  have heq : F = F' := Finset.eq_of_subset_of_card_le hsubF hle
  rw [← hF', ← heq]

/-- In a maximal directed matching from `U` to `W`, no uncovered tail in `U` has an arc to an
uncovered head in `W`. -/
theorem IsMaximalDirectedMatching.not_adj_sdiff {D : Digraph V} {U W : Set V} {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D U W M) {u w : V}
    (huU : u ∈ U) (huM : u ∉ matchingTailSet M)
    (hwW : w ∈ W) (hwM : w ∉ matchingHeadSet M) : ¬ D.Adj u w := by
  intro huw
  have hins := hM.prop.isDirectedMatching_insert huU hwW huw huM hwM
  have hsub := hM.le_of_ge hins (Set.subset_insert (u, w) M)
  exact huM (mem_matchingTailSet_iff.mpr ⟨w, hsub (Set.mem_insert (u, w) M)⟩)

/-- Maximality of `M` implies `N⁻(M₁) = N⁻(Q)` (`main.tex:171`). -/
theorem openInNeighborSet_matchingHeadSet_eq {D : Digraph V} {Q : Set V} {M : Set (V × V)}
    (hQ_ind : D.IsIndepSet Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M) :
    D.openInNeighborSet (matchingHeadSet M) = D.openInNeighborSet Q := by
  have hM₁ : matchingHeadSet M ⊆ Q := matchingHeadSet_subset hM.prop
  ext u
  rw [Digraph.mem_openInNeighborSet_iff, Digraph.mem_openInNeighborSet_iff]
  constructor
  · rintro ⟨_, m, hm, hum⟩
    have hmQ : m ∈ Q := hM₁ hm
    exact ⟨fun huQ ↦ hQ_ind huQ hmQ hum, m, hmQ, hum⟩
  · rintro ⟨huQ, q, hqQ, huq⟩
    refine ⟨fun huM ↦ huQ (hM₁ huM), ?_⟩
    by_cases hqM : q ∈ matchingHeadSet M
    · exact ⟨q, hqM, huq⟩
    · have huN : u ∈ D.openInNeighborSet Q :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨huQ, q, hqQ, huq⟩
      by_cases huM₂ : u ∈ matchingTailSet M
      · obtain ⟨m, hum⟩ := mem_matchingTailSet_iff.mp huM₂
        exact ⟨m, mem_matchingHeadSet_iff.mpr ⟨u, hum⟩, (hM.prop.1 (u, m) hum).2.2⟩
      · exact (hM.not_adj_sdiff huN huM₂ hqQ hqM huq).elim

/-- **Observation 1 (`obs0`, `main.tex:172`)**: if `Q` is a quasi-kernel of `D` and `M` is a
maximal matching from `N⁻(Q)` to `Q` with head set `M₁` and `A = Q \ M₁`, then `M₁` is a
quasi-kernel of `D[V(D) \ A]`. -/
theorem isQuasiKernel_induce_sdiff_matchingHeadCompl {D : Digraph V} {Q : Set V}
    {M : Set (V × V)} (hQ : D.IsQuasiKernel Q)
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M) :
    (D.induce (Q \ matchingHeadSet M)ᶜ).IsQuasiKernel
      (Subtype.val ⁻¹' matchingHeadSet M) := by
  set M₁ := matchingHeadSet M
  set A := Q \ M₁
  have hM₁Q : M₁ ⊆ Q := matchingHeadSet_subset hM.prop
  have hN_eq : D.openInNeighborSet M₁ = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  rw [Digraph.isQuasiKernel_iff_forall]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    exact hQ.isIndepSet (hM₁Q hx) (hM₁Q hy) (Digraph.induce_adj.mp hxy)
  · rintro ⟨u, huAc⟩
    have hu_not_A : u ∉ A := huAc
    rcases (Digraph.isQuasiKernel_iff_forall.mp hQ).2 u with
      huQ | ⟨q, hqQ, huq⟩ | ⟨w, huw, q, hqQ, hwq⟩
    · have huM : u ∈ M₁ := by
        by_contra huM
        exact hu_not_A ⟨huQ, huM⟩
      exact .inl huM
    · have huN : u ∈ D.openInNeighborSet Q :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨fun huQ ↦ hQ.isIndepSet huQ hqQ huq, q, hqQ, huq⟩
      rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
      obtain ⟨_, m, hm, hum⟩ := huN
      have hmAc : m ∈ Aᶜ := fun hmA ↦ hmA.2 hm
      exact .inr (.inl ⟨⟨m, hmAc⟩, hm, Digraph.induce_adj.mpr hum⟩)
    · by_cases hwQ : w ∈ Q
      · have hwN : u ∈ D.openInNeighborSet Q :=
          Digraph.mem_openInNeighborSet_iff.mpr
            ⟨fun huQ ↦ hQ.isIndepSet huQ hwQ huw, w, hwQ, huw⟩
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hwN
        obtain ⟨_, m, hm, hum⟩ := hwN
        have hmAc : m ∈ Aᶜ := fun hmA ↦ hmA.2 hm
        exact .inr (.inl ⟨⟨m, hmAc⟩, hm, Digraph.induce_adj.mpr hum⟩)
      · have hwN : w ∈ D.openInNeighborSet Q :=
          Digraph.mem_openInNeighborSet_iff.mpr ⟨hwQ, q, hqQ, hwq⟩
        have hwAc : w ∈ Aᶜ := fun hwA ↦ hwQ hwA.1
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hwN
        obtain ⟨_, m, hm, hwm⟩ := hwN
        have hmAc : m ∈ Aᶜ := fun hmA ↦ hmA.2 hm
        exact .inr (.inr ⟨⟨w, hwAc⟩, Digraph.induce_adj.mpr huw, ⟨m, hmAc⟩, hm,
          Digraph.induce_adj.mpr hwm⟩)

/-- **Observation 2 (`main.tex:175-177`)**: if `Q` is a quasi-kernel of a sink-free digraph `D`,
`M` is a maximal matching from `N⁻(Q)` to `Q` with `A = Q \ M₁`, and `S ⊆ A`, then `D - S` is
sink-free. -/
theorem isSinkFree_induce_sdiff_subset_matchingHeadCompl {D : Digraph V}
    (hD_sf : D.IsSinkFree) {Q : Set V} (hQ : D.IsQuasiKernel Q) {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {S : Set V} (hS : S ⊆ Q \ matchingHeadSet M) :
    (D.induce Sᶜ).IsSinkFree := by
  have hN_eq : D.openInNeighborSet (matchingHeadSet M) = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isIndepSet hM
  rw [Digraph.isSinkFree_iff]
  rintro ⟨u, huSc⟩
  obtain ⟨v, huv⟩ := (Digraph.isSinkFree_iff.mp hD_sf) u
  by_cases hvS : v ∈ S
  · have hvQ : v ∈ Q := (hS hvS).1
    have huN : u ∈ D.openInNeighborSet Q :=
      Digraph.mem_openInNeighborSet_iff.mpr ⟨fun huQ ↦ hQ.isIndepSet huQ hvQ huv, v, hvQ, huv⟩
    rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
    obtain ⟨_, m, hm, hum⟩ := huN
    have hmSc : m ∈ Sᶜ := fun hmS ↦ (hS hmS).2 hm
    exact ⟨⟨m, hmSc⟩, Digraph.induce_adj.mpr hum⟩
  · exact ⟨⟨v, hvS⟩, Digraph.induce_adj.mpr huv⟩

/-- **Observation 3 (`obs1`, `main.tex:180`)**: if `Q` is a minimal quasi-kernel of `D` and `M`
is a maximal matching from `N⁻(Q)` to `Q`, then there is no arc from `A = Q \ M₁` to `N⁻(Q)`. -/
theorem not_adj_of_isMinimalQuasiKernel_mem_sdiff {D : Digraph V} {Q : Set V}
    (hQ : D.IsMinimalQuasiKernel Q) {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M)
    {a n : V} (ha : a ∈ Q \ matchingHeadSet M) (hn : n ∈ D.openInNeighborSet Q) :
    ¬ D.Adj a n := by
  have hN_eq : D.openInNeighborSet (matchingHeadSet M) = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.isQuasiKernel.isIndepSet hM
  have hM₁ : matchingHeadSet M ⊆ Q := matchingHeadSet_subset hM.prop
  refine hQ.not_adj_openInNeighborSet_of_covered ha.1 (fun x hx ↦ ?_) hn
  rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hx
  obtain ⟨_, m, hm, hxm⟩ := hx
  exact ⟨m, ⟨hM₁ hm, fun heq ↦ ha.2 (heq ▸ hm)⟩, hxm⟩

/-- **Observation 4 (`obs:N2`, `main.tex:199-202`, Jacob–Meyniel)**: if `Q` is a quasi-kernel of
`D` and `Qtilde` is a quasi-kernel of `D[N⁻⁻(Q)]`, then `(Q ∪ Qtilde) \ N⁻(Qtilde)` is a
quasi-kernel of `D`. -/
theorem isQuasiKernel_union_twoStep_sdiff {D : Digraph V} {Q : Set V} (hQ : D.IsQuasiKernel Q)
    {Qtilde : Set (D.twoStepInNeighborSet Q)}
    (hQt : (D.induce (D.twoStepInNeighborSet Q)).IsQuasiKernel Qtilde) :
    D.IsQuasiKernel
      ((Q ∪ Subtype.val '' Qtilde) \ D.openInNeighborSet (Subtype.val '' Qtilde)) := by
  set Qt : Set V := Subtype.val '' Qtilde
  have hQt_sub : Qt ⊆ D.twoStepInNeighborSet Q := by
    rintro _ ⟨⟨q, hq⟩, _, rfl⟩; exact hq
  have hQt_ind : D.IsIndepSet Qt := Digraph.IsIndepSet.induce_iff.mp hQt.isIndepSet
  have hno_Qt_Q : ∀ q ∈ Qt, ∀ x ∈ Q, ¬ D.Adj q x := by
    intro q hq x hx hqx
    have hqN2 := hQt_sub hq
    rw [Digraph.mem_twoStepInNeighborSet_iff] at hqN2
    exact hqN2.1 (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨x, hx, hqx⟩))
  have hdisj_Q_Qt : Disjoint Q Qt := by
    rw [Set.disjoint_left]
    intro x hxQ hxQt
    have hxN2 := hQt_sub hxQt
    rw [Digraph.mem_twoStepInNeighborSet_iff] at hxN2
    exact hxN2.1 (Digraph.subset_closedInNeighborSet D Q hxQ)
  have hQt_sub_Q' : Qt ⊆ (Q ∪ Qt) \ D.openInNeighborSet Qt := by
    intro q hq
    refine ⟨.inr hq, fun hN ↦ (Digraph.disjoint_openInNeighborSet D Qt).notMem_of_mem_left hq hN⟩
  rw [Digraph.isQuasiKernel_iff_forall]
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro x ⟨hxU, hxN⟩ y ⟨hyU, hyN⟩ hxy
    rcases hxU with hxQ | hxQt <;> rcases hyU with hyQ | hyQt
    · exact hQ.isIndepSet hxQ hyQ hxy
    · exact hxN (Digraph.mem_openInNeighborSet_iff.mpr
        ⟨fun hxQt ↦ (Set.disjoint_left.mp hdisj_Q_Qt) hxQ hxQt, y, hyQt, hxy⟩)
    · exact hno_Qt_Q x hxQt y hyQ hxy
    · exact hQt_ind hxQt hyQt hxy
  · rcases (Digraph.isQuasiKernel_iff_forall.mp hQ).2 u with
      huQ | ⟨q, hqQ, huq⟩ | ⟨w, huw, q, hqQ, hwq⟩
    · by_cases huN : u ∈ D.openInNeighborSet Qt
      · obtain ⟨_, t, ht, hut⟩ := Digraph.mem_openInNeighborSet_iff.mp huN
        exact .inr (.inl ⟨t, hQt_sub_Q' ht, hut⟩)
      · exact .inl ⟨.inl huQ, huN⟩
    · by_cases hqN : q ∈ D.openInNeighborSet Qt
      · obtain ⟨_, t, ht, hqt⟩ := Digraph.mem_openInNeighborSet_iff.mp hqN
        exact .inr (.inr ⟨q, huq, t, hQt_sub_Q' ht, hqt⟩)
      · exact .inr (.inl ⟨q, ⟨.inl hqQ, hqN⟩, huq⟩)
    · by_cases huN : u ∈ D.closedInNeighborSet Q
      · rcases Digraph.mem_closedInNeighborSet_iff.mp huN with huQ | ⟨q', hq'Q, huq'⟩
        · by_cases huN' : u ∈ D.openInNeighborSet Qt
          · obtain ⟨_, t, ht, hut⟩ := Digraph.mem_openInNeighborSet_iff.mp huN'
            exact .inr (.inl ⟨t, hQt_sub_Q' ht, hut⟩)
          · exact .inl ⟨.inl huQ, huN'⟩
        · by_cases hq'N : q' ∈ D.openInNeighborSet Qt
          · obtain ⟨_, t, ht, hq't⟩ := Digraph.mem_openInNeighborSet_iff.mp hq'N
            exact .inr (.inr ⟨q', huq', t, hQt_sub_Q' ht, hq't⟩)
          · exact .inr (.inl ⟨q', ⟨.inl hq'Q, hq'N⟩, huq'⟩)
      · have huN2 : u ∈ D.twoStepInNeighborSet Q := by
          rw [Digraph.mem_twoStepInNeighborSet_iff]
          refine ⟨huN, w, Digraph.mem_openInNeighborSet_iff.mpr
            ⟨fun hwQ ↦ huN (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨w, hwQ, huw⟩)),
              q, hqQ, hwq⟩, huw⟩
        have hmem := Digraph.subtype_val_mem_closedTwoStepInNeighborSet_of_induce
          (hQt.mem_closedTwoStepInNeighborSet ⟨u, huN2⟩)
        rw [Digraph.mem_closedTwoStepInNeighborSet_iff] at hmem
        rcases hmem with ht | ⟨t, ht, hut⟩ | ⟨z, huz, t, ht, hzt⟩
        · exact .inl (hQt_sub_Q' ht)
        · exact .inr (.inl ⟨t, hQt_sub_Q' ht, hut⟩)
        · exact .inr (.inr ⟨z, huz, t, hQt_sub_Q' ht, hzt⟩)

end MatchingAndObservations

end Papers.arxiv_2207_12157
