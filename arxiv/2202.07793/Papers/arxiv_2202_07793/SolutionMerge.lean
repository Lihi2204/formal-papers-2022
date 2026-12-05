module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07793.TriangulationPMC

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Section 3 Non-Crossing Potential Maximal Cliques and Solution Merging (`arXiv:2202.07793`)

This module formalizes the non-crossing PMC decomposition and solution-merging theorems from
Section 3 of Hisao Tamaki, *Heuristic computation of exact treewidth* (`arXiv:2202.07793`,
`main.tex:440-509`):

## Main definitions

* `NonCrossingPMCs`: two potential maximal cliques `X` and `Y` of `G` do not cross (`Y ⊆ N_G[C]`
  for a connected component `C` of `G \ X`, `main.tex:462-465, 494-497`).

## Main results

* `NonCrossingPMCs.symm` and `existsUnique_component_of_nonCrossingPMCs`: for distinct
  non-crossing PMCs `X` and `Y`, there exist unique separating components `C` of `G \ X` with
  `Y ⊆ N_G[C]` and `D` of `G \ Y` with `X ⊆ N_G[D]` (`main.tex:462-465`).
* `maximalClique_torso_merge_pmc_or_minSep`: for `U = N_G[C] ∩ N_G[D]` and any minimal
  triangulation `Hhat` of `torso G U`, every maximal clique of `Hhat` is either a potential
  maximal clique of `G` or a minimal separator of `G` (`main.tex:476-478`).
* `exists_merged_treeDecomposition_of_triangulations` and `treewidthWRT_merge_le`: merging
  solutions via `Hhat` produces a tree-decomposition of width at most
  `max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth` using bags from `H_X`, `H_Y`, and PMC
  maximal cliques of `Hhat`, and enlarging the bag family cannot increase `tw_Π(G)`
  (`main.tex:478-486`).
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

section SolutionMerge

variable {V : Type*}

private lemma mem_closedNeighborSet_iff_union {G : SimpleGraph V} {U : Set V} {v : V} :
    v ∈ closedNeighborSet G U ↔ v ∈ U ∨ v ∈ openNeighborSet G U := by
  rw [mem_closedNeighborSet_iff, mem_openNeighborSet_iff]
  tauto

/-- Two potential maximal cliques `X` and `Y` of `G` do not cross if `Y ⊆ N_G[C]` for some
connected component `C` of `G \ X` (Section 3, `main.tex:462-465, 494-497`). -/
def NonCrossingPMCs (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ C : Set V, IsComponentOf G Xᶜ C ∧ Y ⊆ closedNeighborSet G C

/-- Characterization of `NonCrossingPMCs`. -/
theorem nonCrossingPMCs_iff {G : SimpleGraph V} {X Y : Set V} :
    NonCrossingPMCs G X Y ↔ ∃ C : Set V, IsComponentOf G Xᶜ C ∧ Y ⊆ closedNeighborSet G C :=
  Iff.rfl

/-- Symmetry of `NonCrossingPMCs` when `X` is a potential maximal clique of a finite graph `G`
(Section 3, `main.tex:462-465`). -/
theorem NonCrossingPMCs.symm [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hX : IsPotentialMaximalClique G X) (hnc : NonCrossingPMCs G X Y) : NonCrossingPMCs G Y X := by
  obtain ⟨C, hC, hYsub⟩ := hnc
  have hSX_ssub : openNeighborSet G C ⊂ X := (hX.isMinimalSep_openNeighborSet hC).1
  obtain ⟨x₀, hx₀X, hx₀S⟩ := Set.exists_of_ssubset hSX_ssub
  have hx₀Y : x₀ ∉ Y := fun hx₀Y ↦ by
    rcases mem_closedNeighborSet_iff_union.mp (hYsub hx₀Y) with hx₀C | hx₀N
    · exact hC.subset hx₀C hx₀X
    · exact hx₀S hx₀N
  let D := componentOf G Yᶜ x₀ hx₀Y
  have hD := isComponentOf_componentOf G Yᶜ hx₀Y
  refine ⟨D, hD, fun b hbX ↦ ?_⟩
  classical
  by_cases hbx₀ : b = x₀
  · exact subset_closedNeighborSet G D (hbx₀ ▸ self_mem_componentOf G Yᶜ hx₀Y)
  · rcases hX.cliquish hx₀X hbX (Ne.symm hbx₀) with hadj | ⟨B, hB, hx₀B, hbB⟩
    · by_cases hbY : b ∈ Y
      · exact openNeighborSet_subset_closedNeighborSet G D <| mem_openNeighborSet_iff.mpr
          ⟨fun hbD ↦ hD.subset hbD hbY, x₀, self_mem_componentOf G Yᶜ hx₀Y, hadj⟩
      · refine subset_closedNeighborSet G D (hD.walk_mem (.cons hadj .nil)
          (self_mem_componentOf G Yᶜ hx₀Y) fun w hw ↦ ?_)
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl <;> assumption
    · have hBneC : B ≠ C := fun heq ↦ hx₀S (heq ▸ hx₀B)
      have hdisjBC : Disjoint B C := (hB.eq_or_disjoint hC).resolve_left hBneC
      have hBsubY : B ⊆ Yᶜ := fun z hzB hzY ↦ by
        rcases mem_closedNeighborSet_iff_union.mp (hYsub hzY) with hzC | hzN
        · exact Set.disjoint_left.mp hdisjBC hzB hzC
        · exact hB.subset hzB (hC.openNeighborSet_subset hzN)
      obtain ⟨_, z₁, hz₁B, hz₁x₀⟩ := mem_openNeighborSet_iff.mp hx₀B
      obtain ⟨_, z₂, hz₂B, hz₂b⟩ := mem_openNeighborSet_iff.mp hbB
      have hz₁D : z₁ ∈ D :=
        hD.walk_mem (.cons hz₁x₀.symm .nil) (self_mem_componentOf G Yᶜ hx₀Y) fun w hw ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          rcases hw with rfl | rfl
          · exact hx₀Y
          · exact hBsubY hz₁B
      have hBsubD : B ⊆ D := hD.subset_of_connected hB.connected hBsubY ⟨z₁, hz₁D, hz₁B⟩
      by_cases hbY : b ∈ Y
      · exact openNeighborSet_subset_closedNeighborSet G D <| mem_openNeighborSet_iff.mpr
          ⟨fun hbD ↦ hD.subset hbD hbY, z₂, hBsubD hz₂B, hz₂b⟩
      · refine subset_closedNeighborSet G D
          (hD.walk_mem (.cons hz₂b .nil) (hBsubD hz₂B) fun w hw ↦ ?_)
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact hBsubY hz₂B
        · exact hbY

/-- Existence and uniqueness of the separating components `C` of `G \ X` and `D` of `G \ Y` for
distinct non-crossing potential maximal cliques `X` and `Y` (Section 3, `main.tex:462-465`). -/
theorem existsUnique_component_of_nonCrossingPMCs [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hX : IsPotentialMaximalClique G X) (hY : IsPotentialMaximalClique G Y) (hne : X ≠ Y)
    (hnc : NonCrossingPMCs G X Y) :
    (∃! C : Set V, IsComponentOf G Xᶜ C ∧ Y ⊆ closedNeighborSet G C) ∧
      (∃! D : Set V, IsComponentOf G Yᶜ D ∧ X ⊆ closedNeighborSet G D) := by
  have huniq : ∀ {A B : Set V}, IsPotentialMaximalClique G A → IsPotentialMaximalClique G B →
      A ≠ B → NonCrossingPMCs G A B →
      ∃! C : Set V, IsComponentOf G Aᶜ C ∧ B ⊆ closedNeighborSet G C := by
    intro A B hA hB hAB ⟨C, hC, hBsub⟩
    refine ⟨C, ⟨hC, hBsub⟩, fun C' ⟨hC', hBsub'⟩ ↦ ?_⟩
    have hnotSub : ¬ B ⊆ A := fun hsub ↦ hAB (hB.eq_of_subset hA hsub).symm
    obtain ⟨b, hbB, hbA⟩ := Set.not_subset.mp hnotSub
    have hbC : b ∈ C := (mem_closedNeighborSet_iff_union.mp (hBsub hbB)).resolve_right
      fun hN ↦ hbA (hC.openNeighborSet_subset hN)
    have hbC' : b ∈ C' := (mem_closedNeighborSet_iff_union.mp (hBsub' hbB)).resolve_right
      fun hN ↦ hbA (hC'.openNeighborSet_subset hN)
    exact hC'.eq_of_mem hC hbC' hbC
  exact ⟨huniq hX hY hne hnc, huniq hY hX hne.symm (hnc.symm hX)⟩

/-- Helper lemma: given distinct PMCs `X, Y`, their separating components `C, D`, and
`U = N_G[C] ∩ N_G[D]`, the open neighborhood `N_G(C)` arises as `N_G(B)` for a connected component
`B` of `G \ U` lying inside `D ∩ (Cᶜ \ N_G(C))`. -/
private lemma exists_component_compl_merge_openNeighborSet [Finite V] {G : SimpleGraph V}
    {X Y C D : Set V}
    (hX : IsPotentialMaximalClique G X) (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D) :
    ∃ B : Set V, IsComponentOf G (closedNeighborSet G C ∩ closedNeighborSet G D)ᶜ B ∧
      B ⊆ D ∧ B ⊆ Cᶜ \ openNeighborSet G C ∧ openNeighborSet G B = openNeighborSet G C := by
  let U : Set V := closedNeighborSet G C ∩ closedNeighborSet G D
  let SX : Set V := openNeighborSet G C
  let SY : Set V := openNeighborSet G D
  have hSX_U : SX ⊆ U := fun s hs ↦
    ⟨openNeighborSet_subset_closedNeighborSet G C hs, hXsub (hC.openNeighborSet_subset hs)⟩
  have hSY_U : SY ⊆ U := fun s hs ↦
    ⟨hYsub (hD.openNeighborSet_subset hs), openNeighborSet_subset_closedNeighborSet G D hs⟩
  obtain ⟨x₀, hx₀X, hx₀S⟩ := Set.exists_of_ssubset (hX.isMinimalSep_openNeighborSet hC).1
  have hx₀NC : x₀ ∉ closedNeighborSet G C := fun hx₀NC ↦ by
    rcases mem_closedNeighborSet_iff_union.mp hx₀NC with hx₀C | hx₀N
    · exact hC.subset hx₀C hx₀X
    · exact hx₀S hx₀N
  have hx₀U : x₀ ∉ U := fun h ↦ hx₀NC h.1
  have hx₀D : x₀ ∈ D := (mem_closedNeighborSet_iff_union.mp (hXsub hx₀X)).resolve_right fun hSY ↦
    hx₀NC (hYsub (hD.openNeighborSet_subset hSY))
  let B := componentOf G Uᶜ x₀ hx₀U
  have hB := isComponentOf_componentOf G Uᶜ hx₀U
  have hBsubD : B ⊆ D := by
    intro v hv
    obtain ⟨p⟩ := hB.connected.preconnected ⟨x₀, self_mem_componentOf G Uᶜ hx₀U⟩ ⟨v, hv⟩
    have hstay : ∀ {a b : B} (q : (G.induce B).Walk a b), a.1 ∈ D → b.1 ∈ D := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons u w _ huw _ ih =>
        apply ih
        by_contra hwD
        exact hB.subset w.2 (hSY_U (mem_openNeighborSet_iff.mpr ⟨hwD, u.1, ha, huw⟩))
    exact hstay p hx₀D
  have hBsub : B ⊆ Cᶜ \ SX := by
    intro v hv
    obtain ⟨p⟩ := hB.connected.preconnected ⟨x₀, self_mem_componentOf G Uᶜ hx₀U⟩ ⟨v, hv⟩
    have hstay : ∀ {a b : B} (q : (G.induce B).Walk a b),
        a.1 ∉ closedNeighborSet G C → b.1 ∉ closedNeighborSet G C := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons u w _ huw _ ih =>
        apply ih
        intro hw
        rcases mem_closedNeighborSet_iff_union.mp hw with hwC | hwS
        · exact ha (openNeighborSet_subset_closedNeighborSet G C <| mem_openNeighborSet_iff.mpr
            ⟨fun huC ↦ ha (subset_closedNeighborSet G C huC), w.1, hwC, huw.symm⟩)
        · exact hB.subset w.2 (hSX_U hwS)
    have hvNC : v ∉ closedNeighborSet G C := hstay p hx₀NC
    exact ⟨fun hvC ↦ hvNC (subset_closedNeighborSet G C hvC),
      fun hvS ↦ hvNC (openNeighborSet_subset_closedNeighborSet G C hvS)⟩
  have hNB_sub : openNeighborSet G B ⊆ SX := by
    intro w hw
    obtain ⟨hwB, z, hzB, hzw⟩ := mem_openNeighborSet_iff.mp hw
    have hwU : w ∈ U := hB.openNeighborSet_subset hw
    rcases mem_closedNeighborSet_iff_union.mp hwU.1 with hwC | hwS
    · exact ((hBsub hzB).2 (mem_openNeighborSet_iff.mpr
        ⟨(hBsub hzB).1, w, hwC, hzw.symm⟩)).elim
    · exact hwS
  have hSX_sub : SX ⊆ openNeighborSet G B := by
    intro s hsS
    have hsX : s ∈ X := hC.openNeighborSet_subset hsS
    have hsB : s ∉ B := fun hsB ↦ hB.subset hsB (hSX_U hsS)
    have hx₀s : x₀ ≠ s := fun heq ↦ hx₀S (heq ▸ hsS)
    rcases hX.cliquish hx₀X hsX hx₀s with hadj | ⟨B', hB', hx₀B', hsB'⟩
    · exact mem_openNeighborSet_iff.mpr ⟨hsB, x₀, self_mem_componentOf G Uᶜ hx₀U, hadj⟩
    · have hB'neC : B' ≠ C := fun heq ↦ hx₀S (heq ▸ hx₀B')
      have hdisj : Disjoint B' C := (hB'.eq_or_disjoint hC).resolve_left hB'neC
      have hB'subU : B' ⊆ Uᶜ := fun z hzB' hzU ↦ by
        rcases mem_closedNeighborSet_iff_union.mp hzU.1 with hzC | hzS
        · exact Set.disjoint_left.mp hdisj hzB' hzC
        · exact hB'.subset hzB' (hC.openNeighborSet_subset hzS)
      obtain ⟨_, z₁, hz₁B', hz₁x₀⟩ := mem_openNeighborSet_iff.mp hx₀B'
      obtain ⟨_, z₂, hz₂B', hz₂s⟩ := mem_openNeighborSet_iff.mp hsB'
      have hz₁B : z₁ ∈ B :=
        hB.walk_mem (.cons hz₁x₀.symm .nil) (self_mem_componentOf G Uᶜ hx₀U) fun w hw ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          rcases hw with rfl | rfl
          · exact hx₀U
          · exact hB'subU hz₁B'
      have hB'subB : B' ⊆ B := hB.subset_of_connected hB'.connected hB'subU ⟨z₁, hz₁B, hz₁B'⟩
      exact mem_openNeighborSet_iff.mpr ⟨hsB, z₂, hB'subB hz₂B', hz₂s⟩
  exact ⟨B, hB, hBsubD, hBsub, Set.Subset.antisymm hNB_sub hSX_sub⟩

/-- Helper lemma: every connected component `B` of `G \ (N_G[C] ∩ N_G[D])` has open neighborhood
contained in `N_G(C)` or in `N_G(D)`. -/
private lemma openNeighborSet_component_compl_merge_subset {G : SimpleGraph V}
    {X Y C D B : Set V}
    (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D)
    (hB : IsComponentOf G (closedNeighborSet G C ∩ closedNeighborSet G D)ᶜ B) :
    openNeighborSet G B ⊆ openNeighborSet G C ∨ openNeighborSet G B ⊆ openNeighborSet G D := by
  classical
  let U : Set V := closedNeighborSet G C ∩ closedNeighborSet G D
  have hSX_U : openNeighborSet G C ⊆ U := fun s hs ↦
    ⟨openNeighborSet_subset_closedNeighborSet G C hs, hXsub (hC.openNeighborSet_subset hs)⟩
  have hSY_U : openNeighborSet G D ⊆ U := fun s hs ↦
    ⟨hYsub (hD.openNeighborSet_subset hs), openNeighborSet_subset_closedNeighborSet G D hs⟩
  obtain ⟨b, hbB⟩ := hB.nonempty
  have hbU : b ∉ U := hB.subset hbB
  by_cases hbNC : b ∉ closedNeighborSet G C
  · left
    have hBsub : ∀ v ∈ B, v ∉ closedNeighborSet G C := by
      intro v hvB
      obtain ⟨p⟩ := hB.connected.preconnected ⟨b, hbB⟩ ⟨v, hvB⟩
      have hwalk : ∀ {a c : B} (q : (G.induce B).Walk a c),
          a.1 ∉ closedNeighborSet G C → c.1 ∉ closedNeighborSet G C := by
        intro a c q ha
        induction q with
        | nil => exact ha
        | @cons u w _ huw _ ih =>
          apply ih
          intro hw
          rcases mem_closedNeighborSet_iff_union.mp hw with hwC | hwS
          · exact ha (openNeighborSet_subset_closedNeighborSet G C <| mem_openNeighborSet_iff.mpr
              ⟨fun huC ↦ ha (subset_closedNeighborSet G C huC), w.1, hwC, huw.symm⟩)
          · exact hB.subset w.2 (hSX_U hwS)
      exact hwalk p hbNC
    intro w hw
    obtain ⟨_, z, hzB, hzw⟩ := mem_openNeighborSet_iff.mp hw
    have hwU : w ∈ U := hB.openNeighborSet_subset hw
    rcases mem_closedNeighborSet_iff_union.mp hwU.1 with hwC | hwS
    · exact (hBsub z hzB (openNeighborSet_subset_closedNeighborSet G C <|
        mem_openNeighborSet_iff.mpr
          ⟨fun hzC ↦ hBsub z hzB (subset_closedNeighborSet G C hzC), w, hwC, hzw.symm⟩)).elim
    · exact hwS
  · right
    have hbND : b ∉ closedNeighborSet G D := fun hbND ↦ hbU ⟨not_not.mp hbNC, hbND⟩
    have hBsub : ∀ v ∈ B, v ∉ closedNeighborSet G D := by
      intro v hvB
      obtain ⟨p⟩ := hB.connected.preconnected ⟨b, hbB⟩ ⟨v, hvB⟩
      have hwalk : ∀ {a c : B} (q : (G.induce B).Walk a c),
          a.1 ∉ closedNeighborSet G D → c.1 ∉ closedNeighborSet G D := by
        intro a c q ha
        induction q with
        | nil => exact ha
        | @cons u w _ huw _ ih =>
          apply ih
          intro hw
          rcases mem_closedNeighborSet_iff_union.mp hw with hwD | hwS
          · exact ha (openNeighborSet_subset_closedNeighborSet G D <| mem_openNeighborSet_iff.mpr
              ⟨fun huD ↦ ha (subset_closedNeighborSet G D huD), w.1, hwD, huw.symm⟩)
          · exact hB.subset w.2 (hSY_U hwS)
      exact hwalk p hbND
    intro w hw
    obtain ⟨_, z, hzB, hzw⟩ := mem_openNeighborSet_iff.mp hw
    have hwU : w ∈ U := hB.openNeighborSet_subset hw
    rcases mem_closedNeighborSet_iff_union.mp hwU.2 with hwD | hwS
    · exact (hBsub z hzB (openNeighborSet_subset_closedNeighborSet G D <|
        mem_openNeighborSet_iff.mpr
          ⟨fun hzD ↦ hBsub z hzB (subset_closedNeighborSet G D hzD), w, hwD, hzw.symm⟩)).elim
    · exact hwS

/-- Construction of the merged chordal supergraph `M₀` gluing `H_X[Cᶜ]`, `Ĥ`, and
`H_Y[N_G[C] ∩ Dᶜ]` along the cliques `N_G(C)` and `N_G(D)`. -/
private theorem exists_merge_chordal_supergraph [Finite V] {G H_X H_Y : SimpleGraph V}
    {X Y C D : Set V}
    (hHX : IsMinimalTriangulation G H_X) (hXmax : Maximal H_X.IsClique X)
    (hHY : IsMinimalTriangulation G H_Y) (hYmax : Maximal H_Y.IsClique Y)
    (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D)
    {Hhat : SimpleGraph (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hHhat : IsMinimalTriangulation
      (torso G (closedNeighborSet G C ∩ closedNeighborSet G D)) Hhat) :
    ∃ M₀ : SimpleGraph V,
      IsTriangulation G M₀ ∧
      M₀.induce (closedNeighborSet G C ∩ closedNeighborSet G D) = Hhat ∧
      M₀.treewidth ≤ max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth ∧
      M₀.IsClique X ∧ M₀.IsClique Y ∧
      (∀ K : Set V, Maximal M₀.IsClique K →
        Maximal H_X.IsClique K ∨ Maximal H_Y.IsClique K ∨
          ∃ K' : Set (closedNeighborSet G C ∩ closedNeighborSet G D : Set V),
            Maximal Hhat.IsClique K' ∧ Subtype.val '' K' = K) ∧
      (∀ u ∈ Cᶜ \ openNeighborSet G C, ∀ v ∈ closedNeighborSet G C \ openNeighborSet G C,
        ¬ M₀.Adj u v) ∧
      (∀ u ∈ (closedNeighborSet G C ∩ Dᶜ) \ openNeighborSet G D,
        ∀ v ∈ (closedNeighborSet G C ∩ closedNeighborSet G D) \ openNeighborSet G D,
        ¬ M₀.Adj u v) ∧
      (∀ u ∈ (closedNeighborSet G C ∩ Dᶜ) \ openNeighborSet G D,
        ∀ v ∈ Cᶜ \ openNeighborSet G C, ¬ M₀.Adj u v) := by
  classical
  have hX : IsPotentialMaximalClique G X := isPotentialMaximalClique_iff.mpr ⟨H_X, hHX, hXmax⟩
  have hY : IsPotentialMaximalClique G Y := isPotentialMaximalClique_iff.mpr ⟨H_Y, hHY, hYmax⟩
  let NC : Set V := closedNeighborSet G C
  let ND : Set V := closedNeighborSet G D
  let U : Set V := NC ∩ ND
  let SX : Set V := openNeighborSet G C
  let SY : Set V := openNeighborSet G D
  let R : Set V := NC ∩ Dᶜ
  have hSX_U : SX ⊆ U := fun s hs ↦
    ⟨openNeighborSet_subset_closedNeighborSet G C hs, hXsub (hC.openNeighborSet_subset hs)⟩
  have hSY_U : SY ⊆ U := fun s hs ↦
    ⟨hYsub (hD.openNeighborSet_subset hs), openNeighborSet_subset_closedNeighborSet G D hs⟩
  have hSX_cl_H : (torso G U).IsClique (Subtype.val ⁻¹' SX) := by
    obtain ⟨BX, hBX, -, -, hNBX⟩ :=
      exists_component_compl_merge_openNeighborSet hX hC hD hYsub hXsub
    simpa [hNBX] using isClique_preimage_openNeighborSet_torso hBX
  have hSY_cl_H : (torso G U).IsClique (Subtype.val ⁻¹' SY) := by
    obtain ⟨BY, hBY, -, -, hNBY⟩ :=
      exists_component_compl_merge_openNeighborSet hY hD hC hXsub hYsub
    have hBY' : IsComponentOf G Uᶜ BY := by rwa [Set.inter_comm] at hBY
    simpa [hNBY] using isClique_preimage_openNeighborSet_torso hBY'
  have hSX_cl_Hhat : Hhat.IsClique (Subtype.val ⁻¹' SX) :=
    fun a ha b hb hne ↦ hHhat.le (hSX_cl_H ha hb hne)
  have hSY_cl_Hhat : Hhat.IsClique (Subtype.val ⁻¹' SY) :=
    fun a ha b hb hne ↦ hHhat.le (hSY_cl_H ha hb hne)
  let U_NC : Set NC := Subtype.val ⁻¹' U
  let R_NC : Set NC := Subtype.val ⁻¹' R
  have hcov₁ : U_NC ∪ R_NC = Set.univ := Set.eq_univ_of_forall fun v ↦ by
    by_cases hvD : v.1 ∈ D
    · exact Or.inl ⟨v.2, subset_closedNeighborSet G D hvD⟩
    · exact Or.inr ⟨v.2, hvD⟩
  let eU : U_NC ≃ U :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : R_NC ≃ R :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let G₁ : SimpleGraph U_NC := Hhat.comap eU
  let G₂ : SimpleGraph R_NC := (H_Y.induce R).comap eR
  have hIso₁ : G₁ ≃g Hhat := { toEquiv := eU, map_rel_iff' := Iff.rfl }
  have hIso₂ : G₂ ≃g H_Y.induce R := { toEquiv := eR, map_rel_iff' := Iff.rfl }
  have hcl₁ : G₁.IsClique {x : U_NC | x.1 ∈ R_NC} := fun a ha b hb hne ↦ by
    have haSY : a.1.1 ∈ SY := (mem_closedNeighborSet_iff_union.mp a.2.2).resolve_left ha.2
    have hbSY : b.1.1 ∈ SY := (mem_closedNeighborSet_iff_union.mp b.2.2).resolve_left hb.2
    exact hSY_cl_Hhat haSY hbSY fun h ↦
      hne (Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → V) h)))
  have hcl₂ : G₂.IsClique {y : R_NC | y.1 ∈ U_NC} := fun a ha b hb hne ↦ by
    have haSY : a.1.1 ∈ SY := (mem_closedNeighborSet_iff_union.mp ha.2).resolve_left a.2.2
    have hbSY : b.1.1 ∈ SY := (mem_closedNeighborSet_iff_union.mp hb.2).resolve_left b.2.2
    exact hYmax.prop (hD.openNeighborSet_subset haSY) (hD.openNeighborSet_subset hbSY)
      fun h ↦ hne (Subtype.ext (Subtype.ext h))
  let M₁ : SimpleGraph NC := cliqueUnionGraph G₁ G₂
  have hM₁ch : M₁.IsChordal :=
    isChordal_cliqueUnionGraph hcov₁ (hIso₁.isChordal_iff.mpr hHhat.isChordal)
      (hIso₂.isChordal_iff.mpr (hHY.isChordal.induce R)) hcl₁ hcl₂
  have hM₁tw : M₁.treewidth ≤ max Hhat.treewidth H_Y.treewidth := by
    rw [treewidth_cliqueUnionGraph hcov₁ hcl₁ hcl₂, hIso₁.treewidth_eq, hIso₂.treewidth_eq]
    exact max_le_max le_rfl (isMinor_induce H_Y R).treewidth_le
  have hcov₂ : NC ∪ Cᶜ = Set.univ := Set.eq_univ_of_forall fun v ↦
    if hvC : v ∈ C then Or.inl (subset_closedNeighborSet G C hvC) else Or.inr hvC
  have hclM₁_SX : M₁.IsClique {x : NC | x.1 ∈ Cᶜ} := fun a ha b hb hne ↦ by
    have haSX : a.1 ∈ SX := (mem_closedNeighborSet_iff_union.mp a.2).resolve_left ha
    have hbSX : b.1 ∈ SX := (mem_closedNeighborSet_iff_union.mp b.2).resolve_left hb
    exact cliqueUnionGraph_adj_iff.mpr (Or.inl ⟨hSX_U haSX, hSX_U hbSX,
      hSX_cl_Hhat haSX hbSX (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : U → V) h)))⟩)
  have hclHX_SX : (H_X.induce Cᶜ).IsClique {y : (Cᶜ : Set V) | y.1 ∈ NC} := fun a ha b hb hne ↦ by
    have haSX : a.1 ∈ SX := (mem_closedNeighborSet_iff_union.mp ha).resolve_left a.2
    have hbSX : b.1 ∈ SX := (mem_closedNeighborSet_iff_union.mp hb).resolve_left b.2
    exact hXmax.prop (hC.openNeighborSet_subset haSX) (hC.openNeighborSet_subset hbSX)
      (Subtype.coe_ne_coe.mpr hne)
  let M₀ : SimpleGraph V := cliqueUnionGraph M₁ (H_X.induce Cᶜ)
  have hM₀ch : M₀.IsChordal :=
    isChordal_cliqueUnionGraph hcov₂ hM₁ch (hHX.isChordal.induce Cᶜ) hclM₁_SX hclHX_SX
  have hM₀_indNC : M₀.induce NC = M₁ := cliqueUnionGraph_induce_left hclM₁_SX
  have hM₀_indCc : M₀.induce Cᶜ = H_X.induce Cᶜ := cliqueUnionGraph_induce_right hclHX_SX
  have hM₁_indU : M₁.induce U_NC = G₁ := cliqueUnionGraph_induce_left hcl₁
  have hM₁_indR : M₁.induce R_NC = G₂ := cliqueUnionGraph_induce_right hcl₂
  have hM₀_indU : M₀.induce U = Hhat := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have h1 : (M₀.induce U).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔
        (M₁.induce U_NC).Adj ⟨⟨x, hx.1⟩, hx⟩ ⟨⟨y, hy.1⟩, hy⟩ := by
      change M₀.Adj x y ↔ M₁.Adj ⟨x, hx.1⟩ ⟨y, hy.1⟩
      rw [← hM₀_indNC]; rfl
    rw [h1, hM₁_indU]; rfl
  have hM₀_indR : M₀.induce R = H_Y.induce R := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have h1 : (M₀.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔
        (M₁.induce R_NC).Adj ⟨⟨x, hx.1⟩, hx⟩ ⟨⟨y, hy.1⟩, hy⟩ := by
      change M₀.Adj x y ↔ M₁.Adj ⟨x, hx.1⟩ ⟨y, hy.1⟩
      rw [← hM₀_indNC]; rfl
    rw [h1, hM₁_indR]; rfl
  have hX_M₀ : M₀.IsClique X := by
    intro a ha b hb hne
    have haCc : a ∈ Cᶜ := fun haC ↦ hC.subset haC ha
    have hbCc : b ∈ Cᶜ := fun hbC ↦ hC.subset hbC hb
    have hadj : (H_X.induce Cᶜ).Adj ⟨a, haCc⟩ ⟨b, hbCc⟩ := hXmax.prop ha hb hne
    rw [← hM₀_indCc] at hadj; exact hadj
  have hY_M₀ : M₀.IsClique Y := by
    intro a ha b hb hne
    have haR : a ∈ R := ⟨hYsub ha, fun haD ↦ hD.subset haD ha⟩
    have hbR : b ∈ R := ⟨hYsub hb, fun hbD ↦ hD.subset hbD hb⟩
    have hadj : (H_Y.induce R).Adj ⟨a, haR⟩ ⟨b, hbR⟩ := hYmax.prop ha hb hne
    rw [← hM₀_indR] at hadj; exact hadj
  have hGM₀ : G ≤ M₀ := fun u v huv ↦ by
    rw [cliqueUnionGraph_adj_iff]
    by_cases huC : u ∈ C
    · have hvNC : v ∈ NC :=
        if hvC : v ∈ C then subset_closedNeighborSet G C hvC
        else openNeighborSet_subset_closedNeighborSet G C
          (mem_openNeighborSet_iff.mpr ⟨hvC, u, huC, huv⟩)
      refine Or.inl ⟨subset_closedNeighborSet G C huC, hvNC, cliqueUnionGraph_adj_iff.mpr ?_⟩
      by_cases huD : u ∈ D
      · have hvND : v ∈ ND :=
          if hvD : v ∈ D then subset_closedNeighborSet G D hvD
          else openNeighborSet_subset_closedNeighborSet G D
            (mem_openNeighborSet_iff.mpr ⟨hvD, u, huD, huv⟩)
        exact Or.inl ⟨⟨subset_closedNeighborSet G C huC, subset_closedNeighborSet G D huD⟩,
          ⟨hvNC, hvND⟩, hHhat.le (induce_le_torso G U huv)⟩
      · by_cases hvD : v ∈ D
        · have huND : u ∈ ND := openNeighborSet_subset_closedNeighborSet G D
            (mem_openNeighborSet_iff.mpr ⟨huD, v, hvD, huv.symm⟩)
          exact Or.inl ⟨⟨subset_closedNeighborSet G C huC, huND⟩,
            ⟨hvNC, subset_closedNeighborSet G D hvD⟩, hHhat.le (induce_le_torso G U huv)⟩
        · exact Or.inr ⟨⟨subset_closedNeighborSet G C huC, huD⟩, ⟨hvNC, hvD⟩, hHY.le huv⟩
    · by_cases hvC : v ∈ C
      · have huNC : u ∈ NC := openNeighborSet_subset_closedNeighborSet G C
          (mem_openNeighborSet_iff.mpr ⟨huC, v, hvC, huv.symm⟩)
        refine Or.inl ⟨huNC, subset_closedNeighborSet G C hvC, cliqueUnionGraph_adj_iff.mpr ?_⟩
        by_cases huD : u ∈ D
        · have hvND : v ∈ ND :=
            if hvD : v ∈ D then subset_closedNeighborSet G D hvD
            else openNeighborSet_subset_closedNeighborSet G D
              (mem_openNeighborSet_iff.mpr ⟨hvD, u, huD, huv⟩)
          exact Or.inl ⟨⟨huNC, subset_closedNeighborSet G D huD⟩,
            ⟨subset_closedNeighborSet G C hvC, hvND⟩, hHhat.le (induce_le_torso G U huv)⟩
        · by_cases hvD : v ∈ D
          · have huND : u ∈ ND := openNeighborSet_subset_closedNeighborSet G D
              (mem_openNeighborSet_iff.mpr ⟨huD, v, hvD, huv.symm⟩)
            exact Or.inl ⟨⟨huNC, huND⟩,
              ⟨subset_closedNeighborSet G C hvC, subset_closedNeighborSet G D hvD⟩,
              hHhat.le (induce_le_torso G U huv)⟩
          · exact Or.inr ⟨⟨huNC, huD⟩, ⟨subset_closedNeighborSet G C hvC, hvD⟩, hHY.le huv⟩
      · exact Or.inr ⟨huC, hvC, hHX.le huv⟩
  have hM₀tw : M₀.treewidth ≤ max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth := by
    rw [treewidth_cliqueUnionGraph hcov₂ hclM₁_SX hclHX_SX]
    have hHX_ind : (H_X.induce Cᶜ).treewidth ≤ H_X.treewidth := (isMinor_induce H_X Cᶜ).treewidth_le
    omega
  have hM₀_cliques : ∀ K : Set V, Maximal M₀.IsClique K →
      Maximal H_X.IsClique K ∨ Maximal H_Y.IsClique K ∨
        ∃ K' : Set U, Maximal Hhat.IsClique K' ∧ Subtype.val '' K' = K := by
    intro K hK
    rcases isClique_subset_left_or_right_cliqueUnionGraph hcov₂ hK.prop with hK_NC | hK_Cc
    · let K_NC : Set NC := Subtype.val ⁻¹' K
      have hK_M₁ : M₁.IsClique K_NC := fun a ha b hb hne ↦ by
        rw [← hM₀_indNC]
        exact hK.prop ha hb (Subtype.coe_ne_coe.mpr hne)
      rcases isClique_subset_left_or_right_cliqueUnionGraph hcov₁ hK_M₁ with hKU | hKR
      · right; right
        let K' : Set U := Subtype.val ⁻¹' K
        have hKsubU : K ⊆ U := fun x hx ↦ hKU (a := ⟨x, hK_NC hx⟩) hx
        refine ⟨K', ⟨fun a ha b hb hne ↦ ?_, fun T hTcl hKT x hxT ↦ ?_⟩, ?_⟩
        · rw [← hM₀_indU]; exact hK.prop ha hb (Subtype.coe_ne_coe.mpr hne)
        · have hT_M₀ : M₀.IsClique (Subtype.val '' T) := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
            have hadj : (M₀.induce U).Adj a b :=
              hM₀_indU.symm ▸ hTcl ha hb (fun h ↦ hne (congrArg (Subtype.val : U → V) h))
            exact hadj
          have hKsubT : K ⊆ Subtype.val '' T := fun z hz ↦ ⟨⟨z, hKsubU hz⟩, hKT hz, rfl⟩
          exact hK.le_of_ge hT_M₀ hKsubT ⟨x, hxT, rfl⟩
        · ext z; exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hz ↦ ⟨⟨z, hKsubU hz⟩, hz, rfl⟩⟩
      · right; left
        have hKsubR : K ⊆ R := fun x hx ↦ hKR (a := ⟨x, hK_NC hx⟩) hx
        have hK_HY : H_Y.IsClique K := fun a ha b hb hne ↦ by
          have hadj : (M₀.induce R).Adj ⟨a, hKsubR ha⟩ ⟨b, hKsubR hb⟩ := hK.prop ha hb hne
          rw [hM₀_indR] at hadj; exact hadj
        refine ⟨hK_HY, fun T hTcl hKT x hxT ↦ ?_⟩
        by_contra hxK
        have hxR : x ∉ R := fun hxR ↦ by
          have hclM : M₀.IsClique (insert x K) := by
            intro a ha b hb hne
            have haR : a ∈ R := ha.elim (fun h ↦ h ▸ hxR) (fun h ↦ hKsubR h)
            have hbR : b ∈ R := hb.elim (fun h ↦ h ▸ hxR) (fun h ↦ hKsubR h)
            have hadj : (H_Y.induce R).Adj ⟨a, haR⟩ ⟨b, hbR⟩ :=
              hTcl (ha.elim (fun h ↦ h ▸ hxT) (fun h ↦ hKT h))
                (hb.elim (fun h ↦ h ▸ hxT) (fun h ↦ hKT h)) hne
            rw [← hM₀_indR] at hadj; exact hadj
          exact hxK (hK.le_of_ge hclM (Set.subset_insert x K) (Set.mem_insert x K))
        have hxY : x ∉ Y := fun hxY ↦ hxR ⟨hYsub hxY, fun hxD ↦ hD.subset hxD hxY⟩
        let E := componentOf H_Y Yᶜ x hxY
        have hEH := isComponentOf_componentOf H_Y Yᶜ hxY
        have hEG := isComponentOf_of_isMinimalTriangulation_isClique hHY hYmax.prop hEH
        have hKsubY : K ⊆ Y := by
          intro k hk
          by_cases hkE : k ∈ E
          · have hEneD : E ≠ D := fun heq ↦ (hKsubR hk).2 (heq ▸ hkE)
            have hxD : x ∉ D := fun hxD ↦
              hEneD (hEG.eq_of_mem hD (self_mem_componentOf H_Y Yᶜ hxY) hxD)
            have hxNC : x ∉ NC := fun hxNC ↦ hxR ⟨hxNC, hxD⟩
            have hxX : x ∉ X := fun hxX ↦
              hxY (hD.openNeighborSet_subset
                ((mem_closedNeighborSet_iff_union.mp (hXsub hxX)).resolve_left hxD))
            have hB' : IsComponentOf G Xᶜ (componentOf G Xᶜ x hxX) :=
              isComponentOf_componentOf G Xᶜ hxX
            have hB'neC : componentOf G Xᶜ x hxX ≠ C := fun heq ↦
              hxNC (subset_closedNeighborSet G C (heq ▸ self_mem_componentOf G Xᶜ hxX))
            have hdisjB'C : Disjoint (componentOf G Xᶜ x hxX) C :=
              (hB'.eq_or_disjoint hC).resolve_left hB'neC
            have hEsubX : E ⊆ Xᶜ := fun z hzE hzX ↦ by
              rcases mem_closedNeighborSet_iff_union.mp (hXsub hzX) with hzD | hzSY
              · exact hEneD (hEG.eq_of_mem hD hzE hzD)
              · exact hEG.subset hzE (hD.openNeighborSet_subset hzSY)
            have hEsubB' : E ⊆ componentOf G Xᶜ x hxX :=
              hB'.subset_of_connected hEG.connected hEsubX
                ⟨x, self_mem_componentOf G Xᶜ hxX, self_mem_componentOf H_Y Yᶜ hxY⟩
            rcases mem_closedNeighborSet_iff_union.mp (hKsubR hk).1 with hkC | hkS
            · exact (Set.disjoint_left.mp hdisjB'C (hEsubB' hkE) hkC).elim
            · exact (hEsubX hkE (hC.openNeighborSet_subset hkS)).elim
          · have hkx : k ≠ x := fun h ↦ hkE (h ▸ self_mem_componentOf H_Y Yᶜ hxY)
            have hkN : k ∈ openNeighborSet H_Y E := mem_openNeighborSet_iff.mpr
              ⟨hkE, x, self_mem_componentOf H_Y Yᶜ hxY, (hTcl (hKT hk) hxT hkx).symm⟩
            exact hEH.openNeighborSet_subset hkN
        have hKY : K = Y := Set.Subset.antisymm hKsubY (hK.le_of_ge hY_M₀ hKsubY)
        have hxY' : x ∈ Y := hYmax.le_of_ge hTcl (hKY ▸ hKT) hxT
        exact hxY hxY'
    · left
      have hK_HX : H_X.IsClique K := fun a ha b hb hne ↦ by
        have hadj : (M₀.induce Cᶜ).Adj ⟨a, hK_Cc ha⟩ ⟨b, hK_Cc hb⟩ := hK.prop ha hb hne
        rw [hM₀_indCc] at hadj; exact hadj
      refine ⟨hK_HX, fun T hTcl hKT x hxT ↦ ?_⟩
      by_contra hxK
      have hxC : x ∈ C := by
        by_contra hxnotC
        have hclM : M₀.IsClique (insert x K) := by
          intro a ha b hb hne
          have haCc : a ∈ Cᶜ := ha.elim (fun h ↦ h ▸ hxnotC) (fun h ↦ hK_Cc h)
          have hbCc : b ∈ Cᶜ := hb.elim (fun h ↦ h ▸ hxnotC) (fun h ↦ hK_Cc h)
          have hadj : (H_X.induce Cᶜ).Adj ⟨a, haCc⟩ ⟨b, hbCc⟩ :=
            hTcl (ha.elim (fun h ↦ h ▸ hxT) (fun h ↦ hKT h))
              (hb.elim (fun h ↦ h ▸ hxT) (fun h ↦ hKT h)) hne
          rw [← hM₀_indCc] at hadj; exact hadj
        exact hxK (hK.le_of_ge hclM (Set.subset_insert x K) (Set.mem_insert x K))
      have hCH := (isComponentOf_iff_of_isMinimalTriangulation_isClique hHX hXmax.prop).mp hC
      have hKsubX : K ⊆ X := fun k hk ↦ by
        have hkC : k ∉ C := hK_Cc hk
        have hkx : k ≠ x := fun h ↦ hkC (h ▸ hxC)
        exact hCH.openNeighborSet_subset
          (mem_openNeighborSet_iff.mpr ⟨hkC, x, hxC, (hTcl (hKT hk) hxT hkx).symm⟩)
      have hKX : K = X := Set.Subset.antisymm hKsubX (hK.le_of_ge hX_M₀ hKsubX)
      have hxX : x ∈ X := hXmax.le_of_ge hTcl (hKX ▸ hKT) hxT
      exact hC.subset hxC hxX
  have hno1 : ∀ u ∈ Cᶜ \ SX, ∀ v ∈ NC \ SX, ¬ M₀.Adj u v := fun u hu v hv huv ↦ by
    have huNC : u ∉ NC := fun h ↦ hu.2 ((mem_closedNeighborSet_iff_union.mp h).resolve_left hu.1)
    have hvCc : v ∉ Cᶜ := fun h ↦ hv.2 ((mem_closedNeighborSet_iff_union.mp hv.1).resolve_left h)
    exact cliqueUnionGraph_not_adj_across ⟨hv.1, hvCc⟩ ⟨hu.1, huNC⟩ huv.symm
  have hno2 : ∀ u ∈ R \ SY, ∀ v ∈ U \ SY, ¬ M₀.Adj u v := fun u hu v hv huv ↦ by
    have hadjM₁ : M₁.Adj ⟨u, hu.1.1⟩ ⟨v, hv.1.1⟩ := by rw [← hM₀_indNC]; exact huv
    have huU : ⟨u, hu.1.1⟩ ∉ U_NC := fun h ↦
      hu.2 ((mem_closedNeighborSet_iff_union.mp h.2).resolve_left hu.1.2)
    have hvR : ⟨v, hv.1.1⟩ ∉ R_NC := fun h ↦
      hv.2 ((mem_closedNeighborSet_iff_union.mp hv.1.2).resolve_left h.2)
    exact cliqueUnionGraph_not_adj_across (G₁ := G₁) (G₂ := G₂)
      ⟨hv.1, hvR⟩ ⟨hu.1, huU⟩ hadjM₁.symm
  have hno3 : ∀ u ∈ R \ SY, ∀ v ∈ Cᶜ \ SX, ¬ M₀.Adj u v := fun u hu v hv huv ↦ by
    have huSX : u ∉ SX := fun huSX ↦ by
      have huND : u ∈ ND := hXsub (hC.openNeighborSet_subset huSX)
      exact hu.2 ((mem_closedNeighborSet_iff_union.mp huND).resolve_left hu.1.2)
    exact hno1 v hv u ⟨hu.1.1, huSX⟩ huv.symm
  exact ⟨M₀, isTriangulation_iff.mpr ⟨hM₀ch, hGM₀⟩, hM₀_indU, hM₀tw, hX_M₀, hY_M₀, hM₀_cliques,
    hno1, hno2, hno3⟩

/-- Strong form of the Section 3 maximal-clique dichotomy: every maximal clique `K` of a minimal
triangulation `Hhat` of `torso G (N_G[C] ∩ N_G[D])` is a PMC of `G`, `N_G(C)`, or `N_G(D)`. -/
private theorem maximalClique_torso_merge_pmc_or_eq_sep [Finite V] {G : SimpleGraph V}
    {X Y C D : Set V}
    (hX : IsPotentialMaximalClique G X) (hY : IsPotentialMaximalClique G Y)
    (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D)
    {Hhat : SimpleGraph (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hHhat : IsMinimalTriangulation (torso G (closedNeighborSet G C ∩ closedNeighborSet G D)) Hhat)
    {K : Set (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hK : Maximal Hhat.IsClique K) :
    IsPotentialMaximalClique G (Subtype.val '' K) ∨
      Subtype.val '' K = openNeighborSet G C ∨ Subtype.val '' K = openNeighborSet G D := by
  classical
  obtain ⟨H_X, hHX, hXmax⟩ := isPotentialMaximalClique_iff.mp hX
  obtain ⟨H_Y, hHY, hYmax⟩ := isPotentialMaximalClique_iff.mp hY
  obtain ⟨M₀, hM₀tri, hM₀U, -, -, -, -, hno1, hno2, hno3⟩ :=
    exists_merge_chordal_supergraph hHX hXmax hHY hYmax hC hD hYsub hXsub hHhat
  obtain ⟨M, hMmin, hMM₀⟩ := exists_isMinimalTriangulation_le hM₀tri
  let NC : Set V := closedNeighborSet G C
  let ND : Set V := closedNeighborSet G D
  let U : Set V := NC ∩ ND
  let SX : Set V := openNeighborSet G C
  let SY : Set V := openNeighborSet G D
  let R : Set V := NC ∩ Dᶜ
  have hSX_U : SX ⊆ U := fun s hs ↦
    ⟨openNeighborSet_subset_closedNeighborSet G C hs, hXsub (hC.openNeighborSet_subset hs)⟩
  have hSY_U : SY ⊆ U := fun s hs ↦
    ⟨hYsub (hD.openNeighborSet_subset hs), openNeighborSet_subset_closedNeighborSet G D hs⟩
  have hSX_cl_M : M.IsClique SX := by
    obtain ⟨BX, hBX, -, hBXsub, hNBX⟩ :=
      exists_component_compl_merge_openNeighborSet hX hC hD hYsub hXsub
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    obtain ⟨b₀, hb₀⟩ := hBX.nonempty
    have hc₀SX : c₀ ∉ SX := fun h ↦ (mem_openNeighborSet_iff.mp h).1 hc₀
    have hb₀SX : b₀ ∉ SX := (hBXsub hb₀).2
    let CM := componentOf M SXᶜ c₀ hc₀SX
    let BM := componentOf M SXᶜ b₀ hb₀SX
    have hCM := isComponentOf_componentOf M SXᶜ hc₀SX
    have hBM := isComponentOf_componentOf M SXᶜ hb₀SX
    have hCsubCM : C ⊆ CM :=
      hCM.subset_of_connected (hC.connected.mono fun _ _ h ↦ hMmin.le h)
        (fun z hz hzSX ↦ (mem_openNeighborSet_iff.mp hzSX).1 hz)
        ⟨c₀, self_mem_componentOf M SXᶜ hc₀SX, hc₀⟩
    have hBXsubBM : BX ⊆ BM :=
      hBM.subset_of_connected (hBX.connected.mono fun _ _ h ↦ hMmin.le h)
        (fun z hz ↦ (hBXsub hz).2) ⟨b₀, self_mem_componentOf M SXᶜ hb₀SX, hb₀⟩
    have hCM_stay : CM ⊆ NC \ SX := by
      intro v hv
      obtain ⟨p⟩ := hCM.connected.preconnected ⟨c₀, self_mem_componentOf M SXᶜ hc₀SX⟩ ⟨v, hv⟩
      have hwalk : ∀ {a b : CM} (q : (M.induce CM).Walk a b),
          a.1 ∈ NC \ SX → b.1 ∈ NC \ SX := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons u w _ huw _ ih =>
          apply ih
          refine ⟨?_, hCM.subset w.2⟩
          by_contra hwNC
          exact hno1 w.1 ⟨fun h ↦ hwNC (subset_closedNeighborSet G C h), hCM.subset w.2⟩
            u.1 ha (hMM₀ huw.symm)
      exact hwalk p ⟨subset_closedNeighborSet G C hc₀, hc₀SX⟩
    have hdisj : Disjoint CM BM := (hCM.eq_or_disjoint hBM).resolve_left fun heq ↦ by
      have hb₀CM : b₀ ∈ CM := by rw [show CM = BM from heq]; exact self_mem_componentOf M SXᶜ hb₀SX
      exact (hBXsub hb₀).1 ((mem_closedNeighborSet_iff_union.mp (hCM_stay hb₀CM).1).resolve_right
        (hBXsub hb₀).2)
    have hfull_CM : openNeighborSet M CM = SX :=
      Set.Subset.antisymm hCM.openNeighborSet_subset fun s hs ↦ by
        obtain ⟨_, c, hcC, hcs⟩ := mem_openNeighborSet_iff.mp hs
        exact mem_openNeighborSet_iff.mpr
          ⟨fun hsCM ↦ hCM.subset hsCM hs, c, hCsubCM hcC, hMmin.le hcs⟩
    have hfull_BM : openNeighborSet M BM = SX :=
      Set.Subset.antisymm hBM.openNeighborSet_subset fun s hs ↦ by
        obtain ⟨_, b, hbB, hbs⟩ := mem_openNeighborSet_iff.mp (hNBX.symm.subset hs)
        exact mem_openNeighborSet_iff.mpr
          ⟨fun hsBM ↦ hBM.subset hsBM hs, b, hBXsubBM hbB, hMmin.le hbs⟩
    exact hMmin.isChordal.isClique_of_isMinVertexSep <|
      isMinVertexSep_iff_exists_fullComponents.mpr
        ⟨CM, BM, isFullComponent_iff.mpr ⟨hCM, hfull_CM⟩, isFullComponent_iff.mpr ⟨hBM, hfull_BM⟩,
          hdisj, self_mem_componentOf M SXᶜ hc₀SX, self_mem_componentOf M SXᶜ hb₀SX⟩
  have hSY_cl_M : M.IsClique SY := by
    obtain ⟨BY, hBY, hBYsubC, hBYsub, hNBY⟩ :=
      exists_component_compl_merge_openNeighborSet hY hD hC hXsub hYsub
    obtain ⟨d₀, hd₀⟩ := hD.nonempty
    obtain ⟨b₀, hb₀⟩ := hBY.nonempty
    have hd₀SY : d₀ ∉ SY := fun h ↦ (mem_openNeighborSet_iff.mp h).1 hd₀
    have hb₀SY : b₀ ∉ SY := (hBYsub hb₀).2
    let DM := componentOf M SYᶜ d₀ hd₀SY
    let BM := componentOf M SYᶜ b₀ hb₀SY
    have hDM := isComponentOf_componentOf M SYᶜ hd₀SY
    have hBM := isComponentOf_componentOf M SYᶜ hb₀SY
    have hDsubDM : D ⊆ DM :=
      hDM.subset_of_connected (hD.connected.mono fun _ _ h ↦ hMmin.le h)
        (fun z hz hzSY ↦ (mem_openNeighborSet_iff.mp hzSY).1 hz)
        ⟨d₀, self_mem_componentOf M SYᶜ hd₀SY, hd₀⟩
    have hBYsubBM : BY ⊆ BM :=
      hBM.subset_of_connected (hBY.connected.mono fun _ _ h ↦ hMmin.le h)
        (fun z hz ↦ (hBYsub hz).2) ⟨b₀, self_mem_componentOf M SYᶜ hb₀SY, hb₀⟩
    have hBM_stay : BM ⊆ R \ SY := by
      intro v hv
      obtain ⟨p⟩ := hBM.connected.preconnected ⟨b₀, self_mem_componentOf M SYᶜ hb₀SY⟩ ⟨v, hv⟩
      have hwalk : ∀ {a b : BM} (q : (M.induce BM).Walk a b),
          a.1 ∈ R \ SY → b.1 ∈ R \ SY := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons u w _ huw _ ih =>
          apply ih
          refine ⟨⟨?_, ?_⟩, hBM.subset w.2⟩
          · by_contra hwNC
            have hwSX : w.1 ∉ SX := fun h ↦ hwNC (openNeighborSet_subset_closedNeighborSet G C h)
            exact hno3 u.1 ha w.1
              ⟨fun h ↦ hwNC (subset_closedNeighborSet G C h), hwSX⟩ (hMM₀ huw)
          · intro hwD
            by_cases hwNC : w.1 ∈ NC
            · exact hno2 u.1 ha w.1
                ⟨⟨hwNC, subset_closedNeighborSet G D hwD⟩, hBM.subset w.2⟩ (hMM₀ huw)
            · have hwSX : w.1 ∉ SX := fun h ↦ hwNC (openNeighborSet_subset_closedNeighborSet G C h)
              exact hno3 u.1 ha w.1
                ⟨fun h ↦ hwNC (subset_closedNeighborSet G C h), hwSX⟩ (hMM₀ huw)
      exact hwalk p ⟨⟨subset_closedNeighborSet G C (hBYsubC hb₀), (hBYsub hb₀).1⟩, hb₀SY⟩
    have hdisj : Disjoint DM BM := (hDM.eq_or_disjoint hBM).resolve_left fun heq ↦ by
      have hd₀BM : d₀ ∈ BM := by
        rw [show BM = DM from heq.symm]
        exact self_mem_componentOf M SYᶜ hd₀SY
      exact (hBM_stay hd₀BM).1.2 hd₀
    have hfull_DM : openNeighborSet M DM = SY :=
      Set.Subset.antisymm hDM.openNeighborSet_subset fun s hs ↦ by
        obtain ⟨_, d, hdD, hds⟩ := mem_openNeighborSet_iff.mp hs
        exact mem_openNeighborSet_iff.mpr
          ⟨fun hsDM ↦ hDM.subset hsDM hs, d, hDsubDM hdD, hMmin.le hds⟩
    have hfull_BM : openNeighborSet M BM = SY :=
      Set.Subset.antisymm hBM.openNeighborSet_subset fun s hs ↦ by
        obtain ⟨_, b, hbB, hbs⟩ := mem_openNeighborSet_iff.mp (hNBY.symm.subset hs)
        exact mem_openNeighborSet_iff.mpr
          ⟨fun hsBM ↦ hBM.subset hsBM hs, b, hBYsubBM hbB, hMmin.le hbs⟩
    exact hMmin.isChordal.isClique_of_isMinVertexSep <|
      isMinVertexSep_iff_exists_fullComponents.mpr
        ⟨DM, BM, isFullComponent_iff.mpr ⟨hDM, hfull_DM⟩, isFullComponent_iff.mpr ⟨hBM, hfull_BM⟩,
          hdisj, self_mem_componentOf M SYᶜ hd₀SY, self_mem_componentOf M SYᶜ hb₀SY⟩
  have hH_le_MU : torso G U ≤ M.induce U := fun x y hadj ↦ by
    obtain ⟨hne, h⟩ := torso_adj_iff.mp hadj
    exact h.elim (fun hadj ↦ hMmin.le hadj) fun ⟨B, hB, hxB, hyB⟩ ↦ by
      rcases openNeighborSet_component_compl_merge_subset hC hD hYsub hXsub hB with hsub | hsub
      · exact hSX_cl_M (hsub hxB) (hsub hyB) (Subtype.coe_ne_coe.mpr hne)
      · exact hSY_cl_M (hsub hxB) (hsub hyB) (Subtype.coe_ne_coe.mpr hne)
  have hMU_le_Hhat : M.induce U ≤ Hhat := fun x y hadj ↦ by
    rw [← hM₀U]; exact hMM₀ hadj
  have hMU_eq : M.induce U = Hhat :=
    ((isMinimalTriangulation_iff.mp hHhat).2
      (isTriangulation_iff.mpr ⟨hMmin.isChordal.induce U, hH_le_MU⟩) hMU_le_Hhat).symm
  have hKclM : M.IsClique (Subtype.val '' K) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hadj : (M.induce U).Adj a b :=
      hMU_eq.symm ▸ hK.prop ha hb (fun h ↦ hne (congrArg (Subtype.val : U → V) h))
    exact hadj
  by_cases hmax : Maximal M.IsClique (Subtype.val '' K)
  · exact Or.inl (isPotentialMaximalClique_iff.mpr ⟨M, hMmin, hmax⟩)
  · right
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj] at hmax
    have hnotall : ¬ ∀ z ∉ Subtype.val '' K, ∃ k ∈ Subtype.val '' K, ¬ M.Adj z k :=
      fun hall ↦ hmax ⟨hKclM, hall⟩
    push Not at hnotall
    obtain ⟨z, hzK, hzadj⟩ := hnotall
    have hzU : z ∉ U := fun hzU ↦ by
      have hKins : Hhat.IsClique (insert ⟨z, hzU⟩ K) := by
        intro a ha b hb hne
        rw [← hMU_eq]
        rcases ha with rfl | haK
        · rcases hb with rfl | hbK
          · exact (hne rfl).elim
          · exact hzadj b.1 ⟨b, hbK, rfl⟩
        · rcases hb with rfl | hbK
          · exact (hzadj a.1 ⟨a, haK, rfl⟩).symm
          · exact hKclM ⟨a, haK, rfl⟩ ⟨b, hbK, rfl⟩ (Subtype.coe_ne_coe.mpr hne)
      exact hzK ⟨⟨z, hzU⟩, hK.le_of_ge hKins (Set.subset_insert _ K) (Set.mem_insert _ K), rfl⟩
    by_cases hzNC : z ∈ NC
    · right
      have hzR : z ∈ R \ SY :=
        ⟨⟨hzNC, fun hzD ↦ hzU ⟨hzNC, subset_closedNeighborSet G D hzD⟩⟩,
          fun hzSY ↦ hzU (hSY_U hzSY)⟩
      have hKsubSY : Subtype.val '' K ⊆ SY := by
        rintro _ ⟨a, ha, rfl⟩
        by_contra haSY
        exact hno2 z hzR a.1 ⟨a.2, haSY⟩ (hMM₀ (hzadj a.1 ⟨a, ha, rfl⟩))
      have hSY_Hhat : Hhat.IsClique (Subtype.val ⁻¹' SY) := fun a ha b hb hne ↦ by
        rw [← hMU_eq]; exact hSY_cl_M ha hb (Subtype.coe_ne_coe.mpr hne)
      have hKeq : K = Subtype.val ⁻¹' SY :=
        Set.Subset.antisymm (fun a ha ↦ hKsubSY ⟨a, ha, rfl⟩)
          (hK.le_of_ge hSY_Hhat fun a ha ↦ hKsubSY ⟨a, ha, rfl⟩)
      ext v
      exact ⟨fun hv ↦ hKsubSY hv, fun hv ↦ ⟨⟨v, hSY_U hv⟩, hKeq ▸ hv, rfl⟩⟩
    · left
      have hzCc : z ∈ Cᶜ \ SX :=
        ⟨fun hzC ↦ hzNC (subset_closedNeighborSet G C hzC),
          fun hzSX ↦ hzNC (openNeighborSet_subset_closedNeighborSet G C hzSX)⟩
      have hKsubSX : Subtype.val '' K ⊆ SX := by
        rintro _ ⟨a, ha, rfl⟩
        by_contra haSX
        exact hno1 z hzCc a.1 ⟨a.2.1, haSX⟩ (hMM₀ (hzadj a.1 ⟨a, ha, rfl⟩))
      have hSX_Hhat : Hhat.IsClique (Subtype.val ⁻¹' SX) := fun a ha b hb hne ↦ by
        rw [← hMU_eq]; exact hSX_cl_M ha hb (Subtype.coe_ne_coe.mpr hne)
      have hKeq : K = Subtype.val ⁻¹' SX :=
        Set.Subset.antisymm (fun a ha ↦ hKsubSX ⟨a, ha, rfl⟩)
          (hK.le_of_ge hSX_Hhat fun a ha ↦ hKsubSX ⟨a, ha, rfl⟩)
      ext v
      exact ⟨fun hv ↦ hKsubSX hv, fun hv ↦ ⟨⟨v, hSX_U hv⟩, hKeq ▸ hv, rfl⟩⟩

/-- **Section 3 maximal-clique dichotomy (`main.tex:476-478`)**: let `X, Y` be distinct
non-crossing potential maximal cliques of a finite graph `G`, let `C, D` be their unique separating
components (`Y ⊆ N_G[C]`, `X ⊆ N_G[D]`), let `U = N_G[C] ∩ N_G[D]`, and let `Hhat` be any minimal
triangulation of `torso G U`. Then every maximal clique `K` of `Hhat` (viewed in `V`) is either a
potential maximal clique of `G` or a minimal separator of `G`. -/
theorem maximalClique_torso_merge_pmc_or_minSep [Finite V] {G : SimpleGraph V}
    {X Y C D : Set V}
    (hX : IsPotentialMaximalClique G X) (hY : IsPotentialMaximalClique G Y)
    (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D)
    {Hhat : SimpleGraph (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hHhat : IsMinimalTriangulation (torso G (closedNeighborSet G C ∩ closedNeighborSet G D)) Hhat)
    {K : Set (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hK : Maximal Hhat.IsClique K) :
    IsPotentialMaximalClique G (Subtype.val '' K) ∨ IsMinimalSep G (Subtype.val '' K) := by
  rcases maximalClique_torso_merge_pmc_or_eq_sep hX hY hC hD hYsub hXsub hHhat hK with
    hPMC | hSX | hSY
  · exact Or.inl hPMC
  · exact Or.inr (hSX ▸ (hX.isMinimalSep_openNeighborSet hC).2)
  · exact Or.inr (hSY ▸ (hY.isMinimalSep_openNeighborSet hD).2)

/-- **Section 3 merged tree-decomposition (`main.tex:478-483`)**: given minimal triangulations
`H_X, H_Y` of `G` with maximal cliques `X, Y` (`Y ⊆ N_G[C]`, `X ⊆ N_G[D]`) and a minimal
triangulation `Hhat` of `torso G (N_G[C] ∩ N_G[D])`, the combined family of maximal cliques of
`H_X`, maximal cliques of `H_Y`, and PMC maximal cliques of `Hhat` admits a tree-decomposition of
`G` of width at most `max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth`. -/
theorem exists_merged_treeDecomposition_of_triangulations [Finite V] {G H_X H_Y : SimpleGraph V}
    {X Y C D : Set V}
    (hHX : IsMinimalTriangulation G H_X) (hXmax : Maximal H_X.IsClique X)
    (hHY : IsMinimalTriangulation G H_Y) (hYmax : Maximal H_Y.IsClique Y)
    (hC : IsComponentOf G Xᶜ C) (hD : IsComponentOf G Yᶜ D)
    (hYsub : Y ⊆ closedNeighborSet G C) (hXsub : X ⊆ closedNeighborSet G D)
    {Hhat : SimpleGraph (closedNeighborSet G C ∩ closedNeighborSet G D : Set V)}
    (hHhat : IsMinimalTriangulation
      (torso G (closedNeighborSet G C ∩ closedNeighborSet G D)) Hhat) :
    AdmitsTreeDecompositionOfWidthLe G
      ({K | Maximal H_X.IsClique K} ∪ {K | Maximal H_Y.IsClique K} ∪
        {K | ∃ K', Maximal Hhat.IsClique K' ∧ Subtype.val '' K' = K ∧
          IsPotentialMaximalClique G K})
      (max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth) := by
  classical
  have hX : IsPotentialMaximalClique G X := isPotentialMaximalClique_iff.mpr ⟨H_X, hHX, hXmax⟩
  have hY : IsPotentialMaximalClique G Y := isPotentialMaximalClique_iff.mpr ⟨H_Y, hHY, hYmax⟩
  obtain ⟨M₀, hM₀tri, -, hM₀tw, hX_M₀, hY_M₀, hM₀cliques, -, -, -⟩ :=
    exists_merge_chordal_supergraph hHX hXmax hHY hYmax hC hD hYsub hXsub hHhat
  obtain ⟨n, T, bag, hJT⟩ := hM₀tri.isChordal.exists_isJunctionTree
  have hM₀has : M₀.HasTreewidthLe (max (max H_X.treewidth H_Y.treewidth) Hhat.treewidth) :=
    treewidth_le_iff.mp hM₀tw
  refine admitsTreeDecompositionOfWidthLe_iff.mpr
    ⟨n, T, bag, ⟨hJT.isTreeDecomposition.anti hM₀tri.le, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩,
      fun t ↦ ?_⟩
  · have hcl : M₀.IsClique ((Set.toFinite (bag t)).toFinset : Set V) := by
      simpa [Set.Finite.coe_toFinset] using hJT.bag_isClique t
    have hcard := hM₀has.card_le_of_isClique hcl
    rwa [Set.ncard_eq_toFinset_card (bag t) (Set.toFinite _)]
  · have hmax := hJT.bag_maximal_isClique t
    rcases hM₀cliques (bag t) hmax with hHX_cl | hHY_cl | ⟨K', hK'max, hK'eq⟩
    · exact Or.inl (Or.inl hHX_cl)
    · exact Or.inl (Or.inr hHY_cl)
    · right
      refine ⟨K', hK'max, hK'eq, ?_⟩
      rcases maximalClique_torso_merge_pmc_or_eq_sep hX hY hC hD hYsub hXsub hHhat hK'max with
        hPMC | hSX | hSY
      · exact hK'eq ▸ hPMC
      · have hssub : bag t ⊂ X := (hK'eq.symm.trans hSX) ▸ (hX.isMinimalSep_openNeighborSet hC).1
        obtain ⟨x, hxX, hxbag⟩ := Set.exists_of_ssubset hssub
        exact (hxbag (hmax.le_of_ge hX_M₀ hssub.subset hxX)).elim
      · have hssub : bag t ⊂ Y := (hK'eq.symm.trans hSY) ▸ (hY.isMinimalSep_openNeighborSet hD).1
        obtain ⟨y, hyY, hybag⟩ := Set.exists_of_ssubset hssub
        exact (hybag (hmax.le_of_ge hY_M₀ hssub.subset hyY)).elim

/-- Monotonicity of `treewidthWRT` for a merged solution `B' ⊇ B₁ ∪ B₂` (Section 3,
`main.tex:450-458`). -/
theorem treewidthWRT_merge_le {G : SimpleGraph V} {B₁ B₂ B' : Set (Set V)}
    (hB₁ : B₁ ⊆ B') (hB₂ : B₂ ⊆ B') :
    treewidthWRT G B' ≤ min (treewidthWRT G B₁) (treewidthWRT G B₂) :=
  le_min (treewidthWRT_anti hB₁) (treewidthWRT_anti hB₂)

end SolutionMerge

end Papers.arxiv_2202_07793
