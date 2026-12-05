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

public import Papers.arxiv_2202_07793.ContractionLattice
public import Papers.arxiv_2202_07793.SolutionMerge

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Non-Degenerate Joint-Hypothesis and Sharpness Witnesses (`arXiv:2202.07793`)

This module provides concrete, unconditional, non-degenerate finite witnesses demonstrating joint
satisfiability of the hypotheses of every headline theorem in `Papers.arxiv_2202_07793`, together
with a sharpness counterexample for the min-cut threshold in Section 4.4 (`main.tex:736-738`):

## Main results

* `exists_nondegenerate_almostCliqueSepDecomp_fin5`: a 5-vertex graph with a strictly non-clique
  size-3 almost-clique minimal separator `{1, 2, 3}` admitting an almost-clique separator
  decomposition whose torsos are `K_4`, instantiating Proposition 1 (`proposition_acs_dec`) with
  `G.treewidth = 3`.
* `exists_nondegenerate_criticalFill_contractionLattice_fin6`: a 6-vertex graph `G` with a
  2-edge forest `F ≤ G`, a critical fill `{0, 5}`, a nonempty unlifted subset `A = {s(3, 4)}`
  with `0 < ncs G F A 0 5 2`, and a lifted subset `B = {s(0, 1)}` with `ncs G F B 0 5 2 = 0`,
  instantiating Proposition 2 (`proposition_critical`) and Observations 1 & 2.
* `exists_nondegenerate_nonCrossingPMCs_cycleGraph_five`: distinct non-crossing PMCs
  `X = {0, 1, 2}` and `Y = {0, 3, 4}` of `cycleGraph 5`, instantiating Section 3 merging
  (`existsUnique_component_of_nonCrossingPMCs`, `maximalClique_torso_merge_pmc_or_minSep`).
* `exists_sharpness_minCut_eq_k_diamond_fin4`: sharpness witness on the 4-vertex diamond graph
  `K_4 - {0, 2}` at `k = 2`, showing that minimum `0`–`2` vertex cut `= 2 = k` with
  `tw(G + {0, 2}) = 3 > 2` does not prevent a size-`2` crossing separator or force `tw(G) > 2`,
  demonstrating that the strict bound `k < S.ncard` in `treewidth_gt_of_minCut_gt_of_addFill_gt`
  cannot be relaxed to `k ≤ S.ncard` (`main.tex:736-738`).
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Helpers: Small Trees and Clique Treewidth Lower Bounds -/

section SmallTrees

private lemma isTree_completeGraph_fin2 : (completeGraph (Fin 2)).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, fun a c hc ↦ ?_⟩
  · by_cases h : a = b
    · subst h; exact .refl _
    · exact Adj.reachable h
  · have h3 : 3 ≤ c.length := hc.three_le_length
    have hle : c.support.tail.length ≤ Fintype.card (Fin 2) := by
      have hnd : c.support.tail.Nodup := hc.support_nodup
      simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ c.support.tail.toFinset
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    simp only [Fintype.card_fin] at hle
    omega

private lemma preconnected_induce_completeGraph_fin2 (F : Set (Fin 2)) :
    ((completeGraph (Fin 2)).induce F).Preconnected := by
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · exact Adj.reachable (show ((completeGraph (Fin 2)).induce F).Adj a b from
      Subtype.coe_ne_coe.mpr hab)

private def path3Tree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private lemma path3Tree_adj_iff {a b : Fin 3} :
    path3Tree.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  simp only [path3Tree, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma preconnected_induce_path3Tree {F : Set (Fin 3)} (hmid : 0 ∈ F → 2 ∈ F → 1 ∈ F) :
    (path3Tree.induce F).Preconnected := by
  have h01 : path3Tree.Adj 0 1 := path3Tree_adj_iff.mpr (by decide)
  have h12 : path3Tree.Adj 1 2 := path3Tree_adj_iff.mpr (by decide)
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  fin_cases i <;> fin_cases j
  · exact .refl _
  · exact Adj.reachable (show (path3Tree.induce F).Adj ⟨0, hi⟩ ⟨1, hj⟩ from h01)
  · have h1 : (1 : Fin 3) ∈ F := hmid hi hj
    exact (Adj.reachable (show (path3Tree.induce F).Adj ⟨0, hi⟩ ⟨1, h1⟩ from h01)).trans
      (Adj.reachable (show (path3Tree.induce F).Adj ⟨1, h1⟩ ⟨2, hj⟩ from h12))
  · exact Adj.reachable (show (path3Tree.induce F).Adj ⟨1, hi⟩ ⟨0, hj⟩ from h01.symm)
  · exact .refl _
  · exact Adj.reachable (show (path3Tree.induce F).Adj ⟨1, hi⟩ ⟨2, hj⟩ from h12)
  · have h1 : (1 : Fin 3) ∈ F := hmid hj hi
    exact (Adj.reachable (show (path3Tree.induce F).Adj ⟨2, hi⟩ ⟨1, h1⟩ from h12.symm)).trans
      (Adj.reachable (show (path3Tree.induce F).Adj ⟨1, h1⟩ ⟨0, hj⟩ from h01.symm))
  · exact Adj.reachable (show (path3Tree.induce F).Adj ⟨2, hi⟩ ⟨1, hj⟩ from h12.symm)
  · exact .refl _

private lemma isTree_path3Tree : path3Tree.IsTree := by
  have h01 : path3Tree.Adj 0 1 := path3Tree_adj_iff.mpr (by decide)
  have h12 : path3Tree.Adj 1 2 := path3Tree_adj_iff.mpr (by decide)
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, fun a c hc ↦ ?_⟩
  · have hto1 : ∀ x : Fin 3, path3Tree.Reachable x 1 := fun x ↦ by
      fin_cases x
      · exact h01.reachable
      · exact .refl _
      · exact h12.symm.reachable
    exact (hto1 a).trans (hto1 b).symm
  · have h3 : 3 ≤ c.length := hc.three_le_length
    have hle : c.support.tail.length ≤ Fintype.card (Fin 3) := by
      have hnd : c.support.tail.Nodup := hc.support_nodup
      simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ c.support.tail.toFinset
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    simp only [Fintype.card_fin] at hle
    have hlen3 : c.length = 3 := by omega
    have h1 : path3Tree.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h2 : path3Tree.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h3' : path3Tree.Adj (c.getVert 2) (c.getVert 0) := by
      have hstep := c.adj_getVert_succ (i := 2) (by omega)
      have h23 : c.getVert (2 + 1) = c.getVert 0 := by
        rw [show 2 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
      rwa [h23] at hstep
    rw [path3Tree_adj_iff] at h1 h2 h3'
    generalize c.getVert 0 = x at h1 h3'
    generalize c.getVert 1 = y at h1 h2
    generalize c.getVert 2 = z at h2 h3'
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at h1 h2 h3'

private lemma three_le_treewidth_of_fin4_clique {W : Type*} [Finite W] {H : SimpleGraph W}
    (f : Fin 4 → W) (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin 4, i ≠ j → H.Adj (f i) (f j)) :
    3 ≤ H.treewidth := by
  classical
  by_contra hlt
  have hhas : H.HasTreewidthLe 2 := treewidth_le_iff.mp (by omega)
  let s : Finset W := Finset.univ.image f
  have hcl : H.IsClique (s : Set W) := by
    intro x hx y hy hne
    have hx' : x ∈ Set.range f := by simpa [s] using hx
    have hy' : y ∈ Set.range f := by simpa [s] using hy
    obtain ⟨i, rfl⟩ := hx'
    obtain ⟨j, rfl⟩ := hy'
    exact hadj i j fun hij ↦ hne (congrArg f hij)
  have hcard_le : s.card ≤ 2 + 1 := hhas.card_le_of_isClique hcl
  have hcard_eq : s.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

private lemma two_le_treewidth_of_fin3_clique {W : Type*} [Finite W] {H : SimpleGraph W}
    (f : Fin 3 → W) (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin 3, i ≠ j → H.Adj (f i) (f j)) :
    2 ≤ H.treewidth := by
  classical
  by_contra hlt
  have hhas : H.HasTreewidthLe 1 := treewidth_le_iff.mp (by omega)
  let s : Finset W := Finset.univ.image f
  have hcl : H.IsClique (s : Set W) := by
    intro x hx y hy hne
    have hx' : x ∈ Set.range f := by simpa [s] using hx
    have hy' : y ∈ Set.range f := by simpa [s] using hy
    obtain ⟨i, rfl⟩ := hx'
    obtain ⟨j, rfl⟩ := hy'
    exact hadj i j fun hij ↦ hne (congrArg f hij)
  have hcard_le : s.card ≤ 1 + 1 := hhas.card_le_of_isClique hcl
  have hcard_eq : s.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

end SmallTrees

/-! ### 2. Witness 1: Proposition 1 on a 5-Vertex Graph with Strictly Non-Clique Almost-Clique -/

section WitnessProp1

/-- A 5-vertex graph `G₅` on `Fin 5`: `{1, 2, 3}` has only the edge `1-2` (strictly non-clique
almost-clique with apex `3`), while `0` and `4` are each adjacent to all of `{1, 2, 3}`. -/
private def acsGraph5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 1 ∧ b = 2) ∨ (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 4 ∧ (b = 1 ∨ b = 2 ∨ b = 3))

private lemma acsGraph5_adj_iff {a b : Fin 5} :
    acsGraph5.Adj a b ↔
      ((a = 1 ∧ b = 2) ∨ (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
        (a = 4 ∧ (b = 1 ∨ b = 2 ∨ b = 3))) ∨
      ((b = 1 ∧ a = 2) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
        (b = 4 ∧ (a = 1 ∨ a = 2 ∨ a = 3))) := by
  simp only [acsGraph5, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 1 (`proposition_acs_dec`)
and Bodlaender–Koster safety (`isSafeSeparator_of_isAlmostClique_isMinimalSep`): on `Fin 5`,
`{1, 2, 3}` is a strictly non-clique almost-clique minimal separator inducing an almost-clique
separator decomposition whose torsos are complete `K_4` graphs, yielding `G.treewidth = 3`. -/
theorem exists_nondegenerate_almostCliqueSepDecomp_fin5 :
    ∃ (G : SimpleGraph (Fin 5)) (T : SimpleGraph (Fin 2)) (A : Fin 2 → Set (Fin 5)),
      IsAlmostCliqueSepDecomp G T A ∧
      ¬ G.IsClique (A 0 ∩ A 1) ∧
      (A 0 ∩ A 1).ncard = 3 ∧
      G.treewidth = 3 := by
  let S : Set (Fin 5) := {1, 2, 3}
  let A : Fin 2 → Set (Fin 5) := ![{0, 1, 2, 3}, {1, 2, 3, 4}]
  have hA0 : A 0 = {0, 1, 2, 3} := rfl
  have hA1 : A 1 = {1, 2, 3, 4} := rfl
  have hinter : A 0 ∩ A 1 = S := by
    ext x; fin_cases x <;> simp [hA0, hA1, S]
  have hnot_cl : ¬ acsGraph5.IsClique S := fun hcl ↦ by
    have hadj : acsGraph5.Adj 1 3 := hcl (by simp [S]) (by simp [S]) (by decide)
    exact (by simp [acsGraph5_adj_iff] : ¬ acsGraph5.Adj 1 3) hadj
  have hac : IsAlmostClique acsGraph5 S := by
    refine IsAlmostClique.of_sdiff_singleton (v := 3) (by simp [S]) fun a ha b hb hne ↦ ?_
    rw [acsGraph5_adj_iff]
    fin_cases a <;> fin_cases b <;> first | decide | simp [S] at ha hb hne
  have hC0 : IsComponentOf acsGraph5 Sᶜ ({0} : Set (Fin 5)) := by
    refine isComponentOf_iff.mpr ⟨?_, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [S]
    · rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨0, rfl⟩⟩⟩
      have hxy : (⟨x, hx⟩ : ({0} : Set (Fin 5))) = ⟨y, hy⟩ :=
        Subtype.ext ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
      rw [hxy]
    · intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx, acsGraph5_adj_iff] at hadj
      fin_cases y <;> first | exact absurd hadj (by decide) | simp [S] at hy
  have hC4 : IsComponentOf acsGraph5 Sᶜ ({4} : Set (Fin 5)) := by
    refine isComponentOf_iff.mpr ⟨?_, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [S]
    · rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨4, rfl⟩⟩⟩
      have hxy : (⟨x, hx⟩ : ({4} : Set (Fin 5))) = ⟨y, hy⟩ :=
        Subtype.ext ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
      rw [hxy]
    · intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx, acsGraph5_adj_iff] at hadj
      fin_cases y <;> first | exact absurd hadj (by decide) | simp [S] at hy
  have hN0 : openNeighborSet acsGraph5 ({0} : Set (Fin 5)) = S := by
    ext x; rw [mem_openNeighborSet_iff]
    fin_cases x <;> simp [S, acsGraph5_adj_iff]
  have hN4 : openNeighborSet acsGraph5 ({4} : Set (Fin 5)) = S := by
    ext x; rw [mem_openNeighborSet_iff]
    fin_cases x <;> simp [S, acsGraph5_adj_iff]
  have hminS : IsMinimalSep acsGraph5 S :=
    isMinimalSep_iff_exists_two_fullComponents.mpr
      ⟨{0}, {4}, isFullComponent_iff.mpr ⟨hC0, hN0⟩, isFullComponent_iff.mpr ⟨hC4, hN4⟩, by simp⟩
  have hTD : acsGraph5.IsTreeDecomposition (completeGraph (Fin 2)) A := by
    refine isTreeDecomposition_iff.mpr
      ⟨isTree_completeGraph_fin2, ?_, ?_, fun _ ↦ preconnected_induce_completeGraph_fin2 _⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x
      · exact ⟨0, by simp [hA0]⟩
      · exact ⟨0, by simp [hA0]⟩
      · exact ⟨0, by simp [hA0]⟩
      · exact ⟨0, by simp [hA0]⟩
      · exact ⟨1, by simp [hA1]⟩
    · intro u v huv
      rw [acsGraph5_adj_iff] at huv
      have hne4 : ∀ z : Fin 5, z ≠ 4 → z ∈ A 0 := fun z hz ↦ by
        match z with
        | 0 | 1 | 2 | 3 => simp [hA0]
        | 4 => exact (hz rfl).elim
      by_cases hu4 : u = 4
      · subst hu4
        refine ⟨1, by simp [hA1], ?_⟩
        fin_cases v <;> simp [hA1] at huv ⊢
      · by_cases hv4 : v = 4
        · subst hv4
          refine ⟨1, ?_, by simp [hA1]⟩
          fin_cases u <;> simp [hA1] at huv ⊢
        · exact ⟨0, hne4 u hu4, hne4 v hv4⟩
  have hACS : IsAlmostCliqueSepDecomp acsGraph5 (completeGraph (Fin 2)) A := by
    refine isAlmostCliqueSepDecomp_iff.mpr ⟨hTD, fun i j hij ↦ ?_⟩
    have hEq : A i ∩ A j = S := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hinter
      · rw [Set.inter_comm]; exact hinter
      · exact (hij rfl).elim
    rw [hEq]
    exact ⟨hminS, hac⟩
  have htorso0 : torso acsGraph5 (A 0) = ⊤ := by
    have hC4_0 : IsComponentOf acsGraph5 (A 0)ᶜ ({4} : Set (Fin 5)) := by
      have hcompl : (A 0)ᶜ = ({4} : Set (Fin 5)) := by ext z; fin_cases z <;> simp [hA0]
      rw [hcompl]
      exact isComponentOf_iff.mpr ⟨le_rfl, hC4.connected, fun _ _ _ hz _ ↦ hz.2 hz.1⟩
    have h0adj : ∀ z ∈ A 0, z ≠ 0 → acsGraph5.Adj 0 z := fun z hz hne ↦ by
      rw [hA0] at hz; rw [acsGraph5_adj_iff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · decide
      · decide
      · decide
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [torso_adj_iff, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hxy : x ≠ y := Subtype.coe_ne_coe.mpr hne
    by_cases hadj : acsGraph5.Adj x y
    · exact Or.inl hadj
    · have hx0 : x ≠ 0 := fun h ↦ hadj (h ▸ h0adj y hy (h ▸ hxy.symm))
      have hy0 : y ≠ 0 := fun h ↦ hadj (h ▸ (h0adj x hx (h ▸ hxy)).symm)
      have hxS : x ∈ S := by
        rw [hA0] at hx; rcases hx with rfl | h <;> [exact (hx0 rfl).elim; exact h]
      have hyS : y ∈ S := by
        rw [hA0] at hy; rcases hy with rfl | h <;> [exact (hy0 rfl).elim; exact h]
      exact Or.inr ⟨{4}, hC4_0, hN4.symm ▸ hxS, hN4.symm ▸ hyS⟩
  have htorso1 : torso acsGraph5 (A 1) = ⊤ := by
    have hC0_1 : IsComponentOf acsGraph5 (A 1)ᶜ ({0} : Set (Fin 5)) := by
      have hcompl : (A 1)ᶜ = ({0} : Set (Fin 5)) := by ext z; fin_cases z <;> simp [hA1]
      rw [hcompl]
      exact isComponentOf_iff.mpr ⟨le_rfl, hC0.connected, fun _ _ _ hz _ ↦ hz.2 hz.1⟩
    have h4adj : ∀ z ∈ A 1, z ≠ 4 → acsGraph5.Adj 4 z := fun z hz hne ↦ by
      rw [hA1] at hz; rw [acsGraph5_adj_iff]
      rcases hz with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exact (hne rfl).elim
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [torso_adj_iff, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hxy : x ≠ y := Subtype.coe_ne_coe.mpr hne
    by_cases hadj : acsGraph5.Adj x y
    · exact Or.inl hadj
    · have hx4 : x ≠ 4 := fun h ↦ hadj (h ▸ h4adj y hy (h ▸ hxy.symm))
      have hy4 : y ≠ 4 := fun h ↦ hadj (h ▸ (h4adj x hx (h ▸ hxy)).symm)
      have hxS : x ∈ S := by
        rw [hA1] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · simp [S]
        · exact (hx4 rfl).elim
      have hyS : y ∈ S := by
        rw [hA1] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · simp [S]
        · simp [S]
        · simp [S]
        · exact (hy4 rfl).elim
      exact Or.inr ⟨{0}, hC0_1, hN0.symm ▸ hxS, hN0.symm ▸ hyS⟩
  have hcardA0 : Nat.card (A 0) = 4 := by
    rw [Nat.card_coe_set_eq, hA0]
    have : ({0, 1, 2, 3} : Set (Fin 5)) = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext z; simp
    rw [this, Set.ncard_coe_finset]; decide
  have hcardA1 : Nat.card (A 1) = 4 := by
    rw [Nat.card_coe_set_eq, hA1]
    have : ({1, 2, 3, 4} : Set (Fin 5)) = (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext z; simp
    rw [this, Set.ncard_coe_finset]; decide
  have htw : acsGraph5.treewidth = 3 := by
    rw [(proposition_acs_dec hACS).1]
    have h0 : (torso acsGraph5 (A 0)).treewidth = 3 := by rw [htorso0, treewidth_top, hcardA0]
    have h1 : (torso acsGraph5 (A 1)).treewidth = 3 := by rw [htorso1, treewidth_top, hcardA1]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i <;> [exact h0.le; exact h1.le]
    · exact h0 ▸ Finset.le_sup (f := fun i : Fin 2 ↦ (torso acsGraph5 (A i)).treewidth)
        (Finset.mem_univ 0)
  have hcardS : (A 0 ∩ A 1).ncard = 3 := by
    rw [hinter]
    have : S = (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by ext z; simp [S]
    rw [this, Set.ncard_coe_finset]; decide
  exact ⟨acsGraph5, completeGraph (Fin 2), A, hACS, hinter.symm ▸ hnot_cl, hcardS, htw⟩

end WitnessProp1

/-! ### 3. Witness 2: Proposition 2 and Observations 1 & 2 on a 6-Vertex Graph -/

section WitnessProp2

/-- A 6-vertex graph `G₆` on `Fin 6`: `K_4` on `{0, 1, 2, 3}`, pendant `3-4`, and `5` adjacent to
`{2, 3}`. Contracting `F₆ = {s(0, 1), s(3, 4)}` yields the 4-vertex diamond `K_4 - {a, d}` of
treewidth `2`, for which `{0, 5}` is a critical fill. -/
private def critGraph6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b : Fin 6 ↦
    (a.val < 4 ∧ b.val < 4 ∧ a ≠ b) ∨ (a = 3 ∧ b = 4) ∨ (a = 5 ∧ (b = 2 ∨ b = 3))

private lemma critGraph6_adj_iff {a b : Fin 6} :
    critGraph6.Adj a b ↔
      ((a.val < 4 ∧ b.val < 4 ∧ a ≠ b) ∨ (a = 3 ∧ b = 4) ∨ (a = 5 ∧ (b = 2 ∨ b = 3))) ∨
      ((b.val < 4 ∧ a.val < 4 ∧ b ≠ a) ∨ (b = 3 ∧ a = 4) ∨ (b = 5 ∧ (a = 2 ∨ a = 3))) := by
  simp only [critGraph6, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- The 2-edge matching forest `F₆ = {s(0, 1), s(3, 4)}` inside `critGraph6`. -/
private def critForest6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b : Fin 6 ↦ (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4)

private lemma critForest6_adj_iff {a b : Fin 6} :
    critForest6.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  simp only [critForest6, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma critForest6_le : critForest6 ≤ critGraph6 := fun a b hab ↦ by
  rw [critForest6_adj_iff] at hab
  rw [critGraph6_adj_iff]
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide

private lemma critForest6_isAcyclic : critForest6.IsAcyclic := by
  intro a c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have h1 : critForest6.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have h2 : critForest6.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have hne : c.getVert 0 ≠ c.getVert 2 := fun heq ↦ by
    rw [c.getVert_zero] at heq
    have := (hc.getVert_endpoint_iff (i := 2) (by omega)).mp heq.symm
    omega
  rw [critForest6_adj_iff] at h1 h2
  generalize c.getVert 0 = x at h1 hne
  generalize c.getVert 1 = y at h1 h2
  generalize c.getVert 2 = z at h2 hne
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at h1 h2 hne

private lemma critForest6_reachable_iff {a b : Fin 6} :
    critForest6.Reachable a b ↔
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl rfl
    | @cons x y z hxy _ ih =>
      rw [critForest6_adj_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases z <;> simp_all
  · rintro (rfl | h)
    · exact .refl _
    · exact Adj.reachable (critForest6_adj_iff.mpr h)

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 2 (`proposition_critical`)
and Observations 1 & 2 (`ncs_pos_of_isUnlifted`, `ncs_eq_zero_of_isLifted`): on `Fin 6`,
`F ≤ G` is a 2-edge forest, `{0, 5}` is a critical fill for `F`, `A = {s(3, 4)} ⊆ E(F)` is a
nonempty unlifted subset with `0 < ncs G F A 0 5 2`, and `B = {s(0, 1)} ⊆ E(F)` is a lifted subset
with `ncs G F B 0 5 2 = 0`. -/
theorem exists_nondegenerate_criticalFill_contractionLattice_fin6 :
    ∃ (G F : SimpleGraph (Fin 6)) (u v : Fin 6) (A B : Set (Sym2 (Fin 6))),
      F ≤ G ∧ F.IsAcyclic ∧ F ≠ ⊥ ∧
      A ⊆ F.edgeSet ∧ A.Nonempty ∧ B ⊆ F.edgeSet ∧
      IsCriticalFill G F u v ∧
      IsUnlifted G F A ∧
      IsCriticalFill G (F.deleteEdges A) u v ∧
      0 < ncs G F A u v (contractForest G F).treewidth ∧
      IsLifted G F B ∧
      ncs G F B u v (contractForest G F).treewidth = 0 := by
  let A : Set (Sym2 (Fin 6)) := {s(3, 4)}
  let B : Set (Sym2 (Fin 6)) := {s(0, 1)}
  let F' : SimpleGraph (Fin 6) := critForest6.deleteEdges A
  let F'' : SimpleGraph (Fin 6) := critForest6.deleteEdges B
  have hFne : critForest6 ≠ ⊥ := fun h ↦ by
    have : critForest6.Adj 0 1 := critForest6_adj_iff.mpr (by decide)
    rw [h] at this; exact this
  have hAsub : A ⊆ critForest6.edgeSet := fun e he ↦ by
    rw [Set.mem_singleton_iff.mp he]
    exact critForest6_adj_iff.mpr (by decide)
  have hBsub : B ⊆ critForest6.edgeSet := fun e he ↦ by
    rw [Set.mem_singleton_iff.mp he]
    exact critForest6_adj_iff.mpr (by decide)
  have hF'_adj : ∀ a b : Fin 6, F'.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b
    rw [deleteEdges_adj, critForest6_adj_iff]
    fin_cases a <;> fin_cases b <;> simp [A]
  have hF'_reach : ∀ a b : Fin 6, F'.Reachable a b ↔ a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons x y z hxy _ ih =>
        rw [hF'_adj] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases z <;> simp_all
    · rintro (rfl | h)
      · exact .refl _
      · exact Adj.reachable ((hF'_adj a b).mpr h)
  have hF''_adj : ∀ a b : Fin 6, F''.Adj a b ↔ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
    intro a b
    rw [deleteEdges_adj, critForest6_adj_iff]
    fin_cases a <;> fin_cases b <;> simp [B]
  have hF''_reach : ∀ a b : Fin 6,
      F''.Reachable a b ↔ a = b ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
    intro a b
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons x y z hxy _ ih =>
        rw [hF''_adj] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases z <;> simp_all
    · rintro (rfl | h)
      · exact .refl _
      · exact Adj.reachable ((hF''_adj a b).mpr h)
  -- Step 1: `tw(G / F) = 2`
  have htwGF_ge : 2 ≤ (contractForest critGraph6 critForest6).treewidth := by
    let f : Fin 3 → Quotient critForest6.reachableSetoid :=
      ![contractProjF critForest6 0, contractProjF critForest6 2, contractProjF critForest6 3]
    refine two_le_treewidth_of_fin3_clique f ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> try rfl
      all_goals
        rw [contractProjF_eq_iff, critForest6_reachable_iff] at hij
        exact absurd hij (by decide)
    · intro i j hne
      fin_cases i <;> fin_cases j <;> dsimp [f] <;> try exact (hne rfl).elim
      all_goals
        refine contractForest_adj_iff.mpr ⟨fun heq ↦ ?_, _, _, ?_, rfl, rfl⟩
        · rw [contractProjF_eq_iff, critForest6_reachable_iff] at heq; exact absurd heq (by decide)
        · exact critGraph6_adj_iff.mpr (by decide)
  have htwGF_le : (contractForest critGraph6 critForest6).treewidth ≤ 2 := by
    have h10 : contractProjF critForest6 1 = contractProjF critForest6 0 :=
      contractProjF_eq_iff.mpr (critForest6_reachable_iff.mpr (by decide))
    have h43 : contractProjF critForest6 4 = contractProjF critForest6 3 :=
      contractProjF_eq_iff.mpr (critForest6_reachable_iff.mpr (by decide))
    let X : Fin 2 → Set (Quotient critForest6.reachableSetoid) :=
      ![{contractProjF critForest6 0, contractProjF critForest6 2, contractProjF critForest6 3},
        {contractProjF critForest6 2, contractProjF critForest6 3, contractProjF critForest6 5}]
    have hX0 : X 0 = {contractProjF critForest6 0, contractProjF critForest6 2,
        contractProjF critForest6 3} := rfl
    have hX1 : X 1 = {contractProjF critForest6 2, contractProjF critForest6 3,
        contractProjF critForest6 5} := rfl
    refine treewidth_le_iff.mpr ⟨2, completeGraph (Fin 2), X, ?_, ?_⟩
    · refine isTreeDecomposition_iff.mpr
        ⟨isTree_completeGraph_fin2, ?_, ?_, fun _ ↦ preconnected_induce_completeGraph_fin2 _⟩
      · ext q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        rw [← contractProjF_eq_mk]
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        match x with
        | 0 => exact ⟨0, by simp [hX0]⟩
        | 1 => exact ⟨0, by simp [hX0, h10]⟩
        | 2 => exact ⟨0, by simp [hX0]⟩
        | 3 => exact ⟨0, by simp [hX0]⟩
        | 4 => exact ⟨0, by simp [hX0, h43]⟩
        | 5 => exact ⟨1, by simp [hX1]⟩
      · intro c₁ c₂ hadj
        obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractForest_adj_iff.mp hadj
        rw [critGraph6_adj_iff] at hxy
        have hne5 : ∀ z : Fin 6, z ≠ 5 → contractProjF critForest6 z ∈ X 0 := fun z hz ↦ by
          match z with
          | 0 | 2 | 3 => simp [hX0]
          | 1 => simp [hX0, h10]
          | 4 => simp [hX0, h43]
          | 5 => exact (hz rfl).elim
        by_cases hx5 : x = 5
        · subst hx5
          refine ⟨1, by simp [hX1], ?_⟩
          fin_cases y <;> simp [hX1] at hxy ⊢
        · by_cases hy5 : y = 5
          · subst hy5
            refine ⟨1, ?_, by simp [hX1]⟩
            fin_cases x <;> simp [hX1] at hxy ⊢
          · exact ⟨0, hne5 x hx5, hne5 y hy5⟩
    · intro t
      refine ⟨Set.toFinite _, ?_⟩
      fin_cases t <;>
        exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  have htwGF : (contractForest critGraph6 critForest6).treewidth = 2 :=
    le_antisymm htwGF_le htwGF_ge
  -- Step 2: `tw((G + {0, 5}) / F) ≥ 3`, hence `IsCriticalFill G F 0 5`
  have htwGF_fill_ge : 3 ≤ (contractForest (addFill critGraph6 0 5) critForest6).treewidth := by
    let f : Fin 4 → Quotient critForest6.reachableSetoid :=
      ![contractProjF critForest6 0, contractProjF critForest6 2,
        contractProjF critForest6 3, contractProjF critForest6 5]
    refine three_le_treewidth_of_fin4_clique f ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> try rfl
      all_goals
        rw [contractProjF_eq_iff, critForest6_reachable_iff] at hij
        exact absurd hij (by decide)
    · intro i j hne
      fin_cases i <;> fin_cases j <;> dsimp [f] <;> try exact (hne rfl).elim
      all_goals
        refine contractForest_adj_iff.mpr ⟨fun heq ↦ ?_, _, _, ?_, rfl, rfl⟩
        · rw [contractProjF_eq_iff, critForest6_reachable_iff] at heq; exact absurd heq (by decide)
        · rw [addFill_adj_iff, critGraph6_adj_iff]; decide
  have hcrit : IsCriticalFill critGraph6 critForest6 0 5 :=
    isCriticalFill_iff.mpr
      ⟨isFill_iff.mpr ⟨by decide, fun h ↦ absurd (critGraph6_adj_iff.mp h) (by decide)⟩, by omega⟩
  -- Step 3: `tw(H_A) ≤ 2` via 3-bag path tree-decomposition, hence `IsUnlifted G F A`
  have htwHA_le : (latticeGraph critGraph6 critForest6 A).treewidth ≤ 2 := by
    change (contractForest critGraph6 F').treewidth ≤ 2
    let X : Fin 3 → Set (Quotient F'.reachableSetoid) :=
      ![{contractProjF F' 0, contractProjF F' 2, contractProjF F' 3},
        {contractProjF F' 2, contractProjF F' 3, contractProjF F' 5},
        {contractProjF F' 3, contractProjF F' 4}]
    have hX0 : X 0 = {contractProjF F' 0, contractProjF F' 2, contractProjF F' 3} := rfl
    have hX1 : X 1 = {contractProjF F' 2, contractProjF F' 3, contractProjF F' 5} := rfl
    have hX2 : X 2 = {contractProjF F' 3, contractProjF F' 4} := rfl
    have h10 : contractProjF F' 1 = contractProjF F' 0 :=
      contractProjF_eq_iff.mpr ((hF'_reach 1 0).mpr (by decide))
    refine treewidth_le_iff.mpr ⟨3, path3Tree, X, ?_, ?_⟩
    · refine isTreeDecomposition_iff.mpr ⟨isTree_path3Tree, ?_, ?_, ?_⟩
      · ext q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        rw [← contractProjF_eq_mk]
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        match x with
        | 0 => exact ⟨0, by simp [hX0]⟩
        | 1 => exact ⟨0, by simp [hX0, h10]⟩
        | 2 => exact ⟨0, by simp [hX0]⟩
        | 3 => exact ⟨0, by simp [hX0]⟩
        | 4 => exact ⟨2, by simp [hX2]⟩
        | 5 => exact ⟨1, by simp [hX1]⟩
      · intro c₁ c₂ hadj
        obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractForest_adj_iff.mp hadj
        rw [critGraph6_adj_iff] at hxy
        have hne45 : ∀ z : Fin 6, z ≠ 4 → z ≠ 5 → contractProjF F' z ∈ X 0 := fun z h4 h5 ↦ by
          match z with
          | 0 | 2 | 3 => simp [hX0]
          | 1 => simp [hX0, h10]
          | 4 => exact (h4 rfl).elim
          | 5 => exact (h5 rfl).elim
        by_cases hx4 : x = 4
        · subst hx4
          refine ⟨2, by simp [hX2], ?_⟩
          fin_cases y <;> simp [hX2] at hxy ⊢
        · by_cases hy4 : y = 4
          · subst hy4
            refine ⟨2, ?_, by simp [hX2]⟩
            fin_cases x <;> simp [hX2] at hxy ⊢
          · by_cases hx5 : x = 5
            · subst hx5
              refine ⟨1, by simp [hX1], ?_⟩
              fin_cases y <;> simp [hX1] at hxy ⊢
            · by_cases hy5 : y = 5
              · subst hy5
                refine ⟨1, ?_, by simp [hX1]⟩
                fin_cases x <;> simp [hX1] at hxy ⊢
              · exact ⟨0, hne45 x hx4 hx5, hne45 y hy4 hy5⟩
      · intro q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        rw [← contractProjF_eq_mk]
        refine preconnected_induce_path3Tree fun h0 h2 ↦ ?_
        simp only [Set.mem_ofPred_eq] at h0 h2 ⊢
        have hx : contractProjF F' x = contractProjF F' 3 := by
          rw [hX2] at h2
          rcases h2 with h | h
          · exact h
          · rw [hX0] at h0
            have hx4 := (hF'_reach x 4).mp (contractProjF_eq_iff.mp h)
            have hx4' : x = 4 := by fin_cases x <;> simp at hx4 ⊢
            subst hx4'
            rcases h0 with h' | h' | h' <;>
              (have hbad := (hF'_reach 4 _).mp (contractProjF_eq_iff.mp h'); simp at hbad)
        rw [hx, hX1]; simp
    · intro t
      refine ⟨Set.toFinite _, ?_⟩
      fin_cases t
      · exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      · exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      · exact (Set.ncard_insert_le _ _).trans (by simp)
  have hunlA : IsUnlifted critGraph6 critForest6 A :=
    isUnlifted_iff.mpr (htwHA_le.trans htwGF.ge)
  -- Step 4: `tw(H_B) ≥ 3` (4-clique `{0, 1, 2, 3}` survives in `G / {s(3, 4)}`), so `IsLifted`
  have htwHB_ge : 3 ≤ (latticeGraph critGraph6 critForest6 B).treewidth := by
    let f : Fin 4 → Quotient F''.reachableSetoid :=
      ![contractProjF F'' 0, contractProjF F'' 1, contractProjF F'' 2, contractProjF F'' 3]
    refine three_le_treewidth_of_fin4_clique f ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> try rfl
      all_goals rw [contractProjF_eq_iff, hF''_reach] at hij; exact absurd hij (by decide)
    · intro i j hne
      fin_cases i <;> fin_cases j <;> dsimp [f] <;> try exact (hne rfl).elim
      all_goals
        refine contractForest_adj_iff.mpr ⟨fun heq ↦ ?_, _, _, ?_, rfl, rfl⟩
        · rw [contractProjF_eq_iff, hF''_reach] at heq; exact absurd heq (by decide)
        · exact critGraph6_adj_iff.mpr (by decide)
  have hliftB : IsLifted critGraph6 critForest6 B := isLifted_iff.mpr (by omega)
  exact ⟨critGraph6, critForest6, 0, 5, A, B,
    critForest6_le, critForest6_isAcyclic, hFne,
    hAsub, Set.singleton_nonempty _, hBsub,
    hcrit, hunlA, proposition_critical critForest6_le hcrit hunlA,
    ncs_pos_of_isUnlifted critForest6_le hcrit hunlA,
    hliftB, ncs_eq_zero_of_isLifted hliftB⟩

end WitnessProp2

/-! ### 4. Witness 3: Section 3 Non-Crossing PMCs on `cycleGraph 5` -/

section WitnessSection3

private lemma cycleGraph4_adj_iff {a b : Fin 4} :
    (cycleGraph 4).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph5_adj_iff {a b : Fin 5} :
    (cycleGraph 5).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) := by
  fin_cases a <;> fin_cases b <;> decide

private def triC5X : SimpleGraph (Fin 5) :=
  cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 2 4

private lemma triC5X_adj_iff {a b : Fin 5} :
    triC5X.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by
  simp only [triC5X, sup_adj, edge_adj, cycleGraph5_adj_iff]
  fin_cases a <;> fin_cases b <;> decide

private def triC5Y : SimpleGraph (Fin 5) :=
  cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 0 3

private lemma triC5Y_adj_iff {a b : Fin 5} :
    triC5Y.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  simp only [triC5Y, sup_adj, edge_adj, cycleGraph5_adj_iff]
  fin_cases a <;> fin_cases b <;> decide

private lemma isMinimalTriangulation_triC5X : IsMinimalTriangulation (cycleGraph 5) triC5X := by
  have hle : cycleGraph 5 ≤ triC5X := le_sup_left.trans le_sup_left
  let X : Fin 3 → Set (Fin 5) := ![{0, 1, 2}, {0, 2, 4}, {2, 3, 4}]
  have hX0 : X 0 = {0, 1, 2} := rfl
  have hX1 : X 1 = {0, 2, 4} := rfl
  have hX2 : X 2 = {2, 3, 4} := rfl
  have hTD : triC5X.IsTreeDecomposition path3Tree X := by
    refine isTreeDecomposition_iff.mpr ⟨isTree_path3Tree, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      match v with
      | 0 => exact ⟨0, by simp [hX0]⟩
      | 1 => exact ⟨0, by simp [hX0]⟩
      | 2 => exact ⟨0, by simp [hX0]⟩
      | 3 => exact ⟨2, by simp [hX2]⟩
      | 4 => exact ⟨1, by simp [hX1]⟩
    · intro u v huv
      rw [triC5X_adj_iff] at huv
      by_cases h1 : u = 1 ∨ v = 1
      · refine ⟨0, ?_, ?_⟩
        · fin_cases u <;> fin_cases v <;> simp_all
        · fin_cases u <;> fin_cases v <;> simp_all
      · by_cases h3 : u = 3 ∨ v = 3
        · refine ⟨2, ?_, ?_⟩
          · fin_cases u <;> fin_cases v <;> simp_all
          · fin_cases u <;> fin_cases v <;> simp_all
        · refine ⟨1, ?_, ?_⟩
          · fin_cases u <;> simp_all
          · fin_cases v <;> simp_all
    · intro v
      refine preconnected_induce_path3Tree fun h0 h2 ↦ ?_
      fin_cases v <;> simp_all
  have hch : triC5X.IsChordal := hTD.isChordal_of_forall_isClique fun t a ha b hb hne ↦ by
    rw [triC5X_adj_iff]
    fin_cases t <;> fin_cases a <;> fin_cases b <;> simp_all
  refine isMinimalTriangulation_iff.mpr ⟨isTriangulation_iff.mpr ⟨hch, hle⟩, fun M hM hMle ↦ ?_⟩
  have hM01 : M.Adj 0 1 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM12 : M.Adj 1 2 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM23 : M.Adj 2 3 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM34 : M.Adj 3 4 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM40 : M.Adj 4 0 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have h13 : ¬ M.Adj 1 3 := fun h ↦ absurd (triC5X_adj_iff.mp (hMle h)) (by decide)
  have h31 : ¬ M.Adj 3 1 := fun h ↦ h13 h.symm
  have h14 : ¬ M.Adj 1 4 := fun h ↦ absurd (triC5X_adj_iff.mp (hMle h)) (by decide)
  have h41 : ¬ M.Adj 4 1 := fun h ↦ h14 h.symm
  have h03 : ¬ M.Adj 0 3 := fun h ↦ absurd (triC5X_adj_iff.mp (hMle h)) (by decide)
  have h30 : ¬ M.Adj 3 0 := fun h ↦ h03 h.symm
  have h02 : M.Adj 0 2 := by
    by_contra hn02
    have hn20 : ¬ M.Adj 2 0 := fun h ↦ hn02 h.symm
    by_cases h24 : M.Adj 2 4
    · let f : cycleGraph 4 ↪g M :=
        { toFun := ![0, 1, 2, 4]
          inj' := by decide
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [cycleGraph4_adj_iff, hM01, hM01.symm, hM12, hM12.symm, h24, h24.symm,
                hM40, hM40.symm, hn02, hn20, h14, h41] }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 4 le_rfl).false f
    · have hn42 : ¬ M.Adj 4 2 := fun h ↦ h24 h.symm
      let f : cycleGraph 5 ↪g M :=
        { toFun := id
          inj' := Function.injective_id
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [cycleGraph5_adj_iff, hM01, hM01.symm, hM12, hM12.symm, hM23, hM23.symm,
                hM34, hM34.symm, hM40, hM40.symm, hn02, hn20, h03, h30, h13, h31, h14, h41,
                h24, hn42] }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 5 (by omega)).false f
  have h24 : M.Adj 2 4 := by
    by_contra hn24
    have hn42 : ¬ M.Adj 4 2 := fun h ↦ hn24 h.symm
    let f : cycleGraph 4 ↪g M :=
      { toFun := ![0, 2, 3, 4]
        inj' := by decide
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [cycleGraph4_adj_iff, h02, h02.symm, hM23, hM23.symm, hM34, hM34.symm,
              hM40, hM40.symm, h03, h30, hn24, hn42] }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 4 le_rfl).false f
  ext a b
  refine ⟨fun hab ↦ ?_, fun hab ↦ hMle hab⟩
  rw [triC5X_adj_iff] at hab
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | exact hM01 | exact hM01.symm | exact hM12 | exact hM12.symm
    | exact hM23 | exact hM23.symm | exact hM34 | exact hM34.symm
    | exact hM40 | exact hM40.symm | exact h02 | exact h02.symm
    | exact h24 | exact h24.symm

private lemma isMinimalTriangulation_triC5Y : IsMinimalTriangulation (cycleGraph 5) triC5Y := by
  have hle : cycleGraph 5 ≤ triC5Y := le_sup_left.trans le_sup_left
  let X : Fin 3 → Set (Fin 5) := ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}]
  have hX0 : X 0 = {0, 1, 2} := rfl
  have hX1 : X 1 = {0, 2, 3} := rfl
  have hX2 : X 2 = {0, 3, 4} := rfl
  have hTD : triC5Y.IsTreeDecomposition path3Tree X := by
    refine isTreeDecomposition_iff.mpr ⟨isTree_path3Tree, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      match v with
      | 0 => exact ⟨0, by simp [hX0]⟩
      | 1 => exact ⟨0, by simp [hX0]⟩
      | 2 => exact ⟨0, by simp [hX0]⟩
      | 3 => exact ⟨1, by simp [hX1]⟩
      | 4 => exact ⟨2, by simp [hX2]⟩
    · intro u v huv
      rw [triC5Y_adj_iff] at huv
      by_cases h1 : u = 1 ∨ v = 1
      · refine ⟨0, ?_, ?_⟩
        · fin_cases u <;> fin_cases v <;> simp_all
        · fin_cases u <;> fin_cases v <;> simp_all
      · by_cases h4 : u = 4 ∨ v = 4
        · refine ⟨2, ?_, ?_⟩
          · fin_cases u <;> fin_cases v <;> simp_all
          · fin_cases u <;> fin_cases v <;> simp_all
        · refine ⟨1, ?_, ?_⟩
          · fin_cases u <;> simp_all
          · fin_cases v <;> simp_all
    · intro v
      refine preconnected_induce_path3Tree fun h0 h2 ↦ ?_
      fin_cases v <;> simp_all
  have hch : triC5Y.IsChordal := hTD.isChordal_of_forall_isClique fun t a ha b hb hne ↦ by
    rw [triC5Y_adj_iff]
    fin_cases t <;> fin_cases a <;> fin_cases b <;> simp_all
  refine isMinimalTriangulation_iff.mpr ⟨isTriangulation_iff.mpr ⟨hch, hle⟩, fun M hM hMle ↦ ?_⟩
  have hM01 : M.Adj 0 1 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM12 : M.Adj 1 2 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM23 : M.Adj 2 3 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM34 : M.Adj 3 4 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have hM40 : M.Adj 4 0 := hM.le (cycleGraph5_adj_iff.mpr (by decide))
  have h13 : ¬ M.Adj 1 3 := fun h ↦ absurd (triC5Y_adj_iff.mp (hMle h)) (by decide)
  have h31 : ¬ M.Adj 3 1 := fun h ↦ h13 h.symm
  have h14 : ¬ M.Adj 1 4 := fun h ↦ absurd (triC5Y_adj_iff.mp (hMle h)) (by decide)
  have h41 : ¬ M.Adj 4 1 := fun h ↦ h14 h.symm
  have h24 : ¬ M.Adj 2 4 := fun h ↦ absurd (triC5Y_adj_iff.mp (hMle h)) (by decide)
  have h42 : ¬ M.Adj 4 2 := fun h ↦ h24 h.symm
  have h02 : M.Adj 0 2 := by
    by_contra hn02
    have hn20 : ¬ M.Adj 2 0 := fun h ↦ hn02 h.symm
    by_cases h03 : M.Adj 0 3
    · let f : cycleGraph 4 ↪g M :=
        { toFun := ![0, 1, 2, 3]
          inj' := by decide
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [cycleGraph4_adj_iff, hM01, hM01.symm, hM12, hM12.symm, hM23, hM23.symm,
                h03, h03.symm, hn02, hn20, h13, h31] }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 4 le_rfl).false f
    · have hn30 : ¬ M.Adj 3 0 := fun h ↦ h03 h.symm
      let f : cycleGraph 5 ↪g M :=
        { toFun := id
          inj' := Function.injective_id
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [cycleGraph5_adj_iff, hM01, hM01.symm, hM12, hM12.symm, hM23, hM23.symm,
                hM34, hM34.symm, hM40, hM40.symm, hn02, hn20, h03, hn30, h13, h31, h14, h41,
                h24, h42] }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 5 (by omega)).false f
  have h03 : M.Adj 0 3 := by
    by_contra hn03
    have hn30 : ¬ M.Adj 3 0 := fun h ↦ hn03 h.symm
    let f : cycleGraph 4 ↪g M :=
      { toFun := ![0, 2, 3, 4]
        inj' := by decide
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [cycleGraph4_adj_iff, h02, h02.symm, hM23, hM23.symm, hM34, hM34.symm,
              hM40, hM40.symm, hn03, hn30, h24, h42] }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hM.isChordal 4 le_rfl).false f
  ext a b
  refine ⟨fun hab ↦ ?_, fun hab ↦ hMle hab⟩
  rw [triC5Y_adj_iff] at hab
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | exact hM01 | exact hM01.symm | exact hM12 | exact hM12.symm
    | exact hM23 | exact hM23.symm | exact hM34 | exact hM34.symm
    | exact hM40 | exact hM40.symm | exact h02 | exact h02.symm
    | exact h03 | exact h03.symm

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3 non-crossing PMC merging
(`existsUnique_component_of_nonCrossingPMCs`, `maximalClique_torso_merge_pmc_or_minSep`):
in `cycleGraph 5`, `X = {0, 1, 2}` and `Y = {0, 3, 4}` are distinct non-crossing PMCs with unique
separating components `C = {3, 4}` and `D = {1, 2}` and overlap `N[C] ∩ N[D] = {0, 2, 3}`. -/
theorem exists_nondegenerate_nonCrossingPMCs_cycleGraph_five :
    ∃ X Y : Set (Fin 5),
      IsPotentialMaximalClique (cycleGraph 5) X ∧
      IsPotentialMaximalClique (cycleGraph 5) Y ∧
      X ≠ Y ∧
      NonCrossingPMCs (cycleGraph 5) X Y ∧
      NonCrossingPMCs (cycleGraph 5) Y X := by
  let X : Set (Fin 5) := {0, 1, 2}
  let Y : Set (Fin 5) := {0, 3, 4}
  have hXmax : Maximal triC5X.IsClique X := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨fun a ha b hb hne ↦ ?_, fun z hz ↦ ?_⟩
    · rw [triC5X_adj_iff]
      fin_cases a <;> fin_cases b <;> first | decide | exact absurd rfl hne | simp [X] at ha hb
    · fin_cases z
      · exact (hz (by simp [X])).elim
      · exact (hz (by simp [X])).elim
      · exact (hz (by simp [X])).elim
      · exact ⟨0, by simp [X], fun h ↦ absurd (triC5X_adj_iff.mp h) (by decide)⟩
      · exact ⟨1, by simp [X], fun h ↦ absurd (triC5X_adj_iff.mp h) (by decide)⟩
  have hYmax : Maximal triC5Y.IsClique Y := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨fun a ha b hb hne ↦ ?_, fun z hz ↦ ?_⟩
    · rw [triC5Y_adj_iff]
      fin_cases a <;> fin_cases b <;> first | decide | exact absurd rfl hne | simp [Y] at ha hb
    · fin_cases z
      · exact (hz (by simp [Y])).elim
      · exact ⟨3, by simp [Y], fun h ↦ absurd (triC5Y_adj_iff.mp h) (by decide)⟩
      · exact ⟨4, by simp [Y], fun h ↦ absurd (triC5Y_adj_iff.mp h) (by decide)⟩
      · exact (hz (by simp [Y])).elim
      · exact (hz (by simp [Y])).elim
  have hX : IsPotentialMaximalClique (cycleGraph 5) X :=
    isPotentialMaximalClique_iff.mpr ⟨triC5X, isMinimalTriangulation_triC5X, hXmax⟩
  have hY : IsPotentialMaximalClique (cycleGraph 5) Y :=
    isPotentialMaximalClique_iff.mpr ⟨triC5Y, isMinimalTriangulation_triC5Y, hYmax⟩
  have hne : X ≠ Y := fun heq ↦ by
    have : (1 : Fin 5) ∈ Y := heq ▸ (by simp [X] : (1 : Fin 5) ∈ X)
    simp [Y] at this
  have hC : IsComponentOf (cycleGraph 5) Xᶜ ({3, 4} : Set (Fin 5)) := by
    refine isComponentOf_iff.mpr ⟨?_, ?_, ?_⟩
    · intro z hz; fin_cases z <;> simp_all [X]
    · rw [connected_iff]
      have h34 : (cycleGraph 5).Adj 3 4 := cycleGraph5_adj_iff.mpr (by decide)
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨3, by simp⟩⟩⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl _
      · exact Adj.reachable (show ((cycleGraph 5).induce _).Adj ⟨3, Or.inl rfl⟩ ⟨4, Or.inr rfl⟩
          from h34)
      · exact Adj.reachable (show ((cycleGraph 5).induce _).Adj ⟨4, Or.inr rfl⟩ ⟨3, Or.inl rfl⟩
          from h34.symm)
      · exact .refl _
    · intro a _ b hb _
      fin_cases b <;> simp [X] at hb
  have hYsub : Y ⊆ closedNeighborSet (cycleGraph 5) ({3, 4} : Set (Fin 5)) := by
    intro y hy
    rw [mem_closedNeighborSet_iff]
    rcases hy with rfl | rfl | rfl
    · exact Or.inr ⟨4, Or.inr rfl, cycleGraph5_adj_iff.mpr (by decide)⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have hnc : NonCrossingPMCs (cycleGraph 5) X Y := nonCrossingPMCs_iff.mpr ⟨{3, 4}, hC, hYsub⟩
  exact ⟨X, Y, hX, hY, hne, hnc, hnc.symm hX⟩

end WitnessSection3

/-! ### 5. Witness 4: Sharpness of the Section 4.4 Min-Cut Criterion at `minCut = k` -/

section WitnessMinCutSharpness

/-- The 4-vertex diamond graph `K_4 - {0, 2}` on `Fin 4`. -/
private def diamondGraph4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)

private lemma diamondGraph4_adj_iff {a b : Fin 4} :
    diamondGraph4.Adj a b ↔
      a ≠ b ∧ ¬ (a = 0 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 0) := by
  simp only [diamondGraph4, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- **Sharpness witness for the Section 4.4 min-cut criterion (`main.tex:736-738`)**:
on the 4-vertex diamond graph `G = K_4 - {0, 2}` at `k = 2`:
1. Every `0`–`2` vertex separator `S` has cardinality at least `2 = k` (`2 ≤ S.ncard`).
2. `G + {0, 2} = K_4` has treewidth `3 > 2 = k`, so `{0, 2}` is critical for `F = ⊥`.
3. Yet `{1, 3}` is a `0`–`2` separator of cardinality `2 ≤ k` crossing `{0, 2}`, and
   `G.treewidth = 2` (so `¬ (2 < G.treewidth)`).
Hence the strict inequality `k < S.ncard` in `treewidth_gt_of_minCut_gt_of_addFill_gt` is sharp
and cannot be weakened to `k ≤ S.ncard`. -/
theorem exists_sharpness_minCut_eq_k_diamond_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (u v : Fin 4) (k : ℕ),
      k = 2 ∧
      IsCriticalFill G ⊥ u v ∧
      (∀ S : Set (Fin 4), G.IsVertexSep u v S → k ≤ S.ncard) ∧
      (∃ S : Set (Fin 4), G.IsVertexSep u v S ∧ S.ncard = k) ∧
      k < (addFill G u v).treewidth ∧
      G.treewidth = k := by
  have htw_le : diamondGraph4.treewidth ≤ 2 := by
    let X : Fin 2 → Set (Fin 4) := ![{0, 1, 3}, {1, 2, 3}]
    have hX0 : X 0 = {0, 1, 3} := rfl
    have hX1 : X 1 = {1, 2, 3} := rfl
    refine treewidth_le_iff.mpr ⟨2, completeGraph (Fin 2), X, ?_, ?_⟩
    · refine isTreeDecomposition_iff.mpr
        ⟨isTree_completeGraph_fin2, ?_, ?_, fun _ ↦ preconnected_induce_completeGraph_fin2 _⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        match x with
        | 0 => exact ⟨0, by simp [hX0]⟩
        | 1 => exact ⟨0, by simp [hX0]⟩
        | 2 => exact ⟨1, by simp [hX1]⟩
        | 3 => exact ⟨0, by simp [hX0]⟩
      · intro a b hab
        rw [diamondGraph4_adj_iff] at hab
        by_cases h0 : a = 0 ∨ b = 0
        · refine ⟨0, ?_, ?_⟩
          · fin_cases a <;> fin_cases b <;> simp_all
          · fin_cases a <;> fin_cases b <;> simp_all
        · refine ⟨1, ?_, ?_⟩
          · fin_cases a <;> simp_all
          · fin_cases b <;> simp_all
    · intro t
      refine ⟨Set.toFinite _, ?_⟩
      fin_cases t <;>
        exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  have htw_ge : 2 ≤ diamondGraph4.treewidth := by
    let f : Fin 3 → Fin 4 := ![0, 1, 3]
    refine two_le_treewidth_of_fin3_clique f (by decide) fun i j hne ↦ ?_
    rw [diamondGraph4_adj_iff]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
  have htw_eq : diamondGraph4.treewidth = 2 := le_antisymm htw_le htw_ge
  have hadd_top : addFill diamondGraph4 0 2 = ⊤ := by
    ext a b
    rw [addFill_adj_iff, diamondGraph4_adj_iff, top_adj]
    fin_cases a <;> fin_cases b <;> decide
  have hadd_tw : (addFill diamondGraph4 0 2).treewidth = 3 := by
    rw [hadd_top, treewidth_top]
    simp
  have hcrit : IsCriticalFill diamondGraph4 ⊥ 0 2 := by
    refine isCriticalFill_iff.mpr
      ⟨isFill_iff.mpr ⟨by decide, fun h ↦ absurd (diamondGraph4_adj_iff.mp h) (by decide)⟩, ?_⟩
    rw [(contractForest_bot_iso diamondGraph4).treewidth_eq,
      (contractForest_bot_iso (addFill diamondGraph4 0 2)).treewidth_eq, htw_eq, hadd_tw]
    omega
  have hmincut_ge : ∀ S : Set (Fin 4), diamondGraph4.IsVertexSep 0 2 S → 2 ≤ S.ncard := by
    intro S hsep
    obtain ⟨h0S, h2S, hwalks⟩ := isVertexSep_iff.mp hsep
    have h1S : (1 : Fin 4) ∈ S := by
      have h01 : diamondGraph4.Adj 0 1 := diamondGraph4_adj_iff.mpr (by decide)
      have h12 : diamondGraph4.Adj 1 2 := diamondGraph4_adj_iff.mpr (by decide)
      obtain ⟨w, hw, hwS⟩ := hwalks (.cons h01 (.cons h12 .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (h0S hwS).elim
      · exact hwS
      · exact (h2S hwS).elim
    have h3S : (3 : Fin 4) ∈ S := by
      have h03 : diamondGraph4.Adj 0 3 := diamondGraph4_adj_iff.mpr (by decide)
      have h32 : diamondGraph4.Adj 3 2 := diamondGraph4_adj_iff.mpr (by decide)
      obtain ⟨w, hw, hwS⟩ := hwalks (.cons h03 (.cons h32 .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (h0S hwS).elim
      · exact hwS
      · exact (h2S hwS).elim
    have hsub : ({1, 3} : Set (Fin 4)) ⊆ S := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hcard13 : ({1, 3} : Set (Fin 4)).ncard = 2 := by
      have : ({1, 3} : Set (Fin 4)) = (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext z; simp
      rw [this, Set.ncard_coe_finset]; decide
    exact hcard13 ▸ Set.ncard_le_ncard hsub (Set.toFinite S)
  have hsep13 : diamondGraph4.IsVertexSep 0 2 ({1, 3} : Set (Fin 4)) := by
    refine isVertexSep_iff.mpr ⟨by simp, by simp, fun p ↦ ?_⟩
    by_contra! hall
    have hstay : ∀ {a b : Fin 4} (q : diamondGraph4.Walk a b),
        (∀ w ∈ q.support, w ∉ ({1, 3} : Set (Fin 4))) → a = 0 → b = 0 := by
      intro a b q hq ha
      induction q with
      | nil => exact ha
      | @cons x y z hxy r ih =>
        subst ha
        have hy : y ∉ ({1, 3} : Set (Fin 4)) := hq y (by simp)
        have hxy' := diamondGraph4_adj_iff.mp hxy
        fin_cases y <;> simp_all
    exact absurd (hstay p hall rfl) (by decide)
  have hcard13 : ({1, 3} : Set (Fin 4)).ncard = 2 := by
    have : ({1, 3} : Set (Fin 4)) = (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext z; simp
    rw [this, Set.ncard_coe_finset]; decide
  exact ⟨diamondGraph4, 0, 2, 2, rfl, hcrit, hmincut_ge, ⟨{1, 3}, hsep13, hcard13⟩,
    by omega, htw_eq⟩

end WitnessMinCutSharpness

end Papers.arxiv_2202_07793
