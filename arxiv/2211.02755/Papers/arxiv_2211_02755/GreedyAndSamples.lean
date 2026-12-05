/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.Framework
public import PaperLib.Combinatorics.Graph.CycleMatroid

import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Graph.Tree
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Greedy Algorithms, SAMPLE-CONTRACTED, SAMPLE, and the Virtual Algorithm

This module formalizes Section 3.4 (Definition `\label{def:GreedyAlgoMSP}`), Section 4.1
(`SAMPLE-CONTRACTED` and `SAMPLE`), and Section 4.2 (the Virtual Algorithm for MSP) of Simon Park,
*Extension of Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`), together
with a multigraph-to-cycle-matroid reachability bridge reused across the Hat Graph, Modified Hat
Graph, and Strong Forbidden Sets sections.

## Main definitions

* `Papers.arxiv_2211_02755.graphOfEnds`: constructs a `Graph V E` with vertex set `Set.univ` and
  edge set `Set.univ` from an endpoint map `E → V × V`.
* `Papers.arxiv_2211_02755.IsGreedyAlgo`, `Papers.arxiv_2211_02755.IsOnlineGreedyAlgo`:
  Greedy Algorithms for MSP.
* `Papers.arxiv_2211_02755.sampleContractedAlgo`, `Papers.arxiv_2211_02755.sampleAlgo`:
  the `SAMPLE-CONTRACTED` and `SAMPLE` algorithms (Section 4.1).
* `Papers.arxiv_2211_02755.virtualAlgo`: the Virtual Algorithm for MSP (`\label{algo:VirtualMSP}`,
  Section 4.2).
* `Papers.arxiv_2211_02755.triangleGraph`, `Papers.arxiv_2211_02755.triangleMatroid`,
  `Papers.arxiv_2211_02755.triangleWeight`: the 3-vertex triangle graph of Figure 2.

## Main results

* `Papers.arxiv_2211_02755.cycleMatroid_mem_closure_iff_reachable`,
  `Papers.arxiv_2211_02755.cycleMatroid_mem_mwbOn_iff`: graphic-matroid span and `MWB`
  characterization via reachability.
* `Papers.arxiv_2211_02755.lemma_sampleContracted1`,
  `Papers.arxiv_2211_02755.lemma_sampleContracted2`,
  `Papers.arxiv_2211_02755.thm_sampleContracted_isOnlineGreedyAlgo`,
  `Papers.arxiv_2211_02755.thm_sampleContracted_isGreedyAlgo`: `SAMPLE-CONTRACTED` is a Greedy
  Algorithm (Section 4.1).
* `Papers.arxiv_2211_02755.thm_sampleNotGreedyAlgo`: `\label{thm:SampleNotGreedyAlgo}` (`SAMPLE`
  is not a Greedy Algorithm).
* `Papers.arxiv_2211_02755.prop_chooseTopElement`,
  `Papers.arxiv_2211_02755.lemma_virtualChooseTopElement`,
  `thm_virtualNotGreedyAlgo`: `\label{prop:chooseTopElement}`, and the Virtual Algorithm is not
  a Greedy Algorithm
  (Section 4.2).
-/

public section

open Set Matroid Graph
open scoped Graph

namespace Papers.arxiv_2211_02755

/-! ### Multigraph Builder and Cycle-Matroid Reachability Bridge -/

section GraphicBridge

variable {V E : Type*}

/-- Build a multigraph `Graph V E` with vertex set `Set.univ` and edge set `Set.univ` from an
endpoint assignment `ends : E → V × V`. -/
def graphOfEnds (ends : E → V × V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm := fun _ _ => ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  left_mem_of_isLink := fun _ _ _ _ => mem_univ _
  edge_mem_iff_exists_isLink := fun e =>
    ⟨fun _ => ⟨(ends e).1, (ends e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ => mem_univ _⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 => by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The vertex set of `graphOfEnds ends` is `Set.univ`. -/
theorem graphOfEnds_vertexSet (ends : E → V × V) : V(graphOfEnds ends) = Set.univ := by
  rw [graphOfEnds]

/-- The edge set of `graphOfEnds ends` is `Set.univ`. -/
theorem graphOfEnds_edgeSet (ends : E → V × V) : E(graphOfEnds ends) = Set.univ := by
  rw [graphOfEnds]

/-- Link characterization of `graphOfEnds ends`. -/
theorem graphOfEnds_isLink (ends : E → V × V) (e : E) (x y : V) :
    (graphOfEnds ends).IsLink e x y ↔
      (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1) := by
  rw [graphOfEnds]

/-- The ground set of `(graphOfEnds ends).cycleMatroid` is `Set.univ`. -/
theorem graphOfEnds_cycleMatroid_ground (ends : E → V × V) :
    (graphOfEnds ends).cycleMatroid.E = Set.univ := by
  rw [Graph.cycleMatroid_ground, graphOfEnds_edgeSet]

/-- In any graphic matroid `G.cycleMatroid` with `E(G) = Set.univ`, an edge `e` linking `x` and `y`
lies in the matroid closure `G.cycleMatroid.closure S` if and only if `x` and `y` are reachable in
the restricted graph `G.restrict S`. -/
theorem cycleMatroid_mem_closure_iff_reachable {G : Graph V E} (hE : E(G) = Set.univ)
    {e : E} {x y : V} (he : G.IsLink e x y) (S : Set E) :
    e ∈ G.cycleMatroid.closure S ↔ (G.restrict S).Reachable x y := by
  have hSsub : S ⊆ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground, hE]; exact subset_univ _
  have heE : e ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground, hE]; exact mem_univ _
  obtain ⟨I, hI⟩ := G.cycleMatroid.exists_isBasis S hSsub
  have hIF : (G.restrict I).IsForest := (Graph.cycleMatroid_indep_iff.mp hI.indep).2
  have hcl_eq : G.cycleMatroid.closure I = G.cycleMatroid.closure S := hI.closure_eq_closure
  constructor
  · intro hcl
    rw [← hcl_eq] at hcl
    by_cases heI : e ∈ I
    · have hl : (G.restrict S).IsLink e x y := ⟨hI.subset heI, he⟩
      exact hl.reachable
    · have hnotI : ¬ G.cycleMatroid.Indep (insert e I) := fun hind =>
        ((hI.indep.insert_indep_iff_of_notMem heI).mp hind).2 hcl
      have hnotF : ¬ (G.restrict (insert e I)).IsForest := fun hF =>
        hnotI (Graph.cycleMatroid_indep_iff.mpr ⟨by rw [hE]; exact subset_univ _, hF⟩)
      have hreachI : (G.restrict I).Reachable x y :=
        hIF.reachable_restrict_of_not_isForest_insert he heI hnotF
      exact hreachI.mono (G.restrict_mono_right hI.subset)
  · intro hreachS
    by_cases heS : e ∈ S
    · exact G.cycleMatroid.subset_closure S hSsub heS
    · -- Every edge `f ∈ S` links vertices already reachable in `G.restrict I`.
      have hlink : ∀ {f a b}, (G.restrict S).IsLink f a b → (G.restrict I).Reachable a b := by
        intro f a b hf
        by_cases hfI : f ∈ I
        · exact (show (G.restrict I).IsLink f a b from ⟨hfI, hf.2⟩).reachable
        · have hfcl : f ∈ G.cycleMatroid.closure I := by
            rw [hcl_eq]; exact G.cycleMatroid.subset_closure S hSsub hf.1
          have hnotI : ¬ G.cycleMatroid.Indep (insert f I) := fun hind =>
            ((hI.indep.insert_indep_iff_of_notMem hfI).mp hind).2 hfcl
          have hnotF : ¬ (G.restrict (insert f I)).IsForest := fun hF =>
            hnotI (Graph.cycleMatroid_indep_iff.mpr ⟨by rw [hE]; exact subset_univ _, hF⟩)
          exact hIF.reachable_restrict_of_not_isForest_insert hf.2 hfI hnotF
      have hwalk : ∀ {a b}, (G.restrict S).Walk a b → a ∈ V(G.restrict S) →
          (G.restrict I).Reachable a b := by
        intro a b p ha
        induction p with
        | nil => exact Graph.Reachable.refl (by simpa using ha)
        | cons f hf p ih => exact (hlink hf).trans (ih hf.right_mem)
      have hreachI : (G.restrict I).Reachable x y := by
        obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hreachS
        exact hwalk p hx
      rw [← hcl_eq]
      by_contra he_not_cl
      have heI : e ∉ I := fun h => heS (hI.subset h)
      have hind : G.cycleMatroid.Indep (insert e I) :=
        (hI.indep.insert_indep_iff_of_notMem heI).mpr ⟨heE, he_not_cl⟩
      have hF : (G.restrict (insert e I)).IsForest := (Graph.cycleMatroid_indep_iff.mp hind).2
      have he_mem_ins : e ∈ E(G.restrict (insert e I)) := ⟨he.edge_mem, mem_insert e I⟩
      have hbr : (G.restrict (insert e I)).IsBridge e :=
        Graph.isForest_iff_forall_isBridge.mp hF he_mem_ins
      have he_link_ins : (G.restrict (insert e I)).IsLink e x y := ⟨mem_insert e I, he⟩
      have hnot_del : ¬ ((G.restrict (insert e I)).deleteEdges {e}).Reachable x y :=
        he_link_ins.isBridge_iff_not_reachable_deleteEdges.mp hbr
      rw [G.restrict_insert_deleteEdges_singleton heI] at hnot_del
      exact hnot_del hreachI

/-- Graphic-matroid `MWB` characterization via reachability: an edge `e` linking `x` and `y`
belongs to `mwbOn G.cycleMatroid v Y` if and only if `e ∈ Y` and `x, y` are not reachable in
`G.restrict {f ∈ Y | v e < v f}`. -/
theorem cycleMatroid_mem_mwbOn_iff {G : Graph V E} (hE : E(G) = Set.univ)
    {e : E} {x y : V} (he : G.IsLink e x y) (v : E → ℝ) (Y : Set E) :
    e ∈ mwbOn G.cycleMatroid v Y ↔
      e ∈ Y ∧ ¬ (G.restrict {f ∈ Y | v e < v f}).Reachable x y := by
  have hY : Y ⊆ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground, hE]; exact subset_univ _
  rw [mem_mwbOn_iff hY, cycleMatroid_mem_closure_iff_reachable hE he]

end GraphicBridge

/-! ### Greedy Algorithms for MSP (Section 3.4) -/

section GreedyAlgorithms

variable {α : Type*} [Fintype α]

/-- `\label{def:GreedyAlgoMSP}` (Section 3.4): an algorithm `alg` is a *Greedy Algorithm for MSP*
if at all times `τ ≥ p` it maintains an independent set `I_τ` with `A_τ ⊆ I_τ ⊆ A_τ ∪ S` spanning
`V_τ` (i.e., `V_τ ⊆ M.closure I_τ`, equivalently `(M ↾ V_τ).closure I_τ = V_τ`), and accepts an
element `u` arriving at `t u ≥ p` iff `u ∈ MWB((M ↾ (I_{t(u)} ∪ {u})) ／ A_{t(u)})`. -/
structure IsGreedyAlgo (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M) where
  /-- The maintained reference independent set `I_τ` for arrival profile `t` and time `τ`. -/
  refSet : (α → ℝ) → ℝ → Set α
  /-- `I_τ` is independent in `M` for every injective `t` and `τ ≥ p`. -/
  refSet_indep : ∀ t, Function.Injective t → ∀ τ, alg.p ≤ τ → M.Indep (refSet t τ)
  /-- `A_τ ⊆ I_τ`. -/
  acceptedBefore_subset_refSet : ∀ t, Function.Injective t → ∀ τ, alg.p ≤ τ →
    acceptedBefore alg t τ ⊆ refSet t τ
  /-- `I_τ ⊆ A_τ ∪ S`. -/
  refSet_subset : ∀ t, Function.Injective t → ∀ τ, alg.p ≤ τ →
    refSet t τ ⊆ acceptedBefore alg t τ ∪ sampleSet t alg.p
  /-- `I_τ` spans `V_τ` (`V_τ ⊆ M.closure I_τ`). -/
  arrivedBefore_subset_closure_refSet : ∀ t, Function.Injective t → ∀ τ, alg.p ≤ τ →
    arrivedBefore t τ ⊆ M.closure (refSet t τ)
  /-- Acceptance rule: for `u` arriving at `t u ≥ p`, `u ∈ A` iff
  `u ∈ MWB((M ↾ insert u (I_{t(u)})) ／ A_{t(u)})`. -/
  accepted_iff : ∀ t, Function.Injective t → ∀ u, alg.p ≤ t u →
    (u ∈ alg.accepted t ↔
      u ∈ mwb ((M ↾ insert u (refSet t (t u))) ／ acceptedBefore alg t (t u)) v)

/-- Online-causal Greedy Algorithm: an `IsGreedyAlgo` whose maintained reference set `I_τ` depends
only on arrivals strictly before time `τ`. -/
structure IsOnlineGreedyAlgo (M : Matroid α) (v : α → ℝ) (alg : OnlineMSPAlgo M)
    extends IsGreedyAlgo M v alg where
  /-- Online causality of `refSet`: if two injective arrival profiles agree on all elements
  arriving strictly before `τ`, they produce the same `refSet` at time `τ`. -/
  refSet_causal : ∀ t₁ t₂, Function.Injective t₁ → Function.Injective t₂ → ∀ τ, alg.p ≤ τ →
    (∀ u, t₁ u < τ ∨ t₂ u < τ → t₁ u = t₂ u) → refSet t₁ τ = refSet t₂ τ

end GreedyAlgorithms

/-! ### Section 4.1: `SAMPLE-CONTRACTED` and `SAMPLE` -/

section SampleAlgorithms

variable {α : Type*} [Fintype α]

/-- Step predicate for `SAMPLE-CONTRACTED`: `u ∈ MWB((M ／ A) ↾ (S ∪ {u}))`. -/
def sampleContractedStep (M : Matroid α) (v : α → ℝ) (S _V A : Set α) (u : α) : Prop :=
  u ∈ mwb ((M ／ A) ↾ insert u S) v

private theorem sampleContractedStep_indep {β : Type*} (M : Matroid β) (v : β → ℝ)
    (S V A : Set β) (u : β) (hA : M.Indep A) (hstep : sampleContractedStep M v S V A u) :
    M.Indep (insert u A) := by
  have hmem := (mem_mwb_iff ((M ／ A) ↾ insert u S) v).mp hstep
  have hnotloop : u ∉ ((M ／ A) ↾ insert u S).closure ∅ := fun hcl =>
    hmem.2 (((M ／ A) ↾ insert u S).closure_subset_closure (empty_subset _) hcl)
  have hu_indep_rest : ((M ／ A) ↾ insert u S).Indep {u} := by
    rw [← insert_empty_eq]
    exact (((M ／ A) ↾ insert u S).empty_indep.insert_indep_iff_of_notMem (notMem_empty u)).mpr
      ⟨hmem.1, hnotloop⟩
  have hu_indep_con : (M ／ A).Indep {u} := (restrict_indep_iff.mp hu_indep_rest).1
  have hcon := (hA.contract_indep_iff).mp hu_indep_con
  simpa [singleton_union] using hcon.2

/-- Section 4.1, Definition 1: the `SAMPLE-CONTRACTED` algorithm with sampling probability
`p ∈ [0, 1]`. -/
noncomputable def sampleContractedAlgo (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : OnlineMSPAlgo M :=
  mkOnlineMSPAlgo (sampleContractedStep M v)
    (sampleContractedStep_indep M v) p hp0 hp1

/-- The sampling threshold of `sampleContractedAlgo` is `p`. -/
@[simp]
theorem sampleContractedAlgo_p (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sampleContractedAlgo M v p hp0 hp1).p = p := by
  rw [sampleContractedAlgo, mkOnlineMSPAlgo_p]

/-- Exact step equation for `sampleContractedAlgo`. -/
theorem mem_sampleContractedAlgo_iff (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (u : α) :
    u ∈ (sampleContractedAlgo M v p hp0 hp1).accepted t ↔
      p ≤ t u ∧
        u ∈ mwb ((M ／ acceptedBefore (sampleContractedAlgo M v p hp0 hp1) t (t u)) ↾
          insert u (sampleSet t p)) v :=
  mem_mkOnlineMSPAlgo_iff _ _ p hp0 hp1 t u

/-- Step predicate for `SAMPLE`: `A ∪ {u} ∈ I` and `u ∈ MWB(M ↾ (S ∪ {u}))`. -/
def sampleStep (M : Matroid α) (v : α → ℝ) (S _V A : Set α) (u : α) : Prop :=
  M.Indep (insert u A) ∧ u ∈ mwbOn M v (insert u S)

/-- Section 4.1, Definition 2: the `SAMPLE` algorithm with sampling probability `p ∈ [0, 1]`. -/
noncomputable def sampleAlgo (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : OnlineMSPAlgo M :=
  mkOnlineMSPAlgo (sampleStep M v) (fun _ _ _ _ _ h => h.1) p hp0 hp1

/-- The sampling threshold of `sampleAlgo` is `p`. -/
@[simp]
theorem sampleAlgo_p (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sampleAlgo M v p hp0 hp1).p = p := by
  rw [sampleAlgo, mkOnlineMSPAlgo_p]

/-- Exact step equation for `sampleAlgo`. -/
theorem mem_sampleAlgo_iff (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (u : α) :
    u ∈ (sampleAlgo M v p hp0 hp1).accepted t ↔
      p ≤ t u ∧
        M.Indep (insert u (acceptedBefore (sampleAlgo M v p hp0 hp1) t (t u))) ∧
        u ∈ mwbOn M v (insert u (sampleSet t p)) :=
  mem_mkOnlineMSPAlgo_iff _ _ p hp0 hp1 t u

/-- Reference set `I_τ = MWB((M ／ A_τ) ↾ S) ∪ A_τ` for `SAMPLE-CONTRACTED`. -/
noncomputable def sampleContractedRefSet (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (τ : ℝ) : Set α :=
  let A := acceptedBefore (sampleContractedAlgo M v p hp0 hp1) t τ
  mwb ((M ／ A) ↾ sampleSet t p) v ∪ A

/-- `\label{lemma:SampleContracted1}`: the choice `I_τ = MWB((M ／ A_τ) ↾ S) ∪ A_τ` satisfies
Condition 1 of Definition `\label{def:GreedyAlgoMSP}` (independence, `A_τ ⊆ I_τ ⊆ A_τ ∪ S`,
and `V_τ ⊆ M.closure I_τ`). -/
theorem lemma_sampleContracted1 (M : Matroid α) (v : α → ℝ)
    (hE : M.E = Set.univ) (hv : Function.Injective v)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : α → ℝ} (ht : Function.Injective t) {τ : ℝ} (_hτ : p ≤ τ) :
    let alg := sampleContractedAlgo M v p hp0 hp1
    let I := sampleContractedRefSet M v p hp0 hp1 t τ
    M.Indep I ∧
      acceptedBefore alg t τ ⊆ I ∧
      I ⊆ acceptedBefore alg t τ ∪ sampleSet t p ∧
      arrivedBefore t τ ⊆ M.closure I := by
  set alg := sampleContractedAlgo M v p hp0 hp1
  set A := acceptedBefore alg t τ
  set S := sampleSet t p
  set B := mwb ((M ／ A) ↾ S) v
  set I := B ∪ A
  have hA_ind : M.Indep A := acceptedBefore_indep alg ht τ
  have hAS : Disjoint A S := by
    simpa [alg, A, S] using disjoint_acceptedBefore_sampleSet alg t τ
  have hS_sub : S ⊆ (M ／ A).E := by
    rw [contract_ground, hE]
    exact subset_sdiff.mpr ⟨subset_univ _, hAS.symm⟩
  have hB_eq : B = mwbOn (M ／ A) v S := (mwbOn_eq_mwb_restrict (M ／ A) v S).symm
  have hB_basis : (M ／ A).IsBasis B S := by
    rw [hB_eq]
    exact mwbOn_isBasis hS_sub (Set.toFinite S) hv.injOn
  have hI_ind : M.Indep I := ((hA_ind.contract_indep_iff).mp hB_basis.indep).2
  have hA_sub_I : A ⊆ I := subset_union_right
  have hI_sub : I ⊆ A ∪ S :=
    union_subset (hB_basis.subset.trans subset_union_right) subset_union_left
  have hSA_sub_cl : S ∪ A ⊆ M.closure I := by
    refine union_subset ?_ (hA_sub_I.trans (M.subset_closure I hI_ind.subset_ground))
    intro s hs
    have hs_cl : s ∈ (M ／ A).closure B := hB_basis.subset_closure hs
    rw [contract_closure_eq] at hs_cl
    exact hs_cl.1
  have hV_sub_cl : arrivedBefore t τ ⊆ M.closure I := by
    intro u huV
    have huV_lt : t u < τ := mem_arrivedBefore.mp huV
    by_cases huS : u ∈ S
    · exact hSA_sub_cl (Or.inl huS)
    · by_cases huA : u ∈ A
      · exact hSA_sub_cl (Or.inr huA)
      · have hpu : p ≤ t u := not_lt.mp (fun h => huS (mem_sampleSet.mpr h))
        have hu_notA : u ∉ alg.accepted t := fun h => huA (mem_acceptedBefore.mpr ⟨h, huV_lt⟩)
        have hnot_mwb : u ∉ mwb ((M ／ acceptedBefore alg t (t u)) ↾ insert u S) v := by
          intro hm
          exact hu_notA ((mem_sampleContractedAlgo_iff M v p hp0 hp1 t u).mpr ⟨hpu, hm⟩)
        set A' := acceptedBefore alg t (t u)
        have hA'_sub_A : A' ⊆ A := acceptedBefore_mono alg t (le_of_lt huV_lt)
        have hu_notA' : u ∉ A' := fun h => lt_irrefl (t u) (mem_acceptedBefore.mp h).2
        have hAS' : Disjoint A' S := by
          simpa [alg, A', S] using disjoint_acceptedBefore_sampleSet alg t (t u)
        have hins_sub : insert u S ⊆ (M ／ A').E := by
          rw [contract_ground, hE]
          refine insert_subset ⟨mem_univ _, hu_notA'⟩ ?_
          exact subset_sdiff.mpr ⟨subset_univ _, hAS'.symm⟩
        rw [← mwbOn_eq_mwb_restrict, mem_mwbOn_iff hins_sub] at hnot_mwb
        have hu_cl_con : u ∈ (M ／ A').closure {x ∈ insert u S | v u < v x} := by
          by_contra hnot
          exact hnot_mwb ⟨mem_insert u S, hnot⟩
        have hheavy_sub_S : {x ∈ insert u S | v u < v x} ⊆ S := by
          intro x ⟨hx, hlt⟩
          rcases mem_insert_iff.mp hx with rfl | hxS
          · exact absurd hlt (lt_irrefl _)
          · exact hxS
        have hu_cl_S : u ∈ (M ／ A').closure S :=
          (M ／ A').closure_subset_closure hheavy_sub_S hu_cl_con
        rw [contract_closure_eq] at hu_cl_S
        have hSA'_sub : S ∪ A' ⊆ S ∪ A := union_subset_union_right S hA'_sub_A
        exact M.closure_subset_closure_of_subset_closure hSA_sub_cl
          (M.closure_subset_closure hSA'_sub hu_cl_S.1)
  exact ⟨hI_ind, hA_sub_I, hI_sub, hV_sub_cl⟩

/-- `\label{lemma:SampleContracted2}`: the Greedy Algorithm acceptance rule with
`I_t = MWB((M ／ A_t) ↾ S) ∪ A_t` is equivalent to `SAMPLE-CONTRACTED`. -/
theorem lemma_sampleContracted2 (M : Matroid α) (v : α → ℝ)
    (hE : M.E = Set.univ) (hv : Function.Injective v)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (u : α) :
    let alg := sampleContractedAlgo M v p hp0 hp1
    let A := acceptedBefore alg t (t u)
    let I := sampleContractedRefSet M v p hp0 hp1 t (t u)
    mwb ((M ／ A) ↾ insert u (sampleSet t p)) v = mwb ((M ↾ insert u I) ／ A) v := by
  set alg := sampleContractedAlgo M v p hp0 hp1
  set A := acceptedBefore alg t (t u)
  have hS : sampleSet t p ⊆ M.E := by rw [hE]; exact subset_univ _
  have huE : u ∈ M.E := by rw [hE]; exact mem_univ _
  have huA : u ∉ A := fun h => lt_irrefl (t u) (mem_acceptedBefore.mp h).2
  have hAS : Disjoint A (sampleSet t p) := by
    simpa [alg, A] using disjoint_acceptedBefore_sampleSet alg t (t u)
  exact mwb_contract_restrict_eq hS (Set.toFinite _) hAS huE huA hv.injOn

/-- Section 4.1, Theorem 1: `SAMPLE-CONTRACTED` is an online Greedy Algorithm. -/
noncomputable def thm_sampleContracted_isOnlineGreedyAlgo (M : Matroid α) (v : α → ℝ)
    (hE : M.E = Set.univ) (hv : Function.Injective v)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsOnlineGreedyAlgo M v (sampleContractedAlgo M v p hp0 hp1) where
  refSet := sampleContractedRefSet M v p hp0 hp1
  refSet_indep _ ht _ hτ :=
    (lemma_sampleContracted1 M v hE hv p hp0 hp1 ht (by simpa using hτ)).1
  acceptedBefore_subset_refSet _ ht _ hτ :=
    (lemma_sampleContracted1 M v hE hv p hp0 hp1 ht (by simpa using hτ)).2.1
  refSet_subset _ ht _ hτ := by
    simpa using (lemma_sampleContracted1 M v hE hv p hp0 hp1 ht (by simpa using hτ)).2.2.1
  arrivedBefore_subset_closure_refSet _ ht _ hτ :=
    (lemma_sampleContracted1 M v hE hv p hp0 hp1 ht (by simpa using hτ)).2.2.2
  accepted_iff t _ u hpu := by
    have hpu' : p ≤ t u := by simpa using hpu
    rw [mem_sampleContractedAlgo_iff, and_iff_right hpu',
      lemma_sampleContracted2 M v hE hv p hp0 hp1 t u]
  refSet_causal t₁ t₂ ht₁ ht₂ τ hτ hagree := by
    have hτ' : p ≤ τ := by simpa using hτ
    have hS : sampleSet t₁ p = sampleSet t₂ p := by
      ext x
      simp only [mem_sampleSet]
      constructor
      · intro hx; rwa [← hagree x (Or.inl (lt_of_lt_of_le hx hτ'))]
      · intro hx; rwa [hagree x (Or.inr (lt_of_lt_of_le hx hτ'))]
    have hA := acceptedBefore_eq_of_eq_lt (sampleContractedAlgo M v p hp0 hp1)
      ht₁ ht₂ hagree
    simp only [sampleContractedRefSet, hS, hA]

/-- Section 4.1, Theorem 1 (non-causal view): `SAMPLE-CONTRACTED` is a Greedy Algorithm. -/
theorem thm_sampleContracted_isGreedyAlgo (M : Matroid α) (v : α → ℝ)
    (hE : M.E = Set.univ) (hv : Function.Injective v)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Nonempty (IsGreedyAlgo M v (sampleContractedAlgo M v p hp0 hp1)) :=
  ⟨(thm_sampleContracted_isOnlineGreedyAlgo M v hE hv p hp0 hp1).toIsGreedyAlgo⟩

/-! #### Theorem `\label{thm:SampleNotGreedyAlgo}`: `SAMPLE` is not a Greedy Algorithm -/

/-- Endpoint assignment for the triangle graph `K_3` of Figure 2:
`e_1 = (v_1, v_2)` (`0`), `e_2 = (v_2, v_3)` (`1`), `e_3 = (v_3, v_1)` (`2`). -/
def triangleEnds : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 0)

/-- The triangle graph `K_3` used in the proof of `\label{thm:SampleNotGreedyAlgo}`. -/
def triangleGraph : Graph (Fin 3) (Fin 3) :=
  graphOfEnds triangleEnds

/-- The graphic matroid of the triangle graph `K_3`. -/
noncomputable def triangleMatroid : Matroid (Fin 3) :=
  triangleGraph.cycleMatroid

/-- Edge weights `v(e_i) = i + 1` (`1, 2, 3`) on the triangle graph `K_3`. -/
def triangleWeight (e : Fin 3) : ℝ :=
  (e.1 : ℝ) + 1

private theorem triangleMatroid_indep_iff (I : Set (Fin 3)) :
    triangleMatroid.Indep I ↔ I ≠ Set.univ := by
  have hE : E(triangleGraph) = Set.univ := graphOfEnds_edgeSet triangleEnds
  have hG : triangleMatroid.E = Set.univ := graphOfEnds_cycleMatroid_ground triangleEnds
  have hreach_pair : ∀ a b : Fin 3, a ≠ b →
      (triangleGraph.restrict {e | e ≠ a ∧ e ≠ b}).Reachable (triangleEnds a).1 (triangleEnds a).2 →
      False := by
    intro a b hab hr
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    fin_cases a <;> fin_cases b
    all_goals try exact hab rfl
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 0 ∧ e ≠ 1}).Walk u w),
          (u = 1 ↔ w = 1) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 0 ∧ e ≠ 2}).Walk u w),
          (u = 0 ↔ w = 0) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 1 ∧ e ≠ 0}).Walk u w),
          (u = 1 ↔ w = 1) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 1 ∧ e ≠ 2}).Walk u w),
          (u = 2 ↔ w = 2) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 2 ∧ e ≠ 0}).Walk u w),
          (u = 0 ↔ w = 0) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
    · have : ∀ {u w : Fin 3}
          (q : (triangleGraph.restrict {e : Fin 3 | e ≠ 2 ∧ e ≠ 1}).Walk u w),
          (u = 2 ↔ w = 2) := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e he q ih =>
          rcases he with ⟨heS, hel⟩
          rw [triangleGraph, graphOfEnds_isLink] at hel
          fin_cases e <;>
            (simp only [triangleEnds] at hel; rcases hel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all)
      have h := this p; simp [triangleEnds] at h
  -- Every 2-element subset `{x, y}` is independent; `Set.univ` is dependent.
  have hpair_indep : ∀ c : Fin 3, triangleMatroid.Indep ({c}ᶜ) := by
    intro c
    -- Build `{c}ᶜ = {a, b}` by inserting `a` then `b` into `∅`.
    have h0 : ∀ a : Fin 3, triangleMatroid.Indep {a} := by
      intro a
      rw [← insert_empty_eq]
      refine (triangleMatroid.empty_indep.insert_indep_iff_of_notMem (by simp)).mpr
        ⟨by rw [hG]; exact mem_univ _, ?_⟩
      rw [triangleMatroid, cycleMatroid_mem_closure_iff_reachable hE
        (show triangleGraph.IsLink a (triangleEnds a).1 (triangleEnds a).2 by
          rw [triangleGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩)]
      intro hr
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
      fin_cases a <;> (simp only [triangleEnds] at p; cases p with | cons _ he _ => exact he.1)
    have hex : ∃ a b : Fin 3, a ≠ b ∧ ({c}ᶜ : Set (Fin 3)) = insert a {b} := by
      fin_cases c
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp⟩
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp⟩
    obtain ⟨a, b, hab, hcompl⟩ := hex
    rw [hcompl]
    refine ((h0 b).insert_indep_iff_of_notMem (by simpa using hab)).mpr
      ⟨by rw [hG]; exact mem_univ _, ?_⟩
    rw [triangleMatroid, cycleMatroid_mem_closure_iff_reachable hE
      (show triangleGraph.IsLink a (triangleEnds a).1 (triangleEnds a).2 by
        rw [triangleGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩)]
    intro hr
    have hsub : ({b} : Set (Fin 3)) ⊆ {e | e ≠ a ∧ e ≠ c} := by
      intro x hx
      rw [mem_singleton_iff] at hx
      rw [hx]
      refine ⟨hab.symm, ?_⟩
      have hbc : b ∈ ({c}ᶜ : Set (Fin 3)) := by rw [hcompl]; simp
      exact hbc
    have hca : a ≠ c := by
      have hac : a ∈ ({c}ᶜ : Set (Fin 3)) := by rw [hcompl]; simp
      exact hac
    exact hreach_pair a c hca (hr.mono (triangleGraph.restrict_mono_right hsub))
  have huniv_dep : ¬ triangleMatroid.Indep Set.univ := by
    intro hind
    have h2 : triangleMatroid.Indep ({0}ᶜ : Set (Fin 3)) := hpair_indep 0
    have hcl : (0 : Fin 3) ∈ triangleMatroid.closure ({0}ᶜ : Set (Fin 3)) := by
      rw [triangleMatroid, cycleMatroid_mem_closure_iff_reachable hE
        (show triangleGraph.IsLink 0 0 1 by
          rw [triangleGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩)]
      have hl1 : (triangleGraph.restrict ({0}ᶜ : Set (Fin 3))).IsLink 2 0 2 :=
        ⟨by simp, by rw [triangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
      have hl2 : (triangleGraph.restrict ({0}ᶜ : Set (Fin 3))).IsLink 1 2 1 :=
        ⟨by simp, by rw [triangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
      exact hl1.reachable.trans hl2.reachable
    have hins : insert (0 : Fin 3) ({0}ᶜ : Set (Fin 3)) = Set.univ := by ext x; simp [em]
    rw [← hins] at hind
    exact ((h2.insert_indep_iff_of_notMem (by simp)).mp hind).2 hcl
  constructor
  · intro hI heq
    exact huniv_dep (heq ▸ hI)
  · intro hne
    have hex : ∃ c : Fin 3, c ∉ I := by
      by_contra! hall
      exact hne (eq_univ_of_forall hall)
    obtain ⟨c, hc⟩ := hex
    exact (hpair_indep c).subset fun x hx => fun hxc => hc (hxc ▸ hx)

/-- `\label{thm:SampleNotGreedyAlgo}`: `SAMPLE` is not a Greedy Algorithm (for any `p ∈ (0, 1)`,
witnessed by the triangle graph `K_3` with weights `1, 2, 3`). -/
theorem thm_sampleNotGreedyAlgo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsEmpty (IsGreedyAlgo triangleMatroid triangleWeight
      (sampleAlgo triangleMatroid triangleWeight p (le_of_lt hp0) (le_of_lt hp1))) := by
  refine ⟨fun hG => ?_⟩
  set alg := sampleAlgo triangleMatroid triangleWeight p (le_of_lt hp0) (le_of_lt hp1)
  -- Arrival times: `e_3 = 2` in `S`, then `e_2 = 1`, then `e_1 = 0`.
  let t : Fin 3 → ℝ := ![p + 2 * (1 - p) / 3, p + (1 - p) / 3, p / 2]
  have ht_inj : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢ <;> linarith
  have hS_eq : sampleSet t p = {2} := by
    ext x
    fin_cases x <;> simp [mem_sampleSet, t] <;> linarith
  have hV1 : arrivedBefore t (t 1) = {2} := by
    ext x
    fin_cases x <;> simp [mem_arrivedBefore, t] <;> linarith
  have hV0 : arrivedBefore t (t 0) = {1, 2} := by
    ext x
    fin_cases x <;> simp [mem_arrivedBefore, t] <;> linarith
  -- `SAMPLE` rejects `2` (in `S`), accepts `1`, and accepts `0`.
  have h2_not : (2 : Fin 3) ∉ alg.accepted t :=
    alg.notMem_accepted_of_lt t 2 (by simp [alg, t]; linarith)
  have hA1 : acceptedBefore alg t (t 1) = ∅ := by
    ext x
    simp only [mem_acceptedBefore, mem_empty_iff_false, iff_false, not_and]
    intro hxA hlt
    have hxV : x ∈ arrivedBefore t (t 1) := mem_arrivedBefore.mpr hlt
    rw [hV1, mem_singleton_iff] at hxV
    exact h2_not (hxV ▸ hxA)
  have h1_acc : (1 : Fin 3) ∈ alg.accepted t := by
    rw [mem_sampleAlgo_iff]
    refine ⟨by simp [t]; linarith, ?_, ?_⟩
    · rw [hA1, triangleMatroid_indep_iff]
      intro h; have := eq_univ_iff_forall.mp h 0; simp at this
    · rw [hS_eq]
      have hsub : insert (1 : Fin 3) {2} ⊆ triangleMatroid.E := by
        rw [triangleMatroid, triangleGraph, graphOfEnds_cycleMatroid_ground]; exact subset_univ _
      rw [mem_mwbOn_iff hsub]
      refine ⟨mem_insert 1 _, ?_⟩
      have hheavy : {x ∈ insert (1 : Fin 3) ({2} : Set (Fin 3)) |
          triangleWeight 1 < triangleWeight x} = {2} := by
        ext x; fin_cases x <;> simp [triangleWeight]
      rw [hheavy]
      intro hcl
      have hind12 : triangleMatroid.Indep (insert (1 : Fin 3) {2}) := by
        rw [triangleMatroid_indep_iff]
        intro h; have := eq_univ_iff_forall.mp h 0; simp at this
      have hind2 : triangleMatroid.Indep ({2} : Set (Fin 3)) :=
        hind12.subset (subset_insert 1 _)
      exact ((hind2.insert_indep_iff_of_notMem (by simp)).mp hind12).2 hcl
  have hA0 : acceptedBefore alg t (t 0) = {1} := by
    ext x
    simp only [mem_acceptedBefore, mem_singleton_iff]
    constructor
    · rintro ⟨hxA, hlt⟩
      have hxV : x ∈ arrivedBefore t (t 0) := mem_arrivedBefore.mpr hlt
      rw [hV0] at hxV
      rcases hxV with rfl | rfl
      · rfl
      · exact absurd hxA h2_not
    · rintro rfl
      exact ⟨h1_acc, by simp [t]; linarith⟩
  have h0_acc : (0 : Fin 3) ∈ alg.accepted t := by
    rw [mem_sampleAlgo_iff]
    refine ⟨by simp [t]; linarith, ?_, ?_⟩
    · rw [hA0, triangleMatroid_indep_iff]
      intro h; have := eq_univ_iff_forall.mp h 2; simp at this
    · rw [hS_eq]
      have hsub : insert (0 : Fin 3) {2} ⊆ triangleMatroid.E := by
        rw [triangleMatroid, triangleGraph, graphOfEnds_cycleMatroid_ground]; exact subset_univ _
      rw [mem_mwbOn_iff hsub]
      refine ⟨mem_insert 0 _, ?_⟩
      have hheavy : {x ∈ insert (0 : Fin 3) ({2} : Set (Fin 3)) |
          triangleWeight 0 < triangleWeight x} = {2} := by
        ext x; fin_cases x <;> simp [triangleWeight]
      rw [hheavy]
      intro hcl
      have hind02 : triangleMatroid.Indep (insert (0 : Fin 3) {2}) := by
        rw [triangleMatroid_indep_iff]
        intro h; have := eq_univ_iff_forall.mp h 1; simp at this
      have hind2 : triangleMatroid.Indep ({2} : Set (Fin 3)) :=
        hind02.subset (subset_insert 0 _)
      exact ((hind2.insert_indep_iff_of_notMem (by simp)).mp hind02).2 hcl
  -- On the other hand, any Greedy Algorithm must have `I_{t(0)} = {1, 2}` and hence reject `0`.
  have hp0_le : alg.p ≤ t 0 := by simp [alg, t]; linarith
  have hI_ind : triangleMatroid.Indep (hG.refSet t (t 0)) := hG.refSet_indep t ht_inj (t 0) hp0_le
  have hI_sub : hG.refSet t (t 0) ⊆ {1, 2} := by
    have h := hG.refSet_subset t ht_inj (t 0) hp0_le
    rw [hA0] at h
    have hS' : sampleSet t alg.p = {2} := by simpa [alg] using hS_eq
    rw [hS'] at h
    exact h
  have hI_span : ({1, 2} : Set (Fin 3)) ⊆ triangleMatroid.closure (hG.refSet t (t 0)) := by
    rw [← hV0]
    exact hG.arrivedBefore_subset_closure_refSet t ht_inj (t 0) hp0_le
  have hI_eq : hG.refSet t (t 0) = {1, 2} := by
    have h12_ind : triangleMatroid.Indep ({1, 2} : Set (Fin 3)) := by
      rw [triangleMatroid_indep_iff]
      intro h; have := eq_univ_iff_forall.mp h 0; simp at this
    refine subset_antisymm hI_sub fun x hx => ?_
    by_contra hxnot
    have hcl : x ∈ triangleMatroid.closure (hG.refSet t (t 0)) := hI_span hx
    have hins_ind : triangleMatroid.Indep (insert x (hG.refSet t (t 0))) :=
      h12_ind.subset (insert_subset hx hI_sub)
    exact ((hI_ind.insert_indep_iff_of_notMem hxnot).mp hins_ind).2 hcl
  have h0_mwb := (hG.accepted_iff t ht_inj 0 hp0_le).mp h0_acc
  rw [hI_eq, hA0] at h0_mwb
  have h0_not_mwb :
      (0 : Fin 3) ∉ mwb ((triangleMatroid ↾ insert 0 {1, 2}) ／ {1}) triangleWeight := by
    rw [mem_mwb_iff]
    rintro ⟨_, hnotcl⟩
    apply hnotcl
    -- `{2}` is strictly heavier than `0` and spans `0` in `(triangleMatroid ↾ {0,1,2}) ／ {1}`.
    have h2_mem : (2 : Fin 3) ∈
        {x ∈ ((triangleMatroid ↾ insert 0 {1, 2}) ／ {1}).E |
          triangleWeight 0 < triangleWeight x} := by
      rw [contract_ground, restrict_ground_eq]
      exact ⟨⟨by simp, by decide⟩, by simp [triangleWeight]⟩
    have h0_in_cl2 : (0 : Fin 3) ∈ ((triangleMatroid ↾ insert 0 {1, 2}) ／ {1}).closure {2} := by
      rw [contract_closure_eq, restrict_closure_eq']
      refine ⟨Or.inl ⟨?_, by simp⟩, by decide⟩
      have heq_s : ({2} ∪ {1} : Set (Fin 3)) ∩ insert 0 {1, 2} = ({0}ᶜ : Set (Fin 3)) := by
        ext x; fin_cases x <;> simp
      rw [heq_s]
      rw [triangleMatroid, cycleMatroid_mem_closure_iff_reachable
        (show E(triangleGraph) = Set.univ from graphOfEnds_edgeSet triangleEnds)
        (show triangleGraph.IsLink 0 0 1 by
          rw [triangleGraph, graphOfEnds_isLink]; exact Or.inl ⟨rfl, rfl⟩)]
      have hl1 : (triangleGraph.restrict ({0}ᶜ : Set (Fin 3))).IsLink 2 0 2 :=
        ⟨by simp, by rw [triangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
      have hl2 : (triangleGraph.restrict ({0}ᶜ : Set (Fin 3))).IsLink 1 2 1 :=
        ⟨by simp, by rw [triangleGraph, graphOfEnds_isLink]; exact Or.inr ⟨rfl, rfl⟩⟩
      exact hl1.reachable.trans hl2.reachable
    exact ((triangleMatroid ↾ insert 0 {1, 2}) ／ {1}).closure_subset_closure
      (singleton_subset_iff.mpr h2_mem) h0_in_cl2
  exact h0_not_mwb h0_mwb

end SampleAlgorithms

/-! ### Section 4.2: Virtual Algorithm for MSP -/

section VirtualAlgorithm

/-- Characterization of the kicked-out condition in `\label{algo:VirtualMSP}`: since
`|MWB(V) \ MWB(V ∪ {u})| ≤ 1` (`lemma_mwbKickOutOne`), being empty or a singleton in `S` is
equivalent to `MWB(V) \ MWB(V ∪ {u}) ⊆ S`. -/
theorem kickedOut_subset_iff_empty_or_singleton {α : Type*} {M : Matroid α} {v : α → ℝ}
    {S V : Set α} {u : α} (hV : V ⊆ M.E) (hVfin : V.Finite) (huE : u ∈ M.E)
    (hv : Set.InjOn v (insert u V)) :
    mwbOn M v V \ mwbOn M v (insert u V) ⊆ S ↔
      mwbOn M v V \ mwbOn M v (insert u V) = ∅ ∨
        ∃ s ∈ S, mwbOn M v V \ mwbOn M v (insert u V) = {s} := by
  set D := mwbOn M v V \ mwbOn M v (insert u V)
  have hDfin : D.Finite := hVfin.subset (sdiff_subset.trans (mwbOn_subset M v V))
  have hle1 : D.ncard ≤ 1 := lemma_mwbKickOutOne hV hVfin huE hv
  constructor
  · intro hsub
    rcases eq_empty_or_nonempty D with hempty | ⟨s, hs⟩
    · exact Or.inl hempty
    · refine Or.inr ⟨s, hsub hs, ?_⟩
      have hcard : D.ncard = 1 := by
        have hpos : 0 < D.ncard := (Set.ncard_pos hDfin).mpr ⟨s, hs⟩
        omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
      have hsw : s = w := by rw [hw, mem_singleton_iff] at hs; exact hs
      rw [hsw, hw]
  · rintro (hempty | ⟨s, hsS, hsing⟩)
    · rw [hempty]; exact empty_subset S
    · rw [hsing]; exact singleton_subset_iff.mpr hsS

variable {α : Type*} [Fintype α]

/-- Step predicate for the Virtual Algorithm:
`A ∪ {u} ∈ I`, `u ∈ MWB(V ∪ {u})`, and `MWB(V) \ MWB(V ∪ {u}) ⊆ S`. -/
def virtualStep (M : Matroid α) (v : α → ℝ) (S V A : Set α) (u : α) : Prop :=
  M.Indep (insert u A) ∧
    u ∈ mwbOn M v (insert u V) ∧
    mwbOn M v V \ mwbOn M v (insert u V) ⊆ S

/-- `\label{algo:VirtualMSP}` (Section 4.2): the Virtual Algorithm for MSP with sampling
probability `p ∈ [0, 1]`. -/
noncomputable def virtualAlgo (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : OnlineMSPAlgo M :=
  mkOnlineMSPAlgo (virtualStep M v) (fun _ _ _ _ _ h => h.1) p hp0 hp1

/-- The sampling threshold of `virtualAlgo` is `p`. -/
@[simp]
theorem virtualAlgo_p (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (virtualAlgo M v p hp0 hp1).p = p := by
  rw [virtualAlgo, mkOnlineMSPAlgo_p]

/-- Exact step equation for `virtualAlgo`. -/
theorem mem_virtualAlgo_iff (M : Matroid α) (v : α → ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : α → ℝ) (u : α) :
    u ∈ (virtualAlgo M v p hp0 hp1).accepted t ↔
      p ≤ t u ∧
        M.Indep (insert u (acceptedBefore (virtualAlgo M v p hp0 hp1) t (t u))) ∧
        u ∈ mwbOn M v (insert u (arrivedBefore t (t u))) ∧
        mwbOn M v (arrivedBefore t (t u)) \ mwbOn M v (insert u (arrivedBefore t (t u))) ⊆
          sampleSet t p :=
  mem_mkOnlineMSPAlgo_iff _ _ p hp0 hp1 t u

/-- `\label{prop:chooseTopElement}`: if `alg` is a Greedy Algorithm, `u` arrives at `t u ≥ p`,
and `u` has strictly larger weight than every element in `V_{t(u)}`, then `alg` accepts `u` if and
only if `A_{t(u)} ∪ {u}` is independent in `M`. -/
theorem prop_chooseTopElement {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M}
    (hG : IsGreedyAlgo M v alg) {t : α → ℝ} (ht : Function.Injective t)
    {u : α} (hpu : alg.p ≤ t u) (htop : ∀ x ∈ arrivedBefore t (t u), v x < v u) :
    u ∈ alg.accepted t ↔ M.Indep (insert u (acceptedBefore alg t (t u))) := by
  set A := acceptedBefore alg t (t u)
  set I := hG.refSet t (t u)
  have hA_ind : M.Indep A := acceptedBefore_indep alg ht (t u)
  have huA : u ∉ A := fun h => lt_irrefl (t u) (mem_acceptedBefore.mp h).2
  have hI_sub_V : I ⊆ arrivedBefore t (t u) :=
    (hG.refSet_subset t ht (t u) hpu).trans
      (union_subset (acceptedBefore_subset_arrivedBefore alg t (t u))
        (sampleSet_subset_arrivedBefore hpu))
  rw [hG.accepted_iff t ht u hpu]
  constructor
  · intro hmwb
    have hmem := (mem_mwb_iff ((M ↾ insert u I) ／ A) v).mp hmwb
    have hnotloop : u ∉ ((M ↾ insert u I) ／ A).closure ∅ := fun hcl =>
      hmem.2 (((M ↾ insert u I) ／ A).closure_subset_closure (empty_subset _) hcl)
    have hind_sing : ((M ↾ insert u I) ／ A).Indep {u} := by
      rw [← insert_empty_eq]
      exact (((M ↾ insert u I) ／ A).empty_indep.insert_indep_iff_of_notMem (notMem_empty u)).mpr
        ⟨hmem.1, hnotloop⟩
    have hA_sub : A ⊆ insert u I :=
      (hG.acceptedBefore_subset_refSet t ht (t u) hpu).trans (subset_insert u I)
    rw [restrict_contract_eq_contract_restrict M hA_sub, restrict_indep_iff] at hind_sing
    have hcon := (hA_ind.contract_indep_iff).mp hind_sing.1
    simpa [singleton_union] using hcon.2
  · intro hind
    rw [mem_mwb_iff]
    have hA_sub : A ⊆ insert u I :=
      (hG.acceptedBefore_subset_refSet t ht (t u) hpu).trans (subset_insert u I)
    have hE_con : u ∈ ((M ↾ insert u I) ／ A).E := by
      rw [contract_ground, restrict_ground_eq]
      exact ⟨mem_insert u I, huA⟩
    have hempty : {x ∈ ((M ↾ insert u I) ／ A).E | v u < v x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, contract_ground, restrict_ground_eq, mem_sdiff, mem_insert_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨rfl | hxI, _⟩ hlt
      · exact lt_irrefl (v x) hlt
      · exact not_lt.mpr (le_of_lt (htop x (hI_sub_V hxI))) hlt
    refine ⟨hE_con, ?_⟩
    rw [hempty]
    have hu_ind_con : (M ／ A).Indep {u} := by
      rw [hA_ind.contract_indep_iff]
      exact ⟨disjoint_singleton_left.mpr huA, by simpa [singleton_union] using hind⟩
    have hu_ind_rc : ((M ↾ insert u I) ／ A).Indep {u} := by
      rw [restrict_contract_eq_contract_restrict M hA_sub, restrict_indep_iff]
      exact ⟨hu_ind_con, singleton_subset_iff.mpr ⟨mem_insert u I, huA⟩⟩
    exact (((M ↾ insert u I) ／ A).empty_indep.insert_indep_iff_of_notMem (notMem_empty u)).mp
      (by simpa [insert_empty_eq] using hu_ind_rc) |>.2

/-- Weights `v(i) = i + 1` on `Fin 6` for `\label{lemma:VirtualChooseTopElement}`. -/
def unifSixWeight (i : Fin 6) : ℝ :=
  (i.1 : ℝ) + 1

private theorem mwbOn_unif_two_six {S : Set (Fin 6)} {u : Fin 6} :
    u ∈ mwbOn (Matroid.unif 2 6) unifSixWeight S ↔
      u ∈ S ∧ ({x ∈ S | u < x}).ncard < 2 := by
  have hS : S ⊆ (Matroid.unif 2 6).E := by simp [Matroid.unif_ground]
  rw [mem_mwbOn_iff hS]
  have hheavy : {x ∈ S | unifSixWeight u < unifSixWeight x} = {x ∈ S | u < x} := by
    ext x
    simp only [mem_ofPred_eq, unifSixWeight]
    constructor
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have : (u.1 : ℝ) < (x.1 : ℝ) := by linarith
      exact Fin.lt_def.mpr (Nat.cast_lt.mp this)
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have : (u.1 : ℝ) < (x.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hlt)
      linarith
  rw [hheavy]
  constructor
  · rintro ⟨huS, hnotcl⟩
    refine ⟨huS, ?_⟩
    by_contra hge
    have h2 : 2 ≤ ({x ∈ S | u < x}).ncard := not_lt.mp hge
    obtain ⟨T, hTH, hTcard⟩ := Set.exists_subset_card_eq h2
    have hTbase : (Matroid.unif 2 6).IsBase T := by
      rw [Matroid.unif_isBase_iff (by omega), ← (Set.toFinite T).cast_ncard_eq, hTcard]
    have hcl_univ : (Matroid.unif 2 6).closure T = Set.univ := by
      rw [hTbase.closure_eq, Matroid.unif_ground]
    have hucl : u ∈ (Matroid.unif 2 6).closure {x ∈ S | u < x} := by
      have hsub := (Matroid.unif 2 6).closure_subset_closure hTH
      rw [hcl_univ] at hsub
      exact hsub (mem_univ u)
    exact hnotcl hucl
  · rintro ⟨huS, hlt2⟩
    refine ⟨huS, fun hcl => ?_⟩
    set H := {x ∈ S | u < x}
    have huH : u ∉ H := fun h => lt_irrefl u h.2
    have hH_ind : (Matroid.unif 2 6).Indep H := by
      rw [Matroid.unif_indep_iff, ← (Set.toFinite H).cast_ncard_eq]
      exact_mod_cast le_of_lt hlt2
    have hins_ind : (Matroid.unif 2 6).Indep (insert u H) := by
      rw [Matroid.unif_indep_iff, ← (Set.toFinite (insert u H)).cast_ncard_eq,
        Set.ncard_insert_of_notMem huH (Set.toFinite H)]
      exact_mod_cast Nat.succ_le_of_lt hlt2
    exact ((hH_ind.insert_indep_iff_of_notMem huH).mp hins_ind).2 hcl

/-- `\label{lemma:VirtualChooseTopElement}`: on the 2-uniform matroid `U_{2,6}` with weights
`1, …, 6` and any `p ∈ (0, 1)`, there is an injective arrival profile where element `4` (index `3`)
is the heaviest element seen so far and `A_{t(4)} ∪ {4}` is independent, yet the Virtual Algorithm
rejects `4`. -/
theorem lemma_virtualChooseTopElement {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let alg := virtualAlgo (Matroid.unif 2 6) unifSixWeight p (le_of_lt hp0) (le_of_lt hp1)
    ∃ t : Fin 6 → ℝ, Function.Injective t ∧ alg.p ≤ t 3 ∧
      (∀ x ∈ arrivedBefore t (t 3), unifSixWeight x < unifSixWeight 3) ∧
      (Matroid.unif 2 6).Indep (insert (3 : Fin 6) (acceptedBefore alg t (t 3))) ∧
      (3 : Fin 6) ∉ alg.accepted t := by
  set alg := virtualAlgo (Matroid.unif 2 6) unifSixWeight p (le_of_lt hp0) (le_of_lt hp1)
  let δ := (1 - p) / 5
  have hδ : 0 < δ := by positivity
  let t : Fin 6 → ℝ := ![p / 3, p + δ, 2 * p / 3, p + 2 * δ, p + 3 * δ, p + 4 * δ]
  have ht_inj : Function.Injective t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢ <;> linarith
  have hS : sampleSet t p = {0, 2} := by
    ext x; fin_cases x <;> simp [mem_sampleSet, t] <;> linarith
  have hV1 : arrivedBefore t (t 1) = {0, 2} := by
    ext x; fin_cases x <;> simp [mem_arrivedBefore, t] <;> linarith
  have hV3 : arrivedBefore t (t 3) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp [mem_arrivedBefore, t] <;> linarith
  have h0_not : (0 : Fin 6) ∉ alg.accepted t :=
    alg.notMem_accepted_of_lt t 0 (by simp [alg, t]; linarith)
  have h2_not : (2 : Fin 6) ∉ alg.accepted t :=
    alg.notMem_accepted_of_lt t 2 (by simp [alg, t]; linarith)
  have hA1 : acceptedBefore alg t (t 1) = ∅ := by
    ext x
    simp only [mem_acceptedBefore, mem_empty_iff_false, iff_false, not_and]
    intro hxA hlt
    have hxV : x ∈ arrivedBefore t (t 1) := mem_arrivedBefore.mpr hlt
    rw [hV1] at hxV
    rcases hxV with rfl | rfl
    · exact h0_not hxA
    · exact h2_not hxA
  have hmwb02 : mwbOn (Matroid.unif 2 6) unifSixWeight {0, 2} = {0, 2} := by
    ext x
    rw [mwbOn_unif_two_six]
    fin_cases x
    · have hset : {y ∈ ({0, 2} : Set (Fin 6)) | (⟨0, by decide⟩ : Fin 6) < y} = {2} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_singleton]; simp
    · simp
    · have hset : {y ∈ ({0, 2} : Set (Fin 6)) | (⟨2, by decide⟩ : Fin 6) < y} = ∅ := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_empty]; simp
    · simp
    · simp
    · simp
  have hmwb012 : mwbOn (Matroid.unif 2 6) unifSixWeight {0, 1, 2} = {1, 2} := by
    ext x
    rw [mwbOn_unif_two_six]
    fin_cases x
    · have hset : {y ∈ ({0, 1, 2} : Set (Fin 6)) | (⟨0, by decide⟩ : Fin 6) < y} = {1, 2} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_pair (by decide)]; simp
    · have hset : {y ∈ ({0, 1, 2} : Set (Fin 6)) | (⟨1, by decide⟩ : Fin 6) < y} = {2} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_singleton]; simp
    · have hset : {y ∈ ({0, 1, 2} : Set (Fin 6)) | (⟨2, by decide⟩ : Fin 6) < y} = ∅ := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_empty]; simp
    · simp
    · simp
    · simp
  have hmwb0123 : mwbOn (Matroid.unif 2 6) unifSixWeight {0, 1, 2, 3} = {2, 3} := by
    ext x
    rw [mwbOn_unif_two_six]
    fin_cases x
    · have hset : {y ∈ ({0, 1, 2, 3} : Set (Fin 6)) | (⟨0, by decide⟩ : Fin 6) < y} =
          {1, 2, 3} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_pair (by decide)]
      simp
    · have hset : {y ∈ ({0, 1, 2, 3} : Set (Fin 6)) | (⟨1, by decide⟩ : Fin 6) < y} = {2, 3} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_pair (by decide)]; simp
    · have hset : {y ∈ ({0, 1, 2, 3} : Set (Fin 6)) | (⟨2, by decide⟩ : Fin 6) < y} = {3} := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_singleton]; simp
    · have hset : {y ∈ ({0, 1, 2, 3} : Set (Fin 6)) | (⟨3, by decide⟩ : Fin 6) < y} = ∅ := by
        ext y; fin_cases y <;> simp
      rw [hset, Set.ncard_empty]; simp
    · simp
    · simp
  have h1_acc : (1 : Fin 6) ∈ alg.accepted t := by
    rw [mem_virtualAlgo_iff, hA1, hV1, hS]
    have hins012 : insert (1 : Fin 6) ({0, 2} : Set (Fin 6)) = {0, 1, 2} := by
      ext x; fin_cases x <;> simp
    rw [hins012, hmwb02, hmwb012]
    refine ⟨by simp [t]; linarith, ?_, by simp, ?_⟩
    · rw [Matroid.unif_indep_iff, insert_empty_eq, Set.encard_singleton]; norm_num
    · intro x ⟨hx1, _⟩
      exact hx1
  have hA3 : acceptedBefore alg t (t 3) = {1} := by
    ext x
    simp only [mem_acceptedBefore, mem_singleton_iff]
    constructor
    · rintro ⟨hxA, hlt⟩
      have hxV : x ∈ arrivedBefore t (t 3) := mem_arrivedBefore.mpr hlt
      rw [hV3] at hxV
      rcases hxV with rfl | rfl | rfl
      · exact absurd hxA h0_not
      · rfl
      · exact absurd hxA h2_not
    · rintro rfl
      exact ⟨h1_acc, by simp [t]; linarith⟩
  refine ⟨t, ht_inj, by simp [alg, t]; linarith, ?_, ?_, ?_⟩
  · intro x hx
    rw [hV3] at hx
    rcases hx with rfl | rfl | rfl <;> simp [unifSixWeight]; norm_num
  · rw [hA3, Matroid.unif_indep_iff]
    rw [Set.encard_pair (by decide)]
    exact le_rfl
  · intro h3_acc
    rw [mem_virtualAlgo_iff, hV3, hS] at h3_acc
    have hins0123 : insert (3 : Fin 6) ({0, 1, 2} : Set (Fin 6)) = {0, 1, 2, 3} := by
      ext x; fin_cases x <;> simp
    rw [hins0123, hmwb012, hmwb0123] at h3_acc
    have h1_in_S : (1 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) :=
      h3_acc.2.2.2 ⟨by simp, by simp⟩
    simp at h1_in_S

/-- Section 4.2, Theorem: the Virtual Algorithm is not a Greedy Algorithm (for any `p ∈ (0, 1)`). -/
theorem thm_virtualNotGreedyAlgo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsEmpty (IsGreedyAlgo (Matroid.unif 2 6) unifSixWeight
      (virtualAlgo (Matroid.unif 2 6) unifSixWeight p (le_of_lt hp0) (le_of_lt hp1))) := by
  refine ⟨fun hG => ?_⟩
  obtain ⟨t, ht_inj, hpt, htop, hind, hnot⟩ := lemma_virtualChooseTopElement hp0 hp1
  exact hnot ((prop_chooseTopElement hG ht_inj hpt htop).mpr hind)

end VirtualAlgorithm

end Papers.arxiv_2211_02755
