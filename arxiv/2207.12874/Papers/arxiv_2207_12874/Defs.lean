module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Core Definitions for Bipartite Ramsey Graphs

This module introduces the basic combinatorial definitions, bipartite graph operations, Ramsey
predicates, induced bipartite subgraphs, and induced edge-size sets used to formalize Eoin Long
and Laurențiu Ploscaru's bipartite Erdős–McKay theorem
(`main.tex`, `arXiv:2207.12874v2`), defining `bipartiteCompl` locally in terms of
`completeBipartiteGraph`.

## Main declarations

- **Bipartite complement**: `Papers.arxiv_2207_12874.bipartiteCompl`, `bipartiteCompl_adj`,
  `bipartiteCompl_adj_inl_inr`, `bipartiteCompl_le`, `bipartiteCompl_bipartiteCompl_eq_inf`.
- **Homogeneous number**: `Papers.arxiv_2207_12874.homNum`, `homNum_def`, `homNum_compl`,
  `isClique_card_le_homNum`, `isIndepSet_card_le_homNum`, `exists_isClique_or_isIndepSet_homNum`.
- **Bipartite swap**: `bipartiteSwap`, `bipartiteSwap_def`, `bipartiteSwap_adj`,
  `bipartiteSwap_le_completeBipartiteGraph`, `bipartiteSwap_bipartiteSwap`,
  `bipartiteSwap_bipartiteCompl`, `bipartiteSwapIso`.
- **Bipartite homogeneous-freeness and Ramsey condition**: `IsBipartiteHomoFree`,
  `isBipartiteHomoFree_def`, `isBipartiteHomoFree_iff`, `IsBipartiteHomoFree.mono`,
  `IsBipartiteHomoFree.bipartiteCompl`, `IsBipartiteHomoFree.bipartiteSwap`,
  `isBipartiteHomoFree_iff_free`, `IsBipartiteRamsey`, `isBipartiteRamsey_def`,
  `isBipartiteRamsey_iff`, `IsBipartiteRamsey.mono_const`, `IsBipartiteRamsey.bipartiteCompl`,
  `IsBipartiteRamsey.bipartiteSwap`.
- **Induced bipartite subgraphs and edge-size spectrum**: `bipartiteInduce`, `bipartiteInduce_def`,
  `bipartiteInduce_le_completeBipartiteGraph`, `bipartiteInduce_adj`,
  `IsBipartiteHomoFree.bipartiteInduce`, `inducedEdgeSizes`, `inducedEdgeSizes_def`,
  `zero_mem_inducedEdgeSizes`, `inducedEdgeSizes_bipartiteInduce_subset`.

## Source correspondence

All references below are to Section 1 (Introduction) of
`main.tex` (`arXiv:2207.12874v2`):

- Homogeneous number `hom(G)`: `homNum`.
- Definition of `$C$-bipartite-Ramsey`: `IsBipartiteHomoFree`, `IsBipartiteRamsey`.
- Main theorem target set `{e(G[U]) : U ⊂ V(G)}`: `inducedEdgeSizes`.
- Bipartite complement, part swap, and induced bipartite subgraph `G[U₁, U₂]`:
  `bipartiteCompl`, `bipartiteSwap`, `bipartiteInduce`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-- The bipartite complement of `G` on `V₁ ⊕ V₂`: all cross-part edges of
`completeBipartiteGraph V₁ V₂` not in `G`. -/
@[expose] def bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    SimpleGraph (V₁ ⊕ V₂) :=
  completeBipartiteGraph V₁ V₂ \ G

@[simp]
theorem bipartiteCompl_adj {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (x y : V₁ ⊕ V₂) :
    (bipartiteCompl G).Adj x y ↔ (completeBipartiteGraph V₁ V₂).Adj x y ∧ ¬ G.Adj x y :=
  Iff.rfl

theorem bipartiteCompl_adj_inl_inr {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (u : V₁)
    (v : V₂) :
    (bipartiteCompl G).Adj (Sum.inl u) (Sum.inr v) ↔ ¬ G.Adj (Sum.inl u) (Sum.inr v) := by
  simp [bipartiteCompl_adj]

theorem bipartiteCompl_le {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    bipartiteCompl G ≤ completeBipartiteGraph V₁ V₂ :=
  fun _ _ h ↦ h.1

/-! ### 1. Homogeneous Number -/

section HomNum

/-- The homogeneous number `hom(G)` of a graph `G`: the maximum cardinality of a finite vertex
subset inducing either a clique or an independent set. -/
@[expose] noncomputable def homNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  max G.cliqueNum G.indepNum

/-- Definitional unfolding of `homNum`. -/
theorem homNum_def {V : Type*} (G : SimpleGraph V) :
    homNum G = max G.cliqueNum G.indepNum :=
  rfl

/-- Taking the graph complement preserves the homogeneous number. -/
@[simp]
theorem homNum_compl {V : Type*} (G : SimpleGraph V) :
    homNum Gᶜ = homNum G := by
  simp [homNum_def, max_comm]

/-- Any clique in a finite graph has cardinality at most `homNum G`. -/
theorem isClique_card_le_homNum {V : Type*} [Finite V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique s) : s.card ≤ homNum G := by
  rw [homNum_def]
  exact hs.card_le_cliqueNum.trans (le_max_left _ _)

/-- Any independent set in a finite graph has cardinality at most `homNum G`. -/
theorem isIndepSet_card_le_homNum {V : Type*} [Finite V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsIndepSet s) : s.card ≤ homNum G := by
  rw [homNum_def]
  exact hs.card_le_indepNum.trans (le_max_right _ _)

/-- Every graph contains a clique or an independent set of cardinality `homNum G`. -/
theorem exists_isClique_or_isIndepSet_homNum {V : Type*} (G : SimpleGraph V) :
    ∃ s : Finset V, (G.IsClique s ∨ G.IsIndepSet s) ∧ s.card = homNum G := by
  rw [homNum_def]
  rcases le_total G.cliqueNum G.indepNum with h | h
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    exact ⟨s, Or.inr hs.isIndepSet, hs.card_eq.trans (max_eq_right h).symm⟩
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact ⟨s, Or.inl hs.isClique, hs.card_eq.trans (max_eq_left h).symm⟩

/-- The homogeneous number is at most the number of vertices. -/
theorem homNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    homNum G ≤ Fintype.card V := by
  obtain ⟨s, _, hs⟩ := exists_isClique_or_isIndepSet_homNum G
  exact hs ▸ Finset.card_le_univ s

/-- Every nonempty finite graph has positive homogeneous number. -/
theorem homNum_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < homNum G := by
  rw [homNum_def]
  exact Nat.pos_of_ne_zero fun h ↦
    G.cliqueNum_ne_zero_of_finite (Nat.le_zero.mp (h ▸ le_max_left _ _))

end HomNum

/-! ### 2. Bipartite Complement Extension -/

section BipartiteCompl

/-- Taking the bipartite complement twice restricts `G` to its cross-part edges. -/
theorem bipartiteCompl_bipartiteCompl_eq_inf {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    bipartiteCompl (bipartiteCompl G) = G ⊓ completeBipartiteGraph V₁ V₂ := by
  ext x y; cases x <;> cases y <;> simp [bipartiteCompl_adj]

end BipartiteCompl

/-! ### 3. Bipartite Swap -/

section BipartiteSwap

/-- Swap the two vertex parts `V₁` and `V₂` of a graph on `V₁ ⊕ V₂`. -/
@[expose] def bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : SimpleGraph (V₂ ⊕ V₁) :=
  G.map (Equiv.sumComm V₁ V₂)

/-- Definitional unfolding of `bipartiteSwap`. -/
theorem bipartiteSwap_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    bipartiteSwap G = G.map (Equiv.sumComm V₁ V₂) :=
  rfl

@[simp, grind =]
theorem bipartiteSwap_adj {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (x y : V₂ ⊕ V₁) :
    (bipartiteSwap G).Adj x y ↔ G.Adj (Equiv.sumComm V₂ V₁ x) (Equiv.sumComm V₂ V₁ y) := by
  rw [bipartiteSwap_def, ← Equiv.coe_toEmbedding, map_adj]
  refine ⟨?_, fun h ↦ ⟨Equiv.sumComm V₂ V₁ x, Equiv.sumComm V₂ V₁ y, h, by simp, by simp⟩⟩
  rintro ⟨x', y', hxy', hx, hy⟩
  have hx' : Equiv.sumComm V₂ V₁ x = x' := by simpa using congrArg (Equiv.sumComm V₂ V₁) hx.symm
  have hy' : Equiv.sumComm V₂ V₁ y = y' := by simpa using congrArg (Equiv.sumComm V₂ V₁) hy.symm
  rwa [hx', hy']

/-- Cross-part adjacency characterization for `bipartiteSwap`. -/
theorem bipartiteSwap_adj_inl_inr {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (v : V₂)
    (u : V₁) :
    (bipartiteSwap G).Adj (Sum.inl v) (Sum.inr u) ↔ G.Adj (Sum.inl u) (Sum.inr v) := by
  simp [adj_comm]

/-- Swapping vertex parts preserves the property of being a bipartite subgraph. -/
theorem bipartiteSwap_le_completeBipartiteGraph {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) :
    bipartiteSwap G ≤ completeBipartiteGraph V₂ V₁ := by
  intro x y hxy
  rw [bipartiteSwap_adj] at hxy
  cases x <;> cases y
  · have h := hG hxy
    simp only [completeBipartiteGraph_adj, Equiv.sumComm_apply, Sum.swap_inl, Sum.isLeft_inr,
      Sum.isRight_inr, Bool.false_eq_true, and_false, and_true, or_self] at h
  · simp [completeBipartiteGraph_adj]
  · simp [completeBipartiteGraph_adj]
  · have h := hG hxy
    simp only [completeBipartiteGraph_adj, Equiv.sumComm_apply, Sum.swap_inr, Sum.isLeft_inl,
      Sum.isRight_inl, Bool.false_eq_true, and_true, and_false, or_self] at h

/-- Swapping vertex parts twice recovers the original graph. -/
@[simp]
theorem bipartiteSwap_bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    bipartiteSwap (bipartiteSwap G) = G := by
  ext x y; simp

/-- Swapping vertex parts commutes with taking the bipartite complement. -/
theorem bipartiteSwap_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    bipartiteSwap (bipartiteCompl G) = bipartiteCompl (bipartiteSwap G) := by
  ext x y; cases x <;> cases y <;> simp

/-- Canonical graph isomorphism between `G` and `bipartiteSwap G`. -/
@[expose] def bipartiteSwapIso {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    G ≃g bipartiteSwap G :=
  { toEquiv := Equiv.sumComm V₁ V₂
    map_rel_iff' := by
      intro x y
      rw [bipartiteSwap_adj]
      simp }

@[simp]
theorem bipartiteSwapIso_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (x : V₁ ⊕ V₂) :
    bipartiteSwapIso G x = Equiv.sumComm V₁ V₂ x :=
  rfl

@[simp]
theorem bipartiteSwapIso_symm_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (y : V₂ ⊕ V₁) :
    (bipartiteSwapIso G).symm y = Equiv.sumComm V₂ V₁ y :=
  rfl

end BipartiteSwap

/-! ### 4. Bipartite Homogeneous-Freeness -/

section HomoFree

/-- `IsBipartiteHomoFree G t₁ t₂` asserts that `G` contains neither a complete bipartite subgraph
`K_{t₁, t₂}` nor an empty bipartite subgraph `K_{t₁, t₂}ᶜ` with left part in `V₁` of size `t₁`
and right part in `V₂` of size `t₂`. -/
@[expose] def IsBipartiteHomoFree {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (t₁ t₂ : ℕ) : Prop :=
  (¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ ∧ A₂.card = t₂ ∧
      ∀ u ∈ A₁, ∀ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v)) ∧
  (¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ ∧ A₂.card = t₂ ∧
      ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ G.Adj (Sum.inl u) (Sum.inr v))

/-- Definitional unfolding of `IsBipartiteHomoFree`. -/
theorem isBipartiteHomoFree_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (t₁ t₂ : ℕ) :
    IsBipartiteHomoFree G t₁ t₂ =
      ((¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ ∧ A₂.card = t₂ ∧
          ∀ u ∈ A₁, ∀ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v)) ∧
       (¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ ∧ A₂.card = t₂ ∧
          ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ G.Adj (Sum.inl u) (Sum.inr v))) :=
  rfl

/-- Quantifier-pushed characterization of `IsBipartiteHomoFree`. -/
theorem isBipartiteHomoFree_iff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (t₁ t₂ : ℕ) :
    IsBipartiteHomoFree G t₁ t₂ ↔
      (∀ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ → A₂.card = t₂ →
          ∃ u ∈ A₁, ∃ v ∈ A₂, ¬ G.Adj (Sum.inl u) (Sum.inr v)) ∧
      (∀ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ → A₂.card = t₂ →
          ∃ u ∈ A₁, ∃ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v)) := by
  rw [isBipartiteHomoFree_def]
  push Not
  rfl

/-- Upward monotonicity of `IsBipartiteHomoFree` in both part sizes. -/
theorem IsBipartiteHomoFree.mono {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {s₁ t₁ s₂ t₂ : ℕ}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hG : IsBipartiteHomoFree G s₁ s₂) :
    IsBipartiteHomoFree G t₁ t₂ := by
  rw [isBipartiteHomoFree_def] at hG ⊢
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, A₂, hA₁, hA₂, hadj⟩
    obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq (h₁.trans hA₁.symm.le)
    obtain ⟨B₂, hB₂sub, hB₂card⟩ := Finset.exists_subset_card_eq (h₂.trans hA₂.symm.le)
    exact hG.1 ⟨B₁, B₂, hB₁card, hB₂card, fun u hu v hv ↦ hadj u (hB₁sub hu) v (hB₂sub hv)⟩
  · rintro ⟨A₁, A₂, hA₁, hA₂, hnadj⟩
    obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq (h₁.trans hA₁.symm.le)
    obtain ⟨B₂, hB₂sub, hB₂card⟩ := Finset.exists_subset_card_eq (h₂.trans hA₂.symm.le)
    exact hG.2 ⟨B₁, B₂, hB₁card, hB₂card, fun u hu v hv ↦ hnadj u (hB₁sub hu) v (hB₂sub hv)⟩

/-- `IsBipartiteHomoFree` is invariant under taking the bipartite complement. -/
theorem isBipartiteHomoFree_bipartiteCompl_iff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (t₁ t₂ : ℕ) :
    IsBipartiteHomoFree (bipartiteCompl G) t₁ t₂ ↔ IsBipartiteHomoFree G t₁ t₂ := by
  simp only [isBipartiteHomoFree_def, bipartiteCompl_adj_inl_inr, not_not]
  exact and_comm

/-- Taking the bipartite complement preserves `IsBipartiteHomoFree`. -/
theorem IsBipartiteHomoFree.bipartiteCompl {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {t₁ t₂ : ℕ} (hG : IsBipartiteHomoFree G t₁ t₂) :
    IsBipartiteHomoFree (bipartiteCompl G) t₁ t₂ :=
  (isBipartiteHomoFree_bipartiteCompl_iff G t₁ t₂).mpr hG

/-- Swapping vertex parts swaps the two parameters in `IsBipartiteHomoFree`. -/
theorem isBipartiteHomoFree_bipartiteSwap_iff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (t₁ t₂ : ℕ) :
    IsBipartiteHomoFree (bipartiteSwap G) t₂ t₁ ↔ IsBipartiteHomoFree G t₁ t₂ := by
  simp only [isBipartiteHomoFree_def, bipartiteSwap_adj_inl_inr]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun ⟨A₁, A₂, c₁, c₂, h⟩ ↦ h₁ ⟨A₂, A₁, c₂, c₁, fun v hv u hu ↦ h u hu v hv⟩,
      fun ⟨A₁, A₂, c₁, c₂, h⟩ ↦ h₂ ⟨A₂, A₁, c₂, c₁, fun v hv u hu ↦ h u hu v hv⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun ⟨A₂, A₁, c₂, c₁, h⟩ ↦ h₁ ⟨A₁, A₂, c₁, c₂, fun u hu v hv ↦ h v hv u hu⟩,
      fun ⟨A₂, A₁, c₂, c₁, h⟩ ↦ h₂ ⟨A₁, A₂, c₁, c₂, fun u hu v hv ↦ h v hv u hu⟩⟩

/-- Swapping vertex parts preserves `IsBipartiteHomoFree` with swapped parameters. -/
theorem IsBipartiteHomoFree.bipartiteSwap {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {t₁ t₂ : ℕ} (hG : IsBipartiteHomoFree G t₁ t₂) :
    IsBipartiteHomoFree (bipartiteSwap G) t₂ t₁ :=
  (isBipartiteHomoFree_bipartiteSwap_iff G t₁ t₂).mpr hG

private lemma isContained_of_all_adj {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {t₁ t₂ : ℕ}
    {A₁ : Finset V₁} {A₂ : Finset V₂} (hA₁ : A₁.card = t₁) (hA₂ : A₂.card = t₂)
    (hadj : ∀ u ∈ A₁, ∀ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v)) :
    completeBipartiteGraph (Fin t₁) (Fin t₂) ⊑ G := by
  rw [completeBipartiteGraph_isContained_iff]
  refine ⟨A₁.map ⟨Sum.inl, Sum.inl_injective⟩, A₂.map ⟨Sum.inr, Sum.inr_injective⟩,
    by simp [hA₁], by simp [hA₂], fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
  exact hadj u hu v hv

/-- If `G` and `bipartiteCompl G` are both `completeBipartiteGraph (Fin t₁) (Fin t₂)`-free, then
`IsBipartiteHomoFree G t₁ t₂`. -/
theorem isBipartiteHomoFree_of_free {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {t₁ t₂ : ℕ}
    (h₁ : (completeBipartiteGraph (Fin t₁) (Fin t₂)).Free G)
    (h₂ : (completeBipartiteGraph (Fin t₁) (Fin t₂)).Free (bipartiteCompl G)) :
    IsBipartiteHomoFree G t₁ t₂ := by
  rw [isBipartiteHomoFree_def]
  refine ⟨fun ⟨A₁, A₂, c₁, c₂, h⟩ ↦ h₁ (isContained_of_all_adj c₁ c₂ h),
    fun ⟨A₁, A₂, c₁, c₂, h⟩ ↦ h₂ (isContained_of_all_adj c₁ c₂
      (fun u hu v hv ↦ (bipartiteCompl_adj_inl_inr G u v).mpr (h u hu v hv)))⟩

private lemma exists_inl_inr_of_isCompleteBetween {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {L R : Finset (V₁ ⊕ V₂)}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcomp : G.IsCompleteBetween L R) :
    (∀ x ∈ L, ∃ u : V₁, x = Sum.inl u) ∧ (∀ y ∈ R, ∃ v : V₂, y = Sum.inr v) ∨
      (∀ x ∈ L, ∃ v : V₂, x = Sum.inr v) ∧ (∀ y ∈ R, ∃ u : V₁, y = Sum.inl u) := by
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨y₀, hy₀⟩ := hR
  cases hx₀' : x₀ with
  | inl u₀ =>
    left
    have hR_inr : ∀ y ∈ R, ∃ v : V₂, y = Sum.inr v := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl _ => simp [completeBipartiteGraph_adj] at hadj
      | inr v => exact ⟨v, rfl⟩
    obtain ⟨v₀, hv₀⟩ := hR_inr y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inr⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hv₀] at hadj
    cases x with
    | inl u => exact ⟨u, rfl⟩
    | inr _ => simp [completeBipartiteGraph_adj] at hadj
  | inr v₀ =>
    right
    have hR_inl : ∀ y ∈ R, ∃ u : V₁, y = Sum.inl u := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl u => exact ⟨u, rfl⟩
      | inr _ => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨u₀, hu₀⟩ := hR_inl y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inl⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hu₀] at hadj
    cases x with
    | inl _ => simp [completeBipartiteGraph_adj] at hadj
    | inr v => exact ⟨v, rfl⟩

private lemma card_toLeft_eq_of_all_inl {V₁ V₂ : Type*} {S : Finset (V₁ ⊕ V₂)} {n : ℕ}
    (hS : S.card = n) (hinl : ∀ x ∈ S, ∃ u : V₁, x = Sum.inl u) : S.toLeft.card = n := by
  rw [← hS]
  refine Finset.card_bij (fun u _ ↦ Sum.inl u) (fun _ hu ↦ Finset.mem_toLeft.mp hu)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := hinl x hx
  exact ⟨u, Finset.mem_toLeft.mpr hx, rfl⟩

private lemma card_toRight_eq_of_all_inr {V₁ V₂ : Type*} {S : Finset (V₁ ⊕ V₂)} {n : ℕ}
    (hS : S.card = n) (hinr : ∀ x ∈ S, ∃ v : V₂, x = Sum.inr v) : S.toRight.card = n := by
  rw [← hS]
  refine Finset.card_bij (fun v _ ↦ Sum.inr v) (fun _ hv ↦ Finset.mem_toRight.mp hv)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := hinr x hx
  exact ⟨v, Finset.mem_toRight.mpr hx, rfl⟩

private lemma free_of_isBipartiteHomoFree_fst {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hG : G ≤ completeBipartiteGraph V₁ V₂)
    (hf₁ : ¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₁ ∧ A₂.card = t₂ ∧
        ∀ u ∈ A₁, ∀ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v))
    (hf₂ : ¬ ∃ (A₁ : Finset V₁) (A₂ : Finset V₂), A₁.card = t₂ ∧ A₂.card = t₁ ∧
        ∀ u ∈ A₁, ∀ v ∈ A₂, G.Adj (Sum.inl u) (Sum.inr v)) :
    (completeBipartiteGraph (Fin t₁) (Fin t₂)).Free G := by
  classical
  intro hcont
  rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  have hLne : L.Nonempty := Finset.card_pos.mp (hLcard.symm ▸ ht₁)
  have hRne : R.Nonempty := Finset.card_pos.mp (hRcard.symm ▸ ht₂)
  rcases exists_inl_inr_of_isCompleteBetween hG hLne hRne hcomp with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact hf₁ ⟨L.toLeft, R.toRight, card_toLeft_eq_of_all_inl hLcard hL,
      card_toRight_eq_of_all_inr hRcard hR, fun u hu v hv ↦
      hcomp (Finset.mem_toLeft.mp hu) (Finset.mem_toRight.mp hv)⟩
  · exact hf₂ ⟨R.toLeft, L.toRight, card_toLeft_eq_of_all_inl hRcard hR,
      card_toRight_eq_of_all_inr hLcard hL, fun u hu v hv ↦
      (hcomp (Finset.mem_toRight.mp hv) (Finset.mem_toLeft.mp hu)).symm⟩

/-- When `1 ≤ t₁`, `1 ≤ t₂`, and `G ≤ completeBipartiteGraph V₁ V₂`, excluding both orientations
of `K_{t₁, t₂}` and `K_{t₁, t₂}ᶜ` in `IsBipartiteHomoFree` is equivalent to `G` and
`bipartiteCompl G` both being `completeBipartiteGraph (Fin t₁) (Fin t₂)`-free. -/
theorem isBipartiteHomoFree_iff_free {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hG : G ≤ completeBipartiteGraph V₁ V₂) :
    (IsBipartiteHomoFree G t₁ t₂ ∧ IsBipartiteHomoFree G t₂ t₁) ↔
      (completeBipartiteGraph (Fin t₁) (Fin t₂)).Free G ∧
        (completeBipartiteGraph (Fin t₁) (Fin t₂)).Free (bipartiteCompl G) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [isBipartiteHomoFree_def] at h₁ h₂
    refine ⟨free_of_isBipartiteHomoFree_fst ht₁ ht₂ hG h₁.1 h₂.1, ?_⟩
    have hb₁ : IsBipartiteHomoFree (bipartiteCompl G) t₁ t₂ :=
      (isBipartiteHomoFree_bipartiteCompl_iff G t₁ t₂).mpr h₁
    have hb₂ : IsBipartiteHomoFree (bipartiteCompl G) t₂ t₁ :=
      (isBipartiteHomoFree_bipartiteCompl_iff G t₂ t₁).mpr h₂
    rw [isBipartiteHomoFree_def] at hb₁ hb₂
    exact free_of_isBipartiteHomoFree_fst ht₁ ht₂ (bipartiteCompl_le G) hb₁.1 hb₂.1
  · rintro ⟨h₁, h₂⟩
    let iso : completeBipartiteGraph (Fin t₁) (Fin t₂) ≃g
        completeBipartiteGraph (Fin t₂) (Fin t₁) :=
      { toEquiv := Equiv.sumComm (Fin t₁) (Fin t₂)
        map_rel_iff' := by rintro (a | b) (c | d) <;> simp }
    have h₁' : (completeBipartiteGraph (Fin t₂) (Fin t₁)).Free G :=
      (free_congr_left iso).mp h₁
    have h₂' : (completeBipartiteGraph (Fin t₂) (Fin t₁)).Free (bipartiteCompl G) :=
      (free_congr_left iso).mp h₂
    exact ⟨isBipartiteHomoFree_of_free h₁ h₂, isBipartiteHomoFree_of_free h₁' h₂'⟩

/-- Balanced specialization (`t₁ = t₂`) of `isBipartiteHomoFree_iff_free`. -/
theorem isBipartiteHomoFree_self_iff_free {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {t : ℕ}
    (ht : 1 ≤ t) (hG : G ≤ completeBipartiteGraph V₁ V₂) :
    IsBipartiteHomoFree G t t ↔
      (completeBipartiteGraph (Fin t) (Fin t)).Free G ∧
        (completeBipartiteGraph (Fin t) (Fin t)).Free (bipartiteCompl G) := by
  simpa using isBipartiteHomoFree_iff_free ht ht hG

end HomoFree

/-! ### 5. Bipartite Ramsey Predicate -/

section BipartiteRamsey

/-- A finite graph `G` on `V₁ ⊕ V₂` is `C`-bipartite-Ramsey if for all `t₁ ≥ C * log₂ |V₁|`
and `t₂ ≥ C * log₂ |V₂|` with `t₁, t₂ ≥ 1`, `G` has no `t₁ × t₂` homogeneous bipartite set. -/
@[expose] def IsBipartiteRamsey {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (C : ℝ) : Prop :=
  ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ →
    C * Real.logb 2 (Fintype.card V₁ : ℝ) ≤ (t₁ : ℝ) →
    C * Real.logb 2 (Fintype.card V₂ : ℝ) ≤ (t₂ : ℝ) →
    IsBipartiteHomoFree G t₁ t₂

/-- Definitional unfolding of `IsBipartiteRamsey`. -/
theorem isBipartiteRamsey_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (C : ℝ) :
    IsBipartiteRamsey G C =
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ →
        C * Real.logb 2 (Fintype.card V₁ : ℝ) ≤ (t₁ : ℝ) →
        C * Real.logb 2 (Fintype.card V₂ : ℝ) ≤ (t₂ : ℝ) →
        IsBipartiteHomoFree G t₁ t₂) :=
  rfl

/-- Logical characterization of `IsBipartiteRamsey`. -/
theorem isBipartiteRamsey_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (C : ℝ) :
    IsBipartiteRamsey G C ↔
      ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ →
        C * Real.logb 2 (Fintype.card V₁ : ℝ) ≤ (t₁ : ℝ) →
        C * Real.logb 2 (Fintype.card V₂ : ℝ) ≤ (t₂ : ℝ) →
        IsBipartiteHomoFree G t₁ t₂ :=
  Iff.rfl

/-- Any graph with an empty vertex part satisfies `IsBipartiteHomoFree G t₁ t₂` for positive
`t₁, t₂`. -/
theorem isBipartiteHomoFree_of_card_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (h0 : Fintype.card V₁ = 0 ∨ Fintype.card V₂ = 0) :
    IsBipartiteHomoFree G t₁ t₂ := by
  rw [isBipartiteHomoFree_def]
  rcases h0 with h1 | h2
  · have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp h1
    refine ⟨fun ⟨A₁, _, c₁, _⟩ ↦ ?_, fun ⟨A₁, _, c₁, _⟩ ↦ ?_⟩ <;>
      simp [Finset.eq_empty_of_isEmpty A₁] at c₁ <;> omega
  · have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp h2
    refine ⟨fun ⟨_, A₂, _, c₂, _⟩ ↦ ?_, fun ⟨_, A₂, _, c₂, _⟩ ↦ ?_⟩ <;>
      simp [Finset.eq_empty_of_isEmpty A₂] at c₂ <;> omega

/-- Increasing the constant `C` preserves `IsBipartiteRamsey`. -/
theorem IsBipartiteRamsey.mono_const {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (hG : IsBipartiteRamsey G C₁) :
    IsBipartiteRamsey G C₂ := by
  intro t₁ t₂ ht₁ ht₂ h₁ h₂
  by_cases h0 : Fintype.card V₁ = 0 ∨ Fintype.card V₂ = 0
  · exact isBipartiteHomoFree_of_card_zero G ht₁ ht₂ h0
  · push Not at h0
    have hlog₁ : 0 ≤ Real.logb 2 (Fintype.card V₁ : ℝ) :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0.1))
    have hlog₂ : 0 ≤ Real.logb 2 (Fintype.card V₂ : ℝ) :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0.2))
    exact hG t₁ t₂ ht₁ ht₂
      ((mul_le_mul_of_nonneg_right hC hlog₁).trans h₁)
      ((mul_le_mul_of_nonneg_right hC hlog₂).trans h₂)

/-- `IsBipartiteRamsey` is invariant under taking the bipartite complement. -/
theorem isBipartiteRamsey_bipartiteCompl_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (C : ℝ) :
    IsBipartiteRamsey (bipartiteCompl G) C ↔ IsBipartiteRamsey G C := by
  simp only [isBipartiteRamsey_iff, isBipartiteHomoFree_bipartiteCompl_iff]

/-- Taking the bipartite complement preserves `IsBipartiteRamsey`. -/
theorem IsBipartiteRamsey.bipartiteCompl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C : ℝ} (hG : IsBipartiteRamsey G C) :
    IsBipartiteRamsey (bipartiteCompl G) C :=
  (isBipartiteRamsey_bipartiteCompl_iff G C).mpr hG

/-- `IsBipartiteRamsey` is invariant under swapping the two vertex parts. -/
theorem isBipartiteRamsey_bipartiteSwap_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (C : ℝ) :
    IsBipartiteRamsey (bipartiteSwap G) C ↔ IsBipartiteRamsey G C := by
  simp only [isBipartiteRamsey_iff, isBipartiteHomoFree_bipartiteSwap_iff]
  exact ⟨fun h t₁ t₂ ht₁ ht₂ h₁ h₂ ↦ h t₂ t₁ ht₂ ht₁ h₂ h₁,
    fun h t₂ t₁ ht₂ ht₁ h₂ h₁ ↦ h t₁ t₂ ht₁ ht₂ h₁ h₂⟩

/-- Swapping the two vertex parts preserves `IsBipartiteRamsey`. -/
theorem IsBipartiteRamsey.bipartiteSwap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C : ℝ} (hG : IsBipartiteRamsey G C) :
    IsBipartiteRamsey (bipartiteSwap G) C :=
  (isBipartiteRamsey_bipartiteSwap_iff G C).mpr hG

end BipartiteRamsey

/-! ### 6. Induced Bipartite Subgraphs and Induced Edge Sizes -/

section BipartiteInduce

/-- The bipartite subgraph `G[U₁, U₂]` induced on `U₁ : Finset V₁` and `U₂ : Finset V₂`. -/
@[expose] def bipartiteInduce {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) : SimpleGraph (U₁ ⊕ U₂) :=
  G.comap (Sum.map Subtype.val Subtype.val)

/-- Definitional unfolding of `bipartiteInduce`. -/
theorem bipartiteInduce_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteInduce G U₁ U₂ = G.comap (Sum.map Subtype.val Subtype.val) :=
  rfl

/-- Inducing on subsets preserves the property of being a bipartite subgraph. -/
theorem bipartiteInduce_le_completeBipartiteGraph {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteInduce G U₁ U₂ ≤ completeBipartiteGraph U₁ U₂ := by
  rw [bipartiteInduce_def]
  rintro (u | v) (u' | v') h
  · have := hG h; simp [completeBipartiteGraph_adj] at this
  · simp [completeBipartiteGraph_adj]
  · simp [completeBipartiteGraph_adj]
  · have := hG h; simp [completeBipartiteGraph_adj] at this

@[simp, grind =]
theorem bipartiteInduce_adj {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) (x y : U₁ ⊕ U₂) :
    (bipartiteInduce G U₁ U₂).Adj x y ↔
      G.Adj (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y) := by
  rw [bipartiteInduce_def]
  rfl

/-- `IsBipartiteHomoFree` passes to induced bipartite subgraphs. -/
theorem IsBipartiteHomoFree.bipartiteInduce {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {t₁ t₂ : ℕ} (hG : IsBipartiteHomoFree G t₁ t₂) (U₁ : Finset V₁) (U₂ : Finset V₂) :
    IsBipartiteHomoFree (bipartiteInduce G U₁ U₂) t₁ t₂ := by
  rw [isBipartiteHomoFree_def] at hG ⊢
  refine ⟨?_, ?_⟩
  · rintro ⟨A₁, A₂, hA₁, hA₂, hadj⟩
    refine hG.1 ⟨A₁.map (.subtype _), A₂.map (.subtype _), by simpa using hA₁,
      by simpa using hA₂, fun u hu v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact (bipartiteInduce_adj G U₁ U₂ _ _).mp (hadj u' hu' v' hv')
  · rintro ⟨A₁, A₂, hA₁, hA₂, hnadj⟩
    refine hG.2 ⟨A₁.map (.subtype _), A₂.map (.subtype _), by simpa using hA₁,
      by simpa using hA₂, fun u hu v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact (bipartiteInduce_adj G U₁ U₂ _ _).not.mp (hnadj u' hu' v' hv')

/-- Inducing commutes with taking the bipartite complement. -/
theorem bipartiteInduce_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteInduce (bipartiteCompl G) U₁ U₂ = bipartiteCompl (bipartiteInduce G U₁ U₂) := by
  ext x y; cases x <;> cases y <;> simp

/-- Inducing commutes with swapping the two vertex parts. -/
theorem bipartiteInduce_bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    bipartiteInduce (bipartiteSwap G) U₂ U₁ = bipartiteSwap (bipartiteInduce G U₁ U₂) := by
  ext x y; cases x <;> cases y <;> simp

/-- The set of edge sizes of finite induced subgraphs of `G`. -/
@[expose] def inducedEdgeSizes {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : Set ℕ :=
  {m : ℕ | ∃ U : Finset (V₁ ⊕ V₂), (G.induce (U : Set (V₁ ⊕ V₂))).edgeSet.ncard = m}

/-- Definitional unfolding of `inducedEdgeSizes`. -/
theorem inducedEdgeSizes_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (m : ℕ) :
    m ∈ inducedEdgeSizes G ↔
      ∃ U : Finset (V₁ ⊕ V₂), (G.induce (U : Set (V₁ ⊕ V₂))).edgeSet.ncard = m :=
  Iff.rfl

/-- Every graph has an induced subgraph with `0` edges (namely on the empty vertex set). -/
theorem zero_mem_inducedEdgeSizes {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    0 ∈ inducedEdgeSizes G := by
  rw [inducedEdgeSizes_def]
  refine ⟨∅, ?_⟩
  have hemp : (G.induce ((∅ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))).edgeSet = ∅ := by
    simp [Set.eq_empty_iff_forall_notMem]
  rw [hemp, Set.ncard_empty]

/-- Swapping the two vertex parts preserves `inducedEdgeSizes`. -/
theorem inducedEdgeSizes_bipartiteSwap {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    inducedEdgeSizes (bipartiteSwap G) = inducedEdgeSizes G := by
  classical
  ext m
  simp only [inducedEdgeSizes_def]
  constructor
  · rintro ⟨U, hm⟩
    let U' : Finset (V₁ ⊕ V₂) := U.map (Equiv.sumComm V₂ V₁).toEmbedding
    let e : (U : Set (V₂ ⊕ V₁)) ≃ (U' : Set (V₁ ⊕ V₂)) :=
      { toFun := fun x ↦ ⟨Equiv.sumComm V₂ V₁ x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨Equiv.sumComm V₁ V₂ y.1, by
          have hy := y.2
          simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, U'] at hy
          obtain ⟨z, hz, hze⟩ := hy
          have : Equiv.sumComm V₁ V₂ y.1 = z := by
            simpa using congrArg (Equiv.sumComm V₁ V₂) hze.symm
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext; simp
        right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
    let iso : (bipartiteSwap G).induce (U : Set (V₂ ⊕ V₁)) ≃g G.induce (U' : Set (V₁ ⊕ V₂)) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by simp [e] }
    refine ⟨U', ?_⟩
    rw [← hm, ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr iso.symm.mapEdgeSet
  · rintro ⟨U, hm⟩
    let U' : Finset (V₂ ⊕ V₁) := U.map (Equiv.sumComm V₁ V₂).toEmbedding
    let e : (U : Set (V₁ ⊕ V₂)) ≃ (U' : Set (V₂ ⊕ V₁)) :=
      { toFun := fun x ↦ ⟨Equiv.sumComm V₁ V₂ x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨Equiv.sumComm V₂ V₁ y.1, by
          have hy := y.2
          simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, U'] at hy
          obtain ⟨z, hz, hze⟩ := hy
          have : Equiv.sumComm V₂ V₁ y.1 = z := by
            simpa using congrArg (Equiv.sumComm V₂ V₁) hze.symm
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext; simp
        right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
    let iso : G.induce (U : Set (V₁ ⊕ V₂)) ≃g (bipartiteSwap G).induce (U' : Set (V₂ ⊕ V₁)) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by simp [e] }
    refine ⟨U', ?_⟩
    rw [← hm, ← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr iso.symm.mapEdgeSet

/-- Induced edge sizes of an induced bipartite subgraph `bipartiteInduce G U₁ U₂` are induced
edge sizes of `G`. -/
theorem inducedEdgeSizes_bipartiteInduce_subset {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (U₁ : Finset V₁) (U₂ : Finset V₂) :
    inducedEdgeSizes (bipartiteInduce G U₁ U₂) ⊆ inducedEdgeSizes G := by
  classical
  rintro m ⟨S, rfl⟩
  let ι : (U₁ ⊕ U₂) ↪ (V₁ ⊕ V₂) := ⟨Sum.map Subtype.val Subtype.val, by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩
  let S' : Finset (V₁ ⊕ V₂) := S.map ι
  let e : (S : Set (U₁ ⊕ U₂)) ≃ (S' : Set (V₁ ⊕ V₂)) :=
    { toFun := fun x ↦ ⟨ι x.1, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ by
        ext
        exact ι.injective (Finset.mem_map.mp (Finset.mem_map_of_mem ι x.2)).choose_spec.2
      right_inv := fun y ↦ by
        ext
        exact (Finset.mem_map.mp y.2).choose_spec.2 }
  let iso : (bipartiteInduce G U₁ U₂).induce (S : Set (U₁ ⊕ U₂)) ≃g
      G.induce (S' : Set (V₁ ⊕ V₂)) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [comap_adj, e, Equiv.coe_fn_mk, bipartiteInduce_adj]
        rfl }
  refine ⟨S', ?_⟩
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_congr iso.symm.mapEdgeSet

end BipartiteInduce

end Papers.arxiv_2207_12874
