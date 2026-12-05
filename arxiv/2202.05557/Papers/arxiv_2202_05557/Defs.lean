/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Foundations for Polynomial $\chi$-Bounds Excluding a Radius-Two Tree and $K_d(t)$

This module provides the core definitions and foundational lemmas for the formalization of
Alex Scott and Paul Seymour, *Polynomial bounds for chromatic number. V. Excluding a tree of
radius two and a complete multipartite graph* (`arXiv:2202.05557v1`,
`main.tex`).

## Main declarations

- **Complete equipartite subgraph number $\tau_d(G)$**:
  `completeEquipartiteNum`, `completeEquipartiteNum_def`, `completeEquipartiteNum_zero`,
  `completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum`,
  `le_completeEquipartiteNum_iff`, `completeEquipartiteNum_lt_iff`,
  `completeEquipartiteNum_one`, `completeEquipartiteNum_congr`,
  `completeEquipartiteNum_le_of_isContained`, `completeEquipartiteNum_induce_le`,
  `cliqueFree_of_completeEquipartiteNum_lt`, `cliqueNum_div_le_completeEquipartiteNum`,
  `completeEquipartiteNum_induce_lt_of_complete_to`,
  `completeEquipartiteNum_induce_commonNeighbors_lt`.
- **Stable $(w, d)$-cores**:
  `IsStableCore`, `isStableCore_def`, `isStableCore_iff`,
  `IsStableCore.not_adj_of_mem_same_part`, `IsStableCore.adj_iff_parts_ne`,
  `IsStableCore.adj_of_mem_parts_ne`, `IsStableCore.exists_other_part`,
  `IsStableCore.colorable_verts`.
- **Digraph coloring**:
  `isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le`, `dicolour`,
  `dicolour_partition`, `exists_indep_cover_of_digraph_outDegree_le`,
  `exists_indep_subset_of_digraph_outDegree_le`.
- **Chromatic and colorability utilities**:
  `colorable_sup`, `exists_mem_not_colorable_of_biUnion`,
  `exists_mem_not_colorable_of_biUnion_const`, `card_gt_of_not_colorable`.
- **Induced radius-two tree embeddings**:
  `radiusTwoTree_isIndContained_of_witness_of_ne_root`,
  `radiusTwoTree_isIndContained_of_witness`.
- **Inductive Hypothesis A**:
  `polynomial_eval_mono`, `HypothesisA`, `HypothesisA.eval_nonneg`, `HypothesisA.bound`,
  `HypothesisA.coe_bound`, `HypothesisA.bound_mono`, `HypothesisA.le_bound`,
  `HypothesisA.chromaticNumber_le`, `HypothesisA.colorable`, `HypothesisA.colorable_induce`,
  `HypothesisA.colorable_induce_of_le`, `HypothesisA.colorable_induce_of_lt`,
  `HypothesisA.of_nat_poly`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1: `completeEquipartiteNum` ($\tau_d(G)$), `completeEquipartiteNum_one`,
  `cliqueNum_div_le_completeEquipartiteNum`.
- Section 3: `HypothesisA`, `IsStableCore`,
  `radiusTwoTree_isIndContained_of_witness`.
- Section 4: `isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le`,
  `dicolour`, `dicolour_partition`, `exists_indep_cover_of_digraph_outDegree_le`,
  `exists_indep_subset_of_digraph_outDegree_le`.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Complete Equipartite Subgraph Number $\tau_d(G)$ -/

section CompleteEquipartiteNum

/-- For a graph `G` and `d ≥ 1`, `completeEquipartiteNum G d` ($\tau_d(G)$) is the largest `t : ℕ`
such that the complete equipartite graph $K_d(t)$ (`SimpleGraph.completeEquipartiteGraph d t`)
embeds as a (not necessarily induced) subgraph of `G`; it defaults to `0` when `d = 0`. -/
noncomputable def completeEquipartiteNum {V : Type*} (G : SimpleGraph V) (d : ℕ) : ℕ :=
  if 1 ≤ d then sSup {t : ℕ | SimpleGraph.completeEquipartiteGraph d t ⊑ G} else 0

/-- Definitional expansion of `completeEquipartiteNum`. -/
lemma completeEquipartiteNum_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    completeEquipartiteNum G d =
      if 1 ≤ d then sSup {t : ℕ | SimpleGraph.completeEquipartiteGraph d t ⊑ G} else 0 := by rfl

/-- At `d = 0`, `completeEquipartiteNum G 0 = 0`. -/
@[simp]
lemma completeEquipartiteNum_zero {V : Type*} (G : SimpleGraph V) :
    completeEquipartiteNum G 0 = 0 := by
  simp [completeEquipartiteNum_def]

private lemma bddAbove_completeEquipartiteGraph_isContained {V : Type*} [Finite V]
    (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {t : ℕ | SimpleGraph.completeEquipartiteGraph d t ⊑ G} := by
  refine ⟨Nat.card V, fun t ht ↦ ?_⟩
  obtain ⟨f⟩ := ht
  have hle : Nat.card (Fin d × Fin t) ≤ Nat.card V :=
    Nat.card_le_card_of_injective f f.injective
  simp only [Nat.card_prod, Nat.card_fin] at hle
  calc t = 1 * t := (one_mul t).symm
    _ ≤ d * t := Nat.mul_le_mul_right t hd
    _ ≤ Nat.card V := hle

private lemma completeEquipartiteGraph_isContained_of_le {d t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    SimpleGraph.completeEquipartiteGraph d t₁ ⊑ SimpleGraph.completeEquipartiteGraph d t₂ := by
  refine ⟨⟨⟨fun p ↦ (p.1, Fin.castLE h p.2), fun hadj ↦ hadj⟩, fun p q heq ↦ ?_⟩⟩
  change (p.1, Fin.castLE h p.2) = (q.1, Fin.castLE h q.2) at heq
  exact Prod.ext (Prod.mk.inj heq).1 (Fin.castLE_injective h (Prod.mk.inj heq).2)

/-- For a finite graph `G` and `1 ≤ d`, every `t ≤ completeEquipartiteNum G d` gives a copy of
`completeEquipartiteGraph d t` in `G`. -/
theorem completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum
    {V : Type*} [Finite V] {G : SimpleGraph V} {d t : ℕ}
    (hd : 1 ≤ d) (ht : t ≤ completeEquipartiteNum G d) :
    SimpleGraph.completeEquipartiteGraph d t ⊑ G := by
  simp only [completeEquipartiteNum_def, hd, ↓reduceIte] at ht
  have hne : {t : ℕ | SimpleGraph.completeEquipartiteGraph d t ⊑ G}.Nonempty :=
    ⟨0, SimpleGraph.IsContained.of_isEmpty⟩
  have hmem : SimpleGraph.completeEquipartiteGraph d
      (sSup {t : ℕ | SimpleGraph.completeEquipartiteGraph d t ⊑ G}) ⊑ G :=
    Nat.sSup_mem hne (bddAbove_completeEquipartiteGraph_isContained G hd)
  exact (completeEquipartiteGraph_isContained_of_le ht).trans hmem

/-- For a finite graph `G` and `1 ≤ d`, `t ≤ completeEquipartiteNum G d` holds if and only if
`completeEquipartiteGraph d t ⊑ G`. -/
theorem le_completeEquipartiteNum_iff {V : Type*} [Finite V] {G : SimpleGraph V} {d t : ℕ}
    (hd : 1 ≤ d) :
    t ≤ completeEquipartiteNum G d ↔ SimpleGraph.completeEquipartiteGraph d t ⊑ G := by
  refine ⟨completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum hd, fun h ↦ ?_⟩
  simp only [completeEquipartiteNum_def, hd, ↓reduceIte]
  exact le_csSup (bddAbove_completeEquipartiteGraph_isContained G hd) h

/-- For a finite graph `G` and `1 ≤ d`, `completeEquipartiteNum G d < t` holds if and only if
`G` contains no copy of `completeEquipartiteGraph d t`. -/
theorem completeEquipartiteNum_lt_iff {V : Type*} [Finite V] {G : SimpleGraph V} {d t : ℕ}
    (hd : 1 ≤ d) :
    completeEquipartiteNum G d < t ↔ ¬ (SimpleGraph.completeEquipartiteGraph d t ⊑ G) := by
  rw [← not_le, le_completeEquipartiteNum_iff hd]

/-- For every finite graph `G`, `completeEquipartiteNum G 1 = Nat.card V`. -/
theorem completeEquipartiteNum_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    completeEquipartiteNum G 1 = Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · have h := (le_completeEquipartiteNum_iff (G := G) (d := 1)
      (t := completeEquipartiteNum G 1) le_rfl).mp le_rfl
    rw [SimpleGraph.completeEquipartiteGraph_eq_bot_iff.mpr (Or.inl le_rfl),
      SimpleGraph.bot_isContained_iff_card_le] at h
    simpa [Nat.card_eq_fintype_card] using h
  · rw [le_completeEquipartiteNum_iff le_rfl,
      SimpleGraph.completeEquipartiteGraph_eq_bot_iff.mpr (Or.inl le_rfl),
      SimpleGraph.bot_isContained_iff_card_le]
    simp [Nat.card_eq_fintype_card]

/-- Graph isomorphisms preserve `completeEquipartiteNum`. -/
theorem completeEquipartiteNum_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (d : ℕ) :
    completeEquipartiteNum G₁ d = completeEquipartiteNum G₂ d := by
  simp only [completeEquipartiteNum_def]
  congr 1
  congr 1
  ext t
  exact SimpleGraph.isContained_congr_right e

/-- Subgraph containment is monotone for `completeEquipartiteNum` on finite graphs. -/
theorem completeEquipartiteNum_le_of_isContained {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : G₁ ⊑ G₂) (d : ℕ) :
    completeEquipartiteNum G₁ d ≤ completeEquipartiteNum G₂ d := by
  by_cases hd : 1 ≤ d
  · exact (le_completeEquipartiteNum_iff hd).mpr
      ((completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum hd le_rfl).trans h)
  · have hd0 : d = 0 := by omega
    subst hd0
    simp

/-- Passing to an induced subgraph does not increase `completeEquipartiteNum`. -/
theorem completeEquipartiteNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (d : ℕ) :
    completeEquipartiteNum (G.induce S) d ≤ completeEquipartiteNum G d :=
  completeEquipartiteNum_le_of_isContained (SimpleGraph.Copy.induce G S).isContained d

/-- If `1 ≤ d` and `completeEquipartiteNum G d < t`, then `G` has no `(d * t)`-clique. -/
theorem cliqueFree_of_completeEquipartiteNum_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {d t : ℕ} (hd : 1 ≤ d) (h : completeEquipartiteNum G d < t) :
    G.CliqueFree (d * t) := by
  intro s hs
  apply (completeEquipartiteNum_lt_iff hd).mp h
  have hcard : Fintype.card (Fin d × Fin t) = Fintype.card s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hs.card_eq]
  let e : Fin d × Fin t ≃ s := Fintype.equivOfCardEq hcard
  refine ⟨⟨⟨fun p ↦ (e p).1, fun {p q} hadj ↦ ?_⟩, Subtype.val_injective.comp e.injective⟩⟩
  have hne : p ≠ q := fun heq ↦ hadj (congrArg Prod.fst heq)
  exact hs.isClique (e p).2 (e q).2 (Subtype.val_injective.ne (e.injective.ne hne))

/-- For every finite graph `G` and `1 ≤ d`, `G.cliqueNum / d ≤ completeEquipartiteNum G d`. -/
theorem cliqueNum_div_le_completeEquipartiteNum {V : Type*} [Finite V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    G.cliqueNum / d ≤ completeEquipartiteNum G d := by
  by_contra hlt
  push Not at hlt
  have hcf : G.CliqueFree (d * (G.cliqueNum / d)) :=
    cliqueFree_of_completeEquipartiteNum_lt hd hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hle : d * (G.cliqueNum / d) ≤ s.card := by
    rw [hs.card_eq]
    exact Nat.mul_div_le G.cliqueNum d
  obtain ⟨s', hs'sub, hs'card⟩ := Finset.exists_subset_card_eq hle
  exact hcf s' ⟨hs.isClique.subset hs'sub, hs'card⟩

/-- If `T` is a finset of `t` vertices complete to a vertex set `U` and
`completeEquipartiteNum G (d + 1) < t`, then `completeEquipartiteNum (G.induce U) d < t`. -/
theorem completeEquipartiteNum_induce_lt_of_complete_to {V : Type*} [Finite V]
    {G : SimpleGraph V} {d t : ℕ} {T : Finset V} {U : Set V}
    (hT : T.card = t) (hU : ∀ v ∈ U, ∀ u ∈ T, G.Adj u v)
    (hG : completeEquipartiteNum G (d + 1) < t) :
    completeEquipartiteNum (G.induce U) d < t := by
  by_cases hd : 1 ≤ d
  · rw [completeEquipartiteNum_lt_iff hd]
    intro hsub
    rw [SimpleGraph.completeEquipartiteGraph_isContained_iff] at hsub
    obtain ⟨K⟩ := hsub
    classical
    let liftPart : Finset U ↪ Finset V :=
      ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩,
        fun _ _ h ↦ Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h⟩
    let K' : G.CompleteEquipartiteSubgraph d t :=
      { parts := K.parts.map liftPart
        card_parts := by simpa using K.card_parts
        card_mem_parts := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
          change (q.map ⟨Subtype.val, Subtype.val_injective⟩).card = t
          rw [Finset.card_map]
          exact K.card_mem_parts hq
        isCompleteBetween := by
          intro p₁ hp₁ p₂ hp₂ hne u hu v hv
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hp₁
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp hp₂
          have hqne : q₁ ≠ q₂ := fun heq ↦ hne (heq ▸ rfl)
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact K.isCompleteBetween hq₁ hq₂ hqne hu' hv' }
    have hcomp : ∀ p ∈ K'.parts, G.IsCompleteBetween p T := by
      intro p hp v hv u hu
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
      exact (hU v'.1 v'.2 u hu).symm
    have hsucc : SimpleGraph.completeEquipartiteGraph (d + 1) t ⊑ G :=
      SimpleGraph.completeEquipartiteGraph_succ_isContained_iff.mpr ⟨K', T, hT, hcomp⟩
    exact (completeEquipartiteNum_lt_iff (Nat.succ_pos d)).mp hG hsucc
  · have hd0 : d = 0 := by omega
    subst hd0
    simp only [completeEquipartiteNum_zero]
    exact lt_of_le_of_lt (Nat.zero_le _) hG

/-- If `T` is a finset of `t` vertices and `completeEquipartiteNum G (d + 1) < t`, then the
induced subgraph on the common neighbors of `T` inside `S` satisfies
`completeEquipartiteNum < t` for `d` parts. -/
theorem completeEquipartiteNum_induce_commonNeighbors_lt {V : Type*} [Finite V]
    {G : SimpleGraph V} {d t : ℕ} {T : Finset V} (S : Set V)
    (hT : T.card = t) (hG : completeEquipartiteNum G (d + 1) < t) :
    completeEquipartiteNum (G.induce {v : V | v ∈ S ∧ ∀ u ∈ T, G.Adj u v}) d < t :=
  completeEquipartiteNum_induce_lt_of_complete_to hT (fun _ hv ↦ hv.2) hG

end CompleteEquipartiteNum

/-! ### 2. Stable $(w, d)$-Cores -/

section StableCore

/-- A complete equipartite subgraph `C` of `G` with `d` parts of size `w` is a **stable
`(w, d)`-core** if every part of `C` is an independent set in `G`. -/
def IsStableCore {V : Type*} (G : SimpleGraph V) (w d : ℕ)
    (C : G.CompleteEquipartiteSubgraph d w) : Prop :=
  ∀ p ∈ C.parts, G.IsIndepSet (p : Set V)

/-- Definitional expansion of `IsStableCore`. -/
lemma isStableCore_def {V : Type*} (G : SimpleGraph V) (w d : ℕ)
    (C : G.CompleteEquipartiteSubgraph d w) :
    IsStableCore G w d C = ∀ p ∈ C.parts, G.IsIndepSet (p : Set V) := by rfl

/-- Logical characterization of `IsStableCore`. -/
@[simp, grind =]
lemma isStableCore_iff {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} :
    IsStableCore G w d C ↔ ∀ p ∈ C.parts, G.IsIndepSet (p : Set V) := by rfl

/-- Two vertices in the same part of a stable core are nonadjacent in `G`. -/
theorem IsStableCore.not_adj_of_mem_same_part {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    {p : Finset V} (hp : p ∈ C.parts) {u v : V} (hu : u ∈ p) (hv : v ∈ p) :
    ¬ G.Adj u v := fun hadj ↦ hC p hp hu hv hadj.ne hadj

/-- Two vertices in parts `p₁, p₂` of a stable core are adjacent in `G` if and only if
`p₁ ≠ p₂`. -/
theorem IsStableCore.adj_iff_parts_ne {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    {p₁ p₂ : Finset V} (hp₁ : p₁ ∈ C.parts) (hp₂ : p₂ ∈ C.parts)
    {u v : V} (hu : u ∈ p₁) (hv : v ∈ p₂) :
    G.Adj u v ↔ p₁ ≠ p₂ :=
  ⟨fun hadj heq ↦ hC.not_adj_of_mem_same_part hp₁ hu (heq ▸ hv) hadj,
   fun hne ↦ C.isCompleteBetween hp₁ hp₂ hne hu hv⟩

/-- Two vertices in distinct parts of a complete equipartite subgraph are adjacent in `G`. -/
theorem IsStableCore.adj_of_mem_parts_ne {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} {p₁ p₂ : Finset V}
    (hp₁ : p₁ ∈ C.parts) (hp₂ : p₂ ∈ C.parts) (hne : p₁ ≠ p₂)
    {u v : V} (hu : u ∈ p₁) (hv : v ∈ p₂) :
    G.Adj u v :=
  C.isCompleteBetween hp₁ hp₂ hne hu hv

/-- Whenever `2 ≤ d` and `1 ≤ w`, for any finset `p`, a stable `(w, d)`-core contains a part
`q ≠ p` that is an independent set in `G`. -/
theorem IsStableCore.exists_other_part {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    (hd : 2 ≤ d) (hw : 1 ≤ w) (p : Finset V) :
    ∃ q ∈ C.parts, q ≠ p ∧ G.IsIndepSet (q : Set V) := by
  have hcard : 1 < C.parts.card := by
    have hparts : C.parts.card = d := C.card_parts.resolve_right (by omega)
    omega
  obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne hcard p
  exact ⟨q, hq, hne, hC q hq⟩

/-- The vertex set `C.verts` of a stable `(w, d)`-core is `d`-colorable. -/
theorem IsStableCore.colorable_verts {V : Type*} {G : SimpleGraph V}
    {w d : ℕ} {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C) :
    (G.induce (C.verts : Set V)).Colorable d := by
  have hsub : (C.verts : Set V) ⊆ ⋃ p ∈ C.parts, (p : Set V) := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := C.mem_verts.mp hv
    exact Set.mem_biUnion hp hvp
  have hcol := SimpleGraph.colorable_induce_of_subset_biUnion (G := G) (c := fun _ ↦ 1) hsub
    fun p hp ↦ by
      refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {u v} hadj _ ↦ ?_⟩
      exact hC.not_adj_of_mem_same_part hp u.2 v.2 hadj
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hcol
  rcases C.card_parts with hparts | rfl
  · rwa [hparts] at hcol
  · have hempty : C.verts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨p, hp, hvp⟩ := C.mem_verts.mp hv
      have hcard := C.card_mem_parts hp
      rw [Finset.card_eq_zero.mp hcard] at hvp
      exact Finset.notMem_empty v hvp
    have : IsEmpty (C.verts : Set V) := by simp [hempty]
    exact SimpleGraph.Colorable.of_isEmpty d

end StableCore

/-! ### 3. Digraph Coloring -/

section Dicolour

/-- If every vertex of a finite digraph `D` has at most `d` distinct out-neighbors, then
`D.toSimpleGraphInclusive` is `(2 * d)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le
    {V : Type*} [Finite V] {D : Digraph V} {d : ℕ}
    (hout : ∀ v : V, {w : V | w ≠ v ∧ D.Adj v w}.ncard ≤ d) :
    D.toSimpleGraphInclusive.IsSubgraphDegenerate (2 * d) := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S hSfin hSne
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset V := hSfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
  have hsum_out : ∑ v ∈ F, (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card ≤ F.card * d := by
    calc ∑ v ∈ F, (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card
        ≤ ∑ v ∈ F, (Finset.univ.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ F))
      _ ≤ ∑ _v ∈ F, d := Finset.sum_le_sum fun v _ ↦ by
            have hset : ({w : V | w ≠ v ∧ D.Adj v w} : Set V) =
                ((Finset.univ.filter (fun w ↦ w ≠ v ∧ D.Adj v w) : Finset V) : Set V) := by
              ext w; simp
            have hcard := hout v
            rwa [hset, Set.ncard_coe_finset] at hcard
      _ = F.card * d := by simp
  have hsum_in : ∑ v ∈ F, (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v)).card =
      ∑ v ∈ F, (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_deg : ∑ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card ≤
      F.card * (2 * d) := by
    have hpt : ∀ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card ≤
        (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card +
          (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v)).card := fun v _ ↦ by
      calc (F.filter (D.toSimpleGraphInclusive.Adj v)).card
          ≤ ((F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)) ∪
              (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v))).card := by
            refine Finset.card_le_card fun w hw ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_union] at hw ⊢
            have hadj : v ≠ w ∧ (D.Adj v w ∨ D.Adj w v) :=
              (SimpleGraph.fromRel_adj D.Adj v w).mp hw.2
            rcases hadj.2 with hvw | hwv
            · exact Or.inl ⟨hw.1, hadj.1.symm, hvw⟩
            · exact Or.inr ⟨hw.1, hadj.1, hwv⟩
        _ ≤ (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card +
              (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v)).card :=
            Finset.card_union_le _ _
    calc ∑ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card
        ≤ ∑ v ∈ F, ((F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card +
              (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v)).card) := Finset.sum_le_sum hpt
      _ = (∑ v ∈ F, (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card) +
            (∑ v ∈ F, (F.filter (fun w ↦ v ≠ w ∧ D.Adj w v)).card) := Finset.sum_add_distrib
      _ = 2 * ∑ v ∈ F, (F.filter (fun w ↦ w ≠ v ∧ D.Adj v w)).card := by rw [hsum_in, two_mul]
      _ ≤ 2 * (F.card * d) := Nat.mul_le_mul_left 2 hsum_out
      _ = F.card * (2 * d) := by ring
  have hex : ∃ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card ≤ 2 * d := by
    by_contra h
    push Not at h
    have hgt : F.card * (2 * d + 1) ≤
        ∑ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card := by
      calc F.card * (2 * d + 1) = ∑ _v ∈ F, (2 * d + 1) := by simp
        _ ≤ ∑ v ∈ F, (F.filter (D.toSimpleGraphInclusive.Adj v)).card :=
          Finset.sum_le_sum fun v hv ↦ h v hv
    have hFpos : 0 < F.card := hFne.card_pos
    nlinarith
  obtain ⟨v, hvF, hcard⟩ := hex
  refine ⟨v, hSfin.mem_toFinset.mp hvF, ?_⟩
  have hset : ({w ∈ S | D.toSimpleGraphInclusive.Adj v w} : Set V) =
      ((F.filter (D.toSimpleGraphInclusive.Adj v) : Finset V) : Set V) := by
    ext w
    simp [F]
  rwa [hset, Set.ncard_coe_finset]

/-- **Digraph coloring lemma.** If every vertex of a finite digraph `D` has
at most `d` distinct out-neighbors, then `D.toSimpleGraphInclusive` is `(2 * d + 1)`-colorable. -/
theorem dicolour {V : Type*} [Finite V] {D : Digraph V} {d : ℕ}
    (hout : ∀ v : V, {w : V | w ≠ v ∧ D.Adj v w}.ncard ≤ d) :
    D.toSimpleGraphInclusive.Colorable (2 * d + 1) :=
  (isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le hout).colorable_of_finite

/-- **Partition form of **: if every vertex of a finite digraph `D` has at most
`d` distinct out-neighbors, then `V` can be partitioned into `2 * d + 1` pairwise disjoint
digraph-independent sets. -/
theorem dicolour_partition {V : Type*} [Finite V] {D : Digraph V} {d : ℕ}
    (hout : ∀ v : V, {w : V | w ≠ v ∧ D.Adj v w}.ncard ≤ d) :
    ∃ P : Fin (2 * d + 1) → Set V,
      Pairwise (fun c₁ c₂ ↦ Disjoint (P c₁) (P c₂)) ∧
      (⋃ c, P c) = Set.univ ∧
      (∀ c, ∀ u ∈ P c, ∀ v ∈ P c, u ≠ v → ¬ D.Adj u v) := by
  obtain ⟨col⟩ := dicolour hout
  refine ⟨fun c ↦ {v : V | col v = c}, ?_, ?_, ?_⟩
  · intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  · ext v
    exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ Set.mem_iUnion.mpr ⟨col v, rfl⟩⟩
  · intro c u hu v hv hne huv
    have hadj : D.toSimpleGraphInclusive.Adj u v :=
      (SimpleGraph.fromRel_adj D.Adj u v).mpr ⟨hne, Or.inl huv⟩
    exact col.valid hadj (hu.trans hv.symm)

/-- Partitioning a finite vertex set `I` into `2 * d + 1` pairwise disjoint digraph-independent
subsets whenever every vertex in `I` has at most `d` distinct out-neighbors in `I`. -/
theorem exists_indep_cover_of_digraph_outDegree_le {α : Type*}
    {I : Finset α} {D : Digraph α} {d : ℕ}
    (hout : ∀ u ∈ I, {v ∈ (I : Set α) | v ≠ u ∧ D.Adj u v}.ncard ≤ d) :
    ∃ J : Fin (2 * d + 1) → Finset α,
      (∀ c, J c ⊆ I) ∧
      Pairwise (fun c₁ c₂ ↦ Disjoint (J c₁) (J c₂)) ∧
      (∀ x ∈ I, ∃ c, x ∈ J c) ∧
      (∀ c, ∀ u ∈ J c, ∀ v ∈ J c, u ≠ v → ¬ D.Adj u v) := by
  classical
  let D' : Digraph {x // x ∈ I} := ⟨fun u v ↦ v.1 ≠ u.1 ∧ D.Adj u.1 v.1⟩
  have hout' : ∀ u : {x // x ∈ I}, {v : {x // x ∈ I} | v ≠ u ∧ D'.Adj u v}.ncard ≤ d := by
    intro u
    have hcard : ({v : {x // x ∈ I} | v ≠ u ∧ D'.Adj u v} : Set {x // x ∈ I}).ncard =
        {v ∈ (I : Set α) | v ≠ u.1 ∧ D.Adj u.1 v}.ncard := by
      have h1 : ({v : {x // x ∈ I} | v ≠ u ∧ D'.Adj u v} : Set {x // x ∈ I}) =
          ((Finset.univ.filter (fun v : {x // x ∈ I} ↦ v ≠ u ∧ D'.Adj u v) :
            Finset {x // x ∈ I}) : Set {x // x ∈ I}) := by ext v; simp
      have h2 : ({v ∈ (I : Set α) | v ≠ u.1 ∧ D.Adj u.1 v} : Set α) =
          ((I.filter (fun v ↦ v ≠ u.1 ∧ D.Adj u.1 v) : Finset α) : Set α) := by ext v; simp
      rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D'] at hv ⊢
        exact ⟨v.2, hv.2⟩
      · intro v₁ _ v₂ _ heq
        exact Subtype.ext heq
      · intro v hv
        simp only [Finset.mem_filter] at hv
        exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h ↦ hv.2.1 (congrArg Subtype.val h), hv.2⟩, rfl⟩
    rw [hcard]
    exact hout u.1 u.2
  obtain ⟨col⟩ := dicolour hout'
  refine ⟨fun c ↦ I.filter (fun x ↦ if hx : x ∈ I then col ⟨x, hx⟩ = c else False),
    fun c ↦ Finset.filter_subset _ I, ?_, ?_, ?_⟩
  · intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h₁ := Finset.mem_filter.mp hx₁
    have h₂ := Finset.mem_filter.mp hx₂
    have hc₁ : col ⟨x, h₁.1⟩ = c₁ := by simpa [h₁.1] using h₁.2
    have hc₂ : col ⟨x, h₁.1⟩ = c₂ := by simpa [h₁.1] using h₂.2
    exact hne (hc₁.symm.trans hc₂)
  · intro x hx
    exact ⟨col ⟨x, hx⟩, Finset.mem_filter.mpr ⟨hx, by simp [hx]⟩⟩
  · intro c u hu v hv hne huv
    simp only [Finset.mem_filter] at hu hv
    have hcu : col ⟨u, hu.1⟩ = c := by simpa [hu.1] using hu.2
    have hcv : col ⟨v, hv.1⟩ = c := by simpa [hv.1] using hv.2
    have hadj : D'.toSimpleGraphInclusive.Adj ⟨u, hu.1⟩ ⟨v, hv.1⟩ :=
      (SimpleGraph.fromRel_adj D'.Adj _ _).mpr
        ⟨fun heq ↦ hne (congrArg Subtype.val heq), Or.inl ⟨hne.symm, huv⟩⟩
    exact col.valid hadj (hcu.trans hcv.symm)

/-- Pigeonhole corollary of `exists_indep_cover_of_digraph_outDegree_le`: if every vertex in `I`
has at most `d` distinct out-neighbors in `I`, then `I` contains a digraph-independent subset `J`
with `I.card ≤ (2 * d + 1) * J.card`. -/
theorem exists_indep_subset_of_digraph_outDegree_le {α : Type*}
    {I : Finset α} {D : Digraph α} {d : ℕ}
    (hout : ∀ u ∈ I, {v ∈ (I : Set α) | v ≠ u ∧ D.Adj u v}.ncard ≤ d) :
    ∃ J ⊆ I, I.card ≤ (2 * d + 1) * J.card ∧
      ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ D.Adj u v := by
  classical
  obtain ⟨J, hsub, _, hcov, hind⟩ := exists_indep_cover_of_digraph_outDegree_le hout
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 * d + 1)))
    (fun c ↦ (J c).card) Finset.univ_nonempty
  refine ⟨J c₀, hsub c₀, ?_, hind c₀⟩
  have hcov' : I ⊆ Finset.univ.biUnion J := fun x hx ↦ by
    obtain ⟨c, hxc⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxc⟩
  calc I.card ≤ (Finset.univ.biUnion J).card := Finset.card_le_card hcov'
    _ ≤ ∑ c : Fin (2 * d + 1), (J c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin (2 * d + 1), (J c₀).card :=
      Finset.sum_le_sum fun c _ ↦ hc₀ c (Finset.mem_univ c)
    _ = (2 * d + 1) * (J c₀).card := by simp

end Dicolour

/-! ### 4. Chromatic and Colorability Utilities -/

section ColorableUtils

/-- Product coloring of the union (supremum) of two simple graphs. -/
theorem colorable_sup {V : Type*} {G₁ G₂ : SimpleGraph V} {c₁ c₂ : ℕ}
    (h₁ : G₁.Colorable c₁) (h₂ : G₂.Colorable c₂) :
    (G₁ ⊔ G₂).Colorable (c₁ * c₂) := by
  obtain ⟨C₁⟩ := h₁
  obtain ⟨C₂⟩ := h₂
  let C : (G₁ ⊔ G₂).Coloring (Fin c₁ × Fin c₂) :=
    SimpleGraph.Coloring.mk (fun v ↦ (C₁ v, C₂ v)) fun {u v} hadj heq ↦ by
      rcases hadj with h | h
      · exact C₁.valid h (congrArg Prod.fst heq)
      · exact C₂.valid h (congrArg Prod.snd heq)
  simpa [Fintype.card_prod] using C.colorable

/-- Contrapositive subadditivity of colorability over a finite indexed cover. -/
theorem exists_mem_not_colorable_of_biUnion {ι V : Type*} {G : SimpleGraph V}
    {S : Set V} {A : Finset ι} {t : ι → Set V} {c : ι → ℕ}
    (hS : S ⊆ ⋃ i ∈ A, t i) (hnc : ¬ (G.induce S).Colorable (∑ i ∈ A, c i)) :
    ∃ i ∈ A, ¬ (G.induce (t i)).Colorable (c i) := by
  by_contra h
  push Not at h
  exact hnc (SimpleGraph.colorable_induce_of_subset_biUnion hS h)

/-- Constant-bound specialization of `exists_mem_not_colorable_of_biUnion`. -/
theorem exists_mem_not_colorable_of_biUnion_const {ι V : Type*} {G : SimpleGraph V}
    {S : Set V} {A : Finset ι} {t : ι → Set V} {k : ℕ}
    (hS : S ⊆ ⋃ i ∈ A, t i) (hnc : ¬ (G.induce S).Colorable (A.card * k)) :
    ∃ i ∈ A, ¬ (G.induce (t i)).Colorable k := by
  apply exists_mem_not_colorable_of_biUnion (c := fun _ ↦ k) hS
  simpa [Finset.sum_const, smul_eq_mul] using hnc

/-- If an induced subgraph on a finite set `S` is not `k`-colorable, then `k < S.card`. -/
theorem card_gt_of_not_colorable {V : Type*} {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hnc : ¬ (G.induce (S : Set V)).Colorable k) :
    k < S.card := by
  by_contra hle
  push Not at hle
  exact hnc (SimpleGraph.colorable_induce_of_natCard_le
    (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact hle))

end ColorableUtils

/-! ### 5. Induced Embeddings of the Universal Radius-Two Tree $H_s$ -/

section RadiusTwoTreeWitness

/-- General witness criterion (valid for all `s : ℕ`) showing that `SimpleGraph.radiusTwoTree s s`
embeds as an induced subgraph of `G`, given a root `r`, layer-1 vertices `a`, and layer-2 leaves
`b` distinct from `r`. -/
theorem radiusTwoTree_isIndContained_of_witness_of_ne_root {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (r : V) (a : Fin s → V) (b : Fin s → Fin s → V)
    (ha_adj : ∀ i, G.Adj r (a i))
    (ha_indep : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j))
    (hb_ne_r : ∀ i k, b i k ≠ r)
    (hb_not_adj_r : ∀ i k, ¬ G.Adj r (b i k))
    (hab_adj : ∀ i j k, G.Adj (a i) (b j k) ↔ i = j)
    (hb_inj : ∀ i, Function.Injective (b i))
    (hb_indep : ∀ i j k₁ k₂, ¬ G.Adj (b i k₁) (b j k₂)) :
    SimpleGraph.radiusTwoTree s s ⊴ G := by
  let φ : Option (Fin s × Option (Fin s)) → V
    | none => r
    | some (i, none) => a i
    | some (i, some k) => b i k
  have ha_inj : Function.Injective a := fun i j heq ↦ by
    have h1 : G.Adj (a i) (b i i) := (hab_adj i i i).mpr rfl
    rw [heq] at h1
    exact ((hab_adj j i i).mp h1).symm
  have hφ_inj : Function.Injective φ := by
    rintro (_ | ⟨i₁, _ | k₁⟩) (_ | ⟨i₂, _ | k₂⟩) heq
    · rfl
    · exact ((ha_adj i₂).ne heq).elim
    · exact (hb_ne_r i₂ k₂ heq.symm).elim
    · exact ((ha_adj i₁).ne heq.symm).elim
    · exact congrArg (fun i ↦ some (i, none)) (ha_inj heq)
    · exfalso
      have h1 : G.Adj r (a i₁) := ha_adj i₁
      rw [show a i₁ = b i₂ k₂ from heq] at h1
      exact hb_not_adj_r i₂ k₂ h1
    · exact (hb_ne_r i₁ k₁ heq).elim
    · exfalso
      have h1 : G.Adj r (a i₂) := ha_adj i₂
      rw [show a i₂ = b i₁ k₁ from heq.symm] at h1
      exact hb_not_adj_r i₁ k₁ h1
    · have hi : i₁ = i₂ := by
        have h1 : G.Adj (a i₁) (b i₁ k₁) := (hab_adj i₁ i₁ k₁).mpr rfl
        rw [show b i₁ k₁ = b i₂ k₂ from heq] at h1
        exact (hab_adj i₁ i₂ k₂).mp h1
      subst hi
      exact congrArg (fun k ↦ some (i₁, some k)) (hb_inj i₁ heq)
  refine ⟨⟨⟨φ, hφ_inj⟩, fun {u v} ↦ ?_⟩⟩
  rcases u with _ | ⟨i₁, _ | k₁⟩ <;> rcases v with _ | ⟨i₂, _ | k₂⟩
  · simp [φ]
  · simp [φ, ha_adj i₂]
  · simp [φ, hb_not_adj_r i₂ k₂]
  · simp [φ, (ha_adj i₁).symm]
  · simp only [φ, SimpleGraph.radiusTwoTree_adj_some_iff, SimpleGraph.starForest_adj,
      SimpleGraph.irrefl, and_false, iff_false]
    intro hadj
    exact ha_indep i₁ i₂ (fun heq ↦ hadj.ne (congrArg a heq)) hadj
  · simp [φ, hab_adj i₁ i₂ k₂]
  · simp [φ, SimpleGraph.adj_comm, hb_not_adj_r i₁ k₁]
  · simp [φ, SimpleGraph.adj_comm, hab_adj i₂ i₁ k₁, eq_comm]
  · simp [φ, hb_indep i₁ i₂ k₁ k₂]

/-- Witness criterion for `2 ≤ s`: given a root `r`, layer-1 neighbors `a`, and layer-2 leaves `b`
satisfying the adjacency and independence relations of $H_s$, we obtain
`SimpleGraph.radiusTwoTree s s ⊴ G`. (Both `b i k ≠ r` and injectivity of `a` follow
automatically from `2 ≤ s` and `hab_adj`.) -/
theorem radiusTwoTree_isIndContained_of_witness {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hs : 2 ≤ s) (r : V) (a : Fin s → V) (b : Fin s → Fin s → V)
    (ha_adj : ∀ i, G.Adj r (a i))
    (ha_indep : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j))
    (hb_not_adj_r : ∀ i k, ¬ G.Adj r (b i k))
    (hab_adj : ∀ i j k, G.Adj (a i) (b j k) ↔ i = j)
    (hb_inj : ∀ i, Function.Injective (b i))
    (hb_indep : ∀ i j k₁ k₂, ¬ G.Adj (b i k₁) (b j k₂)) :
    SimpleGraph.radiusTwoTree s s ⊴ G := by
  have hb_ne_r : ∀ i k, b i k ≠ r := by
    intro j k heq
    have hcard : 1 < (Finset.univ : Finset (Fin s)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, hij⟩ := Finset.exists_mem_ne hcard j
    have hadj : G.Adj (a i) (b j k) := by
      rw [heq]
      exact (ha_adj i).symm
    exact hij ((hab_adj i j k).mp hadj)
  exact radiusTwoTree_isIndContained_of_witness_of_ne_root r a b
    ha_adj ha_indep hb_ne_r hb_not_adj_r hab_adj hb_inj hb_indep

end RadiusTwoTreeWitness

/-! ### 6. Inductive Hypothesis A -/

section HypothesisA

/-- Every polynomial with nonnegative integer coefficients (`Polynomial ℕ`) is monotone on `ℕ`. -/
theorem polynomial_eval_mono (f : Polynomial ℕ) : Monotone (fun t ↦ f.eval t) := by
  intro x y hxy
  dsimp only
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun e _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy e)

/-- **Hypothesis A** for parameters `s, d ≥ 2` and an increasing integral
polynomial `f : Polynomial ℤ`: every finite induced-$H_s$-free graph `G` (where
$H_s = \mathrm{radiusTwoTree}\ s\ s$) satisfies $\chi(G) \le f(\tau_d(G))$, and $t \le f(t)$
for every $t \ge 1$. -/
structure HypothesisA (s d : ℕ) (f : Polynomial ℤ) : Prop where
  /-- Lower bound `2 ≤ s` on the branching parameter of $H_s$. -/
  hs : 2 ≤ s
  /-- Lower bound `2 ≤ d` on the number of parts in the inductive hypothesis. -/
  hd : 2 ≤ d
  /-- Polynomial $\chi$-binding hypothesis $\chi(G) \le f(\tau_d(G))$ for finite $H_s$-free
  graphs. -/
  chi_bound : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) →
      (G.chromaticNumber.toNat : ℤ) ≤ f.eval (completeEquipartiteNum G d : ℤ)
  /-- Linear lower bound $t \le f(t)$ for all $t \ge 1$. -/
  le_eval : ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ f.eval (t : ℤ)
  /-- Monotonicity of `f` on `ℕ`: `f(x) ≤ f(y)` for all `0 ≤ x ≤ y`. -/
  eval_mono : Monotone (fun t : ℕ ↦ f.eval (t : ℤ))

/-- Under `HypothesisA`, `f.eval (n : ℤ)` is nonnegative for every `n : ℕ`. -/
theorem HypothesisA.eval_nonneg {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) (n : ℕ) :
    0 ≤ f.eval (n : ℤ) := by
  have hd := hA.hd
  have hfree : (⊥ : SimpleGraph Empty).IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) :=
    fun ⟨emb⟩ ↦ (emb none).elim
  have h0 : (0 : ℤ) ≤ f.eval (completeEquipartiteNum (⊥ : SimpleGraph Empty) d : ℤ) :=
    le_trans (Int.natCast_nonneg _) (hA.chi_bound Empty ⊥ hfree)
  have htau : completeEquipartiteNum (⊥ : SimpleGraph Empty) d = 0 := by
    by_contra hne
    have h1 : 1 ≤ completeEquipartiteNum (⊥ : SimpleGraph Empty) d := by omega
    have hsub := completeEquipartiteGraph_isContained_of_le_completeEquipartiteNum
      (by omega : 1 ≤ d) h1
    obtain ⟨emb⟩ := hsub
    exact (emb (⟨0, by omega⟩, ⟨0, by omega⟩)).elim
  rw [htau] at h0
  exact h0.trans (hA.eval_mono (Nat.zero_le n))

/-- The natural-number evaluation `n ↦ (f.eval n).toNat` of `f` under `HypothesisA` (exact with
no truncation, since `HypothesisA.eval_nonneg` shows `0 ≤ f.eval n`). -/
noncomputable def HypothesisA.bound {s d : ℕ} {f : Polynomial ℤ} (_hA : HypothesisA s d f)
    (n : ℕ) : ℕ :=
  (f.eval (n : ℤ)).toNat

/-- Definitional expansion of `HypothesisA.bound`. -/
lemma HypothesisA.bound_def {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) (n : ℕ) :
    hA.bound n = (f.eval (n : ℤ)).toNat := by rfl

/-- Exact integer coercion of `HypothesisA.bound`. -/
@[simp]
lemma HypothesisA.coe_bound {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) (n : ℕ) :
    (hA.bound n : ℤ) = f.eval (n : ℤ) :=
  Int.toNat_of_nonneg (hA.eval_nonneg n)

/-- Monotonicity of `HypothesisA.bound` on `ℕ`. -/
theorem HypothesisA.bound_mono {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) :
    Monotone hA.bound := fun _ _ hxy ↦ by
  have h : f.eval _ ≤ f.eval _ := hA.eval_mono hxy
  rw [← hA.coe_bound, ← hA.coe_bound] at h
  exact Int.ofNat_le.mp h

/-- Linear lower bound `t ≤ hA.bound t` for all `1 ≤ t`. -/
theorem HypothesisA.le_bound {s d : ℕ} {f : Polynomial ℤ} (hA : HypothesisA s d f) {t : ℕ}
    (ht : 1 ≤ t) : t ≤ hA.bound t := by
  have h := hA.le_eval t ht
  rw [← hA.coe_bound] at h
  exact Int.ofNat_le.mp h

private lemma chromaticNumber_eq_coe_toNat_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) := by
  have : Fintype V := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V))
      (SimpleGraph.chromaticNumber_le_iff_colorable.mpr G.colorable_of_fintype)
  exact (ENat.natCast_toNat hne).symm

/-- Universe-polymorphic chromatic-number bound from `HypothesisA`. -/
theorem HypothesisA.chromaticNumber_le {V : Type*} [Finite V] {s d : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f) {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s)) :
    G.chromaticNumber ≤ (hA.bound (completeEquipartiteNum G d) : ℕ∞) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := SimpleGraph.Iso.comap e.symm G
  have hbound := hA.chi_bound (Fin (Nat.card V)) (G.comap e.symm)
    ((iso.isInducedSubgraphFree_iff_left _).mpr hG)
  rw [SimpleGraph.chromaticNumber_congr iso, completeEquipartiteNum_congr iso,
    ← hA.coe_bound] at hbound
  have hnat : G.chromaticNumber.toNat ≤ hA.bound (completeEquipartiteNum G d) :=
    Int.ofNat_le.mp hbound
  rw [chromaticNumber_eq_coe_toNat_of_finite G]
  exact Nat.cast_le.mpr hnat

/-- Universe-polymorphic colorability bound from `HypothesisA`. -/
theorem HypothesisA.colorable {V : Type*} [Finite V] {s d : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f) {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s)) :
    G.Colorable (hA.bound (completeEquipartiteNum G d)) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mp (hA.chromaticNumber_le hG)

/-- Under `HypothesisA`, every induced subgraph `G.induce S` of a finite $H_s$-free graph `G`
is `hA.bound (completeEquipartiteNum (G.induce S) d)`-colorable. -/
theorem HypothesisA.colorable_induce {V : Type*} [Finite V] {s d : ℕ} {f : Polynomial ℤ}
    (hA : HypothesisA s d f) {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s)) (S : Set V) :
    (G.induce S).Colorable (hA.bound (completeEquipartiteNum (G.induce S) d)) :=
  hA.colorable (hG.induce S)

/-- Under `HypothesisA`, if an induced subgraph `G.induce S` of a finite $H_s$-free graph `G`
satisfies `completeEquipartiteNum (G.induce S) d ≤ t`, then `G.induce S` is
`(hA.bound t)`-colorable. -/
theorem HypothesisA.colorable_induce_of_le {V : Type*} [Finite V] {s d t : ℕ}
    {f : Polynomial ℤ} (hA : HypothesisA s d f) {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s)) {S : Set V}
    (hle : completeEquipartiteNum (G.induce S) d ≤ t) :
    (G.induce S).Colorable (hA.bound t) :=
  (hA.colorable_induce hG S).mono (hA.bound_mono hle)

/-- Under `HypothesisA`, if an induced subgraph `G.induce S` of a finite $H_s$-free graph `G`
satisfies `completeEquipartiteNum (G.induce S) d < t`, then `G.induce S` is
`(hA.bound t)`-colorable. -/
theorem HypothesisA.colorable_induce_of_lt {V : Type*} [Finite V] {s d t : ℕ}
    {f : Polynomial ℤ} (hA : HypothesisA s d f) {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s)) {S : Set V}
    (hlt : completeEquipartiteNum (G.induce S) d < t) :
    (G.induce S).Colorable (hA.bound t) :=
  hA.colorable_induce_of_le hG hlt.le

private lemma eval_map_natCast_int (f : Polynomial ℕ) (n : ℕ) :
    (f.map (Nat.castRingHom ℤ)).eval (n : ℤ) = ((f.eval n : ℕ) : ℤ) := by
  change (f.map (Nat.castRingHom ℤ)).eval ((Nat.castRingHom ℤ) n) = (Nat.castRingHom ℤ) (f.eval n)
  exact Polynomial.eval_map_apply (Nat.castRingHom ℤ) n

/-- Constructing `HypothesisA` from a nonnegative-coefficient polynomial `f : Polynomial ℕ`. -/
theorem HypothesisA.of_nat_poly {s d : ℕ} {f : Polynomial ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d)
    (hchi : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) →
        G.chromaticNumber ≤ ((f.eval (completeEquipartiteNum G d) : ℕ) : ℕ∞))
    (hle : ∀ t : ℕ, 1 ≤ t → t ≤ f.eval t) :
    HypothesisA s d (f.map (Nat.castRingHom ℤ)) where
  hs := hs
  hd := hd
  chi_bound := fun V _ G hG ↦ by
    have h1 := hchi V G hG
    rw [chromaticNumber_eq_coe_toNat_of_finite G, Nat.cast_le] at h1
    rw [eval_map_natCast_int]
    exact Int.ofNat_le.mpr h1
  le_eval := fun t ht ↦ by
    rw [eval_map_natCast_int]
    exact Int.ofNat_le.mpr (hle t ht)
  eval_mono := fun x y hxy ↦ by
    dsimp only
    rw [eval_map_natCast_int, eval_map_natCast_int]
    exact Int.ofNat_le.mpr (polynomial_eval_mono f hxy)

end HypothesisA

end Papers.arxiv_2202_05557
