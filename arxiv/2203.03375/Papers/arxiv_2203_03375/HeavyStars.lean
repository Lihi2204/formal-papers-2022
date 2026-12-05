module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2203_03375.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy $(s+1)$-Stars and Dependent Random Choice for $F_{r,s}^t$ and $T_{r,s,s'}^t$

Formalizes the heavy-star hypergraph Turán argument and bipartite dependent random choice lemma
from Sections 2 and 3 of David Conlon and Oliver Janzer, *Rational Exponents Near Two*
(`arXiv:2203.03375`, *Advances in Combinatorics* 2022:9):

1. **Hypergraph lifting for $T_{r,s,s'}^t$ and $F_{r,s}^t$**:
   `exists_heavy_stars_in_subset_le_of_not_exists_center_mem`,
   `exists_heavy_stars_in_subset_le`, and `exists_heavy_stars_in_subset_fPower_le`.
2. **Star-counting identities and heavy-star proportion bound**:
   `card_heavyStars_eq_sum`, `card_stars_eq_sum`, `card_heavyStars_add_card_lightStars`,
   `exists_heavy_stars_le`, `exists_heavy_stars_bipartite_le`,
   `exists_heavy_stars_fPower_le`, and `exists_sum_heavy_stars_fPower_le`.
3. **Bipartite dependent random choice via heavy stars**:
   `exists_fPower_of_bipartite_heavy_degree` (producing a copy of $F_{r,s}^t$ whose $t$ centers
   all lie in `X`) and `isContained_fPower_of_bipartite_heavy_degree`.

## Source correspondence

Corresponds to `aic_oliver.tex`:
- Section 2:
  `exists_heavy_stars_fPower_le`, `exists_sum_heavy_stars_fPower_le`,
  `exists_fPower_of_bipartite_heavy_degree`, `isContained_fPower_of_bipartite_heavy_degree`.
- Section 3 (`\section{Concluding remarks}`):
  `exists_heavy_stars_in_subset_le`, `exists_heavy_stars_le`,
  `exists_heavy_stars_bipartite_le`, and the `X`-centered conclusion of
  `exists_fPower_of_bipartite_heavy_degree`.
-/

public section

namespace Papers.arxiv_2203_03375

open Finset SimpleGraph

/-! ### 1. Hypergraph Lifting and Heavy-Star Bound on a Subset -/

private lemma card_rootedPowerVertex_treeRootSet (r s s' t : ℕ) :
    Fintype.card (RootedPowerVertex (treeRootSet r s s') t) = t + r * s + s' + t * r := by
  have h1 : Fintype.card {x : TreeRootedVertex r s s' // x ∈ treeRootSet r s s'} =
      r * s + s' := by
    rw [Fintype.card_coe, card_treeRootSet]
  have h2 : Fintype.card {x : TreeRootedVertex r s s' // x ∉ treeRootSet r s s'} = r + 1 := by
    have hsdiff :
        Finset.univ.filter (fun x : TreeRootedVertex r s s' ↦ x ∉ treeRootSet r s s') =
          Finset.univ \ treeRootSet r s s' := by
      ext x
      simp
    rw [Fintype.card_subtype, hsdiff, card_univ_sdiff_treeRootSet]
  rw [Fintype.card_sum, Fintype.card_prod, h1, h2, Fintype.card_fin]
  ring

private def heavyStarHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (U : Finset V) :
    TauCeti.UniformHypergraph (s + 1) U where
  edges :=
    (Finset.univ : Finset U).powersetCard (s + 1) |>.filter fun S ↦
      M ≤ #(commonNeighbors G (S.map (Function.Embedding.subtype (· ∈ U))))
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma mem_heavyStarHypergraph_edges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s M : ℕ} {U : Finset V} {e : Finset U} :
    e ∈ (heavyStarHypergraph G s M U).edges ↔
      #e = s + 1 ∧
        M ≤ #(commonNeighbors G (e.map (Function.Embedding.subtype (· ∈ U)))) := by
  simp [heavyStarHypergraph, Finset.mem_powersetCard, Finset.subset_iff]

private lemma card_heavyStarHypergraph_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (U : Finset V) :
    #(heavyStarHypergraph G s M U).edges =
      #((U.powersetCard (s + 1)).filter fun S ↦ M ≤ #(commonNeighbors G S)) := by
  refine Finset.card_bij
    (fun e _ ↦ e.map (Function.Embedding.subtype (· ∈ U))) ?_ ?_ ?_
  · intro e he
    rw [mem_heavyStarHypergraph_edges_iff] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, he.2⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · rw [Finset.card_map]
      exact he.1
  · intro e₁ _ e₂ _ h
    exact Finset.map_injective (Function.Embedding.subtype (· ∈ U)) h
  · intro S hS
    obtain ⟨hSp, hSM⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hSp
    refine ⟨S.subtype (· ∈ U), ?_, Finset.subtype_map_of_mem hSU⟩
    rw [mem_heavyStarHypergraph_edges_iff, Finset.subtype_map_of_mem hSU]
    refine ⟨?_, hSM⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem hSU]
    exact hScard

private theorem exists_tCopy_of_completeMultipartite_embeds
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s t s' : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {w : Fin s' → V} (hw : Function.Injective w)
    {U : Finset V} (hU : U ⊆ commonNeighbors G (Finset.univ.image w))
    (hemb :
      (TauCeti.UniformHypergraph.completeMultipartite
        (Fin.cons t (fun _ : Fin s ↦ r))).Embeds
          (heavyStarHypergraph G s (Fintype.card (RootedPowerVertex (treeRootSet r s s') t)) U)) :
    ∃ φ : (tPower r s s' t).Copy G,
      (∀ k : Fin t, φ (.inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∈ U) ∧
      (∀ (i : Fin r) (j : Fin s), φ (.inl ⟨.leaf i j, mem_treeRootSet_leaf i j⟩) ∈ U) ∧
      (∀ m : Fin s', φ (.inl ⟨.extra m, mem_treeRootSet_extra m⟩) = w m) := by
  let _ := hr
  let _ := hs
  let _ := ht
  let M := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
  let partSz : Fin (s + 1) → ℕ := Fin.cons t (fun _ : Fin s ↦ r)
  obtain ⟨f, hf_inj, hf_edges⟩ :=
    (TauCeti.UniformHypergraph.embeds_completeMultipartite_iff partSz
      (heavyStarHypergraph G s M U)).mp hemb
  let partZero (k : Fin t) : Σ a : Fin (s + 1), Fin (partSz a) :=
    ⟨0, Fin.cast (by simp [partSz]) k⟩
  let partSucc (j : Fin s) (i : Fin r) : Σ a : Fin (s + 1), Fin (partSz a) :=
    ⟨Fin.succ j, Fin.cast (by simp [partSz]) i⟩
  have hpartZero_inj : Function.Injective partZero := by
    intro k₁ k₂ h
    have h1 := Sigma.mk.inj_iff.mp h
    exact Fin.cast_injective _ (eq_of_heq h1.2)
  have hpartSucc_inj : ∀ {j₁ j₂ i₁ i₂},
      partSucc j₁ i₁ = partSucc j₂ i₂ → j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ h
    have h1 := Sigma.mk.inj_iff.mp h
    have hj : j₁ = j₂ := Fin.succ_injective _ h1.1
    subst hj
    exact ⟨rfl, Fin.cast_injective _ (eq_of_heq h1.2)⟩
  have hpartZero_ne_partSucc : ∀ (k : Fin t) (j : Fin s) (i : Fin r),
      partZero k ≠ partSucc j i := by
    intro k j i h
    have h0 := (Sigma.mk.inj_iff.mp h).1
    exact Fin.succ_ne_zero j h0.symm
  let yV (k : Fin t) : V := (f (partZero k)).1
  let leafV (i : Fin r) (j : Fin s) : V := (f (partSucc j i)).1
  let N (k : Fin t) (i : Fin r) : Finset V :=
    commonNeighbors G
      ((Finset.univ.image fun a : Fin (s + 1) ↦
          f ⟨a, Fin.cases (partZero k).2 (fun j ↦ (partSucc j i).2) a⟩).map
        (Function.Embedding.subtype (· ∈ U)))
  have hN_card : ∀ k i, M ≤ #(N k i) := by
    intro k i
    have hedge := hf_edges (Fin.cases (partZero k).2 (fun j ↦ (partSucc j i).2))
    exact (mem_heavyStarHypergraph_edges_iff.mp hedge).2
  have hN_adj_y : ∀ k i z, z ∈ N k i → G.Adj z (yV k) := by
    intro k i z hz
    refine ((mem_commonNeighbors_iff G).mp hz) (yV k) ?_
    refine Finset.mem_map.mpr ⟨f (partZero k), ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hN_adj_leaf : ∀ k i z, z ∈ N k i → ∀ j : Fin s, G.Adj z (leafV i j) := by
    intro k i z hz j
    refine ((mem_commonNeighbors_iff G).mp hz) (leafV i j) ?_
    refine Finset.mem_map.mpr ⟨f (partSucc j i), ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨Fin.succ j, Finset.mem_univ _, rfl⟩
  let A : Finset V :=
    Finset.univ.image yV ∪
      ((Finset.univ : Finset (Fin r × Fin s)).image fun p ↦ leafV p.1 p.2) ∪
      Finset.univ.image w
  have hA_card : #A ≤ t + r * s + s' := by
    have h1 : #(Finset.univ.image yV) ≤ t := Finset.card_image_le.trans (by simp)
    have h2 : #((Finset.univ : Finset (Fin r × Fin s)).image fun p ↦ leafV p.1 p.2) ≤ r * s :=
      Finset.card_image_le.trans (by simp)
    have h3 : #(Finset.univ.image w) ≤ s' := Finset.card_image_le.trans (by simp)
    have hu1 := Finset.card_union_le
      (Finset.univ.image yV ∪
        (Finset.univ : Finset (Fin r × Fin s)).image fun p ↦ leafV p.1 p.2)
      (Finset.univ.image w)
    have hu2 := Finset.card_union_le
      (Finset.univ.image yV)
      ((Finset.univ : Finset (Fin r × Fin s)).image fun p ↦ leafV p.1 p.2)
    dsimp only [A]
    omega
  let idx : Fin t × Fin r ≃ Fin (t * r) := finProdFinEquiv
  have hgreedy :
      ∀ n : ℕ, ∀ hn : n ≤ t * r,
        ∃ z : Fin n → V,
          Function.Injective z ∧
          ∀ m : Fin n,
            z m ∈ N (idx.symm ⟨m.1, lt_of_lt_of_le m.2 hn⟩).1
              (idx.symm ⟨m.1, lt_of_lt_of_le m.2 hn⟩).2 ∧
            z m ∉ A := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, hz_inj, hz_prop⟩ := ih (Nat.le_of_succ_le hn)
      let B : Finset V := A ∪ Finset.univ.image z
      have hB_card : #B < M := by
        have hB_le : #B ≤ #A + #(Finset.univ.image z) := Finset.card_union_le _ _
        have hz_card : #(Finset.univ.image z) ≤ n := Finset.card_image_le.trans (by simp)
        have hM_eq : M = t + r * s + s' + t * r := card_rootedPowerVertex_treeRootSet r s s' t
        omega
      let ki := idx.symm ⟨n, hn⟩
      obtain ⟨v, hvN, hvB⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hB_card (hN_card ki.1 ki.2))
      have hvA : v ∉ A := fun h ↦ hvB (Finset.mem_union_left _ h)
      have hvz : ∀ m : Fin n, v ≠ z m := fun m hm ↦
        hvB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm.symm⟩))
      let z' : Fin (n + 1) → V := fun m ↦ if h : m.1 < n then z ⟨m.1, h⟩ else v
      refine ⟨z', ?_, ?_⟩
      · intro m₁ m₂ h
        by_cases h1 : m₁.1 < n <;> by_cases h2 : m₂.1 < n <;>
          simp only [z', h1, h2, ↓reduceDIte] at h
        · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hz_inj h))
        · exact False.elim (hvz ⟨m₁.1, h1⟩ h.symm)
        · exact False.elim (hvz ⟨m₂.1, h2⟩ h)
        · exact Fin.ext (by omega)
      · intro m
        by_cases hm : m.1 < n
        · simp only [z', hm, ↓reduceDIte]
          exact hz_prop ⟨m.1, hm⟩
        · simp only [z', hm, ↓reduceDIte]
          have hmn : m.1 = n := by omega
          have hidx_eq : (⟨m.1, lt_of_lt_of_le m.2 hn⟩ : Fin (t * r)) = ⟨n, hn⟩ :=
            Fin.ext hmn
          rw [hidx_eq]
          exact ⟨hvN, hvA⟩
  obtain ⟨z0, hz0_inj, hz0_prop⟩ := hgreedy (t * r) le_rfl
  let zFinal (k : Fin t) (i : Fin r) : V := z0 (idx (k, i))
  have hzFinal_inj : ∀ k₁ k₂ i₁ i₂, zFinal k₁ i₁ = zFinal k₂ i₂ → k₁ = k₂ ∧ i₁ = i₂ :=
    fun k₁ k₂ i₁ i₂ h ↦ Prod.mk.inj (idx.injective (hz0_inj h))
  have hzFinal_N : ∀ k i, zFinal k i ∈ N k i := by
    intro k i
    have hp := (hz0_prop (idx (k, i))).1
    have hidx_eq : idx.symm ⟨(idx (k, i)).1, (idx (k, i)).2⟩ = (k, i) := by simp
    rwa [hidx_eq] at hp
  have hzFinal_notA : ∀ k i, zFinal k i ∉ A := fun k i ↦ (hz0_prop (idx (k, i))).2
  let toV : RootedPowerVertex (treeRootSet r s s') t → V
    | .inl ⟨.leaf i j, _⟩ => leafV i j
    | .inl ⟨.extra m, _⟩ => w m
    | .inl ⟨.center, h⟩ => absurd h mem_treeRootSet_center
    | .inl ⟨.mid i, h⟩ => absurd h (mem_treeRootSet_mid i)
    | .inr (k, ⟨.center, _⟩) => yV k
    | .inr (k, ⟨.mid i, _⟩) => zFinal k i
    | .inr (_, ⟨.leaf i j, h⟩) => absurd (mem_treeRootSet_leaf i j) h
    | .inr (_, ⟨.extra m, h⟩) => absurd (mem_treeRootSet_extra m) h
  have hw_ne_U : ∀ m (u : U), w m ≠ u.1 := by
    intro m u hu
    have hadj : G.Adj u.1 (w m) :=
      ((mem_commonNeighbors_iff G).mp (hU u.2)) (w m)
        (Finset.mem_image_of_mem w (Finset.mem_univ m))
    exact G.ne_of_adj hadj hu.symm
  have htoV_inj : Function.Injective toV := by
    have hy_inA : ∀ k, yV k ∈ A := fun k ↦
      Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hleaf_inA : ∀ i j, leafV i j ∈ A := fun i j ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    have hw_inA : ∀ m, w m ∈ A := fun m ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    intro x₁ x₂ h
    rcases x₁ with ⟨u₁, hu₁⟩ | ⟨k₁, ⟨u₁, hu₁⟩⟩ <;>
      rcases x₂ with ⟨u₂, hu₂⟩ | ⟨k₂, ⟨u₂, hu₂⟩⟩ <;>
      cases u₁ <;> cases u₂ <;>
      simp only [mem_treeRootSet_center, mem_treeRootSet_mid, mem_treeRootSet_leaf,
        mem_treeRootSet_extra, not_true_eq_false, not_false_eq_true] at hu₁ hu₂ <;>
      dsimp only [toV] at h
    · obtain ⟨rfl, rfl⟩ := hpartSucc_inj (hf_inj (Subtype.ext h)); rfl
    · exact False.elim (hw_ne_U _ _ h.symm)
    · exact False.elim (hw_ne_U _ _ h)
    · obtain rfl := hw h; rfl
    · exact False.elim ((hpartZero_ne_partSucc k₂ _ _).symm (hf_inj (Subtype.ext h)))
    · exact False.elim (hzFinal_notA k₂ _ (h ▸ hleaf_inA _ _))
    · exact False.elim (hw_ne_U _ _ h)
    · exact False.elim (hzFinal_notA k₂ _ (h ▸ hw_inA _))
    · exact False.elim (hpartZero_ne_partSucc k₁ _ _ (hf_inj (Subtype.ext h)))
    · exact False.elim (hw_ne_U _ _ h.symm)
    · exact False.elim (hzFinal_notA k₁ _ (h.symm ▸ hleaf_inA _ _))
    · exact False.elim (hzFinal_notA k₁ _ (h.symm ▸ hw_inA _))
    · obtain rfl := hpartZero_inj (hf_inj (Subtype.ext h)); rfl
    · exact False.elim (hzFinal_notA k₂ _ (h ▸ hy_inA k₁))
    · exact False.elim (hzFinal_notA k₁ _ (h.symm ▸ hy_inA k₂))
    · obtain ⟨rfl, rfl⟩ := hzFinal_inj k₁ k₂ _ _ h; rfl
  have htoV_hom : ∀ {x₁ x₂}, (tPower r s s' t).Adj x₁ x₂ → G.Adj (toV x₁) (toV x₂) := by
    intro x₁ x₂ hadj
    rcases x₁ with ⟨u₁, hu₁⟩ | ⟨k₁, ⟨u₁, hu₁⟩⟩ <;>
      rcases x₂ with ⟨u₂, hu₂⟩ | ⟨k₂, ⟨u₂, hu₂⟩⟩
    · rw [rootedPower_adj_inl_inl] at hadj
      cases u₁ <;> cases u₂ <;> simp at hu₁ hu₂ <;> exact False.elim hadj
    · rw [rootedPower_adj_inl_inr] at hadj
      cases u₁ <;> cases u₂ <;>
        simp only [mem_treeRootSet_center, mem_treeRootSet_mid, mem_treeRootSet_leaf,
          mem_treeRootSet_extra, not_true_eq_false, not_false_eq_true] at hu₁ hu₂
      · exact False.elim hadj
      · change _ = _ at hadj; subst hadj
        exact (hN_adj_leaf k₂ _ (zFinal k₂ _) (hzFinal_N k₂ _) _).symm
      · exact ((mem_commonNeighbors_iff G).mp (hU (f (partZero k₂)).2)) (w _)
          (Finset.mem_image_of_mem w (Finset.mem_univ _)) |>.symm
      · exact False.elim hadj
    · rw [rootedPower_adj_inr_inl] at hadj
      cases u₁ <;> cases u₂ <;>
        simp only [mem_treeRootSet_center, mem_treeRootSet_mid, mem_treeRootSet_leaf,
          mem_treeRootSet_extra, not_true_eq_false, not_false_eq_true] at hu₁ hu₂
      · exact False.elim hadj
      · exact ((mem_commonNeighbors_iff G).mp (hU (f (partZero k₁)).2)) (w _)
          (Finset.mem_image_of_mem w (Finset.mem_univ _))
      · change _ = _ at hadj; subst hadj
        exact hN_adj_leaf k₁ _ (zFinal k₁ _) (hzFinal_N k₁ _) _
      · exact False.elim hadj
    · rw [rootedPower_adj_inr_inr] at hadj
      obtain ⟨rfl, hadj⟩ := hadj
      cases u₁ <;> cases u₂ <;>
        simp only [mem_treeRootSet_center, mem_treeRootSet_mid, mem_treeRootSet_leaf,
          mem_treeRootSet_extra, not_true_eq_false, not_false_eq_true] at hu₁ hu₂
      · exact False.elim hadj
      · exact (hN_adj_y k₁ _ (zFinal k₁ _) (hzFinal_N k₁ _)).symm
      · exact hN_adj_y k₁ _ (zFinal k₁ _) (hzFinal_N k₁ _)
      · exact False.elim hadj
  exact ⟨⟨⟨toV, @htoV_hom⟩, htoV_inj⟩,
    fun k ↦ (f (partZero k)).2, fun i j ↦ (f (partSucc j i)).2, fun _ ↦ rfl⟩

private lemma pow_le_factorial_mul_choose {m k : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hkm : k ≤ m)
    (hy : y + (k : ℝ) ≤ (m : ℝ) + 1) :
    y ^ k ≤ (Nat.factorial k : ℝ) * (m.choose k : ℝ) := by
  have hprod_real :
      (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ)) =
        (Nat.factorial k : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast
      ((Nat.descFactorial_eq_prod_range m k).symm.trans
        (Nat.descFactorial_eq_factorial_mul_choose m k))
  rw [← hprod_real]
  calc
    y ^ k = ∏ _i ∈ Finset.range k, y := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hy0) fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have him : i ≤ m := by omega
      rw [Nat.cast_sub him]
      have hir : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
      linarith

/-- Hypergraph Turán bound on the number of heavy `(s + 1)`-stars inside a subset `U` of the
common neighborhood of `s'` vertices when no copy of $T_{r,s,s'}^t$ has all `t` centers in `U`. -/
theorem exists_heavy_stars_in_subset_le_of_not_exists_center_mem
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w : Fin s' → V), Function.Injective w →
        ∀ U : Finset V,
          U ⊆ commonNeighbors G (Finset.univ.image w) →
          (¬ ∃ φ : (tPower r s s' t).Copy G,
            ∀ k : Fin t, φ (.inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∈ U) →
          C ≤ (#U : ℝ) →
          (#((U.powersetCard (s + 1)).filter fun S ↦
              Fintype.card (RootedPowerVertex (treeRootSet r s s') t) ≤
                #(commonNeighbors G S)) : ℝ) ≤
            ε * ((#U).choose (s + 1) : ℝ) := by
  let partSz : Fin (s + 1) → ℕ := Fin.cons t (fun _ : Fin s ↦ r)
  have hpart_pos : ∀ i : Fin (s + 1), 0 < partSz i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [partSz, Fin.cons_zero]; omega
    · intro j; simp only [partSz, Fin.cons_succ]; omega
  obtain ⟨C_tur, hC_tur_nonneg, h_turan⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      (s + 1) (by omega) partSz hpart_pos
  let P : ℝ := ∏ i : Fin s, (partSz ⟨i.1, by omega⟩ : ℝ)
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hpart_pos ⟨i.1, by omega⟩)
  let C₁ : ℝ := max C_tur 1
  let k : ℕ := s + 1
  let A : ℝ := C₁ * (2 ^ k * (Nat.factorial k : ℝ)) / ε
  have hA_pos : 0 < A := by
    have : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  let C : ℝ := max (2 * (k : ℝ)) (A ^ P)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {V} _ _ G _ w hw U hU hno hUC ↦ ?_⟩
  let M := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
  let ℋ := heavyStarHypergraph G s M U
  have hfree_emb :
      ¬ (TauCeti.UniformHypergraph.completeMultipartite partSz).Embeds ℋ := by
    intro hemb
    obtain ⟨φ, hφ_cen, _, _⟩ :=
      exists_tCopy_of_completeMultipartite_embeds hr hs ht hw hU hemb
    exact hno ⟨φ, hφ_cen⟩
  have h_edge_le : (#ℋ.edges : ℝ) ≤ C₁ * (#U : ℝ) ^ ((k : ℝ) - 1 / P) := by
    have hturan := h_turan ℋ hfree_emb
    rw [Fintype.card_coe] at hturan
    exact hturan.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [card_heavyStarHypergraph_edges G s M U] at h_edge_le
  have hU_pos : (0 : ℝ) < (#U : ℝ) :=
    lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hUC)
  have hA_le_rpow : A ≤ (#U : ℝ) ^ (1 / P) := by
    have hrpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hUC)
      (by positivity : (0 : ℝ) ≤ 1 / P)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hP_pos.ne', Real.rpow_one] at hrpow
  have hC₁_le : C₁ * (#U : ℝ) ^ ((k : ℝ) - 1 / P) ≤
      (ε / (2 ^ k * (Nat.factorial k : ℝ))) * (#U : ℝ) ^ (k : ℝ) := by
    have hrpow_split :
        (#U : ℝ) ^ (k : ℝ) = (#U : ℝ) ^ ((k : ℝ) - 1 / P) * (#U : ℝ) ^ (1 / P) := by
      rw [← Real.rpow_add hU_pos, sub_add_cancel]
    have hmul : A * (#U : ℝ) ^ ((k : ℝ) - 1 / P) ≤ (#U : ℝ) ^ (k : ℝ) := by
      rw [hrpow_split, mul_comm A _]
      exact mul_le_mul_of_nonneg_left hA_le_rpow (by positivity)
    have hA_eq : C₁ = (ε / (2 ^ k * (Nat.factorial k : ℝ))) * A := by
      dsimp only [A]; field_simp [hε.ne']
    rw [hA_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have h_choose_ge :
      ((#U : ℝ) ^ (k : ℝ)) / (2 ^ k * (Nat.factorial k : ℝ)) ≤ ((#U).choose k : ℝ) := by
    have h2k_real : 2 * (k : ℝ) ≤ (#U : ℝ) := (le_max_left _ _).trans hUC
    have hk_le : k ≤ #U := by exact_mod_cast (show (k : ℝ) ≤ (#U : ℝ) by linarith)
    have hprod_ge := pow_le_factorial_mul_choose (m := #U) (k := k) (y := (#U : ℝ) / 2)
      (by positivity) hk_le (by linarith)
    rw [div_pow, div_le_iff₀ (by positivity)] at hprod_ge
    rw [div_le_iff₀ (by positivity), Real.rpow_natCast]
    linarith
  calc
    (#((U.powersetCard (s + 1)).filter fun S ↦ M ≤ #(commonNeighbors G S)) : ℝ)
      ≤ C₁ * (#U : ℝ) ^ ((k : ℝ) - 1 / P) := h_edge_le
    _ ≤ (ε / (2 ^ k * (Nat.factorial k : ℝ))) * (#U : ℝ) ^ (k : ℝ) := hC₁_le
    _ = ε * (((#U : ℝ) ^ (k : ℝ)) / (2 ^ k * (Nat.factorial k : ℝ))) := by ring
    _ ≤ ε * ((#U).choose k : ℝ) := mul_le_mul_of_nonneg_left h_choose_ge hε.le

/-- Hypergraph Turán bound on the number of heavy `(s + 1)`-stars inside a subset `U` of the
common neighborhood of `s'` vertices in a $T_{r,s,s'}^t$-free graph. -/
theorem exists_heavy_stars_in_subset_le
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w : Fin s' → V), Function.Injective w →
        ∀ U : Finset V,
          (tPower r s s' t).Free G →
          U ⊆ commonNeighbors G (Finset.univ.image w) →
          C ≤ (#U : ℝ) →
          (#((U.powersetCard (s + 1)).filter fun S ↦
              Fintype.card (RootedPowerVertex (treeRootSet r s s') t) ≤
                #(commonNeighbors G S)) : ℝ) ≤
            ε * ((#U).choose (s + 1) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_heavy_stars_in_subset_le_of_not_exists_center_mem s' hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ w hw U hfree hU hUC ↦ ?_⟩
  exact hbound G w hw U hU (fun ⟨φ, _⟩ ↦ hfree ⟨φ⟩) hUC

/-- Specialization of `exists_heavy_stars_in_subset_le` to $F_{r,s}^t$ (`s' = 0`). -/
theorem exists_heavy_stars_in_subset_fPower_le
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : Finset V),
          (fPower r s t).Free G →
          C ≤ (#U : ℝ) →
          (#((U.powersetCard (s + 1)).filter fun S ↦
              Fintype.card (RootedPowerVertex (fRootSet r s) t) ≤
                #(commonNeighbors G S)) : ℝ) ≤
            ε * ((#U).choose (s + 1) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_heavy_stars_in_subset_le 0 hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ U hfree hUC ↦ ?_⟩
  refine hbound G Fin.elim0 (fun a ↦ Fin.elim0 a) U hfree ?_ hUC
  intro u _
  simp [mem_commonNeighbors_iff]

/-! ### 2. Star-Counting Identities and Heavy-Star Proportion Bound -/

instance instDecidableIsHeavyStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (u : V) (S : Finset V) :
    Decidable (IsHeavyStar G s M u S) :=
  decidable_of_iff (S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ M ≤ #(commonNeighbors G S))
    (isHeavyStar_iff G).symm

instance instDecidableIsLightStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (u : V) (S : Finset V) :
    Decidable (IsLightStar G s M u S) :=
  decidable_of_iff (S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ #(commonNeighbors G S) < M)
    (isLightStar_iff G).symm

/-- Exact fiberwise formula for the number of heavy `(s + 1)`-stars `(y, S)` with `y ∈ Y` and
`S ⊆ X`. -/
theorem card_heavyStars_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (X Y : Finset V) :
    #((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsHeavyStar G s M p.1 p.2) =
      ∑ y ∈ Y,
        #(((X.filter (G.Adj y)).powersetCard (s + 1)).filter fun S ↦
          M ≤ #(commonNeighbors G S)) := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, isHeavyStar_iff, Finset.subset_iff,
    mem_neighborFinset]
  constructor
  · rintro ⟨⟨hSX, hcard⟩, hNy, _, hM⟩
    exact ⟨⟨fun x hx ↦ ⟨hSX hx, hNy hx⟩, hcard⟩, hM⟩
  · rintro ⟨⟨hS, hcard⟩, hM⟩
    exact ⟨⟨fun x hx ↦ (hS hx).1, hcard⟩, fun x hx ↦ (hS hx).2, hcard, hM⟩

/-- Exact fiberwise formula for the number of `(s + 1)`-stars `(y, S)` with `y ∈ Y` and
`S ⊆ X`. -/
theorem card_stars_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (X Y : Finset V) :
    #((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ p.2 ⊆ G.neighborFinset p.1) =
      ∑ y ∈ Y, (#(X.filter (G.Adj y))).choose (s + 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard (s + 1) (X.filter (G.Adj y))]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, mem_neighborFinset]
  constructor
  · rintro ⟨⟨hSX, hcard⟩, hNy⟩
    exact ⟨fun x hx ↦ ⟨hSX hx, hNy hx⟩, hcard⟩
  · rintro ⟨hS, hcard⟩
    exact ⟨⟨fun x hx ↦ (hS hx).1, hcard⟩, fun x hx ↦ (hS hx).2⟩

/-- Partition of `(s + 1)`-stars `(y, S)` with `y ∈ Y` and `S ⊆ X` into heavy and light
stars. -/
theorem card_heavyStars_add_card_lightStars {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s M : ℕ) (X Y : Finset V) :
    #((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsHeavyStar G s M p.1 p.2) +
        #((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsLightStar G s M p.1 p.2) =
      #((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ p.2 ⊆ G.neighborFinset p.1) := by
  have hdisj :
      Disjoint
        ((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsHeavyStar G s M p.1 p.2)
        ((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsLightStar G s M p.1 p.2) := by
    rw [Finset.disjoint_filter]
    intro p _ hH hL
    rw [isHeavyStar_iff] at hH
    rw [isLightStar_iff] at hL
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    isHeavyStar_iff, isLightStar_iff]
  constructor
  · rintro (⟨hp, _, _, _⟩ | ⟨hp, _, _, _⟩)
    · exact ⟨hp, by assumption⟩
    · exact ⟨hp, by assumption⟩
  · rintro ⟨⟨hy, hS⟩, hsub⟩
    have hcard : #p.2 = s + 1 := hS.2
    by_cases hM : M ≤ #(commonNeighbors G p.2)
    · exact Or.inl ⟨⟨hy, hS⟩, hsub, hcard, hM⟩
    · exact Or.inr ⟨⟨hy, hS⟩, hsub, hcard, Nat.lt_of_not_ge hM⟩

private lemma filter_adj_eq_neighborFinset_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {y : V} (hy : y ∈ Y) :
    X.filter (G.Adj y) = G.neighborFinset y := by
  ext x
  simp only [Finset.mem_filter, mem_neighborFinset]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
  exact hbip.mem_of_mem_adj' hy hadj.symm

/-- Heavy-star proportion bound (, general `T_{r,s,s'}^t` form):
if `X` lies in the common neighborhood of `s'` vertices `w` and every vertex `y ∈ Y` has at
least `C` neighbors in `X`, then at most an `ε`-fraction of all `(s + 1)`-stars centered in
`Y` with leaves in `X` are heavy. -/
theorem exists_heavy_stars_le
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w : Fin s' → V), Function.Injective w →
        ∀ (X Y : Finset V),
          (tPower r s s' t).Free G →
          X ⊆ commonNeighbors G (Finset.univ.image w) →
          (∀ y ∈ Y, C ≤ (#(X.filter (G.Adj y)) : ℝ)) →
          (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              IsHeavyStar G s (Fintype.card (RootedPowerVertex (treeRootSet r s s') t))
                p.1 p.2) : ℝ) ≤
            ε * (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              p.2 ⊆ G.neighborFinset p.1) : ℝ) := by
  obtain ⟨C, hC, hsub⟩ := exists_heavy_stars_in_subset_le s' hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ w hw X Y hfree hX hdeg ↦ ?_⟩
  rw [card_heavyStars_eq_sum, card_stars_eq_sum, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hUy : X.filter (G.Adj y) ⊆ commonNeighbors G (Finset.univ.image w) :=
    Finset.Subset.trans (Finset.filter_subset _ X) hX
  exact hsub G w hw (X.filter (G.Adj y)) hfree hUy (hdeg y hy)

/-- Bipartite `T_{r,s,s'}^t` heavy-star proportion bound with degree threshold `C ≤ G.degree y`
on `Y`. -/
theorem exists_heavy_stars_bipartite_le
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (w : Fin s' → V), Function.Injective w →
        ∀ (X Y : Finset V),
          (tPower r s s' t).Free G →
          G.IsBipartiteWith (X : Set V) (Y : Set V) →
          X ⊆ commonNeighbors G (Finset.univ.image w) →
          (∀ y ∈ Y, C ≤ (G.degree y : ℝ)) →
          (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              IsHeavyStar G s (Fintype.card (RootedPowerVertex (treeRootSet r s s') t))
                p.1 p.2) : ℝ) ≤
            ε * (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              p.2 ⊆ G.neighborFinset p.1) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_heavy_stars_le s' hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ w hw X Y hfree hbip hX hdeg ↦ ?_⟩
  refine hbound G w hw X Y hfree hX fun y hy ↦ ?_
  rw [filter_adj_eq_neighborFinset_of_isBipartiteWith hbip hy, card_neighborFinset_eq_degree]
  exact hdeg y hy

/-- Heavy-star proportion bound for $F_{r,s}^t$ on a bipartite
graph `(X, Y)` with minimum degree at least `C` on side `Y`. -/
theorem exists_heavy_stars_fPower_le
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V),
          (fPower r s t).Free G →
          G.IsBipartiteWith (X : Set V) (Y : Set V) →
          (∀ y ∈ Y, C ≤ (G.degree y : ℝ)) →
          (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              IsHeavyStar G s (Fintype.card (RootedPowerVertex (fRootSet r s) t))
                p.1 p.2) : ℝ) ≤
            ε * (#((Y ×ˢ X.powersetCard (s + 1)).filter fun p ↦
              p.2 ⊆ G.neighborFinset p.1) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_heavy_stars_bipartite_le 0 hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ X Y hfree hbip hdeg ↦ ?_⟩
  refine hbound G Fin.elim0 (fun a ↦ Fin.elim0 a) X Y hfree hbip ?_ hdeg
  intro x _
  simp [mem_commonNeighbors_iff]

/-- Sum-over-`Y` form of the heavy-star proportion bound for
$F_{r,s}^t$. -/
theorem exists_sum_heavy_stars_fPower_le
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V),
          (fPower r s t).Free G →
          G.IsBipartiteWith (X : Set V) (Y : Set V) →
          (∀ y ∈ Y, C ≤ (G.degree y : ℝ)) →
          ∑ y ∈ Y,
            (#(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
              IsHeavyStar G s (Fintype.card (RootedPowerVertex (fRootSet r s) t)) y S) : ℝ) ≤
            ε * ∑ y ∈ Y, ((G.degree y).choose (s + 1) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_heavy_stars_fPower_le hr hs ht hε
  refine ⟨C, hC, fun {V} _ _ G _ X Y hfree hbip hdeg ↦ ?_⟩
  have h := hbound G X Y hfree hbip hdeg
  rw [card_heavyStars_eq_sum, card_stars_eq_sum, Nat.cast_sum, Nat.cast_sum] at h
  have hL :
      ∑ y ∈ Y, (#(((X.filter (G.Adj y)).powersetCard (s + 1)).filter fun S ↦
          Fintype.card (RootedPowerVertex (fRootSet r s) t) ≤ #(commonNeighbors G S)) : ℝ) =
        ∑ y ∈ Y, (#(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
          IsHeavyStar G s (Fintype.card (RootedPowerVertex (fRootSet r s) t)) y S) : ℝ) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [filter_adj_eq_neighborFinset_of_isBipartiteWith hbip hy]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, isHeavyStar_iff]
    exact ⟨fun ⟨hS, hM⟩ ↦ ⟨hS, hS.1, hS.2, hM⟩, fun ⟨hS, _, _, hM⟩ ↦ ⟨hS, hM⟩⟩
  have hR :
      ∑ y ∈ Y, ((#(X.filter (G.Adj y))).choose (s + 1) : ℝ) =
        ∑ y ∈ Y, ((G.degree y).choose (s + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [filter_adj_eq_neighborFinset_of_isBipartiteWith hbip hy, card_neighborFinset_eq_degree]
  rwa [hL, hR] at h

/-! ### 3. Bipartite Dependent Random Choice via Heavy Stars -/

/-- Bipartite dependent random choice: in a bipartite
graph `G` on `(X, Y)` with `X` nonempty, if the edges from `X` to vertices `y ∈ Y` of degree
at least `q` number at least `|X| * p`, with `q ≥ C₀` and `p * q ^ s ≥ C₀ * |X| ^ s`, then
`G` contains a copy of $F_{r,s}^t$ whose `t` centers all lie in `X`. -/
theorem exists_fPower_of_bipartite_heavy_degree
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V),
        X.Nonempty →
        G.IsBipartiteWith (X : Set V) (Y : Set V) →
        ∀ p q : ℝ,
          C₀ ≤ q →
          C₀ * (#X : ℝ) ^ s ≤ p * q ^ s →
          (#X : ℝ) * p ≤
            (#((X ×ˢ (Y.filter fun y ↦ q ≤ (G.degree y : ℝ))).filter fun e ↦
              G.Adj e.1 e.2) : ℝ) →
          ∃ φ : (fPower r s t).Copy G,
            ∀ k : Fin t, φ (.inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∈ X := by
  let M := Fintype.card (RootedPowerVertex (fRootSet r s) t)
  obtain ⟨C_half, _, h_half⟩ :=
    exists_heavy_stars_in_subset_le_of_not_exists_center_mem 0 hr hs ht
      (by positivity : (0 : ℝ) < 1 / 2)
  let C₀ : ℝ :=
    max (max (2 * ((s + 1 : ℕ) : ℝ)) C_half)
      ((M : ℝ) * 2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ) + 1)
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C₀, hC₀_pos, fun {V} _ _ G _ X Y hX_ne hbip p q hq hpq hE ↦ ?_⟩
  by_contra hno
  let Y' : Finset V := Y.filter fun y ↦ q ≤ (G.degree y : ℝ)
  have hY'_sub : Y' ⊆ Y := Finset.filter_subset _ Y
  have hE_sum :
      #((X ×ˢ Y').filter fun e ↦ G.Adj e.1 e.2) = ∑ y ∈ Y', G.degree y := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← Finset.card_filter]
    have hfilt : X.filter (fun x ↦ G.Adj x y) = G.neighborFinset y := by
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset]
      refine ⟨fun h ↦ h.2.symm, fun hadj ↦ ⟨?_, hadj.symm⟩⟩
      exact hbip.mem_of_mem_adj' (hY'_sub hy) hadj.symm
    rw [hfilt, card_neighborFinset_eq_degree]
  have hstar_y_lower :
      ∀ y ∈ Y',
        (G.degree y : ℝ) * q ^ s / (2 ^ s * (Nat.factorial (s + 1) : ℝ)) ≤
          ((G.degree y).choose (s + 1) : ℝ) := by
    intro y hy
    have hq_deg : q ≤ (G.degree y : ℝ) := (Finset.mem_filter.mp hy).2
    have h2k_real : 2 * ((s + 1 : ℕ) : ℝ) ≤ q :=
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hq
    have h2k_deg : 2 * (s + 1) ≤ G.degree y := by
      exact_mod_cast h2k_real.trans hq_deg
    have hdeg_cast : ((G.degree y - 1 : ℕ) : ℝ) + 1 = (G.degree y : ℝ) := by
      exact_mod_cast (show (G.degree y - 1) + 1 = G.degree y by omega)
    have hprod_ge : (q / 2) ^ s ≤ (Nat.factorial s : ℝ) * ((G.degree y - 1).choose s : ℝ) :=
      pow_le_factorial_mul_choose (by linarith [hC₀_pos, hq]) (by omega)
        (by push_cast at h2k_real; linarith [hdeg_cast])
    have hchoose_real :
        (G.degree y : ℝ) * ((G.degree y - 1).choose s : ℝ) =
          ((G.degree y).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
      have hsub : (G.degree y - 1) + 1 = G.degree y := by omega
      have h := Nat.add_one_mul_choose_eq (G.degree y - 1) s
      rw [hsub] at h
      exact_mod_cast h
    have hfac_succ : (Nat.factorial (s + 1) : ℝ) = ((s + 1 : ℕ) : ℝ) * (Nat.factorial s : ℝ) := by
      exact_mod_cast Nat.factorial_succ s
    rw [div_le_iff₀ (by positivity)]
    calc
      (G.degree y : ℝ) * q ^ s
        = (G.degree y : ℝ) * ((q / 2) ^ s * 2 ^ s) := by
          rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ (G.degree y : ℝ) *
            (((Nat.factorial s : ℝ) * ((G.degree y - 1).choose s : ℝ)) * 2 ^ s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod_ge (by positivity)) (Nat.cast_nonneg _)
      _ = ((G.degree y : ℝ) * ((G.degree y - 1).choose s : ℝ)) *
            (2 ^ s * (Nat.factorial s : ℝ)) := by
        ring
      _ = (((G.degree y).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) *
            (2 ^ s * (Nat.factorial s : ℝ)) := by
        rw [hchoose_real]
      _ = ((G.degree y).choose (s + 1) : ℝ) * (2 ^ s * (Nat.factorial (s + 1) : ℝ)) := by
        rw [hfac_succ]
        ring
  have hsum_stars_lower :
      C₀ * (#X : ℝ) ^ (s + 1) / (2 ^ s * (Nat.factorial (s + 1) : ℝ)) ≤
        ∑ y ∈ Y', ((G.degree y).choose (s + 1) : ℝ) := by
    have hsum_deg :
        (∑ y ∈ Y', (G.degree y : ℝ)) * q ^ s / (2 ^ s * (Nat.factorial (s + 1) : ℝ)) ≤
          ∑ y ∈ Y', ((G.degree y).choose (s + 1) : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      simp_rw [← div_eq_mul_inv]
      exact Finset.sum_le_sum hstar_y_lower
    have hXp_le_sum : (#X : ℝ) * p ≤ ∑ y ∈ Y', (G.degree y : ℝ) := by
      have h := hE
      rw [hE_sum, Nat.cast_sum] at h
      exact h
    have hC₀X_le : C₀ * (#X : ℝ) ^ (s + 1) ≤ (∑ y ∈ Y', (G.degree y : ℝ)) * q ^ s := by
      have hq_nonneg : 0 ≤ q := hC₀_pos.le.trans hq
      calc
        C₀ * (#X : ℝ) ^ (s + 1) = (#X : ℝ) * (C₀ * (#X : ℝ) ^ s) := by ring
        _ ≤ (#X : ℝ) * (p * q ^ s) :=
          mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg _)
        _ = ((#X : ℝ) * p) * q ^ s := by ring
        _ ≤ (∑ y ∈ Y', (G.degree y : ℝ)) * q ^ s :=
          mul_le_mul_of_nonneg_right hXp_le_sum (by positivity)
    exact (div_le_div_of_nonneg_right hC₀X_le (by positivity)).trans hsum_deg
  have hlight_y_lower :
      ∀ y ∈ Y',
        (1 / 2 : ℝ) * ((G.degree y).choose (s + 1) : ℝ) ≤
          (#(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            IsLightStar G s M y S) : ℝ) := by
    intro y hy
    have hUy_sub : G.neighborFinset y ⊆ X := by
      rw [← filter_adj_eq_neighborFinset_of_isBipartiteWith hbip (hY'_sub hy)]
      exact Finset.filter_subset _ X
    have hUy_not :
        ¬ ∃ φ : (tPower r s 0 t).Copy G,
          ∀ k : Fin t, φ (.inr (k, ⟨.center, mem_treeRootSet_center⟩)) ∈ G.neighborFinset y := by
      rintro ⟨φ, hφ⟩
      exact hno ⟨φ, fun k ↦ hUy_sub (hφ k)⟩
    have hUy_w : G.neighborFinset y ⊆ commonNeighbors G (Finset.univ.image Fin.elim0) := by
      intro x _
      simp [mem_commonNeighbors_iff]
    have hUy_C : C_half ≤ (#(G.neighborFinset y) : ℝ) := by
      rw [card_neighborFinset_eq_degree]
      exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans
        (hq.trans (Finset.mem_filter.mp hy).2)
    have hheavy :=
      h_half G Fin.elim0 (fun a ↦ Fin.elim0 a) (G.neighborFinset y) hUy_w hUy_not hUy_C
    have hpart :
        #(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            M ≤ #(commonNeighbors G S)) +
          #(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            IsLightStar G s M y S) =
          (G.degree y).choose (s + 1) := by
      have hdisj :
          Disjoint
            (((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
              M ≤ #(commonNeighbors G S))
            (((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
              IsLightStar G s M y S) := by
        rw [Finset.disjoint_filter]
        intro S _ hM hL
        rw [isLightStar_iff] at hL
        omega
      rw [← Finset.card_union_of_disjoint hdisj, ← card_neighborFinset_eq_degree,
        ← Finset.card_powersetCard (s + 1) (G.neighborFinset y)]
      congr 1
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard, isLightStar_iff]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · rintro ⟨hsub, hcard⟩
        by_cases hM : M ≤ #(commonNeighbors G S)
        · exact Or.inl ⟨⟨hsub, hcard⟩, hM⟩
        · exact Or.inr ⟨⟨hsub, hcard⟩, hsub, hcard, Nat.lt_of_not_ge hM⟩
    have hpart_real :
        (#(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            M ≤ #(commonNeighbors G S)) : ℝ) +
          (#(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            IsLightStar G s M y S) : ℝ) =
          ((G.degree y).choose (s + 1) : ℝ) := by
      exact_mod_cast hpart
    rw [card_neighborFinset_eq_degree] at hheavy
    linarith
  let L : Finset (V × Finset V) :=
    (Y' ×ˢ X.powersetCard (s + 1)).filter fun p ↦ IsLightStar G s M p.1 p.2
  have hL_lower :
      C₀ * (#X : ℝ) ^ (s + 1) / (2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ)) ≤ (#L : ℝ) := by
    have hL_eq :
        #L = ∑ y ∈ Y',
          #(((G.neighborFinset y).powersetCard (s + 1)).filter fun S ↦
            IsLightStar G s M y S) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [← Finset.card_filter]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, isLightStar_iff]
      have hUy : G.neighborFinset y ⊆ X := by
        rw [← filter_adj_eq_neighborFinset_of_isBipartiteWith hbip (hY'_sub hy)]
        exact Finset.filter_subset _ X
      constructor
      · rintro ⟨_, hsub, hcard, hlt⟩
        exact ⟨⟨hsub, hcard⟩, hsub, hcard, hlt⟩
      · rintro ⟨⟨hsub, hcard⟩, _, _, hlt⟩
        exact ⟨⟨hsub.trans hUy, hcard⟩, hsub, hcard, hlt⟩
    have hsum_light :
        (1 / 2 : ℝ) * ∑ y ∈ Y', ((G.degree y).choose (s + 1) : ℝ) ≤ (#L : ℝ) := by
      rw [hL_eq, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hlight_y_lower
    have h1 :=
      (mul_le_mul_of_nonneg_left hsum_stars_lower (by positivity : (0 : ℝ) ≤ 1 / 2)).trans
        hsum_light
    have hlhs :
        (1 / 2 : ℝ) * (C₀ * (#X : ℝ) ^ (s + 1) / (2 ^ s * (Nat.factorial (s + 1) : ℝ))) =
          C₀ * (#X : ℝ) ^ (s + 1) / (2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ)) := by
      rw [pow_succ]
      ring
    rwa [hlhs] at h1
  have hL_upper : (#L : ℝ) ≤ (M : ℝ) * (#X : ℝ) ^ (s + 1) := by
    have hL_fib :
        #L = ∑ S ∈ X.powersetCard (s + 1), #(Y'.filter fun y ↦ IsLightStar G s M y S) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.card_filter]
    have hfib_le :
        ∀ S ∈ X.powersetCard (s + 1), #(Y'.filter fun y ↦ IsLightStar G s M y S) ≤ M := by
      intro S _
      by_cases hne : (Y'.filter fun y ↦ IsLightStar G s M y S).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        have hlight₀ := (Finset.mem_filter.mp hy₀).2
        have hltM : #(commonNeighbors G S) < M := ((isLightStar_iff G).mp hlight₀).2.2
        have hsub : Y'.filter (fun y ↦ IsLightStar G s M y S) ⊆ commonNeighbors G S := by
          intro y hy
          have hlight := (Finset.mem_filter.mp hy).2
          rw [mem_commonNeighbors_iff]
          intro x hx
          exact (G.mem_neighborFinset _ _).mp (((isLightStar_iff G).mp hlight).1 hx)
        exact (Finset.card_le_card hsub).trans hltM.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le M
    have hL_nat : #L ≤ M * (#X) ^ (s + 1) := by
      calc
        #L = ∑ S ∈ X.powersetCard (s + 1), #(Y'.filter fun y ↦ IsLightStar G s M y S) := hL_fib
        _ ≤ ∑ _S ∈ X.powersetCard (s + 1), M := Finset.sum_le_sum hfib_le
        _ = #(X.powersetCard (s + 1)) * M := by rw [Finset.sum_const, smul_eq_mul]
        _ = M * (#X).choose (s + 1) := by rw [Finset.card_powersetCard, mul_comm]
        _ ≤ M * (#X) ^ (s + 1) := Nat.mul_le_mul_left M (Nat.choose_le_pow (#X) (s + 1))
    exact_mod_cast hL_nat
  have hX_pos : (0 : ℝ) < (#X : ℝ) ^ (s + 1) := by
    have hX_card : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
    positivity
  have hfinal := hL_lower.trans hL_upper
  rw [div_le_iff₀ (by positivity)] at hfinal
  have hC₀_le : C₀ * (#X : ℝ) ^ (s + 1) ≤
      ((M : ℝ) * 2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ)) * (#X : ℝ) ^ (s + 1) := by
    linarith
  have hC₀_le' : C₀ ≤ (M : ℝ) * 2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ) :=
    le_of_mul_le_mul_right hC₀_le hX_pos
  have hC₀_gt : (M : ℝ) * 2 ^ (s + 1) * (Nat.factorial (s + 1) : ℝ) < C₀ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  linarith

/-- Subgraph containment form of `exists_fPower_of_bipartite_heavy_degree`. -/
theorem isContained_fPower_of_bipartite_heavy_degree
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (X Y : Finset V),
        X.Nonempty →
        G.IsBipartiteWith (X : Set V) (Y : Set V) →
        ∀ p q : ℝ,
          C₀ ≤ q →
          C₀ * (#X : ℝ) ^ s ≤ p * q ^ s →
          (#X : ℝ) * p ≤
            (#((X ×ˢ (Y.filter fun y ↦ q ≤ (G.degree y : ℝ))).filter fun e ↦
              G.Adj e.1 e.2) : ℝ) →
          fPower r s t ⊑ G := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_fPower_of_bipartite_heavy_degree hr hs ht
  refine ⟨C₀, hC₀, fun {V} _ _ G _ X Y hX hbip p q hq hpq hE ↦ ?_⟩
  obtain ⟨φ, _⟩ := hbound G X Y hX hbip p q hq hpq hE
  exact ⟨φ⟩

end Papers.arxiv_2203_03375
