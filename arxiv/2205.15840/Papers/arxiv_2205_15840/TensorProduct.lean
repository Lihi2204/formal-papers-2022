module

/- Source paper attribution (adapted work):
   Adapted from: Aida Abiad and Hidde Koerts, "On the k-independence number of graph products",
   arXiv:2205.15840 (2022-05-31), https://arxiv.org/abs/2205.15840v1.
   Copyright (c) 2022 Aida Abiad and Hidde Koerts, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.TensorPower

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# $k$-Independence Number of Tensor Graph Products

This module formalizes Section 4 ("Tensor product") of Aida Abiad and Hidde Koerts,
*On the $k$-independence number of graph products* (`arXiv:2205.15840`), establishing:

1. **Disconnectedness of tensor products**: $P_2 \times P_3$ is disconnected
   (`Papers.arxiv_2205_15840.not_connected_pathGraph_two_tensorProd_three`), even though both
   $P_2$ and $P_3$ are connected
   (`Papers.arxiv_2205_15840.connected_pathGraph_two_and_three_not_connected_tensorProd`).
2. **Tensor-product walk distances**: exact extended walk-distance characterization in `ℕ∞`
   (`Papers.arxiv_2205_15840.edist_tensorProd`,
   `Papers.arxiv_2205_15840.edist_tensorProd_le_iff`,
   `Papers.arxiv_2205_15840.edist_tensorProd_eq_top_iff`,
   `Papers.arxiv_2205_15840.reachable_tensorProd_iff`), the reachable natural-number distance
   formula (`Papers.arxiv_2205_15840.dist_tensorProd_of_reachable`), and the coordinate-maximum
   lower bound on extended and reachable distances
   (`Papers.arxiv_2205_15840.max_edist_le_edist_tensorProd`,
   `Papers.arxiv_2205_15840.max_dist_le_dist_tensorProd`).
3. **Supermultiplicativity and tightness**: product lower bound
   $\alpha_k(G_1) \alpha_k(G_2) \le \alpha_k(G_1 \times G_2)$
   (`Papers.arxiv_2205_15840.isDistIndepSet_tensorProd`,
   `Papers.arxiv_2205_15840.distIndepNum_mul_le_tensorProd`), and tightness for all even
   $k \in \mathbb{N}$ on $P_{k + 2} \times P_{k + 2}$
   (`Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathGraph_even`,
   `Papers.arxiv_2205_15840.distIndepNum_tensorProd_iso_pathGraph_even`).

## Main declarations

- `Papers.arxiv_2205_15840.not_connected_pathGraph_two_tensorProd_three`,
  `Papers.arxiv_2205_15840.connected_pathGraph_two_and_three_not_connected_tensorProd`
- `Papers.arxiv_2205_15840.reachable_tensorProd_iff`,
  `Papers.arxiv_2205_15840.edist_tensorProd`,
  `Papers.arxiv_2205_15840.edist_tensorProd_le_iff`,
  `Papers.arxiv_2205_15840.edist_tensorProd_eq_top_iff`,
  `Papers.arxiv_2205_15840.dist_tensorProd_of_reachable`
- `Papers.arxiv_2205_15840.max_edist_le_edist_tensorProd`,
  `Papers.arxiv_2205_15840.max_dist_le_dist_tensorProd`
- `Papers.arxiv_2205_15840.isDistIndepSet_tensorProd`,
  `Papers.arxiv_2205_15840.distIndepNum_mul_le_tensorProd`
- `Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathGraph_even`,
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_iso_pathGraph_even`

## Source correspondence

Corresponds to `On_the_k-independence_number_of_graph_products.tex`,
Section 4 (`\label{sec:tensorproduct}`, lines 240–284):

- Line 243 (non-preservation of connectedness on $P_2 \times P_3$):
  `Papers.arxiv_2205_15840.not_connected_pathGraph_two_tensorProd_three`,
  `Papers.arxiv_2205_15840.connected_pathGraph_two_and_three_not_connected_tensorProd`.
- `\label{prop:tensorproductgraphdistance2}`: `Papers.arxiv_2205_15840.edist_tensorProd`,
  `Papers.arxiv_2205_15840.edist_tensorProd_le_iff`,
  `Papers.arxiv_2205_15840.edist_tensorProd_eq_top_iff`,
  `Papers.arxiv_2205_15840.dist_tensorProd_of_reachable`,
  `Papers.arxiv_2205_15840.reachable_tensorProd_iff`.
- `\label{cor:tensorproductgraphdistance3}`:
  `Papers.arxiv_2205_15840.max_edist_le_edist_tensorProd`,
  `Papers.arxiv_2205_15840.max_dist_le_dist_tensorProd`.
- `\label{thm:product_graphs_tensor_lower_bound}`:
  `Papers.arxiv_2205_15840.isDistIndepSet_tensorProd`,
  `Papers.arxiv_2205_15840.distIndepNum_mul_le_tensorProd`.
- Section 4 Remark (lines 269–282):
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathGraph_even`,
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_iso_pathGraph_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15840

open SimpleGraph

/-! ### 1. Disconnectedness and Tensor-Product Graph Distance -/

section Distance

private lemma mod_two_walk_pathGraph {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    (u.val + w.length) % 2 = v.val % 2 := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

/-- The tensor product `(pathGraph 2).tensorProd (pathGraph 3)` is disconnected, showing that the
tensor product does not preserve connectedness. -/
theorem not_connected_pathGraph_two_tensorProd_three :
    ¬ ((pathGraph 2).tensorProd (pathGraph 3)).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn (0, 0) (0, 1)
  have h1 := mod_two_walk_pathGraph (w.map ((pathGraph 2).tensorProdFst (pathGraph 3)))
  have h2 := mod_two_walk_pathGraph (w.map ((pathGraph 2).tensorProdSnd (pathGraph 3)))
  rw [Walk.length_map] at h1 h2
  simp only [tensorProdFst_apply, tensorProdSnd_apply, Fin.val_zero, Fin.val_one] at h1 h2
  omega

/-- Both `pathGraph 2` and `pathGraph 3` are connected, whereas their tensor product
`(pathGraph 2).tensorProd (pathGraph 3)` is not connected. -/
theorem connected_pathGraph_two_and_three_not_connected_tensorProd :
    (pathGraph 2).Connected ∧ (pathGraph 3).Connected ∧
      ¬ ((pathGraph 2).tensorProd (pathGraph 3)).Connected := by
  refine ⟨?_, ?_, not_connected_pathGraph_two_tensorProd_three⟩
  · refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · rfl
    · exact Adj.reachable (pathGraph_adj.mpr (.inl rfl))
    · exact (Adj.reachable (pathGraph_adj.mpr (.inl rfl))).symm
    · rfl
  · refine ⟨fun u v ↦ ?_⟩
    have h01 : (pathGraph 3).Reachable 0 1 := Adj.reachable (pathGraph_adj.mpr (.inl rfl))
    have h12 : (pathGraph 3).Reachable 1 2 := Adj.reachable (pathGraph_adj.mpr (.inl rfl))
    fin_cases u <;> fin_cases v
    · rfl
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · rfl
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · rfl

private def walkTensorProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ {u₁ v₁ : V₁} {u₂ v₂ : V₂} (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
      w₁.length = w₂.length → (G₁.tensorProd G₂).Walk (u₁, u₂) (v₁, v₂)
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, .nil, .cons _ _, h => by simp at h
  | _, _, _, _, .cons _ _, .nil, h => by simp at h
  | _, _, _, _, .cons h₁ w₁', .cons h₂ w₂', h =>
    .cons (tensorProd_adj.mpr ⟨h₁, h₂⟩) (walkTensorProd w₁' w₂' (by simpa using h))

private lemma length_walkTensorProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} :
    ∀ {u₁ : V₁} {u₂ : V₂} (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂)
      (hlen : w₁.length = w₂.length), (walkTensorProd w₁ w₂ hlen).length = w₁.length
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by simp at h
  | _, _, .cons _ _, .nil, h => by simp at h
  | _, _, .cons _ w₁', .cons _ w₂', h => by
    simp [walkTensorProd, length_walkTensorProd w₁' w₂' (by simpa using h)]

/-- Two vertices `(u₁, u₂)` and `(v₁, v₂)` are reachable in `G₁.tensorProd G₂` if and only if
there exist walks `w₁ : G₁.Walk u₁ v₁` and `w₂ : G₂.Walk u₂ v₂` of the same length `ℓ : ℕ`. -/
theorem reachable_tensorProd_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} :
    (G₁.tensorProd G₂).Reachable (u₁, u₂) (v₁, v₂) ↔
      ∃ (ℓ : ℕ) (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
        w₁.length = ℓ ∧ w₂.length = ℓ := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.length, w.map (G₁.tensorProdFst G₂), w.map (G₁.tensorProdSnd G₂),
      Walk.length_map _ _, Walk.length_map _ _⟩
  · rintro ⟨ℓ, w₁, w₂, rfl, hlen⟩
    exact ⟨walkTensorProd w₁ w₂ hlen.symm⟩

/-- Extended walk distance in the tensor product `G₁.tensorProd G₂` equals the infimum in `ℕ∞` of
all common walk lengths `ℓ` admitted by both `G₁.Walk u₁ v₁` and `G₂.Walk u₂ v₂`. -/
theorem edist_tensorProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂) =
      sInf {(ℓ : ℕ∞) | ∃ (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
        w₁.length = ℓ ∧ w₂.length = ℓ} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro ℓ ⟨w₁, w₂, h₁, h₂⟩
    have hlen : w₁.length = w₂.length := Nat.cast_injective (h₁.trans h₂.symm)
    calc
      (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂)
        ≤ (walkTensorProd w₁ w₂ hlen).length := edist_le _
      _ = w₁.length := by rw [length_walkTensorProd]
      _ = ℓ := h₁
  · rw [edist_eq_sInf]
    refine sInf_le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨w.map (G₁.tensorProdFst G₂), w.map (G₁.tensorProdSnd G₂),
      congrArg Nat.cast (Walk.length_map _ _), congrArg Nat.cast (Walk.length_map _ _)⟩

/-- Extended walk distance in `G₁.tensorProd G₂` is at most `k : ℕ` if and only if there exist
walks `w₁ : G₁.Walk u₁ v₁` and `w₂ : G₂.Walk u₂ v₂` of common length `ℓ ≤ k`. -/
theorem edist_tensorProd_le_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {k : ℕ} :
    (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂) ≤ k ↔
      ∃ ℓ ≤ k, ∃ (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
        w₁.length = ℓ ∧ w₂.length = ℓ := by
  constructor
  · intro h
    have hne : (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
    have hwk : w.length ≤ k := Nat.cast_le.mp (hw.symm ▸ h)
    exact ⟨w.length, hwk, w.map (G₁.tensorProdFst G₂), w.map (G₁.tensorProdSnd G₂),
      Walk.length_map _ _, Walk.length_map _ _⟩
  · rintro ⟨ℓ, hℓ, w₁, w₂, rfl, hlen⟩
    calc
      (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂)
        ≤ (walkTensorProd w₁ w₂ hlen.symm).length := edist_le _
      _ = w₁.length := by rw [length_walkTensorProd]
      _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hℓ

/-- Extended walk distance in `G₁.tensorProd G₂` equals `⊤` if and only if no natural number `ℓ`
is the length of both a walk `G₁.Walk u₁ v₁` and a walk `G₂.Walk u₂ v₂`. -/
theorem edist_tensorProd_eq_top_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u₁ v₁ : V₁} {u₂ v₂ : V₂} :
    (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂) = ⊤ ↔
      ¬ ∃ (ℓ : ℕ) (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
        w₁.length = ℓ ∧ w₂.length = ℓ := by
  rw [← not_ne_iff, edist_ne_top_iff_reachable, reachable_tensorProd_iff]

/-- Natural-number walk distance in `G₁.tensorProd G₂` between reachable vertices `(u₁, u₂)` and
`(v₁, v₂)` equals the minimum common walk length `ℓ : ℕ` admitted by both `G₁.Walk u₁ v₁` and
`G₂.Walk u₂ v₂`. -/
theorem dist_tensorProd_of_reachable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    (hr : (G₁.tensorProd G₂).Reachable (u₁, u₂) (v₁, v₂)) :
    (G₁.tensorProd G₂).dist (u₁, u₂) (v₁, v₂) =
      sInf {ℓ : ℕ | ∃ (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
        w₁.length = ℓ ∧ w₂.length = ℓ} := by
  let S : Set ℕ := {ℓ : ℕ | ∃ (w₁ : G₁.Walk u₁ v₁) (w₂ : G₂.Walk u₂ v₂),
    w₁.length = ℓ ∧ w₂.length = ℓ}
  have hne : S.Nonempty := by
    obtain ⟨ℓ, w₁, w₂, h₁, h₂⟩ := reachable_tensorProd_iff.mp hr
    exact ⟨ℓ, w₁, w₂, h₁, h₂⟩
  refine le_antisymm ?_ ?_
  · refine (Nat.cast_le (α := ℕ∞)).mp ?_
    rw [hr.coe_dist_eq_edist]
    exact edist_tensorProd_le_iff.mpr ⟨_, le_rfl, Nat.sInf_mem hne⟩
  · obtain ⟨ℓ, hℓ, w₁, w₂, h₁, h₂⟩ :=
      edist_tensorProd_le_iff.mp (hr.coe_dist_eq_edist.symm.le)
    exact (Nat.sInf_le (s := S) ⟨w₁, w₂, h₁, h₂⟩).trans hℓ

/-- Extended distance in `G₁.tensorProd G₂` is at least the maximum of the extended factor
distances. -/
theorem max_edist_le_edist_tensorProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) (v₁ : V₁) (v₂ : V₂) :
    max (G₁.edist u₁ v₁) (G₂.edist u₂ v₂) ≤ (G₁.tensorProd G₂).edist (u₁, u₂) (v₁, v₂) :=
  max_le ((G₁.tensorProdFst G₂).edist_le (u₁, u₂) (v₁, v₂))
    ((G₁.tensorProdSnd G₂).edist_le (u₁, u₂) (v₁, v₂))

/-- Whenever `(u₁, u₂)` and `(v₁, v₂)` are reachable in `G₁.tensorProd G₂`, the natural-number
distance satisfies
`max (G₁.dist u₁ v₁) (G₂.dist u₂ v₂) ≤ (G₁.tensorProd G₂).dist (u₁, u₂) (v₁, v₂)`. -/
theorem max_dist_le_dist_tensorProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    (hr : (G₁.tensorProd G₂).Reachable (u₁, u₂) (v₁, v₂)) :
    max (G₁.dist u₁ v₁) (G₂.dist u₂ v₂) ≤ (G₁.tensorProd G₂).dist (u₁, u₂) (v₁, v₂) :=
  max_le ((G₁.tensorProdFst G₂).dist_le hr) ((G₁.tensorProdSnd G₂).dist_le hr)

end Distance

/-! ### 2. Lower Bound on `distIndepNum` and Even-`k` Path Tightness -/

section BoundsAndTightness

/-- The Cartesian product `S₁ ×ˢ S₂` of `k`-independent sets in `G₁` and `G₂` is `k`-independent
in `G₁.tensorProd G₂`. -/
theorem isDistIndepSet_tensorProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {k : ℕ} {S₁ : Set V₁} {S₂ : Set V₂}
    (hS₁ : G₁.IsDistIndepSet k S₁) (hS₂ : G₂.IsDistIndepSet k S₂) :
    (G₁.tensorProd G₂).IsDistIndepSet k (S₁ ×ˢ S₂) := by
  rw [isDistIndepSet_iff]
  intro x hx y hy hne
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hy with ⟨hy₁, hy₂⟩
  have h1 := isDistIndepSet_iff.mp hS₁
  have h2 := isDistIndepSet_iff.mp hS₂
  by_cases hx₁y₁ : x.1 = y.1
  · have hx₂y₂ : x.2 ≠ y.2 := fun h ↦ hne (Prod.ext hx₁y₁ h)
    exact lt_of_lt_of_le (h2 hx₂ hy₂ hx₂y₂)
      ((le_max_right _ _).trans (max_edist_le_edist_tensorProd G₁ G₂ x.1 x.2 y.1 y.2))
  · exact lt_of_lt_of_le (h1 hx₁ hy₁ hx₁y₁)
      ((le_max_left _ _).trans (max_edist_le_edist_tensorProd G₁ G₂ x.1 x.2 y.1 y.2))

/-- Lower bound on the `k`-independence number of a tensor product:
`G₁.distIndepNum k * G₂.distIndepNum k ≤ (G₁.tensorProd G₂).distIndepNum k`. -/
theorem distIndepNum_mul_le_tensorProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    G₁.distIndepNum k * G₂.distIndepNum k ≤ (G₁.tensorProd G₂).distIndepNum k := by
  obtain ⟨S₁, hS₁⟩ := G₁.exists_isNDistIndepSet_distIndepNum k
  obtain ⟨S₂, hS₂⟩ := G₂.exists_isNDistIndepSet_distIndepNum k
  have hind :
      (G₁.tensorProd G₂).IsDistIndepSet k ((S₁ ×ˢ S₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    simpa only [Finset.coe_product] using
      isDistIndepSet_tensorProd hS₁.isDistIndepSet hS₂.isDistIndepSet
  calc
    G₁.distIndepNum k * G₂.distIndepNum k = S₁.card * S₂.card := by
      rw [hS₁.card_eq, hS₂.card_eq]
    _ = (S₁ ×ˢ S₂).card := (Finset.card_product S₁ S₂).symm
    _ ≤ (G₁.tensorProd G₂).distIndepNum k := hind.card_le_distIndepNum

private lemma exists_adj_pathGraph_add_two {n : ℕ} (u : Fin (n + 2)) :
    ∃ v : Fin (n + 2), (pathGraph (n + 2)).Adj u v := by
  by_cases hu : u.val = 0
  · refine ⟨⟨1, by omega⟩, pathGraph_adj.mpr (.inl ?_)⟩
    simp [hu]
  · refine ⟨⟨u.val - 1, by omega⟩, pathGraph_adj.mpr (.inr ?_)⟩
    simp only
    omega

private lemma exists_walk_add_two_mul_pathGraph {n : ℕ} {u v : Fin (n + 2)}
    (w : (pathGraph (n + 2)).Walk u v) (m : ℕ) :
    ∃ w' : (pathGraph (n + 2)).Walk u v, w'.length = w.length + 2 * m := by
  induction m with
  | zero => exact ⟨w, by simp⟩
  | succ m ih =>
    obtain ⟨w', hw'⟩ := ih
    obtain ⟨x, hadj⟩ := exists_adj_pathGraph_add_two u
    exact ⟨.cons hadj (.cons hadj.symm w'), by simp [hw']; omega⟩

private lemma exists_walk_length_pathGraph {n : ℕ} {u v : Fin (n + 2)} {ℓ : ℕ}
    (hle : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ ℓ)
    (hpar : ℓ % 2 = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) % 2) :
    ∃ w : (pathGraph (n + 2)).Walk u v, w.length = ℓ := by
  obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq_coe (edist_pathGraph u v)
  obtain ⟨w, hw⟩ := exists_walk_add_two_mul_pathGraph w₀ ((ℓ - w₀.length) / 2)
  exact ⟨w, by omega⟩

private lemma distIndepNum_pathGraph_add_two (k : ℕ) :
    (pathGraph (k + 2)).distIndepNum k = 2 := by
  refine le_antisymm ?_ ?_
  · rw [distIndepNum_le_iff]
    intro S hS
    let f : Fin (k + 2) → Bool := fun i ↦ decide (i.val ≤ k / 2)
    have hinj : Set.InjOn f (S : Set (Fin (k + 2))) := by
      intro i hi j hj hij
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hS hi hj hne
      rw [edist_pathGraph] at hlt
      have hle : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k := by
        have hdec : decide (i.val ≤ k / 2) = decide (j.val ≤ k / 2) := hij
        by_cases hi' : i.val ≤ k / 2
        · have hj' : j.val ≤ k / 2 := by simpa [hi'] using hdec
          omega
        · have hj' : ¬ j.val ≤ k / 2 := by simpa [hi'] using hdec
          omega
      exact (Nat.cast_lt.mp hlt).not_ge hle
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Bool := Finset.card_le_univ _
      _ = 2 := Fintype.card_bool
  · let a : Fin (k + 2) := 0
    let b : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [a, b] at hv
      omega
    have hind : (pathGraph (k + 2)).IsDistIndepSet k
        (({a, b} : Finset (Fin (k + 2))) : Set (Fin (k + 2))) := by
      rw [isDistIndepSet_iff]
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv rfl)
      · rw [edist_pathGraph]
        exact Nat.cast_lt.mpr (by dsimp [a, b]; omega)
      · rw [edist_pathGraph]
        exact Nat.cast_lt.mpr (by dsimp [a, b]; omega)
      · exact False.elim (huv rfl)
    simpa [Finset.card_pair hab] using hind.card_le_distIndepNum

/-- For every even `k : ℕ`, the tensor-product lower bound is tight on
`(pathGraph (k + 2)).tensorProd (pathGraph (k + 2))`, with `k`-independence number `4`. -/
theorem distIndepNum_tensorProd_pathGraph_even {k : ℕ} (hk : Even k) :
    ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k =
        (pathGraph (k + 2)).distIndepNum k * (pathGraph (k + 2)).distIndepNum k ∧
      ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k = 4 := by
  have hpath := distIndepNum_pathGraph_add_two k
  have hlo : 4 ≤ ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k := by
    calc
      4 = (pathGraph (k + 2)).distIndepNum k * (pathGraph (k + 2)).distIndepNum k := by
        rw [hpath]
      _ ≤ ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k :=
        distIndepNum_mul_le_tensorProd _ _ k
  have hhi : ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k ≤ 4 := by
    rw [distIndepNum_le_iff]
    intro S hS
    let f : Fin (k + 2) × Fin (k + 2) → Bool × Bool :=
      fun p ↦ (decide (p.1.val % 2 = 0), decide (p.2.val % 2 = 0))
    have hinj : Set.InjOn f (S : Set (Fin (k + 2) × Fin (k + 2))) := by
      intro p hp q hq hfpq
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hS hp hq hne
      have hk2 : k % 2 = 0 := Nat.even_iff.mp hk
      have h1par : p.1.val % 2 = q.1.val % 2 := by
        have hdec : decide (p.1.val % 2 = 0) = decide (q.1.val % 2 = 0) :=
          congrArg Prod.fst hfpq
        by_cases hp1 : p.1.val % 2 = 0
        · have hq1 : q.1.val % 2 = 0 := by simpa [hp1] using hdec
          omega
        · have hq1 : q.1.val % 2 ≠ 0 := by simpa [hp1] using hdec
          omega
      have h2par : p.2.val % 2 = q.2.val % 2 := by
        have hdec : decide (p.2.val % 2 = 0) = decide (q.2.val % 2 = 0) :=
          congrArg Prod.snd hfpq
        by_cases hp2 : p.2.val % 2 = 0
        · have hq2 : q.2.val % 2 = 0 := by simpa [hp2] using hdec
          omega
        · have hq2 : q.2.val % 2 ≠ 0 := by simpa [hp2] using hdec
          omega
      have h1le : Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)) ≤ k := by omega
      have h1m : k % 2 = Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)) % 2 := by omega
      have h2le : Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)) ≤ k := by omega
      have h2m : k % 2 = Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)) % 2 := by omega
      obtain ⟨w₁, hw₁⟩ := exists_walk_length_pathGraph h1le h1m
      obtain ⟨w₂, hw₂⟩ := exists_walk_length_pathGraph h2le h2m
      have hed : ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).edist p q ≤ k :=
        edist_tensorProd_le_iff.mpr ⟨k, le_rfl, w₁, w₂, hw₁, hw₂⟩
      exact hlt.not_ge hed
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ _
      _ = 4 := by decide
  have heq4 : ((pathGraph (k + 2)).tensorProd (pathGraph (k + 2))).distIndepNum k = 4 :=
    le_antisymm hhi hlo
  exact ⟨by rw [heq4, hpath], heq4⟩

/-- For every even `k : ℕ`, if `G₁` and `G₂` are both isomorphic to `pathGraph (k + 2)`, then
`(G₁.tensorProd G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k` and equals `4`. -/
theorem distIndepNum_tensorProd_iso_pathGraph_even {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (hk : Even k)
    (e₁ : G₁ ≃g pathGraph (k + 2)) (e₂ : G₂ ≃g pathGraph (k + 2)) :
    (G₁.tensorProd G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k ∧
      (G₁.tensorProd G₂).distIndepNum k = 4 := by
  rw [distIndepNum_congr (Iso.tensorProdCongr e₁ e₂) k,
    distIndepNum_congr e₁ k, distIndepNum_congr e₂ k]
  exact distIndepNum_tensorProd_pathGraph_even hk

end BoundsAndTightness

end Papers.arxiv_2205_15840
