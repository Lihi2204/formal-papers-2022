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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $k$-Independence Number of Cartesian Graph Products

This module formalizes Section 3 ("Cartesian product") of Aida Abiad and Hidde Koerts,
*On the $k$-independence number of graph products* (`arXiv:2205.15840`), establishing:

1. **Cartesian product distances**: extended walk-distance additivity in `ℕ∞`
   (`Papers.arxiv_2205_15840.edist_boxProd`) and natural-number shortest-path distance additivity
   in `G₁ □ G₂` (`Papers.arxiv_2205_15840.dist_boxProd_of_reachable`,
   `Papers.arxiv_2205_15840.dist_boxProd`).
2. **Vizing's bounds (`k = 1`)**: lower and upper bounds on `(G₁ □ G₂).indepNum`
   (`Papers.arxiv_2205_15840.vizing_indepNum_boxProd_lower`,
   `Papers.arxiv_2205_15840.vizing_indepNum_boxProd_upper`,
   `Papers.arxiv_2205_15840.vizing_indepNum_boxProd`) and exact equality for complete graphs
   (`Papers.arxiv_2205_15840.indepNum_boxProd_top`).
3. **General $k$-independence bounds**: lower and upper bounds on `(G₁ □ G₂).distIndepNum k`
   (`Papers.arxiv_2205_15840.distIndepNum_mul_le_boxProd`,
   `Papers.arxiv_2205_15840.distIndepNum_boxProd_le_min`), their `k = 1` specialization to
   Jha–Slutzki Corollary 2.5 (`Papers.arxiv_2205_15840.indepNum_mul_le_boxProd`,
   `Papers.arxiv_2205_15840.jha_slutzki_indepNum_boxProd`), and sharpness/separation examples on
   complete and edgeless graphs.
4. **Tightness characterizations**: tightness for even $k$ on $P_{k + 2} \square P_{k + 2}$, the
   rectangular characterization of equality in the lower bound, and tightness for $k \ge 1$ on
   $K_2 \square C_{2k + 1}$.

## Main declarations

- `Papers.arxiv_2205_15840.edist_boxProd`,
  `Papers.arxiv_2205_15840.dist_boxProd_of_reachable`,
  `Papers.arxiv_2205_15840.dist_boxProd`
- `Papers.arxiv_2205_15840.vizing_indepNum_boxProd_lower`,
  `Papers.arxiv_2205_15840.vizing_indepNum_boxProd_upper`,
  `Papers.arxiv_2205_15840.vizing_indepNum_boxProd`,
  `Papers.arxiv_2205_15840.indepNum_boxProd_top`
- `Papers.arxiv_2205_15840.distIndepNum_mul_le_boxProd`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_le_min`
- `Papers.arxiv_2205_15840.indepNum_mul_le_boxProd`,
  `Papers.arxiv_2205_15840.jha_slutzki_indepNum_boxProd`
- `Papers.arxiv_2205_15840.distIndepNum_boxProd_top_fin_two`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_top`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_bot_left`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_bot_right`
- `Papers.arxiv_2205_15840.distIndepNum_pathGraph_even`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_pathGraph_even`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_iso_pathGraph_even`
- `Papers.arxiv_2205_15840.distIndepNum_boxProd_eq_mul_iff`
- `Papers.arxiv_2205_15840.distIndepNum_cycleGraph_two_mul_add_one`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_top_fin_two_cycleGraph`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_iso_top_fin_two_cycleGraph`

## Source correspondence

Corresponds to `On_the_k-independence_number_of_graph_products.tex`
Section 3 (`\label{sec:cartesianproduct}`, lines 135–238):

- `\label{thm:Vizing}` and line 150 (`K_m \square K_n`):
  `Papers.arxiv_2205_15840.vizing_indepNum_boxProd_lower`,
  `Papers.arxiv_2205_15840.vizing_indepNum_boxProd_upper`,
  `Papers.arxiv_2205_15840.vizing_indepNum_boxProd`,
  `Papers.arxiv_2205_15840.indepNum_boxProd_top`.
- `\label{prop:cartesianproductgraphdistance}`: `Papers.arxiv_2205_15840.edist_boxProd`,
  `Papers.arxiv_2205_15840.dist_boxProd_of_reachable`, and
  `Papers.arxiv_2205_15840.dist_boxProd`.
- `\label{thm:product_graphs_cartesian_bounds}`:
  `Papers.arxiv_2205_15840.distIndepNum_mul_le_boxProd`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_le_min`.
- Lines 189–191 (examples and $k = 1$ specialization to Vizing and Jha–Slutzki Corollary 2.5):
  `Papers.arxiv_2205_15840.indepNum_mul_le_boxProd`,
  `Papers.arxiv_2205_15840.jha_slutzki_indepNum_boxProd`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_top_fin_two`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_top`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_bot_left`,
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_bot_right`.
- Section 3 Remark `(i)`–`(iii)` (lines 193–236):
  - `(i)`: `Papers.arxiv_2205_15840.distIndepNum_pathGraph_even`,
    `Papers.arxiv_2205_15840.distIndepNum_boxProd_pathGraph_even`,
    `Papers.arxiv_2205_15840.distIndepNum_boxProd_iso_pathGraph_even`.
  - `(ii)`: `Papers.arxiv_2205_15840.distIndepNum_boxProd_eq_mul_iff`.
  - `(iii)`: `Papers.arxiv_2205_15840.distIndepNum_cycleGraph_two_mul_add_one`,
    `Papers.arxiv_2205_15840.distIndepNum_boxProd_top_fin_two_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15840

open SimpleGraph

/-! ### 1. Cartesian Product Distance -/

section Metric

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Extended shortest-path distance in the Cartesian product `G₁ □ G₂` equals the sum of the
extended factor distances in `ℕ∞`. -/
theorem edist_boxProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x y : V₁ × V₂) :
    (G₁ □ G₂).edist x y = G₁.edist x.1 y.1 + G₂.edist x.2 y.2 :=
  SimpleGraph.edist_boxProd x y

/-- Natural-number shortest-path distance in `G₁ □ G₂` between coordinatewise reachable
vertices equals the sum of the factor distances. -/
theorem dist_boxProd_of_reachable {x y : V₁ × V₂}
    (hx : G₁.Reachable x.1 y.1) (hy : G₂.Reachable x.2 y.2) :
    (G₁ □ G₂).dist x y = G₁.dist x.1 y.1 + G₂.dist x.2 y.2 := by
  have hxy : (G₁ □ G₂).Reachable x y := reachable_boxProd.mpr ⟨hx, hy⟩
  have hcast :
      (((G₁ □ G₂).dist x y : ℕ) : ℕ∞) = ((G₁.dist x.1 y.1 + G₂.dist x.2 y.2 : ℕ) : ℕ∞) := by
    rw [hxy.coe_dist_eq_edist, edist_boxProd, ← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist,
      Nat.cast_add]
  exact Nat.cast_injective hcast

/-- Natural-number shortest-path distance in the Cartesian product `G₁ □ G₂` of connected
graphs equals `G₁.dist x.1 y.1 + G₂.dist x.2 y.2`. -/
theorem dist_boxProd (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (x y : V₁ × V₂) :
    (G₁ □ G₂).dist x y = G₁.dist x.1 y.1 + G₂.dist x.2 y.2 :=
  dist_boxProd_of_reachable (hG₁ x.1 y.1) (hG₂ x.2 y.2)

end Metric

/-! ### 2. General $k$-Independence Bounds and Vizing's Theorem -/

section Bounds

/-- Lower bound on the $k$-independence number of a Cartesian product:
$\alpha_k(G_1) \cdot \alpha_k(G_2) \le \alpha_k(G_1 \square G_2)$. -/
theorem distIndepNum_mul_le_boxProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    G₁.distIndepNum k * G₂.distIndepNum k ≤ (G₁ □ G₂).distIndepNum k := by
  obtain ⟨S₁, hS₁⟩ := G₁.exists_isNDistIndepSet_distIndepNum k
  obtain ⟨S₂, hS₂⟩ := G₂.exists_isNDistIndepSet_distIndepNum k
  have hind : (G₁ □ G₂).IsDistIndepSet k ((S₁ ×ˢ S₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    rw [isDistIndepSet_iff]
    intro x hx y hy hne
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    rw [edist_boxProd]
    have h1 := isDistIndepSet_iff.mp hS₁.isDistIndepSet
    have h2 := isDistIndepSet_iff.mp hS₂.isDistIndepSet
    by_cases hx1 : x.1 = y.1
    · have hx2 : x.2 ≠ y.2 := fun h2' ↦ hne (Prod.ext hx1 h2')
      exact lt_of_lt_of_le (h2 hx.2 hy.2 hx2) le_add_self
    · exact lt_of_lt_of_le (h1 hx.1 hy.1 hx1) le_self_add
  calc
    G₁.distIndepNum k * G₂.distIndepNum k = S₁.card * S₂.card := by
      rw [hS₁.card_eq, hS₂.card_eq]
    _ = (S₁ ×ˢ S₂).card := (Finset.card_product S₁ S₂).symm
    _ ≤ (G₁ □ G₂).distIndepNum k := hind.card_le_distIndepNum

private lemma distIndepNum_boxProd_le_mul_card {V₁ V₂ : Type*} [Finite V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁ □ G₂).distIndepNum k ≤ G₁.distIndepNum k * Fintype.card V₂ := by
  classical
  obtain ⟨S, hS⟩ := (G₁ □ G₂).exists_isNDistIndepSet_distIndepNum k
  have hfiber : ∀ v₂ : V₂, (S.filter fun p : V₁ × V₂ ↦ p.2 = v₂).card ≤ G₁.distIndepNum k := by
    intro v₂
    have hinj :
        Set.InjOn Prod.fst ((S.filter fun p : V₁ × V₂ ↦ p.2 = v₂ : Finset (V₁ × V₂)) :
          Set (V₁ × V₂)) := by
      intro p hp q hq hpq
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Prod.ext hpq (hp'.2.trans hq'.2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    refine IsDistIndepSet.card_le_distIndepNum ?_
    rw [isDistIndepSet_iff]
    intro u₁ hu₁ u₂ hu₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁S, hb₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, hb₂⟩
    have hpne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (Prod.ext_iff.mp h).1
    have hed := isDistIndepSet_iff.mp hS.isDistIndepSet
      (Finset.mem_coe.mpr hp₁S) (Finset.mem_coe.mpr hp₂S) hpne
    rw [edist_boxProd, hb₁, hb₂, edist_self, add_zero] at hed
    exact hed
  calc
    (G₁ □ G₂).distIndepNum k = S.card := hS.card_eq.symm
    _ = ∑ v₂ : V₂, (S.filter fun p : V₁ × V₂ ↦ p.2 = v₂).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S)
        (t := (Finset.univ : Finset V₂)) (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _v₂ : V₂, G₁.distIndepNum k := Finset.sum_le_sum fun v₂ _ ↦ hfiber v₂
    _ = G₁.distIndepNum k * Fintype.card V₂ := by simp [mul_comm]

/-- Upper bound on the $k$-independence number of a Cartesian product:
$\alpha_k(G_1 \square G_2) \le \min(\alpha_k(G_1)|V(G_2)|, \alpha_k(G_2)|V(G_1)|)$. -/
theorem distIndepNum_boxProd_le_min {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁ □ G₂).distIndepNum k ≤
      min (G₁.distIndepNum k * Fintype.card V₂) (G₂.distIndepNum k * Fintype.card V₁) := by
  refine le_min (distIndepNum_boxProd_le_mul_card G₁ G₂ k) ?_
  rw [distIndepNum_congr (boxProdComm G₁ G₂) k]
  exact distIndepNum_boxProd_le_mul_card G₂ G₁ k

/-- Vizing's lower bound for the independence number of a Cartesian product:
$\alpha(G_1)\alpha(G_2) + \min(|V_1| - \alpha(G_1), |V_2| - \alpha(G_2)) \le
\alpha(G_1 \square G_2)$. -/
theorem vizing_indepNum_boxProd_lower {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.indepNum * G₂.indepNum +
        min (Fintype.card V₁ - G₁.indepNum) (Fintype.card V₂ - G₂.indepNum) ≤
      (G₁ □ G₂).indepNum := by
  classical
  obtain ⟨S₁, hS₁⟩ := G₁.exists_isNIndepSet_indepNum
  obtain ⟨S₂, hS₂⟩ := G₂.exists_isNIndepSet_indepNum
  let m := min (Fintype.card V₁ - G₁.indepNum) (Fintype.card V₂ - G₂.indepNum)
  have hm₁ : m ≤ (Finset.univ \ S₁).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₁.card_eq]
    exact min_le_left _ _
  have hm₂ : m ≤ (Finset.univ \ S₂).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₂.card_eq]
    exact min_le_right _ _
  obtain ⟨T₁, hT₁_sub, hT₁_card⟩ := Finset.exists_subset_card_eq hm₁
  obtain ⟨T₂, hT₂_sub, hT₂_card⟩ := Finset.exists_subset_card_eq hm₂
  let e₁ : Fin m ≃ T₁ := (T₁.equivFinOfCardEq hT₁_card).symm
  let e₂ : Fin m ≃ T₂ := (T₂.equivFinOfCardEq hT₂_card).symm
  let f : Fin m ↪ V₁ × V₂ :=
    ⟨fun i ↦ ((e₁ i).1, (e₂ i).1), fun i j hij ↦ e₁.injective (Subtype.ext (congrArg Prod.fst hij))⟩
  let D : Finset (V₁ × V₂) := (Finset.univ : Finset (Fin m)).map f
  have hD_notMem : ∀ x ∈ D, x.1 ∉ S₁ ∧ x.2 ∉ S₂ := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact ⟨(Finset.mem_sdiff.mp (hT₁_sub (e₁ i).2)).2,
      (Finset.mem_sdiff.mp (hT₂_sub (e₂ i).2)).2⟩
  have hdisj : Disjoint (S₁ ×ˢ S₂) D := by
    rw [Finset.disjoint_left]
    intro x hxS hxD
    exact (hD_notMem x hxD).1 (Finset.mem_product.mp hxS).1
  have hind : (G₁ □ G₂).IsIndepSet (((S₁ ×ˢ S₂) ∪ D : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    intro x hx y hy hne hadj
    simp only [Finset.coe_union, Finset.coe_product, Set.mem_union, Set.mem_prod,
      Finset.mem_coe] at hx hy
    rcases hx with ⟨hx1, hx2⟩ | hxD
    · rcases hy with ⟨hy1, hy2⟩ | hyD
      · rcases boxProd_adj.mp hadj with ⟨hG₁, hEq⟩ | ⟨hG₂, hEq⟩
        · exact hS₁.isIndepSet (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hy1) hG₁.ne hG₁
        · exact hS₂.isIndepSet (Finset.mem_coe.mpr hx2) (Finset.mem_coe.mpr hy2) hG₂.ne hG₂
      · obtain ⟨hy1, hy2⟩ := hD_notMem y hyD
        rcases boxProd_adj.mp hadj with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact hy2 (hEq ▸ hx2)
        · exact hy1 (hEq ▸ hx1)
    · rcases hy with ⟨hy1, hy2⟩ | hyD
      · obtain ⟨hx1, hx2⟩ := hD_notMem x hxD
        rcases boxProd_adj.mp hadj with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact hx2 (hEq.symm ▸ hy2)
        · exact hx1 (hEq.symm ▸ hy1)
      · rcases Finset.mem_map.mp hxD with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hyD with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h ↦ hne (congrArg f h)
        rcases boxProd_adj.mp hadj with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact hij (e₂.injective (Subtype.ext hEq))
        · exact hij (e₁.injective (Subtype.ext hEq))
  calc
    G₁.indepNum * G₂.indepNum + m = S₁.card * S₂.card + D.card := by
      rw [hS₁.card_eq, hS₂.card_eq]
      simp [D]
    _ = ((S₁ ×ˢ S₂) ∪ D).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product]
    _ ≤ (G₁ □ G₂).indepNum := hind.card_le_indepNum

/-- Vizing's upper bound for the independence number of a Cartesian product:
$\alpha(G_1 \square G_2) \le \min(\alpha(G_1)|V_2|, \alpha(G_2)|V_1|)$. -/
theorem vizing_indepNum_boxProd_upper {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ □ G₂).indepNum ≤
      min (G₁.indepNum * Fintype.card V₂) (G₂.indepNum * Fintype.card V₁) := by
  simpa only [distIndepNum_one] using distIndepNum_boxProd_le_min G₁ G₂ 1

/-- Vizing's theorem bounding the independence number of the Cartesian product `G₁ □ G₂`. -/
theorem vizing_indepNum_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.indepNum * G₂.indepNum +
        min (Fintype.card V₁ - G₁.indepNum) (Fintype.card V₂ - G₂.indepNum) ≤
      (G₁ □ G₂).indepNum ∧
    (G₁ □ G₂).indepNum ≤
      min (G₁.indepNum * Fintype.card V₂) (G₂.indepNum * Fintype.card V₁) :=
  ⟨vizing_indepNum_boxProd_lower G₁ G₂, vizing_indepNum_boxProd_upper G₁ G₂⟩

/-- For complete graphs on finite vertex types, Vizing's lower and upper bounds coincide,
yielding the exact value
`((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).indepNum =
min (Fintype.card V₁) (Fintype.card V₂)`. -/
theorem indepNum_boxProd_top {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] :
    ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).indepNum =
      min (Fintype.card V₁) (Fintype.card V₂) := by
  by_cases h1 : Nonempty V₁
  · by_cases h2 : Nonempty V₂
    · obtain ⟨hlo, hhi⟩ := vizing_indepNum_boxProd (⊤ : SimpleGraph V₁) (⊤ : SimpleGraph V₂)
      have h1' : (⊤ : SimpleGraph V₁).indepNum = 1 := by
        rw [← distIndepNum_one, distIndepNum_top le_rfl]
      have h2' : (⊤ : SimpleGraph V₂).indepNum = 1 := by
        rw [← distIndepNum_one, distIndepNum_top le_rfl]
      have hc1 : 1 ≤ Fintype.card V₁ := Fintype.card_pos
      have hc2 : 1 ≤ Fintype.card V₂ := Fintype.card_pos
      rw [h1', h2'] at hlo hhi
      omega
    · have : IsEmpty V₂ := not_nonempty_iff.mp h2
      rw [← distIndepNum_one, distIndepNum_of_isEmpty]
      simp
  · have : IsEmpty V₁ := not_nonempty_iff.mp h1
    rw [← distIndepNum_one, distIndepNum_of_isEmpty]
    simp

/-- The `k = 1` specialization of the lower bound: `G₁.indepNum * G₂.indepNum ≤ (G₁ □ G₂).indepNum`.
-/
theorem indepNum_mul_le_boxProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.indepNum * G₂.indepNum ≤ (G₁ □ G₂).indepNum := by
  simpa only [distIndepNum_one] using distIndepNum_mul_le_boxProd G₁ G₂ 1

/-- Jha–Slutzki bounds (the `k = 1` specialization) for the independence number of a Cartesian
product. -/
theorem jha_slutzki_indepNum_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.indepNum * G₂.indepNum ≤ (G₁ □ G₂).indepNum ∧
      (G₁ □ G₂).indepNum ≤
        min (G₁.indepNum * Fintype.card V₂) (G₂.indepNum * Fintype.card V₁) :=
  ⟨indepNum_mul_le_boxProd G₁ G₂, vizing_indepNum_boxProd_upper G₁ G₂⟩

end Bounds

/-! ### 3. Examples on Complete and Edgeless Graphs -/

section Examples

/-- For complete graphs `⊤` on nonempty vertex types and `k ≥ 2`,
`((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).distIndepNum k = 1` and coincides with the
lower bound `(⊤ : SimpleGraph V₁).distIndepNum k * (⊤ : SimpleGraph V₂).distIndepNum k`. -/
theorem distIndepNum_boxProd_top {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂] {k : ℕ}
    (hk : 2 ≤ k) :
    ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).distIndepNum k = 1 ∧
      ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).distIndepNum k =
        (⊤ : SimpleGraph V₁).distIndepNum k * (⊤ : SimpleGraph V₂).distIndepNum k := by
  have htop : ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).graphPower k = ⊤ := by
    ext x y
    simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
    intro _
    rw [edist_boxProd]
    have h1 : (⊤ : SimpleGraph V₁).edist x.1 y.1 ≤ 1 := by
      by_cases hx : x.1 = y.1
      · simp [hx]
      · simp [edist_top_of_ne hx]
    have h2 : (⊤ : SimpleGraph V₂).edist x.2 y.2 ≤ 1 := by
      by_cases hy : x.2 = y.2
      · simp [hy]
      · simp [edist_top_of_ne hy]
    calc
      (⊤ : SimpleGraph V₁).edist x.1 y.1 + (⊤ : SimpleGraph V₂).edist x.2 y.2 ≤ 1 + 1 :=
        add_le_add h1 h2
      _ = ((2 : ℕ) : ℕ∞) := by norm_num
      _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hk
  have hval : ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).distIndepNum k = 1 := by
    rw [distIndepNum_def, htop, ← distIndepNum_one, distIndepNum_top le_rfl]
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  refine ⟨hval, ?_⟩
  rw [hval, distIndepNum_top hk1, distIndepNum_top hk1, one_mul]

/-- For `G₁ = G₂ = K₂` and `k = 2`, `((⊤ □ ⊤)).distIndepNum 2 = 1`, strictly less than the upper
bound `2`. -/
theorem distIndepNum_boxProd_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).distIndepNum 2 = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).distIndepNum 2 <
        min ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2))
          ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2)) ∧
      min ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2)) = 2 := by
  have hval : ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).distIndepNum 2 = 1 :=
    (distIndepNum_boxProd_top (V₁ := Fin 2) (V₂ := Fin 2) le_rfl).1
  have hupp :
      min ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2))
        ((⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * Fintype.card (Fin 2)) = 2 := by
    rw [distIndepNum_top (by decide : 1 ≤ 2), Fintype.card_fin]
    norm_num
  exact ⟨hval, by omega, hupp⟩

/-- When the left factor is edgeless (`⊥`), the lower and upper bounds on
`((⊥ : SimpleGraph V₁) □ G₂).distIndepNum k` coincide. -/
theorem distIndepNum_boxProd_bot_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₂ : SimpleGraph V₂) (k : ℕ) :
    ((⊥ : SimpleGraph V₁) □ G₂).distIndepNum k =
        (⊥ : SimpleGraph V₁).distIndepNum k * G₂.distIndepNum k ∧
      (⊥ : SimpleGraph V₁).distIndepNum k * G₂.distIndepNum k =
        min ((⊥ : SimpleGraph V₁).distIndepNum k * Fintype.card V₂)
          (G₂.distIndepNum k * Fintype.card V₁) := by
  have hlo := distIndepNum_mul_le_boxProd (⊥ : SimpleGraph V₁) G₂ k
  have hhi := distIndepNum_boxProd_le_min (⊥ : SimpleGraph V₁) G₂ k
  have heq :
      (⊥ : SimpleGraph V₁).distIndepNum k * G₂.distIndepNum k =
        min ((⊥ : SimpleGraph V₁).distIndepNum k * Fintype.card V₂)
          (G₂.distIndepNum k * Fintype.card V₁) := by
    rw [distIndepNum_bot]
    have hle : G₂.distIndepNum k ≤ Fintype.card V₂ := G₂.distIndepNum_le_card k
    have hmul : G₂.distIndepNum k * Fintype.card V₁ ≤ Fintype.card V₁ * Fintype.card V₂ := by
      rw [mul_comm (Fintype.card V₁) (Fintype.card V₂)]
      exact Nat.mul_le_mul_right _ hle
    rw [min_eq_right hmul, mul_comm]
  exact ⟨le_antisymm (hhi.trans_eq heq.symm) hlo, heq⟩

/-- When the right factor is edgeless (`⊥`), the lower and upper bounds on
`(G₁ □ (⊥ : SimpleGraph V₂)).distIndepNum k` coincide. -/
theorem distIndepNum_boxProd_bot_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (k : ℕ) :
    (G₁ □ (⊥ : SimpleGraph V₂)).distIndepNum k =
        G₁.distIndepNum k * (⊥ : SimpleGraph V₂).distIndepNum k ∧
      G₁.distIndepNum k * (⊥ : SimpleGraph V₂).distIndepNum k =
        min (G₁.distIndepNum k * Fintype.card V₂)
          ((⊥ : SimpleGraph V₂).distIndepNum k * Fintype.card V₁) := by
  have hlo := distIndepNum_mul_le_boxProd G₁ (⊥ : SimpleGraph V₂) k
  have hhi := distIndepNum_boxProd_le_min G₁ (⊥ : SimpleGraph V₂) k
  have heq :
      G₁.distIndepNum k * (⊥ : SimpleGraph V₂).distIndepNum k =
        min (G₁.distIndepNum k * Fintype.card V₂)
          ((⊥ : SimpleGraph V₂).distIndepNum k * Fintype.card V₁) := by
    rw [distIndepNum_bot]
    have hle : G₁.distIndepNum k ≤ Fintype.card V₁ := G₁.distIndepNum_le_card k
    have hmul : G₁.distIndepNum k * Fintype.card V₂ ≤ Fintype.card V₂ * Fintype.card V₁ := by
      rw [mul_comm (Fintype.card V₂) (Fintype.card V₁)]
      exact Nat.mul_le_mul_right _ hle
    rw [min_eq_left hmul]
  exact ⟨le_antisymm (hhi.trans_eq heq.symm) hlo, heq⟩

end Examples

/-! ### 4. Tightness Characterizations (Section 3 Remark) -/

section Remarks

private lemma natAbs_sub_le_half_of_same_side {m : ℕ} {i j : Fin (m + m + 2)}
    (h : decide (i.val ≤ m) = decide (j.val ≤ m)) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ m := by
  by_cases hi : i.val ≤ m
  · have hj : j.val ≤ m := by simpa [hi] using h
    omega
  · have hj : ¬ j.val ≤ m := by simpa [hi] using h
    have hi_lt : i.val < m + m + 2 := i.isLt
    have hj_lt : j.val < m + m + 2 := j.isLt
    omega

/-- For every even `k : ℕ`, `(pathGraph (k + 2)).distIndepNum k = 2`. -/
theorem distIndepNum_pathGraph_even {k : ℕ} (hk : Even k) :
    (pathGraph (k + 2)).distIndepNum k = 2 := by
  obtain ⟨m, rfl⟩ := hk
  refine le_antisymm ?_ ?_
  · rw [distIndepNum_le_iff]
    intro S hS
    have hpiece : ∀ b : Bool,
        (S.filter fun i : Fin (m + m + 2) ↦ decide (i.val ≤ m) = b).card ≤ 1 := by
      intro b
      rw [Finset.card_le_one_iff]
      intro i j hi hj
      rcases Finset.mem_filter.mp hi with ⟨hiS, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjb⟩
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hS (Finset.mem_coe.mpr hiS) (Finset.mem_coe.mpr hjS) hne
      have hle := natAbs_sub_le_half_of_same_side hjb.symm
      rw [edist_pathGraph] at hlt
      have hlt' : m + m < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := Nat.cast_lt.mp hlt
      omega
    calc
      S.card = ∑ b : Bool, (S.filter fun i : Fin (m + m + 2) ↦ decide (i.val ≤ m) = b).card := by
        simpa using Finset.card_eq_sum_card_fiberwise (f := fun i : Fin (m + m + 2) ↦
          decide (i.val ≤ m)) (s := S) (t := (Finset.univ : Finset Bool))
          (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _b : Bool, 1 := Finset.sum_le_sum fun b _ ↦ hpiece b
      _ = 2 := by decide
  · let a : Fin (m + m + 2) := ⟨0, by omega⟩
    let b : Fin (m + m + 2) := ⟨m + m + 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [a, b] at hv
      omega
    have hind : (pathGraph (m + m + 2)).IsDistIndepSet (m + m) (({a, b} :
        Finset (Fin (m + m + 2))) : Set (Fin (m + m + 2))) := by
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

/-- For every even `k : ℕ`, the lower bound is tight on `pathGraph (k + 2) □ pathGraph (k + 2)`,
with `(pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k = 4`. -/
theorem distIndepNum_boxProd_pathGraph_even {k : ℕ} (hk : Even k) :
    (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k =
        (pathGraph (k + 2)).distIndepNum k * (pathGraph (k + 2)).distIndepNum k ∧
      (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k = 4 := by
  have hpath := distIndepNum_pathGraph_even hk
  have hlo : 4 ≤ (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k := by
    calc
      4 = (pathGraph (k + 2)).distIndepNum k * (pathGraph (k + 2)).distIndepNum k := by
        rw [hpath]
      _ ≤ (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k :=
        distIndepNum_mul_le_boxProd _ _ k
  have hhi : (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k ≤ 4 := by
    obtain ⟨m, rfl⟩ := hk
    rw [distIndepNum_le_iff]
    intro S hS
    let f : Fin (m + m + 2) × Fin (m + m + 2) → Bool × Bool :=
      fun p ↦ (decide (p.1.val ≤ m), decide (p.2.val ≤ m))
    have hquad : ∀ b : Bool × Bool, (S.filter fun p ↦ f p = b).card ≤ 1 := by
      intro b
      rw [Finset.card_le_one_iff]
      intro p q hp hq
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpf⟩
      rcases Finset.mem_filter.mp hq with ⟨hqS, hqf⟩
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hS (Finset.mem_coe.mpr hpS) (Finset.mem_coe.mpr hqS) hne
      have hfb : f p = f q := hpf.trans hqf.symm
      have h1 : Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)) ≤ m :=
        natAbs_sub_le_half_of_same_side (congrArg Prod.fst hfb)
      have h2 : Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)) ≤ m :=
        natAbs_sub_le_half_of_same_side (congrArg Prod.snd hfb)
      rw [edist_boxProd, edist_pathGraph, edist_pathGraph] at hlt
      have hle : ((Int.natAbs ((p.1.val : ℤ) - (q.1.val : ℤ)) : ℕ∞) +
          (Int.natAbs ((p.2.val : ℤ) - (q.2.val : ℤ)) : ℕ∞)) ≤ ((m + m : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (add_le_add h1 h2)
      exact hlt.not_ge hle
    calc
      S.card = ∑ b : Bool × Bool, (S.filter fun p ↦ f p = b).card := by
        simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := S)
          (t := (Finset.univ : Finset (Bool × Bool))) (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _b : Bool × Bool, 1 := Finset.sum_le_sum fun b _ ↦ hquad b
      _ = 4 := by decide
  have heq4 : (pathGraph (k + 2) □ pathGraph (k + 2)).distIndepNum k = 4 := le_antisymm hhi hlo
  exact ⟨by rw [heq4, hpath], heq4⟩

/-- For every even `k : ℕ`, if `G₁` and `G₂` are both isomorphic to `pathGraph (k + 2)`, then
`(G₁ □ G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k` and equals `4`. -/
theorem distIndepNum_boxProd_iso_pathGraph_even {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (hk : Even k)
    (e₁ : G₁ ≃g pathGraph (k + 2)) (e₂ : G₂ ≃g pathGraph (k + 2)) :
    (G₁ □ G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k ∧
      (G₁ □ G₂).distIndepNum k = 4 := by
  let e : G₁ □ G₂ ≃g pathGraph (k + 2) □ pathGraph (k + 2) :=
    { toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
      map_rel_iff' := by
        intro x y
        simp only [boxProd_adj, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          RelIso.coe_fn_toEquiv, e₁.map_rel_iff, e₂.map_rel_iff, EmbeddingLike.apply_eq_iff_eq] }
  rw [distIndepNum_congr e k, distIndepNum_congr e₁ k, distIndepNum_congr e₂ k]
  exact distIndepNum_boxProd_pathGraph_even hk

/-- Characterization of equality in the Cartesian product lower bound:
`(G₁ □ G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k` holds if and only if
`G₁ □ G₂` admits a maximum `k`-independent set closed under coordinatewise swapping. -/
theorem distIndepNum_boxProd_eq_mul_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁ □ G₂).distIndepNum k = G₁.distIndepNum k * G₂.distIndepNum k ↔
      ∃ S : Finset (V₁ × V₂), (G₁ □ G₂).IsNDistIndepSet k ((G₁ □ G₂).distIndepNum k) S ∧
        ∀ u₁ u₂ v₁ v₂, (u₁, v₁) ∈ S → (u₂, v₂) ∈ S → (u₁, v₂) ∈ S ∧ (u₂, v₁) ∈ S := by
  classical
  constructor
  · intro heq
    obtain ⟨S₁, hS₁⟩ := G₁.exists_isNDistIndepSet_distIndepNum k
    obtain ⟨S₂, hS₂⟩ := G₂.exists_isNDistIndepSet_distIndepNum k
    refine ⟨S₁ ×ˢ S₂, ?_, ?_⟩
    · rw [isNDistIndepSet_iff]
      refine ⟨?_, ?_⟩
      · rw [isDistIndepSet_iff]
        intro x hx y hy hne
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
        rw [edist_boxProd]
        have h1 := isDistIndepSet_iff.mp hS₁.isDistIndepSet
        have h2 := isDistIndepSet_iff.mp hS₂.isDistIndepSet
        by_cases hx1 : x.1 = y.1
        · have hx2 : x.2 ≠ y.2 := fun h2' ↦ hne (Prod.ext hx1 h2')
          exact lt_of_lt_of_le (h2 hx.2 hy.2 hx2) le_add_self
        · exact lt_of_lt_of_le (h1 hx.1 hy.1 hx1) le_self_add
      · rw [Finset.card_product, hS₁.card_eq, hS₂.card_eq, heq]
    · intro u₁ u₂ v₁ v₂ h1 h2
      simp only [Finset.mem_product] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.2⟩, ⟨h2.1, h1.2⟩⟩
  · rintro ⟨S, hS, hrect⟩
    let S₁ : Finset V₁ := S.image Prod.fst
    let S₂ : Finset V₂ := S.image Prod.snd
    have hprod : S = S₁ ×ˢ S₂ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_product, Finset.mem_image, Prod.exists, S₁, S₂]
      constructor
      · intro huv
        exact ⟨⟨u, v, huv, rfl⟩, ⟨u, v, huv, rfl⟩⟩
      · rintro ⟨⟨u', v₁, h1, rfl⟩, ⟨u₂, v', h2, rfl⟩⟩
        exact (hrect u' u₂ v₁ v' h1 h2).1
    have hS₁_ind : G₁.IsDistIndepSet k (S₁ : Set V₁) := by
      rw [isDistIndepSet_iff]
      intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨⟨a₁, v₁⟩, h1, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨⟨a₂, v₂⟩, h2, rfl⟩
      have h2' : (a₂, v₁) ∈ S := (hrect a₁ a₂ v₁ v₂ h1 h2).2
      have hpne : (a₁, v₁) ≠ (a₂, v₁) := fun h ↦ hne (Prod.ext_iff.mp h).1
      have hed := isDistIndepSet_iff.mp hS.isDistIndepSet
        (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2') hpne
      simpa [edist_boxProd] using hed
    have hS₂_ind : G₂.IsDistIndepSet k (S₂ : Set V₂) := by
      rw [isDistIndepSet_iff]
      intro v₁ hv₁ v₂ hv₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨⟨u₁, b₁⟩, h1, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨⟨u₂, b₂⟩, h2, rfl⟩
      have h2' : (u₁, b₂) ∈ S := (hrect u₁ u₂ b₁ b₂ h1 h2).1
      have hpne : (u₁, b₁) ≠ (u₁, b₂) := fun h ↦ hne (Prod.ext_iff.mp h).2
      have hed := isDistIndepSet_iff.mp hS.isDistIndepSet
        (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2') hpne
      simpa [edist_boxProd] using hed
    have hle : (G₁ □ G₂).distIndepNum k ≤ G₁.distIndepNum k * G₂.distIndepNum k := by
      calc
        (G₁ □ G₂).distIndepNum k = S.card := hS.card_eq.symm
        _ = (S₁ ×ˢ S₂).card := by rw [hprod]
        _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
        _ ≤ G₁.distIndepNum k * G₂.distIndepNum k :=
          Nat.mul_le_mul hS₁_ind.card_le_distIndepNum hS₂_ind.card_le_distIndepNum
    exact le_antisymm hle (distIndepNum_mul_le_boxProd G₁ G₂ k)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n m), w.length = m
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | m + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn m (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n m = i + Fin.ofNat n (m + 1) := by
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod_mod, Nat.add_comm 1 m]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph_two_mul_add_one_le (k : ℕ) (i j : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).edist i j ≤ k := by
  match k with
  | 0 =>
    have : Subsingleton (Fin (2 * 0 + 1)) := Fin.subsingleton_iff_le_one.mpr le_rfl
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  | k' + 1 =>
    have hn : 3 ≤ 2 * (k' + 1) + 1 := by omega
    by_cases hle : (j - i).val ≤ k' + 1
    · obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
      have hEq : i + Fin.ofNat (2 * (k' + 1) + 1) (j - i).val = j := by
        have hfin : Fin.ofNat (2 * (k' + 1) + 1) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans (Nat.cast_le.mpr (by simpa [hw] using hle))
    · have hle' : (i - j).val ≤ k' + 1 := by
        have hne : i ≠ j := by
          intro h
          subst h
          simp at hle
        have hsum : (j - i).val + (i - j).val = 2 * (k' + 1) + 1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
            have h2 := Fin.coe_sub_iff_lt.mpr hlt
            omega
          · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
            have h2 := Fin.coe_sub_iff_lt.mpr hgt
            omega
        omega
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
      have hEq : j + Fin.ofNat (2 * (k' + 1) + 1) (i - j).val = i := by
        have hfin : Fin.ofNat (2 * (k' + 1) + 1) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans (Nat.cast_le.mpr (by simpa [hw] using hle'))

private lemma cycleGraph_half_step_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a b : Fin n}
    (h : b = a + 1) :
    min b.val (n - b.val) ≤ min a.val (n - a.val) + 1 ∧
      min a.val (n - a.val) ≤ min b.val (n - b.val) + 1 := by
  have h1 : b.val = (a.val + 1) % n := by
    rw [h, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases Nat.lt_or_ge (a.val + 1) n with hlt | hge
  · rw [h1, Nat.mod_eq_of_lt hlt]
    omega
  · have ha : a.val + 1 = n := by omega
    rw [h1, ha, Nat.mod_self]
    omega

private lemma walk_cycleGraph_min_le {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (w : (cycleGraph n).Walk i j) :
    min j.val (n - j.val) ≤ min i.val (n - i.val) + w.length := by
  have : NeZero n := ⟨by omega⟩
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hba | hab
    · have hstep := (cycleGraph_half_step_le hn hba).1
      omega
    · have hstep := (cycleGraph_half_step_le hn hab).2
      omega

/-- For every `k : ℕ`, the odd cycle `cycleGraph (2 * k + 1)` has `k`-independence number `1`. -/
theorem distIndepNum_cycleGraph_two_mul_add_one (k : ℕ) :
    (cycleGraph (2 * k + 1)).distIndepNum k = 1 := by
  have htop : (cycleGraph (2 * k + 1)).graphPower k = ⊤ := by
    ext i j
    simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
    intro _
    exact edist_cycleGraph_two_mul_add_one_le k i j
  rw [distIndepNum_def, htop, ← distIndepNum_one, distIndepNum_top le_rfl]

/-- For every `k ≥ 1`, the upper bound is tight on `K₂ □ C_{2k + 1}`, with
`((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k = 2`. -/
theorem distIndepNum_boxProd_top_fin_two_cycleGraph {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k =
        min ((⊤ : SimpleGraph (Fin 2)).distIndepNum k * Fintype.card (Fin (2 * k + 1)))
          ((cycleGraph (2 * k + 1)).distIndepNum k * Fintype.card (Fin 2)) ∧
      ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k = 2 := by
  have hupp_eq :
      min ((⊤ : SimpleGraph (Fin 2)).distIndepNum k * Fintype.card (Fin (2 * k + 1)))
        ((cycleGraph (2 * k + 1)).distIndepNum k * Fintype.card (Fin 2)) = 2 := by
    rw [distIndepNum_top hk, distIndepNum_cycleGraph_two_mul_add_one k,
      Fintype.card_fin, Fintype.card_fin, one_mul, one_mul]
    exact min_eq_right (by omega)
  have hhi :
      ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k ≤ 2 :=
    (distIndepNum_boxProd_le_min (⊤ : SimpleGraph (Fin 2)) (cycleGraph (2 * k + 1)) k).trans_eq
      hupp_eq
  let x : Fin 2 × Fin (2 * k + 1) := (0, 0)
  let y : Fin 2 × Fin (2 * k + 1) := (1, ⟨k, by omega⟩)
  have hxy : x ≠ y := by
    intro h
    have hf : (0 : Fin 2) = 1 := congrArg Prod.fst h
    revert hf; decide
  have hle_cy : (k : ℕ∞) ≤ (cycleGraph (2 * k + 1)).edist 0 ⟨k, by omega⟩ := by
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    have hw := walk_cycleGraph_min_le (by omega : 2 ≤ 2 * k + 1) w
    dsimp only [Fin.val_zero] at hw
    exact Nat.cast_le.mpr (by omega)
  have hed : (k : ℕ∞) < ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).edist x y := by
    rw [edist_boxProd, edist_top_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    calc
      (k : ℕ∞) < 1 + (k : ℕ∞) := by exact_mod_cast (by omega : k < 1 + k)
      _ ≤ 1 + (cycleGraph (2 * k + 1)).edist 0 ⟨k, by omega⟩ := add_le_add_right hle_cy 1
  have hind :
      ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).IsDistIndepSet k
        (({x, y} : Finset (Fin 2 × Fin (2 * k + 1))) : Set (Fin 2 × Fin (2 * k + 1))) := by
    rw [isDistIndepSet_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hed
    · rw [edist_comm]; exact hed
    · exact False.elim (hab rfl)
  have hlo :
      2 ≤ ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k := by
    simpa [Finset.card_pair hxy] using hind.card_le_distIndepNum
  have heq : ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1)).distIndepNum k = 2 :=
    le_antisymm hhi hlo
  exact ⟨heq.trans hupp_eq.symm, heq⟩

/-- For every `k ≥ 1`, if `G₁` is isomorphic to `K₂` and `G₂` is isomorphic to `C_{2k + 1}`,
then `(G₁ □ G₂).distIndepNum k` attains the upper bound
`min (G₁.distIndepNum k * Fintype.card V₂) (G₂.distIndepNum k * Fintype.card V₁)` and equals `2`.
-/
theorem distIndepNum_boxProd_iso_top_fin_two_cycleGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (hk : 1 ≤ k)
    (e₁ : G₁ ≃g (⊤ : SimpleGraph (Fin 2))) (e₂ : G₂ ≃g cycleGraph (2 * k + 1)) :
    (G₁ □ G₂).distIndepNum k =
        min (G₁.distIndepNum k * Fintype.card V₂) (G₂.distIndepNum k * Fintype.card V₁) ∧
      (G₁ □ G₂).distIndepNum k = 2 := by
  let e : G₁ □ G₂ ≃g (⊤ : SimpleGraph (Fin 2)) □ cycleGraph (2 * k + 1) :=
    { toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
      map_rel_iff' := by
        intro x y
        simp only [boxProd_adj, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          RelIso.coe_fn_toEquiv, e₁.map_rel_iff, e₂.map_rel_iff, EmbeddingLike.apply_eq_iff_eq] }
  rw [distIndepNum_congr e k, distIndepNum_congr e₁ k, distIndepNum_congr e₂ k,
    Fintype.card_congr e₁.toEquiv, Fintype.card_congr e₂.toEquiv]
  exact distIndepNum_boxProd_top_fin_two_cycleGraph hk

end Remarks

end Papers.arxiv_2205_15840
