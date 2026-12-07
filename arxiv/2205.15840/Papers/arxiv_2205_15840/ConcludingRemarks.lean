module

/- Source paper attribution (adapted work):
   Adapted from: Aida Abiad and Hidde Koerts, "On the k-independence number of graph products",
   arXiv:2205.15840 (2022-05-31), https://arxiv.org/abs/2205.15840v2.
   Copyright (c) 2022 Aida Abiad and Hidde Koerts, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2205_15840.CartesianProduct
public import Papers.arxiv_2205_15840.LexicographicProduct
public import Papers.arxiv_2205_15840.StrongProduct
public import Papers.arxiv_2205_15840.TensorProduct

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Product Comparison Chain, Separation Examples, and Distance-`k` Chromatic Bounds

Formalization of Section 6 ("Concluding remarks") of Aida Abiad and Hidde Koerts,
*On the $k$-independence number of graph products* (`arXiv:2205.15840`, `2022-05-31`,
`On_the_k-independence_number_of_graph_products.tex`,
lines 359–388).

## Main declarations

- **Product comparison chain**:
  `Papers.arxiv_2205_15840.distIndepNum_lexProd_le_strongProd`,
  `Papers.arxiv_2205_15840.distIndepNum_strongProd_le_boxProd`,
  `Papers.arxiv_2205_15840.distIndepNum_strongProd_le_tensorProd`, and
  `Papers.arxiv_2205_15840.distIndepNum_product_chain`
  ($\alpha_k(G_1 \cdot G_2) \le \alpha_k(G_1 \boxtimes G_2) \le
  \alpha_k(G_1 \square G_2), \alpha_k(G_1 \times G_2)$).
- **Strong product tightness for complete graphs and $P_3, K_{1,3}$ separation (line 377)**:
  `Papers.arxiv_2205_15840.distIndepNum_strongProd_top_eq_mul` (tightness of the strong product
  lower bound on complete graphs for $k > 1$),
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_pathThree_starFour`
  ($\alpha_2(P_3 \square K_{1,3}) = 3$),
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathThree_starFour`
  ($\alpha_2(P_3 \times K_{1,3}) = 2$),
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_lt_boxProd_pathThree_starFour`, and
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_lt_boxProd_pathThree_completeBipartite`.
- **Distance-$k$ chromatic number $\chi_k(G) = \chi(G^{(k)})$ and lower bounds (line 380)**:
  product monotonicity inequalities using `SimpleGraph.distChromaticNum`
  (`Papers.arxiv_2205_15840.distChromaticNum_boxProd_le_strongProd`,
  `Papers.arxiv_2205_15840.distChromaticNum_tensorProd_le_strongProd`,
  `Papers.arxiv_2205_15840.distChromaticNum_strongProd_le_lexProd`), Cartesian product chromatic
  lower bounds
  (`Papers.arxiv_2205_15840.card_prod_le_min_distIndepNum_mul_distChromaticNum_boxProd`,
  `Papers.arxiv_2205_15840.card_le_distIndepNum_mul_distChromaticNum_boxProd_left`,
  `Papers.arxiv_2205_15840.card_le_distIndepNum_mul_distChromaticNum_boxProd_right`,
  `Papers.arxiv_2205_15840.div_distIndepNum_le_distChromaticNum_boxProd`), strong product
  chromatic lower bound
  (`Papers.arxiv_2205_15840.div_distIndepNum_le_distChromaticNum_strongProd`),
  and lexicographic product chromatic lower bounds
  (`Papers.arxiv_2205_15840.card_prod_le_lexProd_distIndepNum_mul_distChromaticNum`,
  `Papers.arxiv_2205_15840.div_lexProd_distIndepNum_le_distChromaticNum_lexProd`,
  `Papers.arxiv_2205_15840.div_lexProd_indepNum_le_distChromaticNum_one_lexProd`).
- **Joint intended-domain non-vacuity witness**:
  `Papers.arxiv_2205_15840.joint_product_bounds_witness`.

## Source correspondence

Corresponds to `On_the_k-independence_number_of_graph_products.tex`,
Section 6 ("Concluding remarks", lines 359–388):
- `\label{rem:product_graphs_relation}`:
  `Papers.arxiv_2205_15840.distIndepNum_lexProd_le_strongProd`,
  `Papers.arxiv_2205_15840.distIndepNum_strongProd_le_boxProd`,
  `Papers.arxiv_2205_15840.distIndepNum_strongProd_le_tensorProd`,
  `Papers.arxiv_2205_15840.distIndepNum_product_chain`.
- Line 377 (tightness of `\label{thm:product_graphs_strong_lower_bound}` for complete graphs and
  $k > 1$): `Papers.arxiv_2205_15840.distIndepNum_strongProd_top_eq_mul`.
- Line 377 ($\alpha_2(P_3 \square K_{1,3}) > \alpha_2(P_3 \times K_{1,3})$):
  `Papers.arxiv_2205_15840.distIndepNum_boxProd_pathThree_starFour`,
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_pathThree_starFour`,
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_lt_boxProd_pathThree_starFour`,
  `Papers.arxiv_2205_15840.distIndepNum_tensorProd_lt_boxProd_pathThree_completeBipartite`.
- Line 380 (distance-$k$ chromatic number $\chi_k(G) = \chi(G^k)$ and lower bounds from product
  $\alpha_k$ upper bounds): `SimpleGraph.distChromaticNum` and the chromatic lower-bound
  theorems above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15840

open SimpleGraph

/-! ### 1. Product Comparison Chain (`rem:product_graphs_relation`) -/

section ProductRelation

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]

/-- Comparing spanning subgraphs yields
`(G₁.lexProd G₂).distIndepNum k ≤ (G₁ ⊠ G₂).distIndepNum k`. -/
theorem distIndepNum_lexProd_le_strongProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁.lexProd G₂).distIndepNum k ≤ (G₁ ⊠ G₂).distIndepNum k :=
  distIndepNum_anti_graph (strongProd_le_lexProd G₁ G₂) k

/-- Comparing spanning subgraphs yields
`(G₁ ⊠ G₂).distIndepNum k ≤ (G₁ □ G₂).distIndepNum k`. -/
theorem distIndepNum_strongProd_le_boxProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁ ⊠ G₂).distIndepNum k ≤ (G₁ □ G₂).distIndepNum k :=
  distIndepNum_anti_graph (boxProd_le_strongProd G₁ G₂) k

/-- Comparing spanning subgraphs yields
`(G₁ ⊠ G₂).distIndepNum k ≤ (G₁.tensorProd G₂).distIndepNum k`. -/
theorem distIndepNum_strongProd_le_tensorProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁ ⊠ G₂).distIndepNum k ≤ (G₁.tensorProd G₂).distIndepNum k :=
  distIndepNum_anti_graph (tensorProd_le_strongProd G₁ G₂) k

/-- **Product comparison chain**: for all finite graphs `G₁`, `G₂` and `k : ℕ`,
$\alpha_k(G_1 \cdot G_2) \le \alpha_k(G_1 \boxtimes G_2) \le \alpha_k(G_1 \square G_2)$ and
$\alpha_k(G_1 \boxtimes G_2) \le \alpha_k(G_1 \times G_2)$. -/
theorem distIndepNum_product_chain (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁.lexProd G₂).distIndepNum k ≤ (G₁ ⊠ G₂).distIndepNum k ∧
      (G₁ ⊠ G₂).distIndepNum k ≤ (G₁ □ G₂).distIndepNum k ∧
      (G₁ ⊠ G₂).distIndepNum k ≤ (G₁.tensorProd G₂).distIndepNum k :=
  ⟨distIndepNum_lexProd_le_strongProd G₁ G₂ k,
    distIndepNum_strongProd_le_boxProd G₁ G₂ k,
    distIndepNum_strongProd_le_tensorProd G₁ G₂ k⟩

end ProductRelation

/-! ### 2. Complete-Graph Tightness and `P₃, K_{1,3}` Separation -/

section TightnessAndSeparation

/-- For complete graphs `⊤` on nonempty vertex types and `k ≥ 2`, the strong-product lower bound
is tight: `((⊤ : SimpleGraph V₁) ⊠ (⊤ : SimpleGraph V₂)).distIndepNum k = 1`, matching
`(⊤ : SimpleGraph V₁).distIndepNum k * (⊤ : SimpleGraph V₂).distIndepNum k`. -/
theorem distIndepNum_strongProd_top_eq_mul {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    {k : ℕ} (hk : 2 ≤ k) :
    ((⊤ : SimpleGraph V₁) ⊠ (⊤ : SimpleGraph V₂)).distIndepNum k =
        (⊤ : SimpleGraph V₁).distIndepNum k * (⊤ : SimpleGraph V₂).distIndepNum k ∧
      ((⊤ : SimpleGraph V₁) ⊠ (⊤ : SimpleGraph V₂)).distIndepNum k = 1 := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hval : ((⊤ : SimpleGraph V₁) ⊠ (⊤ : SimpleGraph V₂)).distIndepNum k = 1 := by
    rw [top_strongProd_top, distIndepNum_top hk1]
  refine ⟨?_, hval⟩
  rw [hval, distIndepNum_top hk1, distIndepNum_top hk1, one_mul]

private def starGraphZeroFinFourIsoCompleteBipartite :
    starGraph (0 : Fin 4) ≃g completeBipartiteGraph Unit (Fin 3) where
  toFun
    | 0 => .inl ()
    | 1 => .inr 0
    | 2 => .inr 1
    | 3 => .inr 2
  invFun
    | .inl () => 0
    | .inr 0 => 1
    | .inr 1 => 2
    | .inr 2 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with u | i
    · cases u
      rfl
    · fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp

private lemma distIndepNum_starGraph_two :
    (starGraph (0 : Fin 4)).distIndepNum 2 = 1 := by
  have htop : (starGraph (0 : Fin 4)).graphPower 2 = ⊤ := by
    ext u v
    simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
    intro huv
    by_cases hu : u = 0
    · subst hu
      have hadj : (starGraph (0 : Fin 4)).Adj 0 v := starGraph_center_adj huv
      exact hadj.toWalk.edist_le.trans (by simp)
    · by_cases hv : v = 0
      · subst hv
        have hadj : (starGraph (0 : Fin 4)).Adj u 0 := starGraph_center_adj' huv.symm
        exact hadj.toWalk.edist_le.trans (by simp)
      · let w : (starGraph (0 : Fin 4)).Walk u v :=
          Walk.cons (starGraph_center_adj' (Ne.symm hu))
            (Walk.cons (starGraph_center_adj (Ne.symm hv)) .nil)
        exact w.edist_le.trans (by simp [w])
  rw [distIndepNum_def, htop, ← distIndepNum_one, distIndepNum_top le_rfl]

private lemma one_lt_edist_starGraph_of_ne {a b : Fin 4}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (1 : ℕ∞) < (starGraph (0 : Fin 4)).edist a b := by
  by_contra! hle
  rw [edist_le_one_iff_adj_or_eq, starGraph_adj] at hle
  rcases hle with ⟨_, ha0 | hb0⟩ | heq
  · exact ha ha0
  · exact hb hb0
  · exact hab heq

/-- Exact $2$-independence number of $P_3 \square K_{1,3}$:
`((pathGraph 3) □ (starGraph (0 : Fin 4))).distIndepNum 2 = 3`. -/
theorem distIndepNum_boxProd_pathThree_starFour :
    (pathGraph 3 □ starGraph (0 : Fin 4)).distIndepNum 2 = 3 := by
  refine le_antisymm ?_ ?_
  · calc
      (pathGraph 3 □ starGraph (0 : Fin 4)).distIndepNum 2
        ≤ min ((pathGraph 3).distIndepNum 2 * Fintype.card (Fin 4))
            ((starGraph (0 : Fin 4)).distIndepNum 2 * Fintype.card (Fin 3)) :=
          distIndepNum_boxProd_le_min (pathGraph 3) (starGraph (0 : Fin 4)) 2
      _ ≤ (starGraph (0 : Fin 4)).distIndepNum 2 * Fintype.card (Fin 3) := min_le_right _ _
      _ = 3 := by rw [distIndepNum_starGraph_two, Fintype.card_fin, one_mul]
  · let p₀ : Fin 3 × Fin 4 := (0, 1)
    let p₁ : Fin 3 × Fin 4 := (1, 2)
    let p₂ : Fin 3 × Fin 4 := (2, 3)
    let S : Finset (Fin 3 × Fin 4) := {p₀, p₁, p₂}
    have hcard : S.card = 3 := by decide
    have hind : (pathGraph 3 □ starGraph (0 : Fin 4)).IsDistIndepSet 2
        (S : Set (Fin 3 × Fin 4)) := by
      rw [isDistIndepSet_iff]
      intro u hu v hv huv
      have hu' : u = p₀ ∨ u = p₁ ∨ u = p₂ := by simpa [S] using hu
      have hv' : v = p₀ ∨ v = p₁ ∨ v = p₂ := by simpa [S] using hv
      have hfst : u.1 ≠ v.1 := by
        rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
          first | exact False.elim (huv rfl) | decide
      have hsnd : u.2 ≠ v.2 := by
        rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
          first | exact False.elim (huv rfl) | decide
      have hu0 : u.2 ≠ 0 := by
        rcases hu' with rfl | rfl | rfl <;> decide
      have hv0 : v.2 ≠ 0 := by
        rcases hv' with rfl | rfl | rfl <;> decide
      have h1 : (1 : ℕ∞) ≤ (pathGraph 3).edist u.1 v.1 :=
        Order.one_le_iff_pos.mpr (edist_pos_of_ne hfst)
      have h2 : (2 : ℕ∞) ≤ (starGraph (0 : Fin 4)).edist u.2 v.2 := by
        simpa [one_add_one_eq_two] using
          Order.add_one_le_of_lt (one_lt_edist_starGraph_of_ne hu0 hv0 hsnd)
      rw [edist_boxProd]
      calc
        (2 : ℕ∞) < 1 + 2 := by decide
        _ ≤ (pathGraph 3).edist u.1 v.1 + (starGraph (0 : Fin 4)).edist u.2 v.2 :=
          add_le_add h1 h2
    exact hcard.symm.trans_le hind.card_le_distIndepNum

private def pathThreeStarFourPar (p : Fin 3 × Fin 4) : Bool :=
  decide ((p.1.val % 2 = 0) ↔ p.2 = 0)

private lemma pathThreeStarFourPar_adj {p q : Fin 3 × Fin 4}
    (hadj : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Adj p q) :
    pathThreeStarFourPar p = pathThreeStarFourPar q := by
  rcases tensorProd_adj.mp hadj with ⟨h1, h2⟩
  have h1' := pathGraph_adj.mp h1
  have h2' := starGraph_adj.mp h2
  have hfst : (p.1.val % 2 = 0) ↔ ¬ (q.1.val % 2 = 0) := by omega
  have hsnd : (p.2 = 0) ↔ ¬ (q.2 = 0) := by
    rcases h2' with ⟨hne, hp0 | hq0⟩
    · simp only [hp0, true_iff]
      intro h
      exact hne (hp0.trans h.symm)
    · simp only [hq0, not_true_eq_false, iff_false]
      intro h
      exact hne (h.trans hq0.symm)
  simp only [pathThreeStarFourPar, decide_eq_decide]
  tauto

private lemma pathThreeStarFourPar_walk {p q : Fin 3 × Fin 4}
    (w : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Walk p q) :
    pathThreeStarFourPar p = pathThreeStarFourPar q := by
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih => exact (pathThreeStarFourPar_adj hadj).trans ih

private lemma edist_tensorProd_via_adj {a b : Fin 3 × Fin 4}
    (h : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Adj a b) :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).edist a b ≤ 1 :=
  h.toWalk.edist_le.trans (by simp)

private lemma edist_tensorProd_true_to_zero_zero {p : Fin 3 × Fin 4}
    (hp : pathThreeStarFourPar p = true) (hp20 : p ≠ (2, 0)) :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).edist p (0, 0) ≤ 1 := by
  rcases p with ⟨i, a⟩
  fin_cases i <;> fin_cases a
  · simp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact False.elim (hp20 rfl)
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp

private lemma edist_tensorProd_two_zero_to_true {q : Fin 3 × Fin 4}
    (hq : pathThreeStarFourPar q = true) :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).edist (2, 0) q ≤ 2 := by
  rcases q with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · have h21 : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Adj (2, 0) (1, 1) :=
      ⟨by decide, by decide⟩
    have h10 : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Adj (1, 1) (0, 0) :=
      ⟨by decide, by decide⟩
    exact ((Walk.cons h21 (Walk.cons h10 .nil)).edist_le).trans_eq (by norm_num)
  · simp [pathThreeStarFourPar] at hq
  · simp [pathThreeStarFourPar] at hq
  · simp [pathThreeStarFourPar] at hq
  · simp [pathThreeStarFourPar] at hq
  · exact (edist_tensorProd_via_adj ⟨by decide, by decide⟩).trans (by decide)
  · exact (edist_tensorProd_via_adj ⟨by decide, by decide⟩).trans (by decide)
  · exact (edist_tensorProd_via_adj ⟨by decide, by decide⟩).trans (by decide)
  · simp
  · simp [pathThreeStarFourPar] at hq
  · simp [pathThreeStarFourPar] at hq
  · simp [pathThreeStarFourPar] at hq

private lemma edist_tensorProd_false_to_one_zero {p : Fin 3 × Fin 4}
    (hp : pathThreeStarFourPar p = false) :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).edist p (1, 0) ≤ 1 := by
  rcases p with ⟨i, a⟩
  fin_cases i <;> fin_cases a
  · simp [pathThreeStarFourPar] at hp
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · simp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · simp [pathThreeStarFourPar] at hp
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩
  · exact edist_tensorProd_via_adj ⟨by decide, by decide⟩

private lemma edist_tensorProd_pathThree_starFour_le_two {p q : Fin 3 × Fin 4}
    (h : pathThreeStarFourPar p = pathThreeStarFourPar q) :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).edist p q ≤ 2 := by
  let G := (pathGraph 3).tensorProd (starGraph (0 : Fin 4))
  cases hp : pathThreeStarFourPar p
  · have hq : pathThreeStarFourPar q = false := h.symm.trans hp
    calc
      G.edist p q ≤ G.edist p (1, 0) + G.edist (1, 0) q := G.edist_triangle
      _ ≤ 1 + 1 := by
          rw [G.edist_comm (u := (1, 0))]
          exact add_le_add (edist_tensorProd_false_to_one_zero hp)
            (edist_tensorProd_false_to_one_zero hq)
      _ = 2 := by decide
  · have hq : pathThreeStarFourPar q = true := h.symm.trans hp
    by_cases hp20 : p = (2, 0)
    · subst hp20
      exact edist_tensorProd_two_zero_to_true hq
    · by_cases hq20 : q = (2, 0)
      · subst hq20
        rw [G.edist_comm]
        exact edist_tensorProd_two_zero_to_true hp
      · calc
          G.edist p q ≤ G.edist p (0, 0) + G.edist (0, 0) q := G.edist_triangle
          _ ≤ 1 + 1 := by
              rw [G.edist_comm (u := (0, 0))]
              exact add_le_add (edist_tensorProd_true_to_zero_zero hp hp20)
                (edist_tensorProd_true_to_zero_zero hq hq20)
          _ = 2 := by decide

/-- Exact $2$-independence number of $P_3 \times K_{1,3}$:
`((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).distIndepNum 2 = 2`. -/
theorem distIndepNum_tensorProd_pathThree_starFour :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).distIndepNum 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [distIndepNum_le_iff]
    intro S hS
    have hinj : Set.InjOn pathThreeStarFourPar (S : Set (Fin 3 × Fin 4)) := by
      intro p hp q hq hpar
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hS hp hq hne
      exact hlt.not_ge (edist_tensorProd_pathThree_starFour_le_two hpar)
    calc
      S.card = (S.image pathThreeStarFourPar).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Bool := Finset.card_le_univ _
      _ = 2 := Fintype.card_bool
  · let p₀ : Fin 3 × Fin 4 := (0, 0)
    let p₁ : Fin 3 × Fin 4 := (1, 0)
    have hne : p₀ ≠ p₁ := by decide
    have hnr : ¬ ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).Reachable p₀ p₁ := by
      rintro ⟨w⟩
      have hpar := pathThreeStarFourPar_walk w
      revert hpar
      decide
    have hind : ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).IsDistIndepSet 2
        (({p₀, p₁} : Finset (Fin 3 × Fin 4)) : Set (Fin 3 × Fin 4)) := by
      rw [isDistIndepSet_iff]
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv rfl)
      · rw [edist_eq_top_of_not_reachable hnr]
        exact ENat.natCast_lt_top 2
      · rw [edist_comm, edist_eq_top_of_not_reachable hnr]
        exact ENat.natCast_lt_top 2
      · exact False.elim (huv rfl)
    simpa [Finset.card_pair hne] using hind.card_le_distIndepNum

/-- Separation of the Cartesian and tensor $2$-independence numbers on $P_3$ and $K_{1,3}$:
$\alpha_2(P_3 \times K_{1,3}) = 2 < 3 = \alpha_2(P_3 \square K_{1,3})$, showing that
$\alpha(G_1 \square G_2) \le \alpha(G_1 \times G_2)$ does not extend to $k = 2$. -/
theorem distIndepNum_tensorProd_lt_boxProd_pathThree_starFour :
    ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).distIndepNum 2 <
      (pathGraph 3 □ starGraph (0 : Fin 4)).distIndepNum 2 := by
  rw [distIndepNum_tensorProd_pathThree_starFour, distIndepNum_boxProd_pathThree_starFour]
  decide

/-- The same separation stated directly on `completeBipartiteGraph Unit (Fin 3)` ($K_{1,3}$):
$\alpha_2(P_3 \times K_{1,3}) < \alpha_2(P_3 \square K_{1,3})$. -/
theorem distIndepNum_tensorProd_lt_boxProd_pathThree_completeBipartite :
    ((pathGraph 3).tensorProd (completeBipartiteGraph Unit (Fin 3))).distIndepNum 2 <
      (pathGraph 3 □ completeBipartiteGraph Unit (Fin 3)).distIndepNum 2 := by
  let eBox : pathGraph 3 □ starGraph (0 : Fin 4) ≃g
      pathGraph 3 □ completeBipartiteGraph Unit (Fin 3) :=
    { toEquiv := (Equiv.refl (Fin 3)).prodCongr starGraphZeroFinFourIsoCompleteBipartite.toEquiv
      map_rel_iff' {x y} := by
        simp only [boxProd_adj, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst,
          Prod.map_snd, RelIso.coe_fn_toEquiv,
          starGraphZeroFinFourIsoCompleteBipartite.map_rel_iff,
          EmbeddingLike.apply_eq_iff_eq] }
  let eTen : (pathGraph 3).tensorProd (starGraph (0 : Fin 4)) ≃g
      (pathGraph 3).tensorProd (completeBipartiteGraph Unit (Fin 3)) :=
    Iso.tensorProdCongr Iso.refl starGraphZeroFinFourIsoCompleteBipartite
  rw [← distIndepNum_congr eTen 2, ← distIndepNum_congr eBox 2]
  exact distIndepNum_tensorProd_lt_boxProd_pathThree_starFour

end TightnessAndSeparation

/-! ### 3. Distance-`k` Chromatic Number Product Lower Bounds -/

section ProductChromaticBounds

variable {V₁ V₂ : Type*}

/-- Spanning-subgraph monotonicity for distance-$k$ chromatic numbers:
`(G₁ □ G₂).distChromaticNum k ≤ (G₁ ⊠ G₂).distChromaticNum k`. -/
theorem distChromaticNum_boxProd_le_strongProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (k : ℕ) :
    (G₁ □ G₂).distChromaticNum k ≤ (G₁ ⊠ G₂).distChromaticNum k :=
  distChromaticNum_mono_graph (boxProd_le_strongProd G₁ G₂) k

/-- Spanning-subgraph monotonicity for distance-$k$ chromatic numbers:
`(G₁.tensorProd G₂).distChromaticNum k ≤ (G₁ ⊠ G₂).distChromaticNum k`. -/
theorem distChromaticNum_tensorProd_le_strongProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (k : ℕ) :
    (G₁.tensorProd G₂).distChromaticNum k ≤ (G₁ ⊠ G₂).distChromaticNum k :=
  distChromaticNum_mono_graph (tensorProd_le_strongProd G₁ G₂) k

/-- Spanning-subgraph monotonicity for distance-$k$ chromatic numbers:
`(G₁ ⊠ G₂).distChromaticNum k ≤ (G₁.lexProd G₂).distChromaticNum k`. -/
theorem distChromaticNum_strongProd_le_lexProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (k : ℕ) :
    (G₁ ⊠ G₂).distChromaticNum k ≤ (G₁.lexProd G₂).distChromaticNum k :=
  distChromaticNum_mono_graph (strongProd_le_lexProd G₁ G₂) k

/-- Lower bound on the distance-$k$ chromatic number of `G₁ □ G₂` induced by
`distIndepNum_boxProd_le_min`. -/
theorem card_prod_le_min_distIndepNum_mul_distChromaticNum_boxProd [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    Fintype.card V₁ * Fintype.card V₂ ≤
      min (G₁.distIndepNum k * Fintype.card V₂) (G₂.distIndepNum k * Fintype.card V₁) *
        ((G₁ □ G₂).distChromaticNum k).toNat := by
  have hbase := (G₁ □ G₂).card_le_distIndepNum_mul_toNat_distChromaticNum k
  rw [Fintype.card_prod] at hbase
  exact hbase.trans (Nat.mul_le_mul_right _ (distIndepNum_boxProd_le_min G₁ G₂ k))

/-- Left factor lower bound for the distance-$k$ chromatic number of `G₁ □ G₂`:
for `V₂` nonempty, `Fintype.card V₁ ≤ G₁.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat`. -/
theorem card_le_distIndepNum_mul_distChromaticNum_boxProd_left [Fintype V₁] [Finite V₂]
    [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    Fintype.card V₁ ≤ G₁.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat := by
  have : Fintype V₂ := Fintype.ofFinite V₂
  have hcard : Fintype.card V₁ * Fintype.card V₂ ≤
      (G₁.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat) * Fintype.card V₂ := by
    calc
      Fintype.card V₁ * Fintype.card V₂
        ≤ min (G₁.distIndepNum k * Fintype.card V₂) (G₂.distIndepNum k * Fintype.card V₁) *
            ((G₁ □ G₂).distChromaticNum k).toNat :=
          card_prod_le_min_distIndepNum_mul_distChromaticNum_boxProd G₁ G₂ k
      _ ≤ (G₁.distIndepNum k * Fintype.card V₂) * ((G₁ □ G₂).distChromaticNum k).toNat :=
          Nat.mul_le_mul_right _ (min_le_left _ _)
      _ = (G₁.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat) * Fintype.card V₂ := by
          ring
  exact Nat.le_of_mul_le_mul_right hcard Fintype.card_pos

/-- Right factor lower bound for the distance-$k$ chromatic number of `G₁ □ G₂`:
for `V₁` nonempty, `Fintype.card V₂ ≤ G₂.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat`. -/
theorem card_le_distIndepNum_mul_distChromaticNum_boxProd_right [Finite V₁] [Fintype V₂]
    [Nonempty V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    Fintype.card V₂ ≤ G₂.distIndepNum k * ((G₁ □ G₂).distChromaticNum k).toNat := by
  have : Fintype V₁ := Fintype.ofFinite V₁
  have h := card_le_distIndepNum_mul_distChromaticNum_boxProd_left G₂ G₁ k
  rwa [distChromaticNum_congr (boxProdComm G₂ G₁) k] at h

/-- Real-valued ratio lower bound on the distance-$k$ chromatic number of `G₁ □ G₂`:
$\max(|V_1|/\alpha_k(G_1), |V_2|/\alpha_k(G_2)) \le \chi_k(G_1 \square G_2)$. -/
theorem div_distIndepNum_le_distChromaticNum_boxProd [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    max ((Fintype.card V₁ : ℝ) / (G₁.distIndepNum k : ℝ))
        ((Fintype.card V₂ : ℝ) / (G₂.distIndepNum k : ℝ)) ≤
      (((G₁ □ G₂).distChromaticNum k).toNat : ℝ) := by
  refine max_le ?_ ?_
  · have hpos : (0 : ℝ) < (G₁.distIndepNum k : ℝ) := Nat.cast_pos.mpr (G₁.distIndepNum_pos k)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast card_le_distIndepNum_mul_distChromaticNum_boxProd_left G₁ G₂ k
  · have hpos : (0 : ℝ) < (G₂.distIndepNum k : ℝ) := Nat.cast_pos.mpr (G₂.distIndepNum_pos k)
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast card_le_distIndepNum_mul_distChromaticNum_boxProd_right G₁ G₂ k

/-- Real-valued ratio lower bound on the distance-$k$ chromatic number of `G₁ ⊠ G₂`:
$\max(|V_1|/\alpha_k(G_1), |V_2|/\alpha_k(G_2)) \le \chi_k(G_1 \boxtimes G_2)$. -/
theorem div_distIndepNum_le_distChromaticNum_strongProd [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    max ((Fintype.card V₁ : ℝ) / (G₁.distIndepNum k : ℝ))
        ((Fintype.card V₂ : ℝ) / (G₂.distIndepNum k : ℝ)) ≤
      (((G₁ ⊠ G₂).distChromaticNum k).toNat : ℝ) := by
  have hle : ((G₁ □ G₂).distChromaticNum k).toNat ≤ ((G₁ ⊠ G₂).distChromaticNum k).toNat := by
    refine ENat.toNat_le_of_le_natCast ?_
    rw [ENat.natCast_toNat ((G₁ ⊠ G₂).distChromaticNum_ne_top k)]
    exact distChromaticNum_boxProd_le_strongProd G₁ G₂ k
  exact (div_distIndepNum_le_distChromaticNum_boxProd G₁ G₂ k).trans (Nat.cast_le.mpr hle)

/-- Lower bound on the distance-$k$ chromatic number of `G₁.lexProd G₂` for `k ≥ 2` induced by
`distIndepNum_lexProd`. -/
theorem card_prod_le_lexProd_distIndepNum_mul_distChromaticNum [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card V₁ * Fintype.card V₂ ≤
      (G₁.distIndepNum k + isolatedCount G₁ * (G₂.distIndepNum k - 1)) *
        ((G₁.lexProd G₂).distChromaticNum k).toNat := by
  have hbase := (G₁.lexProd G₂).card_le_distIndepNum_mul_toNat_distChromaticNum k
  rwa [Fintype.card_prod, distIndepNum_lexProd G₁ G₂ hk] at hbase

/-- Real-valued ratio lower bound on the distance-$k$ chromatic number of `G₁.lexProd G₂` for
`k ≥ 2`: $|V_1||V_2| / (\alpha_k(G_1) + \iota(G_1)(\alpha_k(G_2) - 1)) \le
\chi_k(G_1 \cdot G_2)$. -/
theorem div_lexProd_distIndepNum_le_distChromaticNum_lexProd [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {k : ℕ} (hk : 2 ≤ k) :
    ((Fintype.card V₁ * Fintype.card V₂ : ℕ) : ℝ) /
        ((G₁.distIndepNum k + isolatedCount G₁ * (G₂.distIndepNum k - 1) : ℕ) : ℝ) ≤
      (((G₁.lexProd G₂).distChromaticNum k).toNat : ℝ) := by
  rw [← distIndepNum_lexProd G₁ G₂ hk]
  have h := (G₁.lexProd G₂).card_div_distIndepNum_le_toNat_distChromaticNum k
  rwa [Fintype.card_prod] at h

/-- Real-valued ratio lower bound on the distance-$1$ chromatic number of `G₁.lexProd G₂`
induced by the Geller--Stahl identity `(G₁.lexProd G₂).indepNum = G₁.indepNum * G₂.indepNum`:
$|V_1||V_2| / (\alpha(G_1)\alpha(G_2)) \le \chi_1(G_1 \cdot G_2)$. -/
theorem div_lexProd_indepNum_le_distChromaticNum_one_lexProd [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((Fintype.card V₁ * Fintype.card V₂ : ℕ) : ℝ) / ((G₁.indepNum * G₂.indepNum : ℕ) : ℝ) ≤
      (((G₁.lexProd G₂).distChromaticNum 1).toNat : ℝ) := by
  have h := (G₁.lexProd G₂).card_div_distIndepNum_le_toNat_distChromaticNum 1
  rwa [Fintype.card_prod, distIndepNum_one, indepNum_lexProd G₁ G₂] at h

end ProductChromaticBounds

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain witness certifying simultaneously the strong, Cartesian, tensor,
lexicographic, comparison-chain, and distance-$k$ chromatic bounds on concrete finite graph
products at $k = 2$. -/
theorem joint_product_bounds_witness :
    (pathGraph 4 ⊠ pathGraph 4).distIndepNum 2 = 4 ∧
      (pathGraph 3 □ starGraph (0 : Fin 4)).distIndepNum 2 = 3 ∧
      ((pathGraph 3).tensorProd (starGraph (0 : Fin 4))).distIndepNum 2 = 2 ∧
      (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).lexProd
        (pathGraph 4)).distIndepNum 2 = 3 ∧
      (4 : ℕ∞) ≤ (pathGraph 4 □ pathGraph 4).distChromaticNum 2 ∧
      (((pathGraph 4).lexProd (pathGraph 3)).distIndepNum 2 ≤
          (pathGraph 4 ⊠ pathGraph 3).distIndepNum 2 ∧
        (pathGraph 4 ⊠ pathGraph 3).distIndepNum 2 ≤
          (pathGraph 4 □ pathGraph 3).distIndepNum 2 ∧
        (pathGraph 4 ⊠ pathGraph 3).distIndepNum 2 ≤
          ((pathGraph 4).tensorProd (pathGraph 3)).distIndepNum 2) := by
  have hS := distIndepNum_pathGraph_four_strongProd_two
  have hB := distIndepNum_boxProd_pathThree_starFour
  have hT := distIndepNum_tensorProd_pathThree_starFour
  have hL := distIndepNum_lexProd_witness.1
  have hC : (4 : ℕ∞) ≤ (pathGraph 4 □ pathGraph 4).distChromaticNum 2 := by
    have h4 : (pathGraph 4 □ pathGraph 4).distIndepNum 2 = 4 :=
      (distIndepNum_boxProd_pathGraph_even even_two).2
    have hcard := (pathGraph 4 □ pathGraph 4).card_le_distIndepNum_mul_toNat_distChromaticNum 2
    rw [Fintype.card_prod, Fintype.card_fin, h4] at hcard
    have htoNat : 4 ≤ ((pathGraph 4 □ pathGraph 4).distChromaticNum 2).toNat := by omega
    calc
      (4 : ℕ∞) ≤ (((pathGraph 4 □ pathGraph 4).distChromaticNum 2).toNat : ℕ∞) :=
        Nat.cast_le.mpr htoNat
      _ = (pathGraph 4 □ pathGraph 4).distChromaticNum 2 :=
        ENat.natCast_toNat ((pathGraph 4 □ pathGraph 4).distChromaticNum_ne_top 2)
  exact ⟨hS, hB, hT, hL, hC, distIndepNum_product_chain (pathGraph 4) (pathGraph 3) 2⟩

end JointWitness

end Papers.arxiv_2205_15840
