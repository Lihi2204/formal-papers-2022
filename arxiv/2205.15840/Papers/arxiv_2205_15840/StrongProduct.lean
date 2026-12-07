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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.DistancePower

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric

/-!
# Strong Product Distance Powers and `k`-Independence Numbers

Formalization of Sections 1 and 2 ("Strong product") of Aida Abiad and Hidde Koerts,
*On the $k$-independence number of graph products* (`arXiv:2205.15840`). We establish the
extended-metric and connected-metric formulas for the strong product $G_1 \boxtimes G_2$, prove
that distance powers commute with the strong product, deduce
$\alpha(G_1^k \boxtimes G_2^k) = \alpha_k(G_1 \boxtimes G_2)$, prove Jha--Slutzki's
supermultiplicativity of the independence number under $\boxtimes$ and its extension to
$\alpha_k$, and verify the failure of power-product commutation for the Cartesian, tensor, and
lexicographic products on $K_2$ and $P_4$ at $k = 2$.

## Main declarations

- `Papers.arxiv_2205_15840.edist_strongProd`: extended walk distance formula
  $(G_1 \boxtimes G_2).\mathrm{edist}\; x\; y = \max(G_1.\mathrm{edist}\; x_1\; y_1,
  G_2.\mathrm{edist}\; x_2\; y_2)$.
- `Papers.arxiv_2205_15840.dist_strongProd_of_reachable`,
  `Papers.arxiv_2205_15840.dist_strongProd`: natural-number distance formulas under reachability
  and connectedness.
- `Papers.arxiv_2205_15840.graphPower_strongProd`:
  $G_1^{(k)} \boxtimes G_2^{(k)} = (G_1 \boxtimes G_2)^{(k)}$ for all $k \in \mathbb{N}$.
- `Papers.arxiv_2205_15840.indepNum_graphPower_strongProd`:
  $\alpha(G_1^{(k)} \boxtimes G_2^{(k)}) = \alpha_k(G_1 \boxtimes G_2)$ for all $k \in \mathbb{N}$.
- `Papers.arxiv_2205_15840.strongProd_indepNum_ge_mul`: Jha--Slutzki's supermultiplicativity
  bound $\alpha(G_1) \alpha(G_2) \le \alpha(G_1 \boxtimes G_2)$ for finite graphs.
- `Papers.arxiv_2205_15840.distIndepNum_mul_le_strongProd`: $\alpha_k(G_1)\alpha_k(G_2) \le
  \alpha_k(G_1 \boxtimes G_2)$ for finite graphs and all $k \in \mathbb{N}$.
- `Papers.arxiv_2205_15840.boxProd_graphPower_ne_graphPower_boxProd_fin_two_pathFour`,
  `Papers.arxiv_2205_15840.tensorProd_graphPower_ne_graphPower_tensorProd_fin_two_pathFour`,
  `Papers.arxiv_2205_15840.lexProd_graphPower_ne_graphPower_lexProd_fin_two_pathFour`:
  non-commutation witnesses for $k = 2$, $G_1 = K_2$, $G_2 = P_4$.
- `Papers.arxiv_2205_15840.distIndepNum_pathGraph_four_strongProd_two`: concrete sharpness and
  non-vacuity witness $\alpha_2(P_4 \boxtimes P_4) = 4$.

## Source correspondence

Corresponds to `On_the_k-independence_number_of_graph_products.tex`,
Sections 1 and 2:
- `\label{prop:strongproductgraphdistance}`: `Papers.arxiv_2205_15840.edist_strongProd`,
  `Papers.arxiv_2205_15840.dist_strongProd_of_reachable`,
  `Papers.arxiv_2205_15840.dist_strongProd`.
- `\label{lem:strongproductpowerequivalence}`: `Papers.arxiv_2205_15840.graphPower_strongProd`.
- `\label{cor:strongproductrelation}`: `Papers.arxiv_2205_15840.indepNum_graphPower_strongProd`.
- `\label{thm:product_graphs_strong_lower_bound}`:
  `Papers.arxiv_2205_15840.strongProd_indepNum_ge_mul`
  (Jha--Slutzki, *Appl. Math. Lett.* 7 (1994), Theorem 2.6) and
  `Papers.arxiv_2205_15840.distIndepNum_mul_le_strongProd`.
- Section 2, line 132 counterexamples ($k = 2$, $G_1 = K_2$, $G_2 = P_4$):
  `Papers.arxiv_2205_15840.boxProd_graphPower_ne_graphPower_boxProd_fin_two_pathFour`,
  `Papers.arxiv_2205_15840.tensorProd_graphPower_ne_graphPower_tensorProd_fin_two_pathFour`,
  `Papers.arxiv_2205_15840.lexProd_graphPower_ne_graphPower_lexProd_fin_two_pathFour`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15840

open SimpleGraph

/-! ### 1. Distances in the Strong Product -/

section Distance

/-- Extended distance in the strong product `G₁ ⊠ G₂` equals the maximum of the extended factor
distances. -/
theorem edist_strongProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ × V₂) :
    (G₁ ⊠ G₂).edist x y = max (G₁.edist x.1 y.1) (G₂.edist x.2 y.2) :=
  PaperLib.SimpleGraph.edist_strongProd G₁ G₂ x y

/-- Natural-number distance in the strong product `G₁ ⊠ G₂` equals the maximum of the factor
distances whenever both coordinate pairs are reachable. -/
theorem dist_strongProd_of_reachable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x y : V₁ × V₂} (h₁ : G₁.Reachable x.1 y.1)
    (h₂ : G₂.Reachable x.2 y.2) :
    (G₁ ⊠ G₂).dist x y = max (G₁.dist x.1 y.1) (G₂.dist x.2 y.2) :=
  PaperLib.SimpleGraph.dist_strongProd_of_reachable h₁ h₂

/-- Natural-number distance in the strong product of two connected graphs equals the maximum of the
factor distances. -/
theorem dist_strongProd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (x y : V₁ × V₂) :
    (G₁ ⊠ G₂).dist x y = max (G₁.dist x.1 y.1) (G₂.dist x.2 y.2) :=
  PaperLib.SimpleGraph.dist_strongProd h₁ h₂ x y

end Distance

/-! ### 2. Distance Powers and `k`-Independence of Strong Products -/

section PowerAndIndep

/-- Distance powers commute with the strong product: for every `k : ℕ`,
`G₁.graphPower k ⊠ G₂.graphPower k = (G₁ ⊠ G₂).graphPower k`. -/
theorem graphPower_strongProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (k : ℕ) :
    G₁.graphPower k ⊠ G₂.graphPower k = (G₁ ⊠ G₂).graphPower k := by
  ext x y
  simp only [strongProd_adj, graphPower_adj, edist_strongProd, max_le_iff]
  have h1' : x.1 = y.1 → G₁.edist x.1 y.1 ≤ k := fun h ↦ by simp [h]
  have h2' : x.2 = y.2 → G₂.edist x.2 y.2 ≤ k := fun h ↦ by simp [h]
  tauto

/-- For every `k : ℕ`, the independence number of `G₁.graphPower k ⊠ G₂.graphPower k` equals the
`k`-independence number of `G₁ ⊠ G₂`. -/
theorem indepNum_graphPower_strongProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (k : ℕ) :
    (G₁.graphPower k ⊠ G₂.graphPower k).indepNum = (G₁ ⊠ G₂).distIndepNum k := by
  rw [graphPower_strongProd, distIndepNum_def]

/-- Supermultiplicativity of the independence number under the strong product (Jha--Slutzki):
`G₁.indepNum * G₂.indepNum ≤ (G₁ ⊠ G₂).indepNum` for finite graphs. -/
theorem strongProd_indepNum_ge_mul {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.indepNum * G₂.indepNum ≤ (G₁ ⊠ G₂).indepNum := by
  obtain ⟨s, hs⟩ := G₁.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := G₂.exists_isNIndepSet_indepNum
  have hind : (G₁ ⊠ G₂).IsIndepSet ((s ×ˢ t : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
    intro p hp q hq hpq hadj
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hq
    rcases strongProd_adj.mp hadj with ⟨_, h1, h2⟩
    have h1eq : p.1 = q.1 := h1.resolve_right fun hadj1 ↦
      hs.isIndepSet hp.1 hq.1 (G₁.ne_of_adj hadj1) hadj1
    have h2eq : p.2 = q.2 := h2.resolve_right fun hadj2 ↦
      ht.isIndepSet hp.2 hq.2 (G₂.ne_of_adj hadj2) hadj2
    exact hpq (Prod.ext h1eq h2eq)
  simpa [Finset.card_product, hs.card_eq, ht.card_eq] using hind.card_le_indepNum

/-- Supermultiplicativity of the `k`-independence number under the strong product: for finite
graphs and all `k : ℕ`, `G₁.distIndepNum k * G₂.distIndepNum k ≤ (G₁ ⊠ G₂).distIndepNum k`. -/
theorem distIndepNum_mul_le_strongProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    G₁.distIndepNum k * G₂.distIndepNum k ≤ (G₁ ⊠ G₂).distIndepNum k := by
  rw [distIndepNum_def, distIndepNum_def, ← indepNum_graphPower_strongProd]
  exact strongProd_indepNum_ge_mul (G₁.graphPower k) (G₂.graphPower k)

end PowerAndIndep

/-! ### 3. Non-Equivalence Witnesses for Other Products and Sharpness Witness -/

section Witnesses

/-- Distance power of order `2` does not commute with the Cartesian product on `K₂` and `P₄`:
`((⊤ : SimpleGraph (Fin 2)).graphPower 2) □ ((pathGraph 4).graphPower 2)` has no edge between
`(0, 0)` and `(1, 1)`, whereas `((⊤ : SimpleGraph (Fin 2)) □ pathGraph 4).graphPower 2` does. -/
theorem boxProd_graphPower_ne_graphPower_boxProd_fin_two_pathFour :
    (⊤ : SimpleGraph (Fin 2)).graphPower 2 □ (pathGraph 4).graphPower 2 ≠
      ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 4).graphPower 2 := by
  intro h
  have hadj := congrArg (fun G ↦ G.Adj ((0 : Fin 2), (0 : Fin 4)) ((1 : Fin 2), (1 : Fin 4))) h
  have hL :
      ¬ ((⊤ : SimpleGraph (Fin 2)).graphPower 2 □ (pathGraph 4).graphPower 2).Adj (0, 0) (1, 1) :=
    by simp
  have hR :
      (((⊤ : SimpleGraph (Fin 2)) □ pathGraph 4).graphPower 2).Adj (0, 0) (1, 1) := by
    rw [graphPower_adj]
    refine ⟨by decide, ?_⟩
    rw [edist_boxProd, edist_top_of_ne (by decide), edist_pathGraph]
    norm_num
  exact hL (hadj.mpr hR)

/-- Distance power of order `2` does not commute with the tensor product on `K₂` and `P₄`:
`((⊤ : SimpleGraph (Fin 2)).graphPower 2).tensorProd ((pathGraph 4).graphPower 2)` has no edge
between `(0, 0)` and `(0, 2)`, whereas `((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph 4))`
has a length-`2` walk through `(1, 1)`. -/
theorem tensorProd_graphPower_ne_graphPower_tensorProd_fin_two_pathFour :
    ((⊤ : SimpleGraph (Fin 2)).graphPower 2).tensorProd ((pathGraph 4).graphPower 2) ≠
      ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph 4)).graphPower 2 := by
  intro h
  have hadj := congrArg (fun G ↦ G.Adj ((0 : Fin 2), (0 : Fin 4)) ((0 : Fin 2), (2 : Fin 4))) h
  have hL :
      ¬ (((⊤ : SimpleGraph (Fin 2)).graphPower 2).tensorProd
        ((pathGraph 4).graphPower 2)).Adj (0, 0) (0, 2) := by
    simp
  have hR :
      (((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph 4)).graphPower 2).Adj (0, 0) (0, 2) := by
    rw [graphPower_adj]
    have h01 : ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph 4)).Adj (0, 0) (1, 1) :=
      ⟨by decide, pathGraph_adj.mpr (.inl rfl)⟩
    have h12 : ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph 4)).Adj (1, 1) (0, 2) :=
      ⟨by decide, pathGraph_adj.mpr (.inl rfl)⟩
    exact ⟨by decide, (edist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))).trans_eq (by norm_num)⟩
  exact hL (hadj.mpr hR)

/-- Distance power of order `2` does not commute with the lexicographic product on `K₂` and `P₄`:
`((⊤ : SimpleGraph (Fin 2)).graphPower 2).lexProd ((pathGraph 4).graphPower 2)` has no edge
between `(0, 0)` and `(0, 3)`, whereas `((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4))`
has a length-`2` walk through `(1, 0)`. -/
theorem lexProd_graphPower_ne_graphPower_lexProd_fin_two_pathFour :
    ((⊤ : SimpleGraph (Fin 2)).graphPower 2).lexProd ((pathGraph 4).graphPower 2) ≠
      ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4)).graphPower 2 := by
  intro h
  have hadj := congrArg (fun G ↦ G.Adj ((0 : Fin 2), (0 : Fin 4)) ((0 : Fin 2), (3 : Fin 4))) h
  have hL :
      ¬ (((⊤ : SimpleGraph (Fin 2)).graphPower 2).lexProd
        ((pathGraph 4).graphPower 2)).Adj (0, 0) (0, 3) := by
    simp [lexProd_adj, graphPower_adj, edist_pathGraph]
    norm_num
  have hR :
      (((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4)).graphPower 2).Adj (0, 0) (0, 3) := by
    rw [graphPower_adj]
    have h01 : ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4)).Adj (0, 0) (1, 0) :=
      Or.inl (by decide)
    have h12 : ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4)).Adj (1, 0) (0, 3) :=
      Or.inl (by decide)
    exact ⟨by decide, (edist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))).trans_eq (by norm_num)⟩
  exact hL (hadj.mpr hR)

/-- Non-vacuity and sharpness witness instantiating
`Papers.arxiv_2205_15840.distIndepNum_mul_le_strongProd` on `pathGraph 4` at `k = 2`:
`α₂(P₄) · α₂(P₄) = 4 ≤ α₂(P₄ ⊠ P₄) = 4`. -/
theorem distIndepNum_pathGraph_four_strongProd_two :
    (pathGraph 4 ⊠ pathGraph 4).distIndepNum 2 = 4 := by
  refine le_antisymm ?_ ?_
  · rw [distIndepNum_le_iff]
    intro s hs
    let q : Fin 4 × Fin 4 → Fin 4 := fun p ↦ ⟨2 * (p.1.val / 2) + p.2.val / 2, by omega⟩
    have hinj : Set.InjOn q (s : Set (Fin 4 × Fin 4)) := by
      intro p₁ hp₁ p₂ hp₂ hq
      by_contra hne
      have hlt := isDistIndepSet_iff.mp hs hp₁ hp₂ hne
      rw [edist_strongProd, edist_pathGraph, edist_pathGraph, lt_max_iff] at hlt
      have hqval : 2 * (p₁.1.val / 2) + p₁.2.val / 2 = 2 * (p₂.1.val / 2) + p₂.2.val / 2 :=
        congrArg Fin.val hq
      have h1 : Int.natAbs ((p₁.1.val : ℤ) - (p₂.1.val : ℤ)) ≤ 2 := by omega
      have h2 : Int.natAbs ((p₁.2.val : ℤ) - (p₂.2.val : ℤ)) ≤ 2 := by omega
      rcases hlt with hlt1 | hlt2
      · exact (Nat.cast_le.mpr h1).not_gt hlt1
      · exact (Nat.cast_le.mpr h2).not_gt hlt2
    calc
      s.card = (s.image q).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
      _ = 4 := Fintype.card_fin 4
  · have hlow := distIndepNum_mul_le_strongProd (pathGraph 4) (pathGraph 4) 2
    rwa [distIndepNum_pathGraph_four_two] at hlow

end Witnesses

end Papers.arxiv_2205_15840
