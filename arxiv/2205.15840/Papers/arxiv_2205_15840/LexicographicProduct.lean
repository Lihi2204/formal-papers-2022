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
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import PaperLib.Combinatorics.SimpleGraph.LexProductMetric

/-!
# Lexicographic Product and Distance-k Independence Numbers

Formalization of Section 5 of Aida Abiad and Hidde Koerts,
*On the $k$-independence number of graph products* (`arXiv:2205.15840`, `2022-05-31`,
`On_the_k-independence_number_of_graph_products.tex`,
lines 286–358).

## Main declarations

- **Non-commutativity and classical independence number**:
  `Papers.arxiv_2205_15840.lexProd_not_comm_iso`,
  `Papers.arxiv_2205_15840.indepNum_lexProd`
  ($\alpha(G_1 \cdot G_2) = \alpha(G_1)\alpha(G_2)$), and the distance-$2$ failure witness
  `Papers.arxiv_2205_15840.distIndepNum_top_fin_two_lexProd_bot_fin_two_ne` ($k = 2$,
  $G_1 = K_2$, $G_2 = 2K_1$).
- **Disjoint unions and connected components**:
  `Papers.arxiv_2205_15840.distIndepNum_disjointUnion`,
  `Papers.arxiv_2205_15840.distIndepNum_eq_sum_of_iso_disjointUnion`, and
  `Papers.arxiv_2205_15840.distIndepNum_eq_sum_connectedComponent`.
- **Metric characterization of lexicographic products**:
  `Papers.arxiv_2205_15840.edist_lexProd_of_ne_fst`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_isIsolated`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_not_isIsolated`,
  `Papers.arxiv_2205_15840.edist_lexProd`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_degree_eq_zero`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_degree_pos`,
  `Papers.arxiv_2205_15840.edist_lexProd_degree`, together with natural-number distance
  counterparts `Papers.arxiv_2205_15840.dist_lexProd_of_ne_fst`,
  `Papers.arxiv_2205_15840.dist_lexProd_of_isIsolated`,
  `Papers.arxiv_2205_15840.dist_lexProd_of_not_isIsolated`,
  `Papers.arxiv_2205_15840.dist_lexProd_of_not_isIsolated_of_not_reachable`,
  `Papers.arxiv_2205_15840.dist_lexProd`, and `Papers.arxiv_2205_15840.dist_lexProd_degree`.
- **Isolated vertex count**: `Papers.arxiv_2205_15840.isolatedCount` ($\iota(G)$),
  `Papers.arxiv_2205_15840.isolatedCount_def`,
  `Papers.arxiv_2205_15840.isolatedCount_eq_card_filter`,
  `Papers.arxiv_2205_15840.isolatedCount_eq_of_iso`,
  `Papers.arxiv_2205_15840.isolatedCount_le_distIndepNum`,
  `Papers.arxiv_2205_15840.isolatedCount_bot`,
  `Papers.arxiv_2205_15840.isolatedCount_top`, and
  `Papers.arxiv_2205_15840.isolatedCount_sum_eq_add`.
- **Distance-$k$ independence number of lexicographic products ($k \ge 2$)**:
  `Papers.arxiv_2205_15840.distIndepNum_lexProd`
  ($\alpha_k(G_1 \cdot G_2) = \alpha_k(G_1) + \iota(G_1)(\alpha_k(G_2) - 1)$) and the concrete
  mixed-component witness `Papers.arxiv_2205_15840.distIndepNum_lexProd_witness` on
  $(K_2 \oplus 1K_1) \cdot P_4$ at $k = 2$.

## Source correspondence

Corresponds to `On_the_k-independence_number_of_graph_products.tex`,
Section 5:
- Line 288 (non-commutativity of the lexicographic product):
  `Papers.arxiv_2205_15840.lexProd_not_comm_iso`.
- `\label{thm:independence_number_lexicographic_product}`:
  `Papers.arxiv_2205_15840.indepNum_lexProd`.
- Line 296 example ($k = 2$, $G_1 = K_2$, $G_2 = 2K_1$):
  `Papers.arxiv_2205_15840.distIndepNum_top_fin_two_lexProd_bot_fin_two_ne`.
- `\label{prop:disjoint_union}`: `Papers.arxiv_2205_15840.distIndepNum_disjointUnion`,
  `Papers.arxiv_2205_15840.distIndepNum_eq_sum_of_iso_disjointUnion`, and
  `Papers.arxiv_2205_15840.distIndepNum_eq_sum_connectedComponent`.
- `\label{prop:lexicographicproductgraphdistance}`:
  `Papers.arxiv_2205_15840.edist_lexProd_of_ne_fst`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_isIsolated`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_not_isIsolated`,
  `Papers.arxiv_2205_15840.edist_lexProd`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_degree_eq_zero`,
  `Papers.arxiv_2205_15840.edist_lexProd_of_degree_pos`,
  `Papers.arxiv_2205_15840.edist_lexProd_degree`, and `.dist` counterparts
  (`Papers.arxiv_2205_15840.dist_lexProd_of_ne_fst`,
  `Papers.arxiv_2205_15840.dist_lexProd_of_isIsolated`,
  `Papers.arxiv_2205_15840.dist_lexProd_of_not_isIsolated`,
  `Papers.arxiv_2205_15840.dist_lexProd`, `Papers.arxiv_2205_15840.dist_lexProd_degree`).
- `\label{thm:product_graphs_lexicographic}`: `Papers.arxiv_2205_15840.isolatedCount`,
  `Papers.arxiv_2205_15840.distIndepNum_lexProd`, and
  `Papers.arxiv_2205_15840.distIndepNum_lexProd_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15840

open SimpleGraph

/-! ### 1. Classical Independence Number of Lexicographic Products -/

section ClassicalIndep

/-- The lexicographic product is not commutative even up to graph isomorphism:
`K₂ · 2K₁` is connected whereas `2K₁ · K₂` is disconnected. -/
theorem lexProd_not_comm_iso :
    IsEmpty (((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))) ≃g
      ((⊥ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 2)))) := by
  refine ⟨fun e ↦ ?_⟩
  let G := (⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))
  let H := (⊥ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 2))
  have hreachG : ∀ a b : Fin 2 × Fin 2, G.Reachable a b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    by_cases hfst : a₁ = b₁
    · subst hfst
      have hni : ¬ (⊤ : SimpleGraph (Fin 2)).IsIsolated a₁ := fun hiso ↦
        hiso (1 - a₁) (by fin_cases a₁ <;> decide)
      exact reachable_lexProd_same_fst_of_not_isIsolated (H := ⊥) hni a₂ b₂
    · exact (lexProd_adj.mpr (Or.inl hfst)).reachable
  have hreachH : H.Reachable (0, 0) (1, 0) := by
    simpa [e.apply_symm_apply] using (hreachG (e.symm (0, 0)) (e.symm (1, 0))).map e.toHom
  have hbot : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 :=
    (reachable_lexProd_of_ne_fst
      (by decide : ((0 : Fin 2), (0 : Fin 2)).1 ≠ ((1 : Fin 2), (0 : Fin 2)).1)).mp hreachH
  rcases hbot with ⟨p⟩
  cases p with
  | cons hadj _ => exact hadj

/-- **Geller--Stahl theorem** for the independence number of a lexicographic product:
`(G₁.lexProd G₂).indepNum = G₁.indepNum * G₂.indepNum` for all finite simple graphs `G₁`, `G₂`. -/
theorem indepNum_lexProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.lexProd G₂).indepNum = G₁.indepNum * G₂.indepNum := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (G₁.lexProd G₂).exists_isNIndepSet_indepNum
    let S₁ : Finset V₁ := S.image Prod.fst
    let fiber (u : V₁) : Finset V₂ := S.preimage (Prod.mk u) (Prod.mk_right_injective u).injOn
    have hS₁_indep : G₁.IsIndepSet (S₁ : Set V₁) := by
      intro u₁ hu₁ v₁ hv₁ huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨⟨_, u₂⟩, huS, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨⟨_, v₂⟩, hvS, rfl⟩
      exact hS.isIndepSet (Finset.mem_coe.mpr huS) (Finset.mem_coe.mpr hvS)
        (fun h ↦ huv (congrArg Prod.fst h)) (lexProd_adj.mpr (Or.inl hadj))
    have hfib_indep : ∀ u : V₁, G₂.IsIndepSet (fiber u : Set V₂) := by
      intro u w₁ hw₁ w₂ hw₂ hne hadj
      exact hS.isIndepSet (Finset.mem_coe.mpr (Finset.mem_preimage.mp (Finset.mem_coe.mp hw₁)))
        (Finset.mem_coe.mpr (Finset.mem_preimage.mp (Finset.mem_coe.mp hw₂)))
        (fun h ↦ hne (congrArg Prod.snd h)) (lexProd_adj_same_fst.mpr hadj)
    have hpart : S = S₁.biUnion fun u ↦ (fiber u).map ⟨Prod.mk u, Prod.mk_right_injective u⟩ := by
      ext ⟨u, w⟩
      simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_preimage,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, S₁, fiber]
      refine ⟨fun h ↦ ⟨u, Finset.mem_image.mpr ⟨(u, w), h, rfl⟩, w, h, rfl, rfl⟩, ?_⟩
      rintro ⟨_, _, w', hw', rfl, rfl⟩
      exact hw'
    have hdisj : Set.PairwiseDisjoint (S₁ : Set V₁)
        fun u ↦ (fiber u).map ⟨Prod.mk u, Prod.mk_right_injective u⟩ := by
      intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun p hpu hpv ↦ ?_
      rcases Finset.mem_map.mp hpu with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp hpv with ⟨w₂, _, hp⟩
      exact huv (congrArg Prod.fst hp).symm
    have hcard : S.card = ∑ u ∈ S₁, (fiber u).card := by
      rw [hpart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    calc
      (G₁.lexProd G₂).indepNum = S.card := hS.card_eq.symm
      _ = ∑ u ∈ S₁, (fiber u).card := hcard
      _ ≤ ∑ _u ∈ S₁, G₂.indepNum := Finset.sum_le_sum fun u _ ↦ (hfib_indep u).card_le_indepNum
      _ = S₁.card * G₂.indepNum := by simp
      _ ≤ G₁.indepNum * G₂.indepNum := Nat.mul_le_mul_right _ hS₁_indep.card_le_indepNum
  · obtain ⟨S₁, hS₁⟩ := G₁.exists_isNIndepSet_indepNum
    obtain ⟨S₂, hS₂⟩ := G₂.exists_isNIndepSet_indepNum
    have hprod : (G₁.lexProd G₂).IsIndepSet ((S₁ ×ˢ S₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
      rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv hne hadj
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hu hv
      rcases lexProd_adj.mp hadj with h1 | ⟨h1, h2⟩
      · exact hS₁.isIndepSet (Finset.mem_coe.mpr hu.1) (Finset.mem_coe.mpr hv.1) h1.ne h1
      · dsimp only at h1 h2; subst h1
        exact hS₂.isIndepSet (Finset.mem_coe.mpr hu.2) (Finset.mem_coe.mpr hv.2) h2.ne h2
    have hle := hprod.card_le_indepNum
    rwa [Finset.card_product, hS₁.card_eq, hS₂.card_eq] at hle

/-- Counterexample showing `indepNum_lexProd` does not extend directly to `k = 2`:
for `G₁ = K₂` and `G₂ = 2K₁`, `(G₁.lexProd G₂).distIndepNum 2 ≠ G₁.distIndepNum 2 *
G₂.distIndepNum 2`. -/
theorem distIndepNum_top_fin_two_lexProd_bot_fin_two_ne :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).distIndepNum 2 ≠
      (⊤ : SimpleGraph (Fin 2)).distIndepNum 2 * (⊥ : SimpleGraph (Fin 2)).distIndepNum 2 := by
  have hrhs : (⊤ : SimpleGraph (Fin 2)).distIndepNum 2 *
      (⊥ : SimpleGraph (Fin 2)).distIndepNum 2 = 2 := by
    rw [distIndepNum_top (by decide : 1 ≤ 2), distIndepNum_bot, Fintype.card_fin]
  have hlhs : ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).distIndepNum 2 ≤ 1 := by
    rw [distIndepNum_le_iff]
    intro S hS
    rw [Finset.card_le_one_iff]
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hx hy
    by_contra hne
    have hlt := isDistIndepSet_iff.mp hS (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hne
    have hed : ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).edist
        (x₁, x₂) (y₁, y₂) ≤ 2 := by
      by_cases hfst : x₁ = y₁
      · subst hfst
        have hni : ¬ (⊤ : SimpleGraph (Fin 2)).IsIsolated x₁ := fun hiso ↦
          hiso (1 - x₁) (by fin_cases x₁ <;> decide)
        exact SimpleGraph.edist_lexProd_same_fst_le_two hni x₂ y₂
      · exact ((lexProd_adj.mpr (Or.inl hfst)).toWalk.edist_le).trans (by simp)
    exact (lt_of_lt_of_le hlt hed).false
  omega

end ClassicalIndep

/-! ### 2. Distance-$k$ Independence Numbers of Disjoint Unions and Components -/

section DisjointUnion

private lemma exists_walk_disjointUnion {ι : Type*} {W : ι → Type*}
    {C : ∀ i, SimpleGraph (W i)} {x y : Σ i, W i} (p : (disjointUnion C).Walk x y) :
    ∃ h : x.1 = y.1, ∃ q : (C x.1).Walk x.2 (h ▸ y.2), q.length = p.length := by
  induction p with
  | nil => exact ⟨rfl, .nil, rfl⟩
  | @cons x z y hadj p' ih =>
    rcases x with ⟨i, u⟩; rcases z with ⟨j, w⟩; rcases y with ⟨k, v⟩
    obtain ⟨hxz, hadj'⟩ := (disjointUnion_adj C ⟨i, u⟩ ⟨j, w⟩).mp hadj
    obtain ⟨hzy, q', hlen⟩ := ih
    dsimp only at hxz hzy; subst hxz; subst hzy
    exact ⟨rfl, .cons hadj' q', by simp [hlen]⟩

private lemma edist_disjointUnion_of_ne {ι : Type*} {W : ι → Type*}
    (C : ∀ i, SimpleGraph (W i)) {x y : Σ i, W i} (h : x.1 ≠ y.1) :
    (disjointUnion C).edist x y = ⊤ :=
  edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ h (exists_walk_disjointUnion p).1

private lemma edist_disjointUnion_mk_mk {ι : Type*} {W : ι → Type*}
    (C : ∀ i, SimpleGraph (W i)) (i : ι) (u v : W i) :
    (disjointUnion C).edist ⟨i, u⟩ ⟨i, v⟩ = (C i).edist u v := by
  let emb : C i ↪g disjointUnion C :=
    { toFun := fun w ↦ ⟨i, w⟩, inj' := sigma_mk_injective,
      map_rel_iff' := disjointUnion_adj_mk_mk C i _ _ }
  refine le_antisymm (emb.toHom.edist_le u v) (le_sInf ?_)
  rintro _ ⟨p, rfl⟩
  obtain ⟨h, q, hlen⟩ := exists_walk_disjointUnion p
  dsimp only at h q; cases h
  exact q.edist_le.trans_eq (congrArg Nat.cast hlen)

private lemma graphPower_disjointUnion {ι : Type*} {W : ι → Type*}
    (C : ∀ i, SimpleGraph (W i)) (k : ℕ) :
    (disjointUnion C).graphPower k = disjointUnion fun i ↦ (C i).graphPower k := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [graphPower_adj, disjointUnion_adj, ne_eq]
  by_cases hij : i = j
  · subst hij; rw [edist_disjointUnion_mk_mk]
    exact ⟨fun ⟨hne, hed⟩ ↦ ⟨rfl, ⟨fun huv ↦ hne (by rw [huv]), hed⟩⟩,
      fun ⟨_, hne, hed⟩ ↦ ⟨fun h ↦ hne (by cases h; rfl), hed⟩⟩
  · rw [edist_disjointUnion_of_ne C (x := ⟨i, u⟩) (y := ⟨j, v⟩) hij]; simp [hij]

/-- **Disjoint union formula** for the $k$-independence number: for a finite family of finite
simple graphs `C i`, `(disjointUnion C).distIndepNum k = ∑ i : ι, (C i).distIndepNum k` for
every `k : ℕ`. -/
theorem distIndepNum_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (C : ∀ i, SimpleGraph (W i)) (k : ℕ) :
    (disjointUnion C).distIndepNum k = ∑ i : ι, (C i).distIndepNum k := by
  rw [distIndepNum_def, graphPower_disjointUnion, indepNum_disjointUnion]
  simp_rw [← distIndepNum_def]

/-- **Disjoint union formula up to isomorphism** (Proposition 5.2): if `G` is isomorphic to a
finite disjoint union `disjointUnion C`, then
`G.distIndepNum k = ∑ i : ι, (C i).distIndepNum k`. -/
theorem distIndepNum_eq_sum_of_iso_disjointUnion {V : Type*} {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Finite (W i)] {G : SimpleGraph V} {C : ∀ i, SimpleGraph (W i)}
    (e : G ≃g disjointUnion C) (k : ℕ) :
    G.distIndepNum k = ∑ i : ι, (C i).distIndepNum k := by
  rw [distIndepNum_congr e k, distIndepNum_disjointUnion]

private lemma cast_sigma_connectedComponent_val {V : Type*} {G : SimpleGraph V}
    {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (z : c₂) : (h ▸ z).1 = z.1 := by
  cases h; rfl

private def isoDisjointUnionConnectedComponent {V : Type*} (G : SimpleGraph V) :
    G ≃g disjointUnion fun c : G.ConnectedComponent ↦ c.toSimpleGraph where
  toEquiv :=
    { toFun := fun u ↦ ⟨G.connectedComponentMk u, ⟨u, ConnectedComponent.connectedComponentMk_mem⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨c, ⟨u, hu⟩⟩
        have h : G.connectedComponentMk u = c := hu
        subst h
        rfl }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, disjointUnion_adj]
    refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · change G.Adj u (h ▸ (⟨v, ConnectedComponent.connectedComponentMk_mem⟩ :
        G.connectedComponentMk v)).1 at hadj
      rwa [cast_sigma_connectedComponent_val h] at hadj
    · have hmk := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      refine ⟨hmk, ?_⟩
      change G.Adj u (hmk ▸ (⟨v, ConnectedComponent.connectedComponentMk_mem⟩ :
        G.connectedComponentMk v)).1
      rwa [cast_sigma_connectedComponent_val hmk]

/-- Connected-component decomposition of the $k$-independence number: for every finite simple graph
`G` and `k : ℕ`, `G.distIndepNum k = ∑ c : G.ConnectedComponent, c.toSimpleGraph.distIndepNum k`. -/
theorem distIndepNum_eq_sum_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (k : ℕ) :
    G.distIndepNum k = ∑ c : G.ConnectedComponent, c.toSimpleGraph.distIndepNum k := by
  rw [distIndepNum_congr (isoDisjointUnionConnectedComponent G) k, distIndepNum_disjointUnion]

end DisjointUnion

/-! ### 3. Metric Characterization of the Lexicographic Product -/

section LexProdDistance

variable {V₁ V₂ : Type*}

/-- Distance in a lexicographic product between vertices with distinct first coordinates equals
the extended distance in the base graph: `x.1 ≠ y.1` implies
`(G₁.lexProd G₂).edist x y = G₁.edist x.1 y.1`. -/
theorem edist_lexProd_of_ne_fst {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 ≠ y.1) :
    (G₁.lexProd G₂).edist x y = G₁.edist x.1 y.1 :=
  SimpleGraph.edist_lexProd_of_ne_fst h

/-- Distance in a lexicographic product within the fiber of an isolated base vertex reduces to
the extended distance in the fiber graph `G₂`. -/
theorem edist_lexProd_of_isIsolated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 = y.1) (hiso : G₁.IsIsolated x.1) :
    (G₁.lexProd G₂).edist x y = G₂.edist x.2 y.2 := by
  rcases x with ⟨u₁, u₂⟩; rcases y with ⟨v₁, v₂⟩; dsimp only at h hiso ⊢; subst h
  exact SimpleGraph.edist_lexProd_same_fst_of_isIsolated hiso u₂ v₂

/-- Distance in a lexicographic product within the fiber of a non-isolated base vertex equals
`min (G₂.edist x.2 y.2) 2`. -/
theorem edist_lexProd_of_not_isIsolated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 = y.1) (hni : ¬ G₁.IsIsolated x.1) :
    (G₁.lexProd G₂).edist x y = min (G₂.edist x.2 y.2) 2 := by
  rcases x with ⟨u₁, u₂⟩; rcases y with ⟨v₁, v₂⟩; dsimp only at h hni ⊢; subst h
  by_cases hu₂ : u₂ = v₂
  · subst hu₂; simp
  · by_cases hadj : G₂.Adj u₂ v₂
    · rw [SimpleGraph.edist_lexProd_same_fst_of_adj hadj, edist_eq_one_iff_adj.mpr hadj]; simp
    · rw [SimpleGraph.edist_lexProd_same_fst_of_not_adj hni hu₂ hadj]
      have h1lt : (1 : ℕ∞) < G₂.edist u₂ v₂ := by
        by_contra! hle
        rcases edist_le_one_iff_adj_or_eq.mp hle with h' | h'
        · exact hadj h'
        · exact hu₂ h'
      have h2le : (2 : ℕ∞) ≤ G₂.edist u₂ v₂ := by
        simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h1lt
      exact (min_eq_right h2le).symm

/-- Piecewise extended-distance formula for the lexicographic product `G₁.lexProd G₂` in `ℕ∞`
without finiteness or connectedness assumptions. -/
theorem edist_lexProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x y : V₁ × V₂) :
    (G₁.lexProd G₂).edist x y = by
      classical
      exact if x.1 ≠ y.1 then G₁.edist x.1 y.1
        else if G₁.IsIsolated x.1 then G₂.edist x.2 y.2
        else min (G₂.edist x.2 y.2) 2 := by
  classical
  split_ifs with hne hiso
  · exact edist_lexProd_of_ne_fst hne
  · exact edist_lexProd_of_isIsolated (not_not.mp hne) hiso
  · exact edist_lexProd_of_not_isIsolated (not_not.mp hne) hiso

/-- Distance in a lexicographic product within the fiber of a degree-`0` base vertex reduces to
the extended distance in the fiber graph `G₂`. -/
theorem edist_lexProd_of_degree_eq_zero {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} [Fintype (G₁.neighborSet x.1)]
    (h : x.1 = y.1) (hdeg : G₁.degree x.1 = 0) :
    (G₁.lexProd G₂).edist x y = G₂.edist x.2 y.2 :=
  edist_lexProd_of_isIsolated h ((G₁.degree_eq_zero x.1).mp hdeg)

/-- Distance in a lexicographic product within the fiber of a positive-degree base vertex equals
`min (G₂.edist x.2 y.2) 2`. -/
theorem edist_lexProd_of_degree_pos {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} [Fintype (G₁.neighborSet x.1)]
    (h : x.1 = y.1) (hdeg : 0 < G₁.degree x.1) :
    (G₁.lexProd G₂).edist x y = min (G₂.edist x.2 y.2) 2 :=
  edist_lexProd_of_not_isIsolated h ((G₁.degree_pos x.1).mp hdeg)

/-- Piecewise degree-form extended-distance formula for the lexicographic product `G₁.lexProd G₂`
matching the `degree = 0` and `0 < degree` cases. -/
theorem edist_lexProd_degree (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [G₁.LocallyFinite] (x y : V₁ × V₂) :
    (G₁.lexProd G₂).edist x y = by
      classical
      exact if x.1 ≠ y.1 then G₁.edist x.1 y.1
        else if G₁.degree x.1 = 0 then G₂.edist x.2 y.2
        else min (G₂.edist x.2 y.2) 2 := by
  classical
  split_ifs with hne hdeg
  · exact edist_lexProd_of_ne_fst hne
  · exact edist_lexProd_of_degree_eq_zero (not_not.mp hne) hdeg
  · exact edist_lexProd_of_degree_pos (not_not.mp hne) (Nat.pos_of_ne_zero hdeg)

/-- Natural-number distance in a lexicographic product between vertices with distinct first
coordinates equals `G₁.dist x.1 y.1`. -/
theorem dist_lexProd_of_ne_fst {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 ≠ y.1) :
    (G₁.lexProd G₂).dist x y = G₁.dist x.1 y.1 :=
  SimpleGraph.dist_lexProd_of_ne_fst h

/-- Natural-number distance in a lexicographic product within the fiber of an isolated base vertex
equals `G₂.dist x.2 y.2`. -/
theorem dist_lexProd_of_isIsolated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 = y.1) (hiso : G₁.IsIsolated x.1) :
    (G₁.lexProd G₂).dist x y = G₂.dist x.2 y.2 := by
  rcases x with ⟨u₁, u₂⟩; rcases y with ⟨v₁, v₂⟩; dsimp only at h hiso ⊢; subst h
  exact SimpleGraph.dist_lexProd_same_fst_of_isIsolated hiso u₂ v₂

/-- Natural-number distance in a lexicographic product within the fiber of a non-isolated base
vertex equals `min (G₂.dist x.2 y.2) 2` when `x.2` and `y.2` are reachable in `G₂`. -/
theorem dist_lexProd_of_not_isIsolated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 = y.1) (hni : ¬ G₁.IsIsolated x.1)
    (hr : G₂.Reachable x.2 y.2) :
    (G₁.lexProd G₂).dist x y = min (G₂.dist x.2 y.2) 2 := by
  rw [SimpleGraph.dist, edist_lexProd_of_not_isIsolated h hni, ← hr.coe_dist_eq_edist]
  norm_cast

/-- When `x.2` and `y.2` are unreachable in `G₂`, the natural-number distance within the fiber of a
non-isolated base vertex is `2` (showing why reachability is required for `min (G₂.dist x.2 y.2) 2`
since `G₂.dist x.2 y.2 = 0`). -/
theorem dist_lexProd_of_not_isIsolated_of_not_reachable {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (h : x.1 = y.1) (hni : ¬ G₁.IsIsolated x.1)
    (hnr : ¬ G₂.Reachable x.2 y.2) :
    (G₁.lexProd G₂).dist x y = 2 := by
  rw [SimpleGraph.dist, edist_lexProd_of_not_isIsolated h hni, edist_eq_top_of_not_reachable hnr,
    min_top_left]
  rfl

/-- Piecewise natural-number distance formula for `G₁.lexProd G₂` when `x.2` and `y.2` are
reachable in `G₂`. -/
theorem dist_lexProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x y : V₁ × V₂}
    (hr : G₂.Reachable x.2 y.2) :
    (G₁.lexProd G₂).dist x y = by
      classical
      exact if x.1 ≠ y.1 then G₁.dist x.1 y.1
        else if G₁.IsIsolated x.1 then G₂.dist x.2 y.2
        else min (G₂.dist x.2 y.2) 2 := by
  classical
  split_ifs with hne hiso
  · exact dist_lexProd_of_ne_fst hne
  · exact dist_lexProd_of_isIsolated (not_not.mp hne) hiso
  · exact dist_lexProd_of_not_isIsolated (not_not.mp hne) hiso hr

/-- Piecewise degree-form natural-number distance formula for `G₁.lexProd G₂` when `x.2` and
`y.2` are reachable in `G₂`. -/
theorem dist_lexProd_degree (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [G₁.LocallyFinite] {x y : V₁ × V₂} (hr : G₂.Reachable x.2 y.2) :
    (G₁.lexProd G₂).dist x y = by
      classical
      exact if x.1 ≠ y.1 then G₁.dist x.1 y.1
        else if G₁.degree x.1 = 0 then G₂.dist x.2 y.2
        else min (G₂.dist x.2 y.2) 2 := by
  classical
  split_ifs with hne hdeg
  · exact dist_lexProd_of_ne_fst hne
  · exact dist_lexProd_of_isIsolated (not_not.mp hne) ((G₁.degree_eq_zero x.1).mp hdeg)
  · exact dist_lexProd_of_not_isIsolated (not_not.mp hne)
      ((G₁.degree_pos x.1).mp (Nat.pos_of_ne_zero hdeg)) hr

end LexProdDistance

/-! ### 4. Isolated Vertex Count -/

section IsolatedCount

/-- The number $\iota(G)$ of isolated vertices of a simple graph `G`. -/
noncomputable def isolatedCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // G.IsIsolated v}

/-- Definitional unfolding of `Papers.arxiv_2205_15840.isolatedCount`. -/
theorem isolatedCount_def {V : Type*} (G : SimpleGraph V) :
    isolatedCount G = Nat.card {v : V // G.IsIsolated v} := by
  unfold isolatedCount
  rfl

/-- On a finite graph with decidable adjacency, `isolatedCount G` counts the degree-`0`
vertices in `Finset.univ`. -/
theorem isolatedCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    isolatedCount G = (Finset.univ.filter fun v : V ↦ G.degree v = 0).card := by
  rw [isolatedCount_def]
  have e : {v : V // G.IsIsolated v} ≃ {v : V // G.degree v = 0} :=
    Equiv.subtypeEquivRight fun v ↦ (G.degree_eq_zero v).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Graph isomorphisms preserve the number of isolated vertices. -/
theorem isolatedCount_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : isolatedCount G = isolatedCount H := by
  rw [isolatedCount_def, isolatedCount_def]
  have he : {v : V // G.IsIsolated v} ≃ {w : W // H.IsIsolated w} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun w hadj ↦ by
        rw [← e.apply_symm_apply w, e.map_adj_iff] at hadj; exact hv _ hadj⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun v hadj ↦ by
        rw [← e.map_adj_iff, e.apply_symm_apply] at hadj; exact hw _ hadj⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  exact Nat.card_congr he

/-- On any finite graph, the number of isolated vertices is at most `G.distIndepNum k` for every
`k : ℕ`. -/
theorem isolatedCount_le_distIndepNum {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    isolatedCount G ≤ G.distIndepNum k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter G.IsIsolated
  have hindep : G.IsDistIndepSet k (S : Set V) := by
    rw [isDistIndepSet_iff]
    intro u hu v hv huv
    have huIso : G.IsIsolated u := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hnr : ¬ G.Reachable u v := by
      rintro ⟨p⟩
      cases p with
      | nil => exact huv rfl
      | @cons _ w _ hadj _ => exact huIso w hadj
    rw [edist_eq_top_of_not_reachable hnr]
    exact ENat.natCast_lt_top k
  have hcard : S.card = isolatedCount G := by
    rw [isolatedCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hcard ▸ hindep.card_le_distIndepNum

/-- Every vertex of `⊥` is isolated, so `isolatedCount (⊥ : SimpleGraph V) = Nat.card V`. -/
@[simp] theorem isolatedCount_bot (V : Type*) :
    isolatedCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [isolatedCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ IsIsolated.bot)

/-- On any nontrivial vertex type, `⊤` has no isolated vertices. -/
@[simp] theorem isolatedCount_top (V : Type*) [Nontrivial V] :
    isolatedCount (⊤ : SimpleGraph V) = 0 := by
  rw [isolatedCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨w, hne⟩ := exists_ne v
  exact hv w hne.symm

/-- Isolated vertex counts add across a binary disjoint union `G₁ ⊕g G₂`. -/
theorem isolatedCount_sum_eq_add {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    isolatedCount (G₁ ⊕g G₂) = isolatedCount G₁ + isolatedCount G₂ := by
  classical
  have hiso : ∀ x : V₁ ⊕ V₂, (G₁ ⊕g G₂).IsIsolated x ↔
      Sum.elim G₁.IsIsolated G₂.IsIsolated x := by
    rintro (u | w)
    · refine ⟨fun h v hv ↦ h (.inl v) (sum_adj_inl.mpr hv), fun h y hy ↦ ?_⟩
      rcases y with v | z
      · exact h v (sum_adj_inl.mp hy)
      · exact not_adj_sum_inl_inr u z hy
    · refine ⟨fun h v hv ↦ h (.inr v) (sum_adj_inr.mpr hv), fun h y hy ↦ ?_⟩
      rcases y with v | z
      · exact not_adj_sum_inl_inr v w hy.symm
      · exact h z (sum_adj_inr.mp hy)
  let e : {x : V₁ ⊕ V₂ // (G₁ ⊕g G₂).IsIsolated x} ≃
      {v : V₁ // G₁.IsIsolated v} ⊕ {w : V₂ // G₂.IsIsolated w} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl v, hv => .inl ⟨v, (hiso (.inl v)).mp hv⟩
        | .inr w, hw => .inr ⟨w, (hiso (.inr w)).mp hw⟩
      invFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, (hiso (.inl v)).mpr hv⟩
        | .inr ⟨w, hw⟩ => ⟨.inr w, (hiso (.inr w)).mpr hw⟩
      left_inv := by rintro ⟨v | w, hx⟩ <;> rfl
      right_inv := by rintro (⟨v, hv⟩ | ⟨w, hw⟩) <;> rfl }
  rw [isolatedCount_def, isolatedCount_def, isolatedCount_def, Nat.card_congr e, Nat.card_sum]

end IsolatedCount

/-! ### 5. Distance-$k$ Independence Number of Lexicographic Products ($k \ge 2$) -/

section DistIndepLexProd

private lemma cast_sigma_lexProd_fst {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {c₁ c₂ : G₁.ConnectedComponent} (h : c₁ = c₂) (p : ↥c₂ × V₂) :
    (h ▸ p).1.1 = p.1.1 := by
  cases h; rfl

private lemma cast_sigma_lexProd_snd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {c₁ c₂ : G₁.ConnectedComponent} (h : c₁ = c₂) (p : ↥c₂ × V₂) :
    (h ▸ p).2 = p.2 := by
  cases h; rfl

private def lexProdIsoDisjointUnionConnectedComponent {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.lexProd G₂ ≃g disjointUnion fun c : G₁.ConnectedComponent ↦ c.toSimpleGraph.lexProd G₂
    where
  toEquiv :=
    { toFun := fun p ↦
        ⟨G₁.connectedComponentMk p.1, (⟨p.1, ConnectedComponent.connectedComponentMk_mem⟩, p.2)⟩
      invFun := fun q ↦ (q.2.1.1, q.2.2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨c, ⟨u, hu⟩, w⟩
        have h : G₁.connectedComponentMk u = c := hu
        subst h
        rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, u₂⟩; rcases y with ⟨v₁, v₂⟩
    simp only [Equiv.coe_fn_mk, disjointUnion_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, hadj⟩
      rcases lexProd_adj.mp hadj with h1 | ⟨h1, h2⟩
      · change G₁.Adj u₁ (h ▸ ((⟨v₁, ConnectedComponent.connectedComponentMk_mem⟩ :
          G₁.connectedComponentMk v₁), v₂)).1.1 at h1
        rw [cast_sigma_lexProd_fst h] at h1
        exact lexProd_adj.mpr (Or.inl h1)
      · have heq : u₁ = v₁ := by
          have h' := congrArg Subtype.val h1
          change u₁ = (h ▸ ((⟨v₁, ConnectedComponent.connectedComponentMk_mem⟩ :
            G₁.connectedComponentMk v₁), v₂)).1.1 at h'
          rwa [cast_sigma_lexProd_fst h] at h'
        change G₂.Adj u₂ (h ▸ ((⟨v₁, ConnectedComponent.connectedComponentMk_mem⟩ :
          G₁.connectedComponentMk v₁), v₂)).2 at h2
        rw [cast_sigma_lexProd_snd h] at h2
        exact lexProd_adj.mpr (Or.inr ⟨heq, h2⟩)
    · intro hadj
      rcases lexProd_adj.mp hadj with h1 | ⟨h1, h2⟩
      · have hmk := ConnectedComponent.connectedComponentMk_eq_of_adj h1
        refine ⟨hmk, lexProd_adj.mpr (Or.inl ?_)⟩
        change G₁.Adj u₁ (hmk ▸ ((⟨v₁, ConnectedComponent.connectedComponentMk_mem⟩ :
          G₁.connectedComponentMk v₁), v₂)).1.1
        rwa [cast_sigma_lexProd_fst hmk]
      · dsimp only at h1 h2; subst h1
        exact ⟨rfl, lexProd_adj.mpr (Or.inr ⟨rfl, h2⟩)⟩

private lemma isIsolated_iff_subsingleton_connectedComponentMk {V : Type*}
    (G : SimpleGraph V) (v : V) :
    G.IsIsolated v ↔ Subsingleton (G.connectedComponentMk v) := by
  refine ⟨fun hiso ↦ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩, fun hsub w hadj ↦ ?_⟩
  · have hnil : ∀ {x : V}, x ∈ (G.connectedComponentMk v).supp → v = x := by
      intro x hx; obtain ⟨p⟩ := (ConnectedComponent.exact hx).symm
      cases p with | nil => rfl | @cons _ w _ hadj _ => exact False.elim (hiso w hadj)
    exact (hnil ha).symm.trans (hnil hb)
  · have hw : w ∈ (G.connectedComponentMk v).supp :=
      (ConnectedComponent.mem_supp_congr_adj _ hadj).mp rfl
    exact hadj.ne (congrArg Subtype.val
      (@Subsingleton.elim _ hsub ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ ⟨w, hw⟩))

private lemma isolatedCount_eq_card_filter_subsingleton {V : Type*}
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    isolatedCount G = by
      classical
      exact (Finset.univ.filter fun c : G.ConnectedComponent ↦ Subsingleton c).card := by
  classical
  let e : {v : V // G.IsIsolated v} ≃ {c : G.ConnectedComponent // Subsingleton c} :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨G.connectedComponentMk v, (isIsolated_iff_subsingleton_connectedComponentMk G v).mp hv⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨c.out, (isIsolated_iff_subsingleton_connectedComponentMk G c.out).mpr <| by
          have heq : G.connectedComponentMk c.out = c := Quot.out_eq c; rwa [heq]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        dsimp only
        have hsub := (isIsolated_iff_subsingleton_connectedComponentMk G v).mp hv
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub
          ⟨(G.connectedComponentMk v).out, Quot.out_eq _⟩
          ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Quot.out_eq c) }
  rw [isolatedCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma distIndepNum_lexProd_of_forall_not_isIsolated {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    (hni : ∀ u : V₁, ¬ G₁.IsIsolated u) {k : ℕ} (hk : 2 ≤ k) :
    (G₁.lexProd G₂).distIndepNum k = G₁.distIndepNum k := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁; have : Fintype V₂ := Fintype.ofFinite V₂
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (G₁.lexProd G₂).exists_isNDistIndepSet_distIndepNum k
    have hinj : Set.InjOn Prod.fst (S : Set (V₁ × V₂)) := by
      rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv hfst; dsimp only at hfst; subst hfst; by_contra hne
      have hlt := isDistIndepSet_iff.mp hS.isDistIndepSet hu hv hne
      rw [edist_lexProd_of_not_isIsolated (x := (u₁, u₂)) (y := (u₁, v₂)) rfl (hni u₁)] at hlt
      exact hlt.not_ge ((min_le_right _ _).trans (by exact_mod_cast hk))
    let S' : Finset V₁ := S.image Prod.fst
    have hindep : G₁.IsDistIndepSet k (S' : Set V₁) := by
      rw [isDistIndepSet_iff]
      intro u₁ hu₁ v₁ hv₁ huv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨⟨_, u₂⟩, huS, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨⟨_, v₂⟩, hvS, rfl⟩
      have hlt := isDistIndepSet_iff.mp hS.isDistIndepSet
        (Finset.mem_coe.mpr huS) (Finset.mem_coe.mpr hvS) (fun h ↦ huv (congrArg Prod.fst h))
      rwa [edist_lexProd_of_ne_fst huv] at hlt
    rw [← hS.card_eq, ← Finset.card_image_of_injOn hinj]
    exact hindep.card_le_distIndepNum
  · obtain ⟨v₀⟩ := ‹Nonempty V₂›; obtain ⟨S, hS⟩ := G₁.exists_isNDistIndepSet_distIndepNum k
    let T : Finset (V₁ × V₂) := S.map ⟨fun u ↦ (u, v₀), Prod.mk_left_injective v₀⟩
    have hindep : (G₁.lexProd G₂).IsDistIndepSet k (T : Set (V₁ × V₂)) := by
      rw [isDistIndepSet_iff]
      intro x hx y hy hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨w, hw, rfl⟩
      have huw : u ≠ w := fun h ↦ hne (by rw [h])
      rw [edist_lexProd_of_ne_fst huw]
      exact isDistIndepSet_iff.mp hS.isDistIndepSet
        (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hw) huw
    simpa [T, hS.card_eq] using hindep.card_le_distIndepNum

/-- **Characterization of the $k$-independence number of lexicographic products** for `k ≥ 2`:
for finite simple graphs `G₁` and `G₂` with `V₂` nonempty and `2 ≤ k`,
`(G₁.lexProd G₂).distIndepNum k = G₁.distIndepNum k + isolatedCount G₁ * (G₂.distIndepNum k - 1)`.
-/
theorem distIndepNum_lexProd {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {k : ℕ} (hk : 2 ≤ k) :
    (G₁.lexProd G₂).distIndepNum k =
      G₁.distIndepNum k + isolatedCount G₁ * (G₂.distIndepNum k - 1) := by
  classical
  have : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  have hprod : (G₁.lexProd G₂).distIndepNum k =
      ∑ c : G₁.ConnectedComponent, (c.toSimpleGraph.lexProd G₂).distIndepNum k := by
    rw [distIndepNum_congr (lexProdIsoDisjointUnionConnectedComponent G₁ G₂) k,
      distIndepNum_disjointUnion]
  have hbase := distIndepNum_eq_sum_connectedComponent G₁ k
  have hpos₂ : 1 ≤ G₂.distIndepNum k := distIndepNum_pos G₂ k
  have hsub_term : ∀ c : G₁.ConnectedComponent, Subsingleton c →
      (c.toSimpleGraph.lexProd G₂).distIndepNum k =
        c.toSimpleGraph.distIndepNum k + (G₂.distIndepNum k - 1) := by
    intro c hc
    have huniq : Unique c := ⟨⟨⟨c.out, Quot.out_eq c⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have h1 : c.toSimpleGraph.distIndepNum k = 1 := by
      have : Fintype c := Fintype.ofFinite c
      exact le_antisymm ((c.toSimpleGraph.distIndepNum_le_card k).trans_eq Fintype.card_unique)
        (c.toSimpleGraph.distIndepNum_pos k)
    have h2 : (c.toSimpleGraph.lexProd G₂).distIndepNum k = G₂.distIndepNum k :=
      distIndepNum_congr (lexProdUniqueLeftIso c.toSimpleGraph G₂) k
    omega
  have hnontriv_term : ∀ c : G₁.ConnectedComponent, ¬ Subsingleton c →
      (c.toSimpleGraph.lexProd G₂).distIndepNum k = c.toSimpleGraph.distIndepNum k := by
    intro c hnsub
    have : Nontrivial c := not_subsingleton_iff_nontrivial.mp hnsub
    have hni : ∀ u : c, ¬ c.toSimpleGraph.IsIsolated u := fun u hiso ↦ by
      obtain ⟨w, hadj⟩ := c.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial u
      exact hiso w hadj
    exact distIndepNum_lexProd_of_forall_not_isIsolated G₂ hni hk
  have hsplit₁ := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : G₁.ConnectedComponent ↦ Subsingleton c)
    (fun c ↦ (c.toSimpleGraph.lexProd G₂).distIndepNum k)).symm
  have hsplit₂ := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : G₁.ConnectedComponent ↦ Subsingleton c)
    (fun c ↦ c.toSimpleGraph.distIndepNum k)).symm
  have hsum1 : ∑ c ∈ Finset.univ.filter (fun c : G₁.ConnectedComponent ↦ Subsingleton c),
        (c.toSimpleGraph.lexProd G₂).distIndepNum k =
      ∑ c ∈ Finset.univ.filter (fun c : G₁.ConnectedComponent ↦ Subsingleton c),
        (c.toSimpleGraph.distIndepNum k + (G₂.distIndepNum k - 1)) :=
    Finset.sum_congr rfl fun c hc ↦ hsub_term c (Finset.mem_filter.mp hc).2
  have hsum2 : ∑ c ∈ Finset.univ.filter (fun c : G₁.ConnectedComponent ↦ ¬ Subsingleton c),
        (c.toSimpleGraph.lexProd G₂).distIndepNum k =
      ∑ c ∈ Finset.univ.filter (fun c : G₁.ConnectedComponent ↦ ¬ Subsingleton c),
        c.toSimpleGraph.distIndepNum k :=
    Finset.sum_congr rfl fun c hc ↦ hnontriv_term c (Finset.mem_filter.mp hc).2
  rw [hprod, hbase, isolatedCount_eq_card_filter_subsingleton, hsplit₁, hsplit₂, hsum1, hsum2,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  omega

/-- Concrete non-vacuity witness for `Papers.arxiv_2205_15840.distIndepNum_lexProd` on the
mixed-component graph `G₁ = (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))` (with one
non-isolated $K_2$ component and one isolated vertex), `G₂ = pathGraph 4`, and `k = 2`. -/
theorem distIndepNum_lexProd_witness :
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).lexProd
        (pathGraph 4)).distIndepNum 2 = 3 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).distIndepNum 2 = 2 ∧
      isolatedCount ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))) = 1 ∧
      (pathGraph 4).distIndepNum 2 = 2 := by
  let G₁ : SimpleGraph (Fin 2 ⊕ Fin 1) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
  have hiso : isolatedCount G₁ = 1 := by
    dsimp [G₁]
    rw [isolatedCount_sum_eq_add, isolatedCount_top, isolatedCount_bot, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hG₁ : G₁.distIndepNum 2 = 2 := by
    let C : ∀ b : Bool, SimpleGraph (Bool.rec (Fin 1) (Fin 2) b) :=
      fun b ↦ match b with | true => ⊤ | false => ⊥
    let _instFin : ∀ b : Bool, Finite (Bool.rec (Fin 1) (Fin 2) b) := fun b ↦ match b with
      | true => inferInstanceAs (Finite (Fin 2))
      | false => inferInstanceAs (Finite (Fin 1))
    let e : G₁ ≃g disjointUnion C :=
      { toEquiv :=
          { toFun := fun | .inl u => ⟨true, u⟩ | .inr w => ⟨false, w⟩
            invFun := fun | ⟨true, u⟩ => .inl u | ⟨false, w⟩ => .inr w
            left_inv := by rintro (u | w) <;> rfl
            right_inv := by rintro ⟨true | false, x⟩ <;> rfl }
        map_rel_iff' := by
          rintro (u | u) (v | v) <;> simp [disjointUnion_adj, G₁, C] }
    rw [distIndepNum_eq_sum_of_iso_disjointUnion e 2, Fintype.sum_bool]
    have htrue : (C true).distIndepNum 2 = 1 := distIndepNum_top (by decide : 1 ≤ 2)
    have hfalse : (C false).distIndepNum 2 = 1 := by
      change (⊥ : SimpleGraph (Fin 1)).distIndepNum 2 = 1
      rw [distIndepNum_bot, Fintype.card_fin]
    omega
  have hG₂ : (pathGraph 4).distIndepNum 2 = 2 := distIndepNum_pathGraph_four_two
  have hmain : (G₁.lexProd (pathGraph 4)).distIndepNum 2 = 3 := by
    rw [distIndepNum_lexProd G₁ (pathGraph 4) le_rfl, hG₁, hiso, hG₂]
  exact ⟨hmain, hG₁, hiso, hG₂⟩

end DistIndepLexProd

end Papers.arxiv_2205_15840
