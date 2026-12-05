module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09327.GeneralBounds
public import Papers.arxiv_2211_09327.PathsCycles

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Domination and Metric Dimension Invariants for Classical Graph Families

Formalizes Sections 2 (`\label{tab:EW}`, `\label{tab:EF}`), 3.2, 3.3, and Section 6
(`\label{tab:COM}`) of `arXiv:2211.09327v1` under standard Lean axioms on canonical graph carriers:

## Source correspondence

- **Complete ($K_n$), complete bipartite ($K_{n,m}$), and star ($S_{1,n}$) graphs** (Sections 3.2
  & 3.3): `veDomEdgeMetricDim_completeGraph`, `veDomEdgeMetricDim_completeGraph_fin`,
  `veDomEdgeMetricDim_completeGraph_eq_edgeMetricDim`; `veDomEdgeMetricDim_completeBipartiteGraph`,
  `veDomEdgeMetricDim_completeBipartiteGraph_fin`,
  `veDomEdgeMetricDim_completeBipartiteGraph_eq_edgeMetricDim` (`\label{g-emd-kmn}`);
  `veDomNum_starGraph`, `veDomNum_starGraph_option`, `edgeMetricDim_starGraph`,
  `veDomEdgeMetricDim_starGraph`, `veDomEdgeMetricDim_starGraph_option`,
  `veDomEdgeMetricDim_starGraph_option_of_three_le`, and `veDomEdgeMetricDim_starGraph_option_one`.
- **Wheel ($W_{1,n}$) and fan ($F_{1,n}$) graphs** (Sections 2, 3.3, & 6):
  `veDomNum_wheelGraph`, `veDomNum_fanGraph`, `edgeMetricDim_wheelGraph` (`\label{tab:EW}`),
  `veDomEdgeMetricDim_wheelGraph`, `veDomEdgeMetricDim_wheelGraph_of_five_le`,
  `veDomEdgeMetricDim_wheelGraph_eq_edgeMetricDim`, `edgeMetricDim_fanGraph` (`\label{tab:EF}`),
  `veDomEdgeMetricDim_fanGraph`, `veDomEdgeMetricDim_fanGraph_of_four_le`,
  `veDomEdgeMetricDim_fanGraph_of_five_le`, `veDomEdgeMetricDim_fanGraph_eq_edgeMetricDim`,
  `edgeMetricDim_fanGraph_one`, `veDomEdgeMetricDim_fanGraph_one`,
  `metricDim_wheelGraph_of_seven_le`, `metricDim_fanGraph_of_seven_le`,
  `domMetricDim_wheelGraph_of_seven_le`, `domMetricDim_fanGraph_of_seven_le`, $n = 5, 6$
  counterexamples, and `domMetricDim_lt_veDomEdgeMetricDim_{wheelGraph,fanGraph}`
  (`\label{tab:COM}`).

## Formalization notes

1. In Section 3.3 (`arXiv:2211.09327v1`, lines 482–542), the proposition stating $\gamma_{md}(G) =
   \beta(G)$ for $n \equiv 0, 2, 4 \pmod 5$ and $\beta(G) + 1$ for $n \equiv 1, 3 \pmod 5$ omits
   the hypothesis $n \ge 7$ from its cited sources (Buczkowski et al. and Hernando et al.). Both
   $W_{1,5}$ and $F_{1,5}$ ($5 \equiv 0 \pmod 5$) have $\beta = 2$ and $\gamma_{md} = 3 \ne 2$,
   and both $W_{1,6}$ and $F_{1,6}$ ($6 \equiv 1 \pmod 5$) have $\beta = 3$ and $\gamma_{md} = 3
   \ne 4$ (also noted in Table 2, `\label{tab:COM}`, lines 1056 and 1060). Restricting to $n \ge 7$
   restores the stated formula sharply, and $\gamma_{md} < \gamma_{emd}$ holds for all $n \ge 5$.
2. Under empty-set edge resolvability on single-edge graphs, $K_2$, $S_{1,1}$, and $F_{1,1}$ have
   $\beta_e = 0$ and $\gamma_{emd} = 1$, while $\gamma_{emd} = \beta_e$ holds for all $n \ge 3$
   ($K_n$) and $n \ge 2$ ($S_{1,n}, F_{1,n}$).
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Complete Graphs, Complete Bipartite Graphs, and Star Graphs -/

section CompleteBipartiteStar

variable {V W : Type*}

private lemma edgeMetricDim_completeGraph_aux [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (completeGraph V).edgeMetricDim = Fintype.card V - 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_, _, hne⟩ := exists_pair_ne V
  exact edgeMetricDim_eq_card_sub_one_of_two_universal hV hne (by simp) (by simp)

/-- For any finite complete graph of order `2 ≤ Fintype.card V`,
`veDomEdgeMetricDim (completeGraph V) = Fintype.card V - 1`. -/
theorem veDomEdgeMetricDim_completeGraph [Fintype V] (hV : 2 ≤ Fintype.card V) :
    veDomEdgeMetricDim (completeGraph V) = Fintype.card V - 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_, _, hne⟩ := exists_pair_ne V
  exact veDomEdgeMetricDim_eq_card_sub_one_of_two_universal hne (by simp) (by simp)

/-- For `2 ≤ n`, `veDomEdgeMetricDim (completeGraph (Fin n)) = n - 1`. -/
theorem veDomEdgeMetricDim_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (completeGraph (Fin n)) = n - 1 := by
  simpa using veDomEdgeMetricDim_completeGraph (V := Fin n) (by simp [hn])

/-- For `3 ≤ Fintype.card V`, `veDomEdgeMetricDim (completeGraph V)` agrees with
`(completeGraph V).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_completeGraph_eq_edgeMetricDim [Fintype V] (hV : 3 ≤ Fintype.card V) :
    veDomEdgeMetricDim (completeGraph V) = (completeGraph V).edgeMetricDim :=
  (veDomEdgeMetricDim_completeGraph (by omega)).trans (edgeMetricDim_completeGraph_aux hV).symm

private lemma connected_completeBipartiteGraph_aux [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (V ⊕ W) := ⟨.inl v₀⟩; refine ⟨fun x y ↦ ?_⟩
  have hr : ∀ z : V ⊕ W, (completeBipartiteGraph V W).Reachable z (.inl v₀)
    | .inl v => (Adj.reachable (by simp :
        (completeBipartiteGraph V W).Adj (.inl v) (.inr w₀))).trans (Adj.reachable (by simp))
    | .inr _ => Adj.reachable (by simp)
  exact (hr x).trans (hr y).symm

private lemma card_add_card_sub_two_le_of_bipartite_edgeGen [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) (S : Finset (V ⊕ W))
    (hS : (completeBipartiteGraph V W).IsEdgeMetricGenerator (S : Set (V ⊕ W))) :
    Fintype.card V + Fintype.card W - 2 ≤ S.card := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hconn := connected_completeBipartiteGraph_aux (V := V) (W := W)
  obtain ⟨a, b, c, hab, hac, hbc⟩ :=
    Fintype.two_lt_card_iff.mp (by rw [Fintype.card_sum]; omega : 2 < Fintype.card (V ⊕ W))
  have hsub1 : ∀ {A : Finset (V ⊕ W)},
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → (completeBipartiteGraph V W).IsTwin u v) →
      A.card - 1 ≤ (A ∩ S).card := fun {A} htw ↦ by
    have hd : (A \ S).card ≤ 1 := by
      rw [Finset.card_le_one_iff]; intro u v hu hv; by_contra huv
      obtain ⟨z, hzS, hm⟩ := hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin
        ⟨a, b, c, hab, hbc, hac⟩ hS
        (htw u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv)
      exact hm.elim (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hzS))
        fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hzS)
    have := Finset.card_inter_add_card_sdiff A S; omega
  let A := Finset.univ.image (Sum.inl : V → V ⊕ W); let B := Finset.univ.image (Sum.inr : W → V ⊕ W)
  have hA : A.card = Fintype.card V := Finset.card_image_of_injective _ Sum.inl_injective
  have hB : B.card = Fintype.card W := Finset.card_image_of_injective _ Sum.inr_injective
  have hleA := hsub1 (A := A) fun _ hx _ hy hne ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    exact Or.inl ⟨hne, Set.ext fun z ↦ by cases z <;> simp⟩
  have hleB := hsub1 (A := B) fun _ hx _ hy hne ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    exact Or.inl ⟨hne, Set.ext fun z ↦ by cases z <;> simp⟩
  have hdisj : Disjoint (A ∩ S) (B ∩ S) := Finset.disjoint_left.mpr fun _ hxA hxB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxA).1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxB).1; exact nomatch heq
  have := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right (by simp)))
  omega

private lemma card_erase_pair_sum [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (v₀ : V) (w₀ : W) :
    ((Finset.univ.erase (Sum.inl v₀)).erase (Sum.inr w₀) : Finset (V ⊕ W)).card =
      Fintype.card V + Fintype.card W - 2 := by
  rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_sum]; omega

private lemma isVEDomEdgeGenerator_completeBipartiteGraph_compl_pair [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (v₀ : V) (w₀ : W) :
    IsVEDomEdgeGenerator (completeBipartiteGraph V W)
      (((Finset.univ.erase (Sum.inl v₀)).erase (Sum.inr w₀) : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_ne v₀; obtain ⟨w₁, hw₁⟩ := exists_ne w₀
  let S : Finset (V ⊕ W) := (Finset.univ.erase (.inl v₀)).erase (.inr w₀)
  have hconn := connected_completeBipartiteGraph_aux (V := V) (W := W)
  refine ⟨IsIsolatingSet.of_isDominatingSet (G := completeBipartiteGraph V W) (S := (S : Set _))
    fun x hx ↦ by
    simp only [S, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, not_and_or, not_not] at hx
    exact hx.elim (fun h ↦ h ▸ ⟨.inr w₁, by simp [S, hw₁], by simp⟩)
      fun h ↦ h ▸ ⟨.inl v₁, by simp [S, hv₁], by simp⟩,
    hconn.isEdgeMetricGenerator_of_isBipartite (IsBipartite.completeBipartiteGraph V W) ?_⟩
  rw [hconn.isMetricGenerator_iff_dist]; intro x y hxy
  by_cases hxS : x ∈ S
  · exact ⟨x, hxS, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
  by_cases hyS : y ∈ S
  · exact ⟨y, hyS, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
  simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hxS hyS
  have hd1 : (completeBipartiteGraph V W).dist (.inl v₁) (.inr w₀) = 1 :=
    dist_eq_one_iff_adj.mpr (by simp)
  have hd2 : (completeBipartiteGraph V W).dist (.inl v₁) (.inl v₀) = 2 := by
    have ha1 : (completeBipartiteGraph V W).Adj (.inl v₁) (.inr w₀) := by simp
    have ha2 : (completeBipartiteGraph V W).Adj (.inr w₀) (.inl v₀) := by simp
    have hle : (completeBipartiteGraph V W).dist (.inl v₁) (.inl v₀) ≤ 2 :=
      dist_le (Walk.cons ha1 (Walk.cons ha2 .nil))
    have hlt := hconn.one_lt_dist_of_ne_of_not_adj (Sum.inl_injective.ne hv₁) (by simp); omega
  rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
  exacts [(hxy rfl).elim, ⟨.inl v₁, by simp [hv₁], by rw [hd1, hd2]; decide⟩,
    ⟨.inl v₁, by simp [hv₁], by rw [hd2, hd1]; decide⟩, (hxy rfl).elim]

private lemma edgeMetricDim_completeBipartiteGraph_aux [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    (completeBipartiteGraph V W).edgeMetricDim = Fintype.card V + Fintype.card W - 2 := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph V W).exists_finset_card_eq_edgeMetricDim
  exact le_antisymm (((completeBipartiteGraph V W).edgeMetricDim_le_of_isEdgeMetricGenerator
    (isVEDomEdgeGenerator_completeBipartiteGraph_compl_pair hV hW v₀ w₀).2).trans_eq
    (card_erase_pair_sum v₀ w₀))
    (hcard ▸ card_add_card_sub_two_le_of_bipartite_edgeGen hV hW S hS)

/-- For `2 ≤ Fintype.card V` and `2 ≤ Fintype.card W`,
`veDomEdgeMetricDim (completeBipartiteGraph V W) = Fintype.card V + Fintype.card W - 2`. -/
theorem veDomEdgeMetricDim_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    veDomEdgeMetricDim (completeBipartiteGraph V W) = Fintype.card V + Fintype.card W - 2 := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (isVEDomEdgeGenerator_completeBipartiteGraph_compl_pair hV hW v₀ w₀)).trans_eq
      (card_erase_pair_sum v₀ w₀))
    ((edgeMetricDim_completeBipartiteGraph_aux hV hW).symm.trans_le
      (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- For `2 ≤ n` and `2 ≤ m`,
`veDomEdgeMetricDim (completeBipartiteGraph (Fin n) (Fin m)) = n + m - 2`. -/
theorem veDomEdgeMetricDim_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    veDomEdgeMetricDim (completeBipartiteGraph (Fin n) (Fin m)) = n + m - 2 := by
  simpa using veDomEdgeMetricDim_completeBipartiteGraph (V := Fin n) (W := Fin m)
    (by simp [hn]) (by simp [hm])

/-- For `2 ≤ Fintype.card V` and `2 ≤ Fintype.card W`,
`veDomEdgeMetricDim (completeBipartiteGraph V W) = (completeBipartiteGraph V W).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_completeBipartiteGraph_eq_edgeMetricDim [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    veDomEdgeMetricDim (completeBipartiteGraph V W) = (completeBipartiteGraph V W).edgeMetricDim :=
  (veDomEdgeMetricDim_completeBipartiteGraph hV hW).trans
    (edgeMetricDim_completeBipartiteGraph_aux hV hW).symm

/-- For `2 ≤ Fintype.card V`, `veDomNum (starGraph r) = 1`. -/
theorem veDomNum_starGraph [Fintype V] {r : V} (hV : 2 ≤ Fintype.card V) :
    veDomNum (starGraph r) = 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne r
  have hne_bot : starGraph r ≠ ⊥ := fun hbot ↦ by
    have hadj : (starGraph r).Adj r u := starGraph_center_adj hu.symm; rw [hbot] at hadj; exact hadj
  refine le_antisymm ((veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet
    fun x hx ↦ ⟨r, by simp, starGraph_center_adj' (Ne.symm (by simpa using hx))⟩)).trans_eq
      (Finset.card_singleton r)) (one_le_veDomNum_of_ne_bot hne_bot)

/-- For `1 ≤ n`, `veDomNum (starGraph (none : Option (Fin n))) = 1`. -/
theorem veDomNum_starGraph_option {n : ℕ} (hn : 1 ≤ n) :
    veDomNum (starGraph (none : Option (Fin n))) = 1 := veDomNum_starGraph (by simp; omega)

private lemma card_erase_pair_star [Fintype V] [DecidableEq V] {r v₀ : V} (hV : 3 ≤ Fintype.card V)
    (hv₀ : v₀ ≠ r) : ((Finset.univ.erase r).erase v₀ : Finset V).card = Fintype.card V - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀, Finset.mem_univ v₀⟩),
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega

private lemma isVEDomEdgeGenerator_starGraph_compl_pair [Fintype V] [DecidableEq V] {r v₀ : V}
    (hV : 3 ≤ Fintype.card V) (hv₀ : v₀ ≠ r) :
    IsVEDomEdgeGenerator (starGraph r)
      (((Finset.univ.erase r).erase v₀ : Finset V) : Set V) := by
  let S : Finset V := (Finset.univ.erase r).erase v₀
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by rw [card_erase_pair_star hV hv₀]; omega : 0 < S.card)
  have hwr : w ≠ r := fun h ↦ by simp [S, h] at hwS
  refine ⟨?_, ?_⟩
  · rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]; rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, starGraph_adj] at he; refine ⟨w, hwS, ?_⟩
      rcases he.2 with rfl | rfl
      exacts [(veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inl (starGraph_center_adj' hwr.symm))),
        (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inr (starGraph_center_adj' hwr.symm)))]
  · have hconn := connected_starGraph r; rw [hconn.isEdgeMetricGenerator_iff_dist]
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ he_ne
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        rw [mem_edgeSet, starGraph_adj] at he₁ he₂
        have hex : ∀ x y : V, x ≠ y → (x = r ∨ y = r) → ∃ z : V, z ≠ r ∧ s(x, y) = s(r, z) :=
          fun x y hxy h ↦ h.elim (fun hx ↦ ⟨y, hx ▸ hxy.symm, hx ▸ rfl⟩)
            (fun hy ↦ ⟨x, hy ▸ hxy, hy ▸ Sym2.eq_swap⟩)
        obtain ⟨a, har, ha_eq⟩ := hex a₁ b₁ he₁.1 he₁.2
        obtain ⟨b, hbr, hb_eq⟩ := hex a₂ b₂ he₂.1 he₂.2
        have hab : a ≠ b := fun h ↦ he_ne (Subtype.ext (by dsimp only; rw [ha_eq, hb_eq, h]))
        have hstep : ∀ u v : V, u ≠ r → v ≠ r → u ≠ v →
            (starGraph r).edgeDist u s(r, u) ≠ (starGraph r).edgeDist u s(r, v) :=
          fun u v hur _ huv ↦ by
            have h0 := edgeDist_eq_zero_of_mem (G := starGraph r) (Sym2.mem_mk_right r u)
            have hpos : (starGraph r).edgeDist u s(r, v) ≠ 0 := by
              rw [ne_eq, hconn.edgeDist_eq_zero_iff, Sym2.mem_iff]; push Not; exact ⟨hur, huv⟩
            omega
        by_cases haS : a ∈ S
        · refine ⟨a, haS, ?_⟩
          change (starGraph r).edgeDist a s(a₁, b₁) ≠ (starGraph r).edgeDist a s(a₂, b₂)
          rw [ha_eq, hb_eq]; exact hstep a b har hbr hab
        · have hbS : b ∈ S := by
            by_contra hbS; apply hab
            exact (by by_contra h; exact haS (by simp [S, har, h]) : a = v₀).trans
              (by by_contra h; exact hbS (by simp [S, hbr, h]) : b = v₀).symm
          refine ⟨b, hbS, ?_⟩
          change (starGraph r).edgeDist b s(a₁, b₁) ≠ (starGraph r).edgeDist b s(a₂, b₂)
          rw [ha_eq, hb_eq]; exact (hstep b a hbr har hab.symm).symm

/-- Edge metric dimension of `starGraph r` for `3 ≤ Fintype.card V`: `Fintype.card V - 2`. -/
theorem edgeMetricDim_starGraph [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    (starGraph r).edgeMetricDim = Fintype.card V - 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne r
  exact le_antisymm (((starGraph r).edgeMetricDim_le_of_isEdgeMetricGenerator
    (isVEDomEdgeGenerator_starGraph_compl_pair hV hv₀).2).trans_eq (card_erase_pair_star hV hv₀))
    (card_sub_two_le_edgeMetricDim_of_isUniversal isUniversal_starGraph_self)

/-- Edge metric dimension of `starGraph (none : Option (Fin n))` ($S_{1,n}$) for `2 ≤ n`:
`n - 1`. -/
theorem edgeMetricDim_starGraph_option {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (none : Option (Fin n))).edgeMetricDim = n - 1 := by
  rw [edgeMetricDim_starGraph (by simp; omega)]; simp

/-- Vertex-edge dominant edge metric dimension of `starGraph r` for `3 ≤ Fintype.card V`:
`Fintype.card V - 2`. -/
theorem veDomEdgeMetricDim_starGraph [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    veDomEdgeMetricDim (starGraph r) = Fintype.card V - 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne r
  exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (isVEDomEdgeGenerator_starGraph_compl_pair hV hv₀)).trans_eq (card_erase_pair_star hV hv₀))
    ((edgeMetricDim_starGraph hV).symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- For `2 ≤ n`, `veDomEdgeMetricDim (starGraph (none : Option (Fin n)))` equals `edgeMetricDim`
and `n - 1`. -/
theorem veDomEdgeMetricDim_starGraph_option {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (starGraph (none : Option (Fin n))) =
      (starGraph (none : Option (Fin n))).edgeMetricDim ∧
      veDomEdgeMetricDim (starGraph (none : Option (Fin n))) = n - 1 := by
  have hv := veDomEdgeMetricDim_starGraph (r := (none : Option (Fin n))) (by simp; omega)
  have := edgeMetricDim_starGraph_option hn
  simp only [Fintype.card_option, Fintype.card_fin] at hv; exact ⟨by omega, by omega⟩

/-- For `3 ≤ n`, `veDomEdgeMetricDim (starGraph (none : Option (Fin n)))` equals `edgeMetricDim`
and `n - 1`. -/
theorem veDomEdgeMetricDim_starGraph_option_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (starGraph (none : Option (Fin n))) =
      (starGraph (none : Option (Fin n))).edgeMetricDim ∧
      veDomEdgeMetricDim (starGraph (none : Option (Fin n))) = n - 1 :=
  veDomEdgeMetricDim_starGraph_option (by omega)

/-- Boundary case $S_{1,1} \cong K_2$: `veDomEdgeMetricDim = 1` while `edgeMetricDim = 0`. -/
theorem veDomEdgeMetricDim_starGraph_option_one :
    veDomEdgeMetricDim (starGraph (none : Option (Fin 1))) = 1 ∧
      (starGraph (none : Option (Fin 1))).edgeMetricDim = 0 := by
  have hsub : Subsingleton (starGraph (none : Option (Fin 1))).edgeSet := ⟨by
    rintro ⟨e₁, h1⟩ ⟨e₂, h2⟩; apply Subtype.ext
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      revert a b c d h1 h2; decide⟩
  exact ⟨veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one (by decide) (by decide),
    edgeMetricDim_eq_zero_of_subsingleton_edgeSet _⟩

end CompleteBipartiteStar

/-! ### 2. Hub-and-Rim Distance, Edge Metric Dimension, and VE-Domination for Wheels and Fans -/

section WheelAndFanEdgeMetric

private lemma dist_hubGraph_eq {V : Type*} [DecidableEq V] {G : SimpleGraph (Option V)}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hnone : ∀ i : V, G.Adj none (some i))
    (hsome : ∀ i j : V, G.Adj (some i) (some j) ↔ H.Adj i j) :
    (∀ i : V, G.dist none (some i) = 1) ∧
    (∀ i j : V, G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2) := by
  refine ⟨fun i ↦ dist_eq_one_iff_adj.mpr (hnone i), fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : H.Adj i j
    · rw [ite_eq_right (fun h ↦ (hij h).elim), ite_eq_left hadj]
      exact dist_eq_one_iff_adj.mpr ((hsome i j).mpr hadj)
    · rw [ite_eq_right (fun h ↦ (hij h).elim), ite_eq_right hadj]
      have hconn : G.Connected := ⟨fun x y ↦ by
        have hr : ∀ z : Option V, G.Reachable z none
          | none => .refl none | some k => Adj.reachable (hnone k).symm
        exact (hr x).trans (hr y).symm⟩
      have hle : G.dist (some i) (some j) ≤ 2 :=
        dist_le (Walk.cons (hnone i).symm (Walk.cons (hnone j) .nil))
      have hlt := hconn.one_lt_dist_of_ne_of_not_adj (fun h ↦ hij (Option.some.inj h))
        (fun h ↦ hadj ((hsome i j).mp h)); omega

private lemma dist_wheelGraph_none_some (n : ℕ) (i : Fin n) :
    (wheelGraph n).dist none (some i) = 1 :=
  (dist_hubGraph_eq (wheelGraph_adj_none_some n) (wheelGraph_adj_some_some n)).1 i

private lemma dist_wheelGraph_some_some (n : ℕ) (i j : Fin n) :
    (wheelGraph n).dist (some i) (some j) =
      if i = j then 0 else if (cycleGraph n).Adj i j then 1 else 2 :=
  (dist_hubGraph_eq (wheelGraph_adj_none_some n) (wheelGraph_adj_some_some n)).2 i j

private lemma dist_fanGraph_none_some (n : ℕ) (i : Fin n) :
    (fanGraph n).dist none (some i) = 1 :=
  (dist_hubGraph_eq (fanGraph_adj_none_some n) (fanGraph_adj_some_some n)).1 i

private lemma dist_fanGraph_some_some (n : ℕ) (i j : Fin n) :
    (fanGraph n).dist (some i) (some j) =
      if i = j then 0 else if (pathGraph n).Adj i j then 1 else 2 :=
  (dist_hubGraph_eq (fanGraph_adj_none_some n) (fanGraph_adj_some_some n)).2 i j

private lemma veDomNum_hubGraph_one {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Option (Fin n))}
    (hnone : ∀ i : Fin n, G.Adj none (some i)) : veDomNum G = 1 := by
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj none (some ⟨0, hn⟩) := hnone _; rw [hbot] at hadj; exact hadj
  refine le_antisymm ?_ (one_le_veDomNum_of_ne_bot hne_bot)
  have hdom : G.IsDominatingSet (({none} : Finset (Option (Fin n))) : Set (Option (Fin n))) :=
    fun x hx ↦ match x with
      | none => (hx (by simp)).elim | some i => ⟨none, by simp, (hnone i).symm⟩
  exact (veDomNum_le_of_isIsolatingSet (IsIsolatingSet.of_isDominatingSet hdom)).trans_eq
    (Finset.card_singleton none)

/-- For `1 ≤ n`, `veDomNum (wheelGraph n) = 1`. -/
theorem veDomNum_wheelGraph {n : ℕ} (hn : 1 ≤ n) : veDomNum (wheelGraph n) = 1 :=
  veDomNum_hubGraph_one hn (wheelGraph_adj_none_some n)

/-- For `1 ≤ n`, `veDomNum (fanGraph n) = 1`. -/
theorem veDomNum_fanGraph {n : ℕ} (hn : 1 ≤ n) : veDomNum (fanGraph n) = 1 :=
  veDomNum_hubGraph_one hn (fanGraph_adj_none_some n)

private def rimPrefixFinset (n : ℕ) : Finset (Option (Fin n)) :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1)).image some

private lemma card_rimPrefixFinset {n : ℕ} (hn : 1 ≤ n) : (rimPrefixFinset n).card = n - 1 := by
  rw [rimPrefixFinset, Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  have himg : Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1) = (Finset.range (n - 1)).attach.map
      ⟨fun k ↦ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨_, hk, hki⟩ ↦ hki ▸ hk⟩
  rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma some_mem_rimPrefixFinset_iff {n : ℕ} (i : Fin n) :
    some i ∈ rimPrefixFinset n ↔ i.val < n - 1 := by simp [rimPrefixFinset]

private lemma isVEDomEdgeGenerator_hubGraph_rimPrefix {n : ℕ} {G : SimpleGraph (Option (Fin n))}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hn : 4 ≤ n) (hconn : G.Connected)
    (hnone : ∀ i : Fin n, G.Adj none (some i))
    (hsome : ∀ i j : Fin n, G.Adj (some i) (some j) ↔ H.Adj i j)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (hsep : ∀ i : Fin n, i.val < n - 1 → H.Adj i ⟨n - 1, by omega⟩ →
      ∃ w : Fin n, w.val < n - 1 ∧ w ≠ i ∧ ¬ H.Adj w i ∧ ¬ H.Adj w ⟨n - 1, by omega⟩) :
    IsVEDomEdgeGenerator G (rimPrefixFinset n : Set (Option (Fin n))) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have h0_mem : (some ⟨0, by omega⟩ : Option (Fin n)) ∈ rimPrefixFinset n := by
    rw [some_mem_rimPrefixFinset_iff]; dsimp; omega
  refine ⟨?_, ?_⟩
  · rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]; rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y => match x, y with
      | none, _ =>
        exact ⟨_, h0_mem, (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inl (hnone _).symm))⟩
      | some _, none =>
        exact ⟨_, h0_mem, (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inr (hnone _).symm))⟩
      | some i, some j =>
        by_cases hi : i.val < n - 1
        · exact ⟨_, (some_mem_rimPrefixFinset_iff i).mpr hi,
            (veDominatesEdge_mk _ _ _ _).mpr (Or.inl (Or.inl rfl))⟩
        · have hj : j.val < n - 1 := by
            have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne ((hsome i j).mp he).ne; omega
          exact ⟨_, (some_mem_rimPrefixFinset_iff j).mpr hj,
            (veDominatesEdge_mk _ _ _ _).mpr (Or.inl (Or.inr rfl))⟩
  · rw [hconn.isEdgeMetricGenerator_iff_dist]; rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ he_ne
    by_contra hno; push Not at hno
    have hmem_iff : ∀ i : Fin n, i.val < n - 1 → (some i ∈ e₁ ↔ some i ∈ e₂) := fun i hi ↦ by
      rw [← hconn.edgeDist_eq_zero_iff, ← hconn.edgeDist_eq_zero_iff]
      exact iff_of_eq (congrArg (· = 0) (hno (some i) ((some_mem_rimPrefixFinset_iff i).mpr hi)))
    have hlast_ne : ∀ i : Fin n, i.val < n - 1 → i ≠ last := fun i hi h ↦ by
      have := congrArg Fin.val h; dsimp [last] at this; omega
    have hcls : ∀ z : Option (Fin n),
        (∃ i : Fin n, i.val < n - 1 ∧ z = some i) ∨ (z = none ∨ z = some last)
      | none => Or.inr (Or.inl rfl)
      | some i => if hi : i.val < n - 1 then Or.inl ⟨i, hi, rfl⟩ else
          Or.inr (Or.inr (congrArg some (Fin.ext (by have := i.isLt; dsimp [last]; omega))))
    have h12 : ∀ {x y : Option (Fin n)}, s(x, y) ∈ G.edgeSet →
        (∃ i j : Fin n, i.val < n - 1 ∧ j.val < n - 1 ∧ s(x, y) = s(some i, some j)) ∨
        (∃ i : Fin n, i.val < n - 1 ∧ ∃ z, (z = none ∨ z = some last) ∧ s(x, y) = s(some i, z)) ∨
        s(x, y) = s(none, some last) := fun {x y} hxy ↦ by
      rcases hcls x with ⟨i, hi, rfl⟩ | hx <;> rcases hcls y with ⟨j, hj, rfl⟩ | hy
      exacts [Or.inl ⟨i, j, hi, hj, rfl⟩, Or.inr (Or.inl ⟨i, hi, y, hy, rfl⟩),
        Or.inr (Or.inl ⟨j, hj, x, hx, Sym2.eq_swap⟩), by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          exacts [(G.loopless.irrefl none hxy).elim, Or.inr (Or.inr rfl),
            Or.inr (Or.inr Sym2.eq_swap), (G.loopless.irrefl (some last) hxy).elim]]
    have hhalf : ∀ {a b c d : Option (Fin n)}, s(a, b) ∈ G.edgeSet →
        (∀ i : Fin n, i.val < n - 1 → (some i ∈ s(a, b) ↔ some i ∈ s(c, d))) →
        (∃ i j : Fin n, i.val < n - 1 ∧ j.val < n - 1 ∧ s(a, b) = s(some i, some j)) →
        s(a, b) = s(c, d) := fun {a b c d} hab hiff ⟨i, j, hi, hj, heq⟩ ↦ by
      have hij : (some i : Option (Fin n)) ≠ some j := by rw [heq] at hab; exact hab.ne
      rw [heq]; symm
      rcases Sym2.mem_iff.mp ((hiff i hi).mp (heq ▸ Sym2.mem_mk_left _ _)) with h1 | h1 <;>
        rcases Sym2.mem_iff.mp ((hiff j hj).mp (heq ▸ Sym2.mem_mk_right _ _)) with h2 | h2
      exacts [(hij (h1.trans h2.symm)).elim, by rw [h1, h2], by rw [h1, h2, Sym2.eq_swap],
        (hij (h1.trans h2.symm)).elim]
    have hnot_spoke : ∀ (i : Fin n) {x y : Sym2 (Option (Fin n))},
        (∀ v ∈ (rimPrefixFinset n : Set (Option (Fin n))), G.edgeDist v x = G.edgeDist v y) →
        i.val < n - 1 → x = s(some i, none) → y = s(some i, some last) →
        y ∈ G.edgeSet → False := fun i x y hdeq hi hx hy hyE ↦ by
      obtain ⟨w, hwi, hwne, hnw1, hnw2⟩ :=
        hsep i hi (by rw [hy] at hyE; exact (hsome i last).mp hyE)
      have hweq := hdeq (some w) ((some_mem_rimPrefixFinset_iff w).mpr hwi)
      change G.edgeDist (some w) x = G.edgeDist (some w) y at hweq
      rw [hx, hy, edgeDist_mk, edgeDist_mk, dist_eq_one_iff_adj.mpr (hnone w).symm,
        hdist2 w i, hdist2 w last] at hweq
      have hnw2' : ¬ H.Adj w last := hnw2; simp [hwne, hlast_ne w hwi, hnw1, hnw2'] at hweq
    have hin_none : ∀ {k : Fin n}, k.val < n - 1 → some k ∈ s(none, some last) → False :=
      fun hk hm ↦ (Sym2.mem_iff.mp hm).elim (fun h ↦ nomatch h) fun h ↦
        hlast_ne _ hk (Option.some.inj h)
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      apply he_ne; apply Subtype.ext
      rcases h12 he₁ with hA | ⟨i, hi, z₁, hz₁, heq1⟩ | heq1
      · exact hhalf he₁ hmem_iff hA
      · rcases h12 he₂ with hB | ⟨k, hk, z₂, hz₂, heq2⟩ | heq2
        · exact (hhalf he₂ (fun m hm ↦ (hmem_iff m hm).symm) hB).symm
        · have hik : i = k := (Sym2.mem_iff.mp
            (heq2 ▸ (hmem_iff i hi).mp (heq1 ▸ Sym2.mem_mk_left _ _))).elim Option.some.inj
            fun h2 ↦ by rcases hz₂ with rfl | rfl; · nomatch h2
                        · exact absurd (Option.some.inj h2) (hlast_ne i hi)
          subst hik; rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
          exacts [heq1.trans heq2.symm, (hnot_spoke i hno hi heq1 heq2 he₂).elim,
            (hnot_spoke i (fun v hv ↦ (hno v hv).symm) hi heq2 heq1 he₁).elim, heq1.trans heq2.symm]
        · exact (hin_none hi (heq2 ▸ (hmem_iff i hi).mp (heq1 ▸ Sym2.mem_mk_left _ _))).elim
      · rcases h12 he₂ with hB | ⟨k, hk, _, _, heq2⟩ | heq2
        · exact (hhalf he₂ (fun m hm ↦ (hmem_iff m hm).symm) hB).symm
        · exact (hin_none hk (heq1 ▸ (hmem_iff k hk).mpr (heq2 ▸ Sym2.mem_mk_left _ _))).elim
        · exact heq1.trans heq2.symm

private lemma isVEDomEdgeGenerator_wheelGraph_rimPrefix {n : ℕ} (hn : 5 ≤ n) :
    IsVEDomEdgeGenerator (wheelGraph n) (rimPrefixFinset n : Set (Option (Fin n))) := by
  refine isVEDomEdgeGenerator_hubGraph_rimPrefix (by omega) (connected_wheelGraph n)
    (wheelGraph_adj_none_some n) (wheelGraph_adj_some_some n) (dist_wheelGraph_some_some n)
    fun i hi hadj ↦ ?_
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hcases : i.val = 0 ∨ i.val = n - 2 := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · have hval := congrArg Fin.val h1; rw [Fin.val_add, h1v] at hval; dsimp at hval
      rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at hval; omega
    · have hval := congrArg Fin.val h2; rw [Fin.val_add, h1v] at hval; dsimp at hval
      rw [show (n - 1 + 1) % n = 0 by rw [show n - 1 + 1 = n by omega, Nat.mod_self]] at hval
      omega
  have hsub_ne : ∀ {a b : Fin n}, a.val < b.val → b.val - a.val ≠ 1 →
      b.val - a.val ≠ n - 1 → ¬ (cycleGraph n).Adj a b := fun {a b} hlt h1 h2 had ↦ by
    rw [cycleGraph_adj'] at had
    have hs1 : (a - b).val = n + a.val - b.val := by
      rw [Fin.val_sub]; have := b.isLt
      rw [show n - b.val + a.val = n + a.val - b.val by omega, Nat.mod_eq_of_lt (by omega)]
    have hs2 : (b - a).val = b.val - a.val := Fin.sub_val_of_le (Fin.mk_le_mk.mpr hlt.le)
    rw [hs1, hs2] at had; omega
  rcases hcases with hi0 | hi2
  · exact ⟨⟨2, by omega⟩, by dsimp; omega, Fin.ne_of_val_ne (by dsimp; omega),
      fun h ↦ hsub_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) h.symm,
      hsub_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩
  · exact ⟨⟨1, by omega⟩, by dsimp; omega, Fin.ne_of_val_ne (by dsimp; omega),
      hsub_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
      hsub_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩

private lemma isVEDomEdgeGenerator_fanGraph_rimPrefix {n : ℕ} (hn : 4 ≤ n) :
    IsVEDomEdgeGenerator (fanGraph n) (rimPrefixFinset n : Set (Option (Fin n))) :=
  isVEDomEdgeGenerator_hubGraph_rimPrefix hn (connected_fanGraph n) (fanGraph_adj_none_some n)
    (fanGraph_adj_some_some n) (dist_fanGraph_some_some n) fun i hi hadj ↦ by
      rw [pathGraph_adj] at hadj; dsimp at hadj
      refine ⟨⟨0, by omega⟩, by dsimp; omega, Fin.ne_of_val_ne (by dsimp; omega), ?_, ?_⟩ <;>
        (rw [pathGraph_adj]; dsimp; omega)

/-! #### Small-case finite evaluation checkers for `wheelGraph` and `fanGraph` -/

private def evalEdgeDistHub {V : Type*} (d : V → V → ℕ) (v : V) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun x y ↦ min (d v x) (d v y), fun _ _ ↦ min_comm _ _⟩

private def checkVEDomHub {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) : Bool :=
  edges.all fun e ↦ L.any fun w ↦ decide (VEDominatesEdge G w e)

private def checkEdgeMetricHub {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) (d : V → V → ℕ)
    (L : List V) : Bool := edges.all fun e₁ ↦ edges.all fun e₂ ↦
  (e₁ == e₂) || L.any fun v ↦ evalEdgeDistHub d v e₁ != evalEdgeDistHub d v e₂

private def checkDomHub {V : Type*} [DecidableEq V] (verts : List V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) : Bool :=
  verts.all fun u ↦ decide (u ∈ L) || L.any fun v ↦ decide (G.Adj u v)

private def checkMetricHub {V : Type*} [DecidableEq V] (verts : List V) (d : V → V → ℕ)
    (L : List V) : Bool :=
  verts.all fun u ↦ verts.all fun v ↦ (u == v) || L.any fun w ↦ d w u != d w v

private lemma isEdgeMetricGenerator_hub_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    G.IsEdgeMetricGenerator {x : V | x ∈ L} ↔ checkEdgeMetricHub edges d L = true := by
  rw [hconn.isEdgeMetricGenerator_iff_dist]
  have hed : ∀ v (e : Sym2 V), G.edgeDist v e = evalEdgeDistHub d v e := fun v e ↦ by
    induction e using Sym2.ind with | _ x y => simp [evalEdgeDistHub, hd]
  simp only [checkEdgeMetricHub, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne, Subtype.forall, hedges, Set.mem_ofPred_eq, hed]
  refine ⟨fun h e₁ he₁ e₂ he₂ ↦ if heq : e₁ = e₂ then Or.inl heq else
      Or.inr (h e₁ he₁ e₂ he₂ fun hs ↦ heq (congrArg Subtype.val hs)),
    fun h e₁ he₁ e₂ he₂ hne ↦ (h e₁ he₁ e₂ he₂).resolve_left fun heq ↦ hne (Subtype.ext heq)⟩

private lemma isMetricGenerator_hub_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (verts : List V) (hverts : ∀ u, u ∈ verts) (d : V → V → ℕ)
    (hd : ∀ u v, G.dist u v = d u v) (L : List V) :
    G.IsMetricGenerator {x : V | x ∈ L} ↔ checkMetricHub verts d L = true := by
  rw [hconn.isMetricGenerator_iff_dist]
  simp only [checkMetricHub, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne, Set.mem_ofPred_eq, hd]
  refine ⟨fun h u _ v _ ↦ if huv : u = v then Or.inl huv else Or.inr (h huv),
    fun h u v hne ↦ (h u (hverts u) v (hverts v)).resolve_left hne⟩

private lemma isDomMetricGenerator_hub_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (verts : List V) (hverts : ∀ u, u ∈ verts)
    (d : V → V → ℕ) (hd : ∀ u v, G.dist u v = d u v) (L : List V) :
    IsDomMetricGenerator G {x : V | x ∈ L} ↔
      (checkDomHub verts G L && checkMetricHub verts d L) = true := by
  rw [isDomMetricGenerator_def, Bool.and_eq_true, G.isDominatingSet_iff,
    isMetricGenerator_hub_iff hconn verts hverts d hd]
  simp only [checkDomHub, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Set.mem_ofPred_eq]
  refine and_congr ⟨fun h u _ ↦ if hu : u ∈ L then Or.inl hu else Or.inr (h u hu),
    fun h u hu ↦ (h u (hverts u)).resolve_left hu⟩ Iff.rfl

private def optVerts (n : ℕ) : List (Option (Fin n)) := none :: (List.finRange n).map some

private lemma mem_optVerts {n : ℕ} (x : Option (Fin n)) : x ∈ optVerts n := by
  cases x <;> simp [optVerts, List.mem_finRange]

private def hubDistFn {n : ℕ} (G : SimpleGraph (Option (Fin n))) [DecidableRel G.Adj]
    (u v : Option (Fin n)) : ℕ :=
  if u = v then 0 else if decide (G.Adj u v) then 1 else 2

private lemma hub_dist_eq {n : ℕ} {G : SimpleGraph (Option (Fin n))} {H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hn : ∀ i : Fin n, G.Adj none (some i)) (hs : ∀ i j, G.Adj (some i) (some j) ↔ H.Adj i j)
    (h2 : ∀ i j, G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (u v : Option (Fin n)) : G.dist u v = hubDistFn G u v := by
  match u, v with
  | none, none => simp [hubDistFn]
  | none, some j => simp [h1, hubDistFn, hn]
  | some i, none => simp [SimpleGraph.dist_comm, h1, hubDistFn, (hn i).symm]
  | some i, some j =>
    rw [h2]; by_cases hij : i = j; · subst hij; simp [hubDistFn]
    · by_cases hadj : H.Adj i j <;> simp [hij, hadj, hs i j, hubDistFn]

private def wheelEdgesList (n : ℕ) [NeZero n] : List (Sym2 (Option (Fin n))) :=
  ((List.finRange n).map fun i ↦ s(none, some i)) ++
    ((List.finRange n).map fun i ↦ s(some i, some (i + 1)))

private def fanEdgesList (n : ℕ) : List (Sym2 (Option (Fin n))) :=
  ((List.finRange n).map fun i ↦ s(none, some i)) ++
    ((List.finRange n).filterMap fun i : Fin n ↦
      if hi : i.val + 1 < n then some s(some i, some ⟨i.val + 1, hi⟩) else none)

private lemma mem_wheelEdges3_iff (e : Sym2 (Option (Fin 3))) :
    e ∈ (wheelGraph 3).edgeSet ↔ e ∈ wheelEdgesList 3 :=
  Sym2.ind (fun x y ↦ by revert x y; decide) e

private lemma mem_wheelEdges4_iff (e : Sym2 (Option (Fin 4))) :
    e ∈ (wheelGraph 4).edgeSet ↔ e ∈ wheelEdgesList 4 :=
  Sym2.ind (fun x y ↦ by revert x y; decide) e

private lemma mem_fanEdges2_iff (e : Sym2 (Option (Fin 2))) :
    e ∈ (fanGraph 2).edgeSet ↔ e ∈ fanEdgesList 2 :=
  Sym2.ind (fun x y ↦ by revert x y; decide) e

private lemma mem_fanEdges3_iff (e : Sym2 (Option (Fin 3))) :
    e ∈ (fanGraph 3).edgeSet ↔ e ∈ fanEdgesList 3 :=
  Sym2.ind (fun x y ↦ by revert x y; decide) e

private lemma isVEDomEdgeGenerator_hub_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    IsVEDomEdgeGenerator G {x : V | x ∈ L} ↔
      (checkVEDomHub edges G L && checkEdgeMetricHub edges d L) = true := by
  rw [isVEDomEdgeGenerator_def, Bool.and_eq_true,
    isIsolatingSet_iff_forall_edgeSet_veDominatesEdge,
    isEdgeMetricGenerator_hub_iff hconn edges hedges d hd L]
  simp [checkVEDomHub, List.all_eq_true, List.any_eq_true, Subtype.forall, hedges]

private lemma le_upper_of_check {V : Type*} [DecidableEq V] {P : Set V → Prop}
    {chk : List V → Bool} (hchk : ∀ L, P {x : V | x ∈ L} ↔ chk L = true)
    (L : List V) (hL : chk L = true) :
    P (L.toFinset : Set V) ∧ L.toFinset.card ≤ L.length :=
  ⟨by rw [show (L.toFinset : Set V) = {x : V | x ∈ L} by ext x; simp, hchk]; exact hL,
    List.toFinset_card_le L⟩

private lemma eval_dim_two {V : Type*} [Fintype V] {P : Set V → Prop}
    (hmono : ∀ ⦃A B : Set V⦄, A ⊆ B → P A → P B) {inv : ℕ}
    (hup : ∀ S : Finset V, P (S : Set V) → inv ≤ S.card)
    (hwit : ∃ S : Finset V, S.card = inv ∧ P (S : Set V)) (verts : List V) (hverts : ∀ x, x ∈ verts)
    (chk : List V → Bool) (hchk : ∀ L, P {x : V | x ∈ L} ↔ chk L = true)
    (hne : 1 ≤ Fintype.card V) (L : List V) (hLen : L.length = 2) (hL : chk L = true)
    (hall : (verts.all fun x ↦ !chk [x]) = true) : inv = 2 := by
  classical
  refine le_antisymm ((hup L.toFinset (le_upper_of_check hchk L hL).1).trans
    ((le_upper_of_check hchk L hL).2.trans_eq hLen)) ?_
  obtain ⟨S, rfl, hS⟩ := hwit; by_contra hlt
  obtain ⟨T, hST, -, hTcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (by omega : S.card ≤ 1) (by simpa using hne)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hTcard
  have hTP : P {y : V | y ∈ [x]} := by
    convert hmono (Finset.coe_subset.mpr hST) hS using 1; ext y; simp
  rw [hchk] at hTP; have hf := List.all_eq_true.mp hall x (hverts x); simp [hTP] at hf

private lemma eval_dim_three {V : Type*} [Fintype V] {P : Set V → Prop}
    (hmono : ∀ ⦃A B : Set V⦄, A ⊆ B → P A → P B) {inv : ℕ}
    (hup : ∀ S : Finset V, P (S : Set V) → inv ≤ S.card)
    (hwit : ∃ S : Finset V, S.card = inv ∧ P (S : Set V)) (verts : List V) (hverts : ∀ x, x ∈ verts)
    (chk : List V → Bool) (hchk : ∀ L, P {x : V | x ∈ L} ↔ chk L = true)
    (h2 : 2 ≤ Fintype.card V) (L : List V) (hLen : L.length = 3) (hL : chk L = true)
    (hall : (verts.all fun x ↦ verts.all fun y ↦ !chk [x, y]) = true) : inv = 3 := by
  classical
  refine le_antisymm ((hup L.toFinset (le_upper_of_check hchk L hL).1).trans
    ((le_upper_of_check hchk L hL).2.trans_eq hLen)) ?_
  obtain ⟨S, rfl, hS⟩ := hwit; by_contra hlt
  obtain ⟨T, hST, -, hTcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (by omega : S.card ≤ 2) (by simpa using h2)
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hTcard
  have hTP : P {z : V | z ∈ [x, y]} := by
    convert hmono (Finset.coe_subset.mpr hST) hS using 1; ext z; simp
  rw [hchk] at hTP
  have hf := List.all_eq_true.mp (List.all_eq_true.mp hall x (hverts x)) y (hverts y)
  simp [hTP] at hf

private lemma wheel_dist_eq (n : ℕ) (u v : Option (Fin n)) :
    (wheelGraph n).dist u v = hubDistFn (wheelGraph n) u v :=
  hub_dist_eq (dist_wheelGraph_none_some n) (wheelGraph_adj_none_some n)
    (wheelGraph_adj_some_some n) (dist_wheelGraph_some_some n) u v

private lemma fan_dist_eq (n : ℕ) (u v : Option (Fin n)) :
    (fanGraph n).dist u v = hubDistFn (fanGraph n) u v :=
  hub_dist_eq (dist_fanGraph_none_some n) (fanGraph_adj_none_some n)
    (fanGraph_adj_some_some n) (dist_fanGraph_some_some n) u v

private lemma hub_metric_eval_two {n : ℕ} {G : SimpleGraph (Option (Fin n))} [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ u v, G.dist u v = hubDistFn G u v)
    (hne : 1 ≤ Fintype.card (Option (Fin n))) (L : List (Option (Fin n))) (hLen : L.length = 2)
    (hL : checkMetricHub (optVerts n) (hubDistFn G) L = true) (hall : ((optVerts n).all fun x ↦
      !checkMetricHub (optVerts n) (hubDistFn G) [x]) = true) : G.metricDim = 2 :=
  eval_dim_two (fun _ _ h hA ↦ hA.mono h) (fun _ hS ↦ G.metricDim_le_of_isMetricGenerator hS)
    G.exists_finset_card_eq_metricDim (optVerts n) mem_optVerts
    (checkMetricHub (optVerts n) (hubDistFn G))
    (isMetricGenerator_hub_iff hc (optVerts n) mem_optVerts (hubDistFn G) hd) hne L hLen hL hall

private lemma hub_metric_eval_three {n : ℕ} {G : SimpleGraph (Option (Fin n))} [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ u v, G.dist u v = hubDistFn G u v)
    (h2 : 2 ≤ Fintype.card (Option (Fin n))) (L : List (Option (Fin n))) (hLen : L.length = 3)
    (hL : checkMetricHub (optVerts n) (hubDistFn G) L = true)
    (hall : ((optVerts n).all fun x ↦ (optVerts n).all fun y ↦
      !checkMetricHub (optVerts n) (hubDistFn G) [x, y]) = true) : G.metricDim = 3 :=
  eval_dim_three (fun _ _ h hA ↦ hA.mono h) (fun _ hS ↦ G.metricDim_le_of_isMetricGenerator hS)
    G.exists_finset_card_eq_metricDim (optVerts n) mem_optVerts
    (checkMetricHub (optVerts n) (hubDistFn G))
    (isMetricGenerator_hub_iff hc (optVerts n) mem_optVerts (hubDistFn G) hd) h2 L hLen hL hall

private lemma hub_dom_eval_three {n : ℕ} {G : SimpleGraph (Option (Fin n))} [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ u v, G.dist u v = hubDistFn G u v)
    (h2 : 2 ≤ Fintype.card (Option (Fin n))) (L : List (Option (Fin n))) (hLen : L.length = 3)
    (hL : (checkDomHub (optVerts n) G L && checkMetricHub (optVerts n) (hubDistFn G) L) = true)
    (hall : ((optVerts n).all fun x ↦ (optVerts n).all fun y ↦
      !(checkDomHub (optVerts n) G [x, y] &&
        checkMetricHub (optVerts n) (hubDistFn G) [x, y])) = true) : domMetricDim G = 3 :=
  eval_dim_three (fun _ _ h hA ↦ hA.mono h) (fun _ hS ↦ domMetricDim_le_of_isDomMetricGenerator hS)
    (exists_finset_card_eq_domMetricDim G) (optVerts n) mem_optVerts
    (fun M ↦ checkDomHub (optVerts n) G M && checkMetricHub (optVerts n) (hubDistFn G) M)
    (isDomMetricGenerator_hub_iff hc (optVerts n) mem_optVerts (hubDistFn G) hd) h2 L hLen hL hall

private lemma edgeMetricDim_wheelGraph_three : (wheelGraph 3).edgeMetricDim = 3 :=
  edgeMetricDim_eq_card_sub_one_of_two_universal (G := wheelGraph 3) (v₁ := none) (v₂ := some 0)
    (by decide) (Option.some_ne_none 0).symm (by decide) (by decide)

private lemma edgeMetricDim_wheelGraph_four : (wheelGraph 4).edgeMetricDim = 4 := by
  classical
  have hchk := isEdgeMetricGenerator_hub_iff (connected_wheelGraph 4) (wheelEdgesList 4)
    mem_wheelEdges4_iff (hubDistFn (wheelGraph 4)) (wheel_dist_eq 4)
  refine le_antisymm (((wheelGraph 4).edgeMetricDim_le_of_isEdgeMetricGenerator (le_upper_of_check
    hchk [none, some 0, some 1, some 2] (by decide)).1).trans (by decide)) ?_
  obtain ⟨S, hcard, hS⟩ := (wheelGraph 4).exists_finset_card_eq_edgeMetricDim
  rw [← hcard]; by_contra hlt
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (by omega : S.card ≤ 3) (by decide : 3 ≤ (Finset.univ : Finset (Option (Fin 4))).card)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT
  have hTP : (wheelGraph 4).IsEdgeMetricGenerator {w | w ∈ [x, y, z]} := by
    convert hS.mono (Finset.coe_subset.mpr hST) using 1; ext w; simp
  rw [hchk] at hTP
  have hall : ((optVerts 4).all fun a ↦ (optVerts 4).all fun b ↦ (optVerts 4).all fun c ↦
      decide (a = b ∨ a = c ∨ b = c) ||
        !checkEdgeMetricHub (wheelEdgesList 4) (hubDistFn (wheelGraph 4)) [a, b, c]) =
      true := by decide
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall x
    (mem_optVerts x)) y (mem_optVerts y)) z (mem_optVerts z)
  simp [hxy, hxz, hyz, hTP] at hf

/-- For `3 ≤ n`, `(wheelGraph n).edgeMetricDim = if n ≤ 4 then n else n - 1`. -/
theorem edgeMetricDim_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).edgeMetricDim = if n ≤ 4 then n else n - 1 := by
  split_ifs with h4
  · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    exacts [edgeMetricDim_wheelGraph_three, edgeMetricDim_wheelGraph_four]
  · have hlb := card_sub_two_le_edgeMetricDim_of_isUniversal (G := wheelGraph n) (v := none)
      fun x hx ↦ match x with | none => (hx rfl).elim | some i => wheelGraph_adj_none_some n i
    simp only [Fintype.card_option, Fintype.card_fin] at hlb
    exact le_antisymm (((wheelGraph n).edgeMetricDim_le_of_isEdgeMetricGenerator
      (isVEDomEdgeGenerator_wheelGraph_rimPrefix (by omega)).2).trans_eq
        (card_rimPrefixFinset (by omega))) (by omega)

/-- For `5 ≤ n`, `veDomEdgeMetricDim (wheelGraph n) = n - 1`. -/
theorem veDomEdgeMetricDim_wheelGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    veDomEdgeMetricDim (wheelGraph n) = n - 1 :=
  le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (isVEDomEdgeGenerator_wheelGraph_rimPrefix hn)).trans_eq (card_rimPrefixFinset (by omega)))
    ((by rw [edgeMetricDim_wheelGraph (by omega), ite_eq_right (by omega)] :
      n - 1 = (wheelGraph n).edgeMetricDim).trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- Exact vertex-edge dominant edge metric dimension of `wheelGraph n` for all `3 ≤ n`:
`veDomEdgeMetricDim (wheelGraph n) = if n ≤ 4 then n else n - 1`. -/
theorem veDomEdgeMetricDim_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (wheelGraph n) = if n ≤ 4 then n else n - 1 := by
  split_ifs with h4
  · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator (le_upper_of_check
        (isVEDomEdgeGenerator_hub_iff (connected_wheelGraph 3) (wheelEdgesList 3)
          mem_wheelEdges3_iff (hubDistFn (wheelGraph 3)) (wheel_dist_eq 3))
        [none, some 0, some 1] (by decide)).1).trans (by decide))
        (edgeMetricDim_wheelGraph_three.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))
    · exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator (le_upper_of_check
        (isVEDomEdgeGenerator_hub_iff (connected_wheelGraph 4) (wheelEdgesList 4)
          mem_wheelEdges4_iff (hubDistFn (wheelGraph 4)) (wheel_dist_eq 4))
        [none, some 0, some 1, some 2] (by decide)).1).trans (by decide))
        (edgeMetricDim_wheelGraph_four.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))
  · exact veDomEdgeMetricDim_wheelGraph_of_five_le (by omega)

/-- For all `3 ≤ n`, `veDomEdgeMetricDim (wheelGraph n) = (wheelGraph n).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_wheelGraph_eq_edgeMetricDim {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (wheelGraph n) = (wheelGraph n).edgeMetricDim :=
  (veDomEdgeMetricDim_wheelGraph hn).trans (edgeMetricDim_wheelGraph hn).symm

/-- Boundary case $F_{1,1} \cong K_2$: `(fanGraph 1).edgeMetricDim = 0`. -/
theorem edgeMetricDim_fanGraph_one : (fanGraph 1).edgeMetricDim = 0 := by
  have : Subsingleton (fanGraph 1).edgeSet := ⟨by
    rintro ⟨e₁, h1⟩ ⟨e₂, h2⟩; apply Subtype.ext
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      revert a b c d h1 h2; decide⟩
  exact edgeMetricDim_eq_zero_of_subsingleton_edgeSet _

/-- Boundary case $F_{1,1} \cong K_2$: `veDomEdgeMetricDim (fanGraph 1) = 1`. -/
theorem veDomEdgeMetricDim_fanGraph_one : veDomEdgeMetricDim (fanGraph 1) = 1 :=
  veDomEdgeMetricDim_eq_one_of_card_eq_two_maxDegree_eq_one (by decide) (by decide)

private lemma edgeMetricDim_fanGraph_two : (fanGraph 2).edgeMetricDim = 2 :=
  eval_dim_two (fun _ _ h hA ↦ hA.mono h)
    (fun _ hS ↦ (fanGraph 2).edgeMetricDim_le_of_isEdgeMetricGenerator hS)
    (fanGraph 2).exists_finset_card_eq_edgeMetricDim (optVerts 2) mem_optVerts
    (checkEdgeMetricHub (fanEdgesList 2) (hubDistFn (fanGraph 2)))
    (isEdgeMetricGenerator_hub_iff (connected_fanGraph 2) (fanEdgesList 2) mem_fanEdges2_iff
      (hubDistFn (fanGraph 2)) (fan_dist_eq 2))
    (by decide) [none, some 0] rfl (by decide) (by decide)

private lemma edgeMetricDim_fanGraph_three : (fanGraph 3).edgeMetricDim = 3 :=
  eval_dim_three (fun _ _ h hA ↦ hA.mono h)
    (fun _ hS ↦ (fanGraph 3).edgeMetricDim_le_of_isEdgeMetricGenerator hS)
    (fanGraph 3).exists_finset_card_eq_edgeMetricDim (optVerts 3) mem_optVerts
    (checkEdgeMetricHub (fanEdgesList 3) (hubDistFn (fanGraph 3)))
    (isEdgeMetricGenerator_hub_iff (connected_fanGraph 3) (fanEdgesList 3) mem_fanEdges3_iff
      (hubDistFn (fanGraph 3)) (fan_dist_eq 3))
    (by decide) [none, some 0, some 1] rfl (by decide) (by decide)

/-- For `2 ≤ n`, `(fanGraph n).edgeMetricDim = if n ≤ 3 then n else n - 1`. -/
theorem edgeMetricDim_fanGraph {n : ℕ} (hn : 2 ≤ n) :
    (fanGraph n).edgeMetricDim = if n ≤ 3 then n else n - 1 := by
  split_ifs with h3
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    exacts [edgeMetricDim_fanGraph_two, edgeMetricDim_fanGraph_three]
  · have hlb := card_sub_two_le_edgeMetricDim_of_isUniversal (G := fanGraph n) (v := none)
      fun x hx ↦ match x with | none => (hx rfl).elim | some i => fanGraph_adj_none_some n i
    simp only [Fintype.card_option, Fintype.card_fin] at hlb
    exact le_antisymm (((fanGraph n).edgeMetricDim_le_of_isEdgeMetricGenerator
      (isVEDomEdgeGenerator_fanGraph_rimPrefix (by omega)).2).trans_eq
        (card_rimPrefixFinset (by omega))) (by omega)

/-- For `4 ≤ n`, `veDomEdgeMetricDim (fanGraph n) = n - 1`. -/
theorem veDomEdgeMetricDim_fanGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    veDomEdgeMetricDim (fanGraph n) = n - 1 :=
  le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (isVEDomEdgeGenerator_fanGraph_rimPrefix hn)).trans_eq (card_rimPrefixFinset (by omega)))
    ((by rw [edgeMetricDim_fanGraph (by omega), ite_eq_right (by omega)] :
      n - 1 = (fanGraph n).edgeMetricDim).trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- For `5 ≤ n`, `veDomEdgeMetricDim (fanGraph n) = n - 1`. -/
theorem veDomEdgeMetricDim_fanGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    veDomEdgeMetricDim (fanGraph n) = n - 1 := veDomEdgeMetricDim_fanGraph_of_four_le (by omega)

/-- Exact vertex-edge dominant edge metric dimension of `fanGraph n` for all `2 ≤ n`:
`veDomEdgeMetricDim (fanGraph n) = if n ≤ 3 then n else n - 1`. -/
theorem veDomEdgeMetricDim_fanGraph {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (fanGraph n) = if n ≤ 3 then n else n - 1 := by
  split_ifs with h3
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator (le_upper_of_check
        (isVEDomEdgeGenerator_hub_iff (connected_fanGraph 2) (fanEdgesList 2)
          mem_fanEdges2_iff (hubDistFn (fanGraph 2)) (fan_dist_eq 2))
        [none, some 0] (by decide)).1).trans (by decide))
        (edgeMetricDim_fanGraph_two.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))
    · exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator (le_upper_of_check
        (isVEDomEdgeGenerator_hub_iff (connected_fanGraph 3) (fanEdgesList 3)
          mem_fanEdges3_iff (hubDistFn (fanGraph 3)) (fan_dist_eq 3))
        [none, some 0, some 1] (by decide)).1).trans (by decide))
        (edgeMetricDim_fanGraph_three.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim _))
  · exact veDomEdgeMetricDim_fanGraph_of_four_le (by omega)

/-- For all `2 ≤ n`, `veDomEdgeMetricDim (fanGraph n) = (fanGraph n).edgeMetricDim`. -/
theorem veDomEdgeMetricDim_fanGraph_eq_edgeMetricDim {n : ℕ} (hn : 2 ≤ n) :
    veDomEdgeMetricDim (fanGraph n) = (fanGraph n).edgeMetricDim :=
  (veDomEdgeMetricDim_fanGraph hn).trans (edgeMetricDim_fanGraph hn).symm

end WheelAndFanEdgeMetric

/-! ### 3. Metric Dimension, Dominant Metric Dimension, and Small-Order Behavior -/

section WheelAndFanMetricAndDomMetric

/-! #### 3.1. Exact evaluations at `n = 5, 6` -/

/-- `(wheelGraph 5).metricDim = 2`. -/
theorem metricDim_wheelGraph_five : (wheelGraph 5).metricDim = 2 :=
  hub_metric_eval_two (connected_wheelGraph 5) (wheel_dist_eq 5) (by decide)
    [some 0, some 1] rfl (by decide) (by decide)

/-- `domMetricDim (wheelGraph 5) = 3`. -/
theorem domMetricDim_wheelGraph_five : domMetricDim (wheelGraph 5) = 3 :=
  hub_dom_eval_three (connected_wheelGraph 5) (wheel_dist_eq 5) (by decide)
    [none, some 0, some 1] rfl (by decide) (by decide)

/-- On `wheelGraph 5` (`5 % 5 = 0`), `domMetricDim (wheelGraph 5) = 3 ≠ 2 = metricDim`. -/
theorem domMetricDim_wheelGraph_five_ne_metricDim :
    domMetricDim (wheelGraph 5) ≠ (wheelGraph 5).metricDim := by
  rw [domMetricDim_wheelGraph_five, metricDim_wheelGraph_five]; decide

/-- `(wheelGraph 6).metricDim = 3`. -/
theorem metricDim_wheelGraph_six_eval : (wheelGraph 6).metricDim = 3 :=
  hub_metric_eval_three (connected_wheelGraph 6) (wheel_dist_eq 6) (by decide)
    [none, some 0, some 2] rfl (by decide) (by decide)

private lemma domMetricDim_wheelGraph_six_eval : domMetricDim (wheelGraph 6) = 3 :=
  le_antisymm ((domMetricDim_le_of_isDomMetricGenerator (le_upper_of_check
    (isDomMetricGenerator_hub_iff (connected_wheelGraph 6) (optVerts 6) mem_optVerts
      (hubDistFn (wheelGraph 6)) (wheel_dist_eq 6)) [none, some 0, some 2] (by decide)).1).trans
    (by decide)) (metricDim_wheelGraph_six_eval ▸ metricDim_le_domMetricDim _)

/-- On `wheelGraph 6` (`6 % 5 = 1`), `domMetricDim (wheelGraph 6) = 3 ≠ 4 = metricDim + 1`. -/
theorem domMetricDim_wheelGraph_six_ne_metricDim_add_one :
    domMetricDim (wheelGraph 6) ≠ (wheelGraph 6).metricDim + 1 := by
  rw [domMetricDim_wheelGraph_six_eval, metricDim_wheelGraph_six_eval]; decide

/-- `(fanGraph 5).metricDim = 2`. -/
theorem metricDim_fanGraph_five : (fanGraph 5).metricDim = 2 := hub_metric_eval_two
  (connected_fanGraph 5) (fan_dist_eq 5) (by decide) [some 0, some 4] rfl (by decide) (by decide)

/-- `domMetricDim (fanGraph 5) = 3`. -/
theorem domMetricDim_fanGraph_five : domMetricDim (fanGraph 5) = 3 :=
  hub_dom_eval_three (connected_fanGraph 5) (fan_dist_eq 5) (by decide)
    [none, some 0, some 2] rfl (by decide) (by decide)

/-- On `fanGraph 5` (`5 % 5 = 0`), `domMetricDim (fanGraph 5) = 3 ≠ 2 = metricDim`. -/
theorem domMetricDim_fanGraph_five_ne_metricDim :
    domMetricDim (fanGraph 5) ≠ (fanGraph 5).metricDim := by
  rw [domMetricDim_fanGraph_five, metricDim_fanGraph_five]; decide

/-- `(fanGraph 6).metricDim = 3`. -/
theorem metricDim_fanGraph_six : (fanGraph 6).metricDim = 3 :=
  hub_metric_eval_three (connected_fanGraph 6) (fan_dist_eq 6) (by decide)
    [none, some 1, some 3] rfl (by decide) (by decide)

/-- `domMetricDim (fanGraph 6) = 3`. -/
theorem domMetricDim_fanGraph_six : domMetricDim (fanGraph 6) = 3 :=
  le_antisymm ((domMetricDim_le_of_isDomMetricGenerator (le_upper_of_check
    (isDomMetricGenerator_hub_iff (connected_fanGraph 6) (optVerts 6) mem_optVerts
      (hubDistFn (fanGraph 6)) (fan_dist_eq 6)) [none, some 1, some 3] (by decide)).1).trans
    (by decide)) (metricDim_fanGraph_six ▸ metricDim_le_domMetricDim _)

/-- On `fanGraph 6` (`6 % 5 = 1`), `domMetricDim (fanGraph 6) = 3 ≠ 4 = metricDim + 1`. -/
theorem domMetricDim_fanGraph_six_ne_metricDim_add_one :
    domMetricDim (fanGraph 6) ≠ (fanGraph 6).metricDim + 1 := by
  rw [domMetricDim_fanGraph_six, metricDim_fanGraph_six]; decide

/-! #### 3.2. Uniform double-counting lower bound (`(2*n+2)/5` and `(2*n+4)/5`) -/

private def rimFilter {n : ℕ} (S : Finset (Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun x ↦ some x ∈ S)

private lemma card_rimFilter_le {n : ℕ} (S : Finset (Option (Fin n))) :
    (rimFilter S).card ≤ S.card := by
  rw [← Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  exact Finset.card_le_card fun _ hz ↦
    let ⟨_, hx, heq⟩ := Finset.mem_image.mp hz; heq ▸ (Finset.mem_filter.mp hx).2

private lemma hubGraph_doubleCount_lower {n : ℕ} {G : SimpleGraph (Option (Fin n))}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hconn : G.Connected)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (hdeg : ∀ x : Fin n, H.degree x ≤ 2)
    {S : Finset (Option (Fin n))} (hS : G.IsMetricGenerator (S : Set (Option (Fin n)))) :
    let U0 : Finset (Fin n) := (Finset.univ \ rimFilter S).filter
      (fun x ↦ ((rimFilter S).filter (fun s ↦ H.Adj x s)).card = 0)
    U0.card ≤ 1 ∧ 2 * (n - U0.card) ≤ 5 * (rimFilter S).card := by
  classical
  intro U0; let Srim := rimFilter S; let U := Finset.univ \ Srim
  let NS : Fin n → Finset (Fin n) := fun x ↦ Srim.filter (fun s ↦ H.Adj x s)
  have hmet := (hconn.isMetricGenerator_iff_dist (S : Set (Option (Fin n)))).mp hS
  have hinj : ∀ x ∈ U, ∀ y ∈ U, NS x = NS y → x = y := fun x hxU y hyU hNS ↦ by
    by_contra hne
    have hxS : some x ∉ S := by simpa [Srim, rimFilter, U] using (Finset.mem_sdiff.mp hxU).2
    have hyS : some y ∉ S := by simpa [Srim, rimFilter, U] using (Finset.mem_sdiff.mp hyU).2
    obtain ⟨w, hwS, hdiff⟩ := hmet (fun h ↦ hne (Option.some.inj h)); apply hdiff
    cases w with
    | none => rw [hdist1 x, hdist1 y]
    | some s =>
      have hsS : s ∈ Srim := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hwS⟩
      have hmem_iff : H.Adj x s ↔ H.Adj y s := by
        have h1 : s ∈ NS x ↔ s ∈ NS y := by rw [hNS]
        simpa [NS, hsS] using h1
      rw [hdist2 s x, hdist2 s y]
      have hadj_iff : H.Adj s x ↔ H.Adj s y :=
        (H.adj_comm s x).trans (hmem_iff.trans (H.adj_comm y s))
      simp [show s ≠ x from fun h ↦ hxS (h ▸ hwS), show s ≠ y from fun h ↦ hyS (h ▸ hwS), hadj_iff]
  have hU0_le : U0.card ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro x y hx hy
    exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      ((Finset.card_eq_zero.mp (Finset.mem_filter.mp hx).2).trans
        (Finset.card_eq_zero.mp (Finset.mem_filter.mp hy).2).symm)
  let U1 := U.filter (fun x ↦ (NS x).card = 1); let U2 := U.filter (fun x ↦ 2 ≤ (NS x).card)
  have hU_part : U0.card + U1.card + U2.card = U.card := by
    let Uge1 := U.filter (fun x ↦ ¬ (NS x).card = 0)
    have h0 := Finset.card_filter_add_card_filter_not (s := U) (p := fun x ↦ (NS x).card = 0)
    have h12 := Finset.card_filter_add_card_filter_not (s := Uge1) (p := fun x ↦ (NS x).card = 1)
    rw [show Uge1.filter (fun x ↦ (NS x).card = 1) = U1 from by
        ext x; simp only [Finset.mem_filter, Uge1, U1]; exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩,
          fun ⟨a, b⟩ ↦ ⟨⟨a, by omega⟩, b⟩⟩,
      show Uge1.filter (fun x ↦ ¬ (NS x).card = 1) = U2 from by
        ext x; simp only [Finset.mem_filter, Uge1, U2]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, by omega⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, by omega⟩, by omega⟩⟩] at h12
    change U0.card + Uge1.card = U.card at h0; omega
  have hSrim_U : Srim.card + U.card = n := by
    dsimp [U]; rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Srim)).trans (by simp)
  have hsum_deg : ∀ A : Finset (Fin n),
      ∑ s ∈ Srim, (A.filter fun x ↦ H.Adj x s).card = ∑ x ∈ A, (NS x).card := fun A ↦ by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter (fun s ↦ H.Adj x s) Srim).symm
  have hd1_le : ∀ s ∈ Srim, (U1.filter fun x ↦ H.Adj x s).card ≤ 1 := fun s hs ↦ by
    rw [Finset.card_le_one_iff]; intro x y hx hy
    obtain ⟨hx1, hxa⟩ := Finset.mem_filter.mp hx; obtain ⟨hy1, hya⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxU, hxc⟩ := Finset.mem_filter.mp hx1; obtain ⟨hyU, hyc⟩ := Finset.mem_filter.mp hy1
    have hsing : ∀ z : Fin n, (NS z).card = 1 → H.Adj z s → NS z = {s} := fun z hzc hza ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hzc
      have hsa : s = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨hs, hza⟩)
      rw [ha, hsa]
    exact hinj x hxU y hyU ((hsing x hxc hxa).trans (hsing y hyc hya).symm)
  have hd12_le : ∀ s : Fin n,
      (U1.filter fun x ↦ H.Adj x s).card + (U2.filter fun x ↦ H.Adj x s).card ≤ 2 := fun s ↦ by
    have hdisj : Disjoint (U1.filter fun x ↦ H.Adj x s) (U2.filter fun x ↦ H.Adj x s) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
    have hle := Finset.card_le_card (Finset.union_subset
      (fun x hx ↦ by rw [mem_neighborFinset, H.adj_comm]; exact (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ by rw [mem_neighborFinset, H.adj_comm]; exact (Finset.mem_filter.mp hx).2) :
      U1.filter (fun x ↦ H.Adj x s) ∪ U2.filter (fun x ↦ H.Adj x s) ⊆ H.neighborFinset s)
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree] at hle
    exact hle.trans (hdeg s)
  have hsum1 : ∑ s ∈ Srim, (U1.filter fun x ↦ H.Adj x s).card = U1.card := by
    rw [hsum_deg]
    exact (Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2).trans (by simp [U1])
  have hsum2 : 2 * U2.card ≤ ∑ s ∈ Srim, (U2.filter fun x ↦ H.Adj x s).card := by
    rw [hsum_deg]; exact (by simp [mul_comm] : 2 * U2.card = ∑ _x ∈ U2, 2).trans_le
      (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hsum_comb : 2 * ∑ s ∈ Srim, (U1.filter fun x ↦ H.Adj x s).card +
      ∑ s ∈ Srim, (U2.filter fun x ↦ H.Adj x s).card ≤ 3 * Srim.card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun s hs ↦ show 2 * (U1.filter fun x ↦ H.Adj x s).card +
      (U2.filter fun x ↦ H.Adj x s).card ≤ 3 by have := hd1_le s hs; have := hd12_le s; omega
      ).trans_eq (by simp [mul_comm])
  change U0.card ≤ 1 ∧ 2 * (n - U0.card) ≤ 5 * Srim.card; exact ⟨hU0_le, by omega⟩

private lemma metricDim_hubGraph_ge {n : ℕ} {G : SimpleGraph (Option (Fin n))}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hconn : G.Connected)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (hdeg : ∀ x : Fin n, H.degree x ≤ 2) : (2 * n + 2) / 5 ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  have ⟨hU0, hcnt⟩ := hubGraph_doubleCount_lower hconn hdist1 hdist2 hdeg hS
  have hSrim_le := card_rimFilter_le S
  have h2n : 2 * n ≤ 5 * S.card + 2 := by omega
  omega

private lemma domMetricDim_hubGraph_ge {n : ℕ} {G : SimpleGraph (Option (Fin n))}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hconn : G.Connected)
    (hsome : ∀ i j : Fin n, G.Adj (some i) (some j) ↔ H.Adj i j)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (hdeg : ∀ x : Fin n, H.degree x ≤ 2) : (2 * n + 4) / 5 ≤ domMetricDim G := by
  obtain ⟨S, hcard, hdom, hmet⟩ := exists_finset_card_eq_domMetricDim G
  have ⟨hU0, hcnt⟩ := hubGraph_doubleCount_lower hconn hdist1 hdist2 hdeg hmet
  have hSrim_le := card_rimFilter_le S
  by_cases hnone_mem : (none : Option (Fin n)) ∈ S
  · have hlt : (rimFilter S).card < S.card := by
      rw [← Finset.card_image_of_injective (rimFilter S) (Option.some_injective (Fin n))]
      exact Finset.card_lt_card ⟨fun _ hz ↦ by
        obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hx).2,
        fun hsub ↦ by have := hsub hnone_mem; simp at this⟩
    omega
  · have hU0_empty : (Finset.univ \ rimFilter S).filter
        (fun x ↦ ((rimFilter S).filter (fun s ↦ H.Adj x s)).card = 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨w, hwS, hadj⟩ := hdom (some x)
          (by simpa [rimFilter] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2)
        match w with
        | none => exact hnone_mem hwS
        | some s =>
          have hmem : s ∈ (rimFilter S).filter (fun t ↦ H.Adj x t) := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, hwS⟩, (hsome x s).mp hadj⟩
          rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hx).2] at hmem; simp at hmem
    rw [hU0_empty, Finset.card_empty, Nat.sub_zero] at hcnt; omega

/-! #### 3.3. Uniform constructive upper bound for `7 ≤ n` -/

private def rimGenFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    if n % 5 = 3 then ((x.val % 5 = 1 ∨ x.val % 5 = 3) ∧ x.val ≠ n - 2) ∨ x.val = n - 1
    else x.val % 5 = 1 ∨ x.val % 5 = 3

private lemma mem_rimGenFinset_iff {n : ℕ} (x : Fin n) :
    x ∈ rimGenFinset n ↔
      if n % 5 = 3 then ((x.val % 5 = 1 ∨ x.val % 5 = 3) ∧ x.val ≠ n - 2) ∨ x.val = n - 1
      else x.val % 5 = 1 ∨ x.val % 5 = 3 := by simp [rimGenFinset]

private lemma card_filter_mod5_eq (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n ↦ x.val % 5 = 1 ∨ x.val % 5 = 3)).card =
      (2 * n + 2) / 5 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let P : ∀ k, Fin k → Prop := fun _ x ↦ x.val % 5 = 1 ∨ x.val % 5 = 3
    have himg : Finset.univ.filter (P (m + 1)) = if m % 5 = 1 ∨ m % 5 = 3 then
        insert ⟨m, Nat.lt_succ_self m⟩ ((Finset.univ.filter (P m)).image Fin.castSucc)
      else (Finset.univ.filter (P m)).image Fin.castSucc := by
      split_ifs with hm <;> ext x <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, P]
      · refine ⟨fun hx ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt)).elim
          (fun hlt ↦ Or.inr ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩) (fun h ↦ Or.inl (Fin.ext h)), ?_⟩
        rintro (rfl | ⟨_, hy, hyx⟩); exacts [hm, hyx ▸ hy]
      · refine ⟨fun hx ↦ ?_, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
        have := x.isLt; have hne : x.val ≠ m := fun h ↦ hm (h ▸ hx)
        exact ⟨⟨x.val, by omega⟩, hx, Fin.ext rfl⟩
    rw [himg]; split_ifs with hm
    · have hnot : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉
          (Finset.univ.filter (P m)).image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and, Fin.ext_iff]; intro y _ heq; have := y.isLt; dsimp at heq; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Fin.castSucc_injective (n := m)), ih]; omega
    · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (n := m)), ih]; omega

private lemma card_rimGenFinset {n : ℕ} (hn : 4 ≤ n) :
    (rimGenFinset n).card = (2 * n + 2) / 5 := by
  by_cases hm3 : n % 5 = 3
  · let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val % 5 = 1 ∨ x.val % 5 = 3)
    let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩
    have ha : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl (by dsimp [a]; omega)⟩
    have hb : b ∉ A := fun h ↦ by have := (Finset.mem_filter.mp h).2; dsimp [b] at this; omega
    have heq : rimGenFinset n = insert b (A.erase a) := by
      have hne_ab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
      ext x; rw [mem_rimGenFinset_iff, ite_eq_left hm3, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_filter]
      by_cases hxb : x = b; · subst hxb; simp [b]
      have hxbv : x.val ≠ n - 1 := fun h ↦ hxb (Fin.ext h)
      by_cases hxa : x = a; · rw [hxa]; simp [a, hne_ab]; omega
      have hxav : x.val ≠ n - 2 := fun h ↦ hxa (Fin.ext h); simp [hxb, hxbv, hxa, hxav]
    rw [heq, Finset.card_insert_of_notMem fun h ↦ hb (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem ha, card_filter_mod5_eq]
    exact Nat.sub_add_cancel (by omega : 1 ≤ (2 * n + 2) / 5)
  · have heq : rimGenFinset n =
        Finset.univ.filter (fun x : Fin n ↦ x.val % 5 = 1 ∨ x.val % 5 = 3) := by
      ext x; simp [mem_rimGenFinset_iff, hm3]
    rw [heq, card_filter_mod5_eq]

private lemma rimGenFinset_adj_val_iff {n : ℕ} (hn : 7 ≤ n)
    {H : SimpleGraph (Fin n)} (hH_cyc : H = cycleGraph n ∨ H = pathGraph n) (i j : Fin n) :
    H.Adj i j ↔ (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨
      (H = cycleGraph n ∧ ((i.val = 0 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = 0)))) := by
  rcases hH_cyc with rfl | rfl
  · have : NeZero n := ⟨by omega⟩
    have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    have hadj_succ : ∀ a b : Fin n, b.val = (a.val + 1) % n → (cycleGraph n).Adj a b := fun a b h ↦
      by rw [show b = a + 1 from Fin.ext (by rw [Fin.val_add, h1v, h])]
         exact TauCeti.cycleGraph_adj_add_one (by omega) a
    constructor
    · intro hij; rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with h | h
      · have hv := congrArg Fin.val h; rw [Fin.val_add, h1v] at hv
        rcases lt_or_ge (i.val + 1) n with hlt | _
        · rw [Nat.mod_eq_of_lt hlt] at hv; exact Or.inl hv
        · have hi : i.val = n - 1 := by have := i.isLt; omega
          rw [show i.val + 1 = n by omega, Nat.mod_self] at hv
          exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hi, hv⟩⟩)
      · have hv := congrArg Fin.val h; rw [Fin.val_add, h1v] at hv
        rcases lt_or_ge (j.val + 1) n with hlt | _
        · rw [Nat.mod_eq_of_lt hlt] at hv; exact Or.inr (Or.inl hv)
        · have hj : j.val = n - 1 := by have := j.isLt; omega
          rw [show j.val + 1 = n by omega, Nat.mod_self] at hv
          exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hv, hj⟩⟩)
    · rintro (h | h | ⟨_, ⟨hi0, hj⟩ | ⟨hi, hj0⟩⟩)
      · exact hadj_succ i j (by rw [← h, Nat.mod_eq_of_lt j.isLt])
      · exact (hadj_succ j i (by rw [← h, Nat.mod_eq_of_lt i.isLt])).symm
      · exact (hadj_succ j i (by rw [hj, hi0, show n - 1 + 1 = n by omega, Nat.mod_self])).symm
      · exact hadj_succ i j (by rw [hi, hj0, show n - 1 + 1 = n by omega, Nat.mod_self])
  · rw [pathGraph_adj]
    refine ⟨fun h ↦ h.elim (fun a ↦ Or.inl a.symm) (fun b ↦ Or.inr (Or.inl b.symm)), ?_⟩
    rintro (h | h | ⟨heq, _⟩); exacts [Or.inl h.symm, Or.inr h.symm, by
      have : NeZero n := ⟨by omega⟩
      have h0n : (cycleGraph n).Adj ⟨n - 1, by omega⟩ (⟨n - 1, by omega⟩ + 1) :=
        TauCeti.cycleGraph_adj_add_one (by omega) ⟨n - 1, by omega⟩
      have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
      rw [← heq, pathGraph_adj] at h0n
      have hval : (⟨n - 1, by omega⟩ + 1 : Fin n).val = 0 := by
        rw [Fin.val_add, h1v]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      dsimp at h0n; rw [hval] at h0n; omega]

private lemma rimGenFinset_isMetricGenerator_hub {n : ℕ} (hn : 7 ≤ n)
    {G : SimpleGraph (Option (Fin n))} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH_cyc : H = cycleGraph n ∨ H = pathGraph n) (hconn : G.Connected)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2) :
    G.IsMetricGenerator ((rimGenFinset n).image some : Set (Option (Fin n))) := by
  have hS3 : 3 ≤ (rimGenFinset n).card := by rw [card_rimGenFinset (by omega)]; omega
  have hmem_mod : ∀ (k : ℕ) (hk : k < n), (k % 5 = 1 ∨ k % 5 = 3) → (n % 5 = 3 → k ≠ n - 2) →
      (⟨k, hk⟩ : Fin n) ∈ rimGenFinset n := fun k hk h13 hne ↦ by
    rw [mem_rimGenFinset_iff]; split_ifs with hm3; exacts [Or.inl ⟨h13, hne hm3⟩, h13]
  have hsep_none : ∀ x : Fin n, ∃ s ∈ rimGenFinset n, ¬ H.Adj s x := fun x ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (rimGenFinset n).card)
    rcases hH_cyc with rfl | rfl
    · rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (hnot a ha).symm (hnot b hb).symm
        (hnot c hc).symm with h | h | h; exacts [hab h, hbc h, hac h.symm]
    · have ha' := (hnot a ha).symm; have hb' := (hnot b hb).symm; have hc' := (hnot c hc).symm
      rw [pathGraph_adj] at ha' hb' hc'
      rcases (show a.val = b.val ∨ b.val = c.val ∨ c.val = a.val by omega) with h | h | h
      exacts [hab (Fin.ext h), hbc (Fin.ext h), hac (Fin.ext h.symm)]
  have hadj_val := rimGenFinset_adj_val_iff hn hH_cyc
  have hU0_le_one : ∀ x y : Fin n, x ∉ rimGenFinset n → y ∉ rimGenFinset n →
      (∀ s ∈ rimGenFinset n, ¬ H.Adj x s) → (∀ s ∈ rimGenFinset n, ¬ H.Adj y s) → x = y := by
    have hunique : ∀ z : Fin n, z ∉ rimGenFinset n → (∀ s ∈ rimGenFinset n, ¬ H.Adj z s) →
        (n % 5 = 1 ∧ z.val = n - 1) ∨ (n % 5 = 3 ∧ z.val = n - 3) := fun z hzS hno ↦ by
      rw [mem_rimGenFinset_iff] at hzS
      have hsucc : ∀ k : ℕ, (hk : k < n) → (⟨k, hk⟩ : Fin n) ∈ rimGenFinset n →
          ¬ (k = z.val + 1 ∨ z.val = k + 1) := fun k hk hmem hstep ↦
        hno ⟨k, hk⟩ hmem ((hadj_val z ⟨k, hk⟩).mpr (hstep.elim Or.inl (Or.inr ∘ Or.inl)))
      have hzlt := z.isLt
      by_cases hlast2 : n % 5 = 3 ∧ z.val = n - 2
      · exfalso; refine hsucc (n - 1) (by omega)
          (by rw [mem_rimGenFinset_iff, ite_eq_left hlast2.1]; exact Or.inr rfl) (Or.inl (by omega))
      have hzmod : z.val % 5 = 0 ∨ z.val % 5 = 2 ∨ z.val % 5 = 4 := by split_ifs at hzS <;> omega
      rcases hzmod with h0 | h24
      · by_cases hlt : z.val + 1 < n
        · by_cases h32 : n % 5 = 3 ∧ z.val + 1 = n - 2; · exact Or.inr ⟨h32.1, by omega⟩
          exact (hsucc _ hlt (hmem_mod _ hlt (Or.inl (by omega)) (by omega)) (Or.inl rfl)).elim
        · exact Or.inl ⟨by omega, by omega⟩
      · exact (hsucc (z.val - 1) (by omega) (hmem_mod _ (by omega) (by omega) fun hm3 ↦ by
          have : z.val ≠ n - 1 := fun h ↦ hzS (by rw [ite_eq_left hm3]; exact Or.inr h)
          omega) (Or.inr (by omega))).elim
    intro x y hx hy hnx hny
    rcases hunique x hx hnx with ⟨_, hxv⟩ | ⟨_, hxv⟩ <;>
      rcases hunique y hy hny with ⟨_, hyv⟩ | ⟨_, hyv⟩ <;>
      first | exact Fin.ext (hxv.trans hyv.symm) | omega
  have hshare_sep : ∀ s ∈ rimGenFinset n, ∀ x y : Fin n, x ≠ y → H.Adj s x → H.Adj s y →
      ∃ t ∈ rimGenFinset n, (H.Adj x t ↔ ¬ H.Adj y t) := fun s hs x y hxy hsx hsy ↦ by
    have hs_pos : 0 < s.val := by
      by_contra h0; rw [mem_rimGenFinset_iff] at hs; split_ifs at hs <;> omega
    have hnot_adj_of : ∀ a b : Fin n, a.val + 2 ≤ b.val → ¬ (a.val = 0 ∧ b.val = n - 1) →
        ¬ H.Adj a b := fun a b hgap hnwrap hab ↦ by
      rcases (hadj_val a b).mp hab with h1 | h2 | ⟨_, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      exacts [by omega, by omega, hnwrap ⟨h0, h1⟩, by omega]
    have hcase_pair : ∀ (a b t : Fin n), (∀ z : Fin n, H.Adj s z → z = a ∨ z = b) →
        t ∈ rimGenFinset n → H.Adj a t → ¬ H.Adj b t →
        ∃ t' ∈ rimGenFinset n, (H.Adj x t' ↔ ¬ H.Adj y t') := fun a b t hmem ht hat hbt ↦
      ⟨t, ht, by
        rcases hmem x hsx with rfl | rfl <;> rcases hmem y hsy with rfl | rfl
        exacts [(hxy rfl).elim, ⟨fun _ ↦ hbt, fun _ ↦ hat⟩,
          ⟨fun h ↦ (hbt h).elim, fun h ↦ (h hat).elim⟩, (hxy rfl).elim]⟩
    by_cases hlast : s.val = n - 1
    · let t : Fin n := ⟨1, by omega⟩
      refine hcase_pair ⟨0, by omega⟩ ⟨n - 2, by omega⟩ t (fun a hsa ↦ by
        rcases (hadj_val s a).mp hsa with h1 | h2 | ⟨_, ⟨hs0, _⟩ | ⟨_, ha0⟩⟩
        exacts [by have := a.isLt; omega, Or.inr (Fin.ext (by dsimp; omega)),
          by omega, Or.inl (Fin.ext (by dsimp; omega))])
        (hmem_mod 1 (by omega) (Or.inl rfl) (by omega)) ((hadj_val _ _).mpr (Or.inl rfl))
        fun hadj ↦ hnot_adj_of t ⟨n - 2, by omega⟩ (by dsimp [t]; omega) (by dsimp [t]; omega)
          hadj.symm
    have hlt_n : s.val + 1 < n := by have := s.isLt; omega
    let p1 : Fin n := ⟨s.val - 1, by omega⟩; let p2 : Fin n := ⟨s.val + 1, hlt_n⟩
    have hmem_pair : ∀ a : Fin n, H.Adj s a → a = p1 ∨ a = p2 := fun a hsa ↦ by
      rcases (hadj_val s a).mp hsa with h1 | h2 | ⟨_, ⟨hs0, _⟩ | ⟨hsn, _⟩⟩
      exacts [Or.inr (Fin.ext h1), Or.inl (Fin.ext (by dsimp [p1]; omega)), by omega, by omega]
    have hs_mod : s.val % 5 = 1 ∨ s.val % 5 = 3 := by
      rw [mem_rimGenFinset_iff] at hs; split_ifs at hs
      exacts [hs.elim (fun h ↦ h.1) (fun h ↦ by omega), hs]
    rcases hs_mod with h1 | h3
    · have hs_lt2 : s.val + 2 < n := by
        rw [mem_rimGenFinset_iff] at hs; split_ifs at hs; · rcases hs with ⟨_, _⟩ | _ <;> omega
        · omega
      let t : Fin n := ⟨s.val + 2, hs_lt2⟩
      refine hcase_pair p2 p1 t (fun a ha ↦ (hmem_pair a ha).symm)
        (hmem_mod _ hs_lt2 (Or.inr (by omega)) (by omega))
        ((hadj_val p2 t).mpr (Or.inl (by dsimp [p2, t])))
        fun hadj ↦ hnot_adj_of p1 t (by dsimp [p1, t]; omega)
          (fun ⟨h0, h1'⟩ ↦ by dsimp [p1, t] at h0 h1'; omega) hadj
    · let t : Fin n := ⟨s.val - 2, by omega⟩
      refine hcase_pair p1 p2 t hmem_pair (hmem_mod _ (by omega) (Or.inl (by omega)) (by omega))
        ((hadj_val p1 t).mpr (Or.inr (Or.inl (by dsimp [p1, t]; omega))))
        fun hadj ↦ hnot_adj_of t p2 (by dsimp [t, p2]; omega)
          (fun ⟨h0, h1'⟩ ↦ by dsimp [t, p2] at h0 h1'; omega) hadj.symm
  have hnone_some : ∀ y : Fin n, ∃ w ∈ ((rimGenFinset n).image some : Set (Option (Fin n))),
      G.dist w none ≠ G.dist w (some y) := fun y ↦ by
    by_cases hy : y ∈ rimGenFinset n
    · refine ⟨some y, by simpa using hy, ?_⟩
      rw [SimpleGraph.dist_comm (G := G), hdist1, SimpleGraph.dist_self]; decide
    · obtain ⟨s, hs, hnsy⟩ := hsep_none y; refine ⟨some s, by simpa using hs, ?_⟩
      rw [SimpleGraph.dist_comm (G := G) (u := some s) (v := none), hdist1, hdist2]
      simp [show s ≠ y from fun h ↦ hy (h ▸ hs), hnsy]
  rw [hconn.isMetricGenerator_iff_dist]; intro a b hab
  match a, b with
  | none, none => exact (hab rfl).elim
  | none, some y => exact hnone_some y
  | some x, none => obtain ⟨w, hw, hdiff⟩ := hnone_some x; exact ⟨w, hw, hdiff.symm⟩
  | some x, some y =>
    have hxy : x ≠ y := fun h ↦ hab (congrArg some h)
    by_cases hx : x ∈ rimGenFinset n
    · exact ⟨some x, by simpa using hx,
        by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hab).ne⟩
    by_cases hy : y ∈ rimGenFinset n
    · exact ⟨some y, by simpa using hy,
        by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hab.symm).ne.symm⟩
    by_cases hex : ∃ s ∈ rimGenFinset n, ¬ (H.Adj x s ↔ H.Adj y s)
    · obtain ⟨s, hs, hdiff⟩ := hex; refine ⟨some s, by simpa using hs, ?_⟩
      rw [hdist2, hdist2]
      simp only [show s ≠ x from fun h ↦ hx (h ▸ hs), show s ≠ y from fun h ↦ hy (h ▸ hs),
        ↓reduceIte]
      by_cases hxs : H.Adj s x <;> by_cases hys : H.Adj s y
      exacts [(hdiff ⟨fun _ ↦ hys.symm, fun _ ↦ hxs.symm⟩).elim, by simp [hxs, hys],
        by simp [hxs, hys], (hdiff ⟨fun h ↦ (hxs h.symm).elim, fun h ↦ (hys h.symm).elim⟩).elim]
    · push Not at hex; by_cases hx_nbr : ∃ s ∈ rimGenFinset n, H.Adj x s
      · obtain ⟨s, hs, hsx⟩ := hx_nbr
        obtain ⟨t, ht, _⟩ := hshare_sep s hs x y hxy hsx.symm ((hex s hs).mp hsx).symm
        have := hex t ht; tauto
      · push Not at hx_nbr
        exact (hxy (hU0_le_one x y hx hy hx_nbr fun s hs hys ↦
          hx_nbr s hs ((hex s hs).mpr hys))).elim

private lemma isDomMetricGenerator_rimGenFinset_evenCases {n : ℕ} (hn : 7 ≤ n)
    (heven : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 4)
    {G : SimpleGraph (Option (Fin n))} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH_cyc : H = cycleGraph n ∨ H = pathGraph n) (hconn : G.Connected)
    (hnone : ∀ i : Fin n, G.Adj none (some i))
    (hsome : ∀ i j : Fin n, G.Adj (some i) (some j) ↔ H.Adj i j)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2) :
    IsDomMetricGenerator G ((rimGenFinset n).image some : Set (Option (Fin n))) := by
  have hm3 : n % 5 ≠ 3 := by omega
  have hadj_H : ∀ i j : Fin n, (j.val = i.val + 1 ∨ i.val = j.val + 1) → H.Adj i j := fun i j hij ↦
    (rimGenFinset_adj_val_iff hn hH_cyc i j).mpr (hij.elim Or.inl (Or.inr ∘ Or.inl))
  refine ⟨fun v hv ↦ ?_, rimGenFinset_isMetricGenerator_hub hn hH_cyc hconn hdist1 hdist2⟩
  cases v with
  | none => exact ⟨some ⟨1, by omega⟩, by simp [mem_rimGenFinset_iff, hm3], hnone _⟩
  | some x =>
    have hx_not : x ∉ rimGenFinset n := fun h ↦ hv (by simpa using h)
    rw [mem_rimGenFinset_iff, ite_eq_right hm3] at hx_not
    have hlt_x : x.val < n := x.isLt
    rcases (show x.val % 5 = 0 ∨ x.val % 5 = 2 ∨ x.val % 5 = 4 by omega) with h0 | h2 | h4
    · have hx1 : x.val + 1 < n := by rcases heven with hn0 | hn2 | hn4 <;> omega
      exact ⟨some ⟨x.val + 1, hx1⟩, by simp [mem_rimGenFinset_iff, hm3]; omega,
        (hsome _ _).mpr (hadj_H _ _ (Or.inl rfl))⟩
    all_goals exact ⟨some ⟨x.val - 1, by omega⟩, by simp [mem_rimGenFinset_iff, hm3]; omega,
      (hsome _ _).mpr (hadj_H _ _ (Or.inr (by dsimp; omega)))⟩

private lemma degree_cycleGraph_le_two' : ∀ (n : ℕ) (v : Fin n), (cycleGraph n).degree v ≤ 2
  | 0, v => v.elim0
  | 1, _ => by simp [cycleGraph_one_eq_bot]
  | _ + 2, v => by rw [cycleGraph_degree_two_le]; exact Finset.card_le_two

private lemma degree_pathGraph_le_two' (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  have hv := v.isLt
  refine (Finset.card_le_card (t := {⟨v.val - 1, by omega⟩, ⟨min (n - 1) (v.val + 1), by omega⟩})
    fun w hw ↦ ?_).trans Finset.card_le_two
  rw [mem_neighborFinset, pathGraph_adj] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

/-- Buczkowski et al.: for `7 ≤ n`, `(wheelGraph n).metricDim = (2 * n + 2) / 5`. -/
theorem metricDim_wheelGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    (wheelGraph n).metricDim = (2 * n + 2) / 5 :=
  le_antisymm (((wheelGraph n).metricDim_le_of_isMetricGenerator (rimGenFinset_isMetricGenerator_hub
    hn (Or.inl rfl) (connected_wheelGraph n) (dist_wheelGraph_none_some n)
    (dist_wheelGraph_some_some n))).trans_eq (by
      rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
        card_rimGenFinset (by omega)]))
    (metricDim_hubGraph_ge (connected_wheelGraph n) (dist_wheelGraph_none_some n)
      (dist_wheelGraph_some_some n) (degree_cycleGraph_le_two' n))

/-- Hernando et al.: for `7 ≤ n`, `(fanGraph n).metricDim = (2 * n + 2) / 5`. -/
theorem metricDim_fanGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    (fanGraph n).metricDim = (2 * n + 2) / 5 :=
  le_antisymm (((fanGraph n).metricDim_le_of_isMetricGenerator (rimGenFinset_isMetricGenerator_hub
    hn (Or.inr rfl) (connected_fanGraph n) (dist_fanGraph_none_some n)
    (dist_fanGraph_some_some n))).trans_eq (by
      rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
        card_rimGenFinset (by omega)]))
    (metricDim_hubGraph_ge (connected_fanGraph n) (dist_fanGraph_none_some n)
      (dist_fanGraph_some_some n) (degree_pathGraph_le_two' n))

private lemma domMetricDim_hubGraph_seven_le {n : ℕ} (hn : 7 ≤ n)
    {G : SimpleGraph (Option (Fin n))} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH_cyc : H = cycleGraph n ∨ H = pathGraph n) (hconn : G.Connected)
    (hnone : ∀ i : Fin n, G.Adj none (some i))
    (hsome : ∀ i j : Fin n, G.Adj (some i) (some j) ↔ H.Adj i j)
    (hdist1 : ∀ i : Fin n, G.dist none (some i) = 1)
    (hdist2 : ∀ i j : Fin n,
      G.dist (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2)
    (hdeg : ∀ x : Fin n, H.degree x ≤ 2) (hmet : G.metricDim = (2 * n + 2) / 5) :
    domMetricDim G = if n % 5 = 1 ∨ n % 5 = 3 then G.metricDim + 1 else G.metricDim := by
  rw [hmet]; have hlb := domMetricDim_hubGraph_ge hconn hsome hdist1 hdist2 hdeg
  have hc : ((rimGenFinset n).image some : Finset (Option (Fin n))).card = (2 * n + 2) / 5 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
      card_rimGenFinset (by omega)]
  split_ifs with hodd
  · refine le_antisymm ((domMetricDim_le_of_isDomMetricGenerator
      (S := insert none ((rimGenFinset n).image some)) ⟨fun v hv ↦ match v with
        | none => (hv (by simp)).elim | some i => ⟨none, by simp, (hnone i).symm⟩,
        (rimGenFinset_isMetricGenerator_hub hn hH_cyc hconn hdist1 hdist2).mono fun _ hx ↦ by
          simp only [Finset.coe_insert, Set.mem_insert_iff]; exact Or.inr hx⟩).trans_eq
      (by rw [Finset.card_insert_of_notMem (by simp), hc])) (by omega)
  · refine le_antisymm ((domMetricDim_le_of_isDomMetricGenerator
      (isDomMetricGenerator_rimGenFinset_evenCases hn (by omega) hH_cyc hconn hnone hsome hdist1
        hdist2)).trans_eq hc) (by omega)

/-- For `7 ≤ n`, `domMetricDim (wheelGraph n)` equals `(wheelGraph n).metricDim + 1` when
`n % 5 = 1 ∨ n % 5 = 3`, and `(wheelGraph n).metricDim` otherwise. -/
theorem domMetricDim_wheelGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    domMetricDim (wheelGraph n) =
      if n % 5 = 1 ∨ n % 5 = 3 then (wheelGraph n).metricDim + 1 else (wheelGraph n).metricDim :=
  domMetricDim_hubGraph_seven_le hn (Or.inl rfl) (connected_wheelGraph n)
    (wheelGraph_adj_none_some n) (wheelGraph_adj_some_some n) (dist_wheelGraph_none_some n)
    (dist_wheelGraph_some_some n) (degree_cycleGraph_le_two' n)
    (metricDim_wheelGraph_of_seven_le hn)

/-- For `7 ≤ n`, `domMetricDim (fanGraph n)` equals `(fanGraph n).metricDim + 1` when
`n % 5 = 1 ∨ n % 5 = 3`, and `(fanGraph n).metricDim` otherwise. -/
theorem domMetricDim_fanGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    domMetricDim (fanGraph n) =
      if n % 5 = 1 ∨ n % 5 = 3 then (fanGraph n).metricDim + 1 else (fanGraph n).metricDim :=
  domMetricDim_hubGraph_seven_le hn (Or.inr rfl) (connected_fanGraph n)
    (fanGraph_adj_none_some n) (fanGraph_adj_some_some n) (dist_fanGraph_none_some n)
    (dist_fanGraph_some_some n) (degree_pathGraph_le_two' n)
    (metricDim_fanGraph_of_seven_le hn)

/-- For all `5 ≤ n`, `domMetricDim (wheelGraph n) < veDomEdgeMetricDim (wheelGraph n)`. -/
theorem domMetricDim_lt_veDomEdgeMetricDim_wheelGraph {n : ℕ} (hn : 5 ≤ n) :
    domMetricDim (wheelGraph n) < veDomEdgeMetricDim (wheelGraph n) := by
  rw [veDomEdgeMetricDim_wheelGraph_of_five_le hn]
  by_cases h5 : n = 5; · subst h5; rw [domMetricDim_wheelGraph_five]; decide
  by_cases h6 : n = 6; · subst h6; rw [domMetricDim_wheelGraph_six_eval]; decide
  rw [domMetricDim_wheelGraph_of_seven_le (by omega), metricDim_wheelGraph_of_seven_le (by omega)]
  split_ifs <;> omega

/-- For all `5 ≤ n`, `domMetricDim (fanGraph n) < veDomEdgeMetricDim (fanGraph n)`. -/
theorem domMetricDim_lt_veDomEdgeMetricDim_fanGraph {n : ℕ} (hn : 5 ≤ n) :
    domMetricDim (fanGraph n) < veDomEdgeMetricDim (fanGraph n) := by
  rw [veDomEdgeMetricDim_fanGraph_of_five_le hn]
  by_cases h5 : n = 5; · subst h5; rw [domMetricDim_fanGraph_five]; decide
  by_cases h6 : n = 6; · subst h6; rw [domMetricDim_fanGraph_six]; decide
  rw [domMetricDim_fanGraph_of_seven_le (by omega), metricDim_fanGraph_of_seven_le (by omega)]
  split_ifs <;> omega

end WheelAndFanMetricAndDomMetric

end Papers.arxiv_2211_09327
