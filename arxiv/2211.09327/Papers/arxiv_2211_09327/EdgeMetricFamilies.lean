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

public import Papers.arxiv_2211_09327.Defs
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.Linarith

/-!
# Classical Domination and Edge Metric Dimension Formulas on Families and Grids

This module formalizes the family, universal-vertex, path-characterization, and grid results of
Section 2 (`\label{prelim}`) of `arXiv:2211.09327v1` under standard Lean axioms:
- **Universal resolving upper bounds**: `isMetricGenerator_compl_singleton`,
  `metricDim_le_card_sub_one`, `isEdgeMetricGenerator_univ_sdiff_singleton`, and
  `edgeMetricDim_le_card_sub_one_of_nonempty`.
- **Classical families for $\beta$, $\gamma_{md}$, $\gamma_{ve}$, and $\beta_e$**: star graphs,
  complete graphs, and complete bipartite graphs (Susilowati et al., Peters, Kelenc et al.).
- **Universal vertices, paths, and grids**: universal-vertex formulas (`\label{thm:lemma}`,
  `\label{thm:edimn-1}`), characterization of $\beta_e = 1$ via paths (`\label{tab:EP}`), and
  grid identity $\beta_e(P_r \mathbin{\square} P_t) = 2$ (`\label{thm:edimLn}`).

## Source correspondence

- Section 2 (Preliminaries):
  - Susilowati et al. classical $\gamma_{md}$ and $\beta$ values (Theorem 1):
    `domMetricDim_starGraph`, `domMetricDim_starGraph_option`, `metricDim_starGraph_option`,
    `domMetricDim_completeGraph`, `metricDim_completeGraph`, `metricDim_completeGraph_fin`,
    `domMetricDim_completeBipartiteGraph`, `metricDim_completeBipartiteGraph`.
  - Peters `veDomNum` values (Proposition 2): `veDomNum_completeGraph`,
    `veDomNum_completeBipartiteGraph`.
  - Kelenc et al. edge metric dimension results (Theorem 2(i), (iii)–(v); Lemma 1;
    Proposition 1): `edgeMetricDim_eq_one_iff_nonempty_iso_pathGraph`,
    `edgeMetricDim_completeGraph`, `edgeMetricDim_completeGraph_fin`,
    `edgeMetricDim_completeGraph_fin_two`, `edgeMetricDim_completeBipartiteGraph`,
    `edgeMetricDim_pathGraph_boxProd_pathGraph`, `edgeMetricDim_pathGraph_boxProd_pathGraph_of_le`,
    `edgeMetricDim_eq_card_sub_one_of_two_degree_eq`,
    `edgeMetricDim_eq_sub_one_or_sub_two_of_degree_eq`,
    `edgeMetricDim_eq_of_maxDegree_eq_card_sub_one`.

## Formalization notes

None (the single-edge empty-set vacuity boundary `(completeGraph (Fin 2)).edgeMetricDim = 0` and
`(pathGraph 2).edgeMetricDim = 0` is documented in `Papers/arxiv-2211.09327/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Universal Resolving Upper Bounds -/

section UniversalUpperBounds

variable {V : Type*}

/-- Omitting any single vertex `v₀` leaves a metric generator of `G`. -/
theorem isMetricGenerator_compl_singleton (G : SimpleGraph V) (v₀ : V) :
    G.IsMetricGenerator ({v₀}ᶜ : Set V) := by
  classical
  intro x y hxy
  exact if hx : x = v₀ then ⟨y, hx ▸ hxy.symm,
    by rw [SimpleGraph.edist_self]; exact (edist_pos_of_ne hxy.symm).ne.symm⟩
  else ⟨x, hx, by rw [SimpleGraph.edist_self]; exact (edist_pos_of_ne hxy).ne⟩

/-- On any nonempty finite vertex type, `G.metricDim ≤ Fintype.card V - 1`. -/
theorem metricDim_le_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.metricDim ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hgen : G.IsMetricGenerator ((Finset.univ.erase v₀ : Finset V) : Set V) := by
    convert isMetricGenerator_compl_singleton G v₀ using 1; ext x; simp
  exact (G.metricDim_le_of_isMetricGenerator hgen).trans_eq (by simp)

private lemma sym2_eq_of_forall_ne_mem {α : Type*} {v₀ a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ∀ z ≠ v₀, z ∈ s(a, b) ↔ z ∈ s(c, d)) : s(a, b) = s(c, d) := by
  classical
  have hdir : ∀ {p q r t : α}, r ≠ t → (∀ z ≠ v₀, z ∈ s(p, q) ↔ z ∈ s(r, t)) →
      v₀ ∈ s(p, q) → v₀ ∈ s(r, t) := fun {p q r t} hrt hm hv₀ ↦ by
    by_contra hnot
    have hrv : r ≠ v₀ := fun e ↦ hnot (e ▸ Sym2.mem_mk_left r t)
    have htv : t ≠ v₀ := fun e ↦ hnot (e ▸ Sym2.mem_mk_right r t)
    have hr := (hm r hrv).mpr (Sym2.mem_mk_left r t)
    have ht := (hm t htv).mpr (Sym2.mem_mk_right r t)
    rcases Sym2.mem_iff.mp hv₀ with rfl | rfl <;> rcases Sym2.mem_iff.mp hr with rfl | rfl <;>
      rcases Sym2.mem_iff.mp ht with rfl | rfl <;> contradiction
  exact Sym2.ext fun z ↦ if hz : z = v₀ then
    hz ▸ ⟨hdir hcd h, hdir hab fun u hu ↦ (h u hu).symm⟩ else h z hz

/-- Omitting any single vertex `v₀` leaves an edge metric generator of `G`. -/
theorem isEdgeMetricGenerator_univ_sdiff_singleton (G : SimpleGraph V) (v₀ : V) :
    G.IsEdgeMetricGenerator (Set.univ \ {v₀}) := by
  rw [G.isEdgeMetricGenerator_iff]; rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    exact sym2_eq_of_forall_ne_mem (G.mem_edgeSet.mp he₁).ne (G.mem_edgeSet.mp he₂).ne fun v hv ↦ by
      rw [← G.edgeEDist_eq_zero_iff, ← G.edgeEDist_eq_zero_iff, heq v ⟨Set.mem_univ v, hv⟩]

/-- On any nonempty finite vertex type, `G.edgeMetricDim ≤ Fintype.card V - 1`. -/
theorem edgeMetricDim_le_card_sub_one_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.edgeMetricDim ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hgen : G.IsEdgeMetricGenerator ((Finset.univ.erase v₀ : Finset V) : Set V) := by
    convert isEdgeMetricGenerator_univ_sdiff_singleton G v₀ using 1; ext x; simp
  exact (G.edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq (by simp)

end UniversalUpperBounds

/-! ### 2. Star, Complete, and Complete Bipartite Graphs (Susilowati et al., Peters, Kelenc) -/

section ClassicalPreliminaryFamilies

variable {V W : Type*}

private lemma card_sdiff_le_one_of_pairwise_inter_nonempty {α : Type*} [DecidableEq α]
    {A S : Finset α} (hpair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((S : Set α) ∩ {u, v}).Nonempty) :
    (A \ S).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro u v hu hv; by_contra huv
  obtain ⟨z, hzS, hmem⟩ := hpair u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  exact hmem.elim (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hzS))
    fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hzS)

private lemma card_sub_one_le_inter_of_pairwise_inter_nonempty {α : Type*} [DecidableEq α]
    {A S : Finset α} (hpair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((S : Set α) ∩ {u, v}).Nonempty) :
    A.card - 1 ≤ (A ∩ S).card := by
  have := card_sdiff_le_one_of_pairwise_inter_nonempty hpair
  have := Finset.card_inter_add_card_sdiff A S; omega

private lemma isTwin_starGraph_leaves {r u v : V} (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v) :
    (starGraph r).IsTwin u v :=
  Or.inl ⟨huv, Set.ext fun w ↦ by
    by_cases hwr : w = r <;> simp [mem_neighborSet, starGraph_adj, hu, hv, hwr]⟩

private lemma dist_starGraph_center {r u : V} (hu : u ≠ r) : (starGraph r).dist u r = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj' hu.symm)

private lemma dist_starGraph_leaves {r u v : V} (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v) :
    (starGraph r).dist u v = 2 := by
  have hle : (starGraph r).dist u v ≤ 2 := dist_le
    (Walk.cons (starGraph_center_adj' hu.symm) (Walk.cons (starGraph_center_adj hv.symm) .nil))
  have hlt := (connected_starGraph r).one_lt_dist_of_ne_of_not_adj huv
    (by simp [starGraph_adj, hu, hv])
  omega

/-- Metric dimension of `starGraph r` on `3 ≤ Fintype.card V`: `Fintype.card V - 2`. -/
theorem metricDim_starGraph [Fintype V] (r : V) (hV : 3 ≤ Fintype.card V) :
    (starGraph r).metricDim = Fintype.card V - 2 := by
  classical
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({r} : Finset V).card < (Finset.univ : Finset V).card by simp; omega)
  have hv₀r : v₀ ≠ r := by simpa using hv₀
  apply le_antisymm
  · let S : Finset V := (Finset.univ.erase r).erase v₀
    have hcardS : S.card = Fintype.card V - 2 := by simp [S, Finset.mem_erase, hv₀r]; omega
    have hgen : (starGraph r).IsMetricGenerator (S : Set V) := by
      rw [(connected_starGraph r).isMetricGenerator_iff_dist]; intro x y hxy
      by_cases hxS : x ∈ S
      · exact ⟨x, hxS, by
          rw [SimpleGraph.dist_self]; exact ((connected_starGraph r).pos_dist_of_ne hxy).ne⟩
      by_cases hyS : y ∈ S
      · exact ⟨y, hyS, by
          rw [SimpleGraph.dist_self]
          exact ((connected_starGraph r).pos_dist_of_ne hxy.symm).ne.symm⟩
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({r, v₀} : Finset V).card < (Finset.univ : Finset V).card by
          rw [Finset.card_pair hv₀r.symm, Finset.card_univ]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwS : w ∈ S := by simp [S, hw.1, hw.2]
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hxS hyS
      rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨w, hwS, by
          rw [dist_starGraph_leaves hw.1 hv₀r hw.2, dist_starGraph_center hw.1]; decide⟩
      · exact ⟨w, hwS, by
          rw [dist_starGraph_center hw.1, dist_starGraph_leaves hw.1 hv₀r hw.2]; decide⟩
      · exact (hxy rfl).elim
    exact ((starGraph r).metricDim_le_of_isMetricGenerator hgen).trans_eq hcardS
  · obtain ⟨S, hcard, hS⟩ := (starGraph r).exists_finset_card_eq_metricDim
    let A := Finset.univ.erase r; have hA : A.card = Fintype.card V - 1 := by simp [A]
    have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := A) (S := S)
      fun u hu v hv huv ↦ hS.inter_pair_nonempty_of_isTwin
        (isTwin_starGraph_leaves (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1 huv)
    have hinter := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := S)); omega

/-- Metric dimension of `starGraph (none : Option (Fin n))` ($S_{1,n}$) for `2 ≤ n`. -/
theorem metricDim_starGraph_option {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (none : Option (Fin n))).metricDim = n - 1 := by
  rw [metricDim_starGraph none (by simp; omega)]; simp

/-- Susilowati et al.: `domMetricDim (starGraph r) = Fintype.card V - 1` (`3 ≤ card V`). -/
theorem domMetricDim_starGraph [Fintype V] (r : V) (hV : 3 ≤ Fintype.card V) :
    domMetricDim (starGraph r) = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · let S : Finset V := Finset.univ.erase r
    have hdom : (starGraph r).IsDominatingSet (S : Set V) := fun x hx ↦ by
      have hxr : x = r := by simpa [S] using hx
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({r} : Finset V).card < (Finset.univ : Finset V).card by simp; omega)
      have hur : u ≠ r := by simpa using hu
      rw [hxr]; exact ⟨u, by simp [S, hur], starGraph_center_adj hur.symm⟩
    have hgen : IsDomMetricGenerator (starGraph r) (S : Set V) :=
      ⟨hdom, by convert isMetricGenerator_compl_singleton (starGraph r) r using 1; ext; simp [S]⟩
    exact (domMetricDim_le_of_isDomMetricGenerator hgen).trans_eq (by simp [S])
  · obtain ⟨S, hcard, hdom, hmet⟩ := exists_finset_card_eq_domMetricDim (starGraph r)
    rw [← hcard]; let A := Finset.univ.erase r; have hA : A.card = Fintype.card V - 1 := by simp [A]
    by_cases hrS : r ∈ S
    · have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := A) (S := S)
        fun u hu v hv huv ↦ hmet.inter_pair_nonempty_of_isTwin
          (isTwin_starGraph_leaves (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1 huv)
      have hnot : r ∉ A ∩ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
      have hcard_ins := Finset.card_insert_of_notMem hnot
      have hleS := Finset.card_le_card
        (Finset.insert_subset hrS (Finset.inter_subset_right (s₁ := A)))
      omega
    · refine hA ▸ Finset.card_le_card fun u hu ↦ by
        by_contra huS; obtain ⟨w, hwS, hadj⟩ := hdom u huS
        exact hrS (((starGraph_adj.mp hadj).2.resolve_left (Finset.mem_erase.mp hu).1) ▸ hwS)

/-- Susilowati et al.: for `2 ≤ n`, `domMetricDim (starGraph (none : Option (Fin n))) = n`. -/
theorem domMetricDim_starGraph_option {n : ℕ} (hn : 2 ≤ n) :
    domMetricDim (starGraph (none : Option (Fin n))) = n := by
  rw [domMetricDim_starGraph none (by simp; omega)]; simp

private lemma isTwin_completeGraph {u v : V} (huv : u ≠ v) : (completeGraph V).IsTwin u v :=
  Or.inr ⟨huv, Set.ext fun w ↦ by by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp_all⟩

/-- Metric dimension of `completeGraph V` for `2 ≤ Fintype.card V`. -/
theorem metricDim_completeGraph [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (completeGraph V).metricDim = Fintype.card V - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm (metricDim_le_card_sub_one (completeGraph V))
  obtain ⟨S, hcard, hS⟩ := (completeGraph V).exists_finset_card_eq_metricDim
  have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := Finset.univ) (S := S)
    fun u _ v _ huv ↦ hS.inter_pair_nonempty_of_isTwin (isTwin_completeGraph huv)
  simp only [Finset.univ_inter, Finset.card_univ] at hle; omega

/-- Metric dimension of `completeGraph (Fin n)` for `2 ≤ n`. -/
theorem metricDim_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).metricDim = n - 1 := by
  simpa using metricDim_completeGraph (V := Fin n) (by simp [hn])

/-- Susilowati et al.: `domMetricDim (completeGraph V) = Fintype.card V - 1` (`2 ≤ card V`). -/
theorem domMetricDim_completeGraph [Fintype V] (hV : 2 ≤ Fintype.card V) :
    domMetricDim (completeGraph V) = Fintype.card V - 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  refine le_antisymm ?_ (metricDim_completeGraph hV ▸ metricDim_le_domMetricDim (completeGraph V))
  let S : Finset V := Finset.univ.erase v₀
  have hdom : (completeGraph V).IsDominatingSet (S : Set V) := fun x hx ↦
    (by simpa [S] using hx : x = v₀) ▸ ⟨v₁, by simp [S, hne.symm], hne⟩
  have hgen : IsDomMetricGenerator (completeGraph V) (S : Set V) :=
    ⟨hdom, by convert isMetricGenerator_compl_singleton (completeGraph V) v₀ using 1; ext; simp [S]⟩
  exact (domMetricDim_le_of_isDomMetricGenerator hgen).trans_eq (by simp [S])

/-- Dominant metric dimension of `completeGraph (Fin n)` for `2 ≤ n`. -/
theorem domMetricDim_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    domMetricDim (completeGraph (Fin n)) = n - 1 := by
  simpa using domMetricDim_completeGraph (V := Fin n) (by simp [hn])

/-- Kelenc et al.: `(completeGraph V).edgeMetricDim = Fintype.card V - 1` (`3 ≤ card V`). -/
theorem edgeMetricDim_completeGraph [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (completeGraph V).edgeMetricDim = Fintype.card V - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm (edgeMetricDim_le_card_sub_one_of_nonempty (completeGraph V))
  obtain ⟨S, hcard, hS⟩ := (completeGraph V).exists_finset_card_eq_edgeMetricDim
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := Finset.univ) (S := S)
    fun u _ v _ huv ↦ connected_top.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin
      ⟨a, b, c, hab, hbc, hac⟩ hS (isTwin_completeGraph huv)
  simp only [Finset.univ_inter, Finset.card_univ] at hle; omega

/-- Edge metric dimension of `completeGraph (Fin n)` for `3 ≤ n`. -/
theorem edgeMetricDim_completeGraph_fin {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin n)).edgeMetricDim = n - 1 := by
  simpa using edgeMetricDim_completeGraph (V := Fin n) (by simp [hn])

/-- On `Fin 2`, `completeGraph (Fin 2)` has at most one edge, so edge metric dimension is `0`. -/
theorem edgeMetricDim_completeGraph_fin_two : (completeGraph (Fin 2)).edgeMetricDim = 0 :=
  SimpleGraph.edgeMetricDim_completeGraph_fin_two

/-- Peters: `veDomNum (completeGraph V) = 1` for `2 ≤ Fintype.card V`. -/
theorem veDomNum_completeGraph [Fintype V] (hV : 2 ≤ Fintype.card V) :
    veDomNum (completeGraph V) = 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne_bot : completeGraph V ≠ ⊥ := fun h ↦
    absurd (show (completeGraph V).Adj u v from huv) (by rw [h]; exact id)
  refine le_antisymm ?_ (one_le_veDomNum_of_ne_bot hne_bot)
  have hiso : (completeGraph V).IsIsolatingSet (({u} : Finset V) : Set V) := by
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]; rintro ⟨e, _⟩
    induction e using Sym2.ind with | _ x y => exact ⟨u, Finset.mem_singleton_self u,
      if hux : u = x then (veDominatesEdge_mk _ u x y).mpr (Or.inl (Or.inl hux))
      else (veDominatesEdge_mk _ u x y).mpr (Or.inr (Or.inl hux))⟩
  exact (veDomNum_le_of_isIsolatingSet hiso).trans_eq (Finset.card_singleton u)

/-- Peters: `veDomNum (completeGraph (Fin n)) = 1` for `2 ≤ n`. -/
theorem veDomNum_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    veDomNum (completeGraph (Fin n)) = 1 := veDomNum_completeGraph (by simp [hn])

private lemma connected_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (V ⊕ W) := ⟨Sum.inl v₀⟩; refine ⟨fun x y ↦ ?_⟩
  have hr : ∀ z : V ⊕ W, (completeBipartiteGraph V W).Reachable z (Sum.inl v₀)
    | .inl v => (Adj.reachable (by simp :
        (completeBipartiteGraph V W).Adj (.inl v) (.inr w₀))).trans (Adj.reachable (by simp))
    | .inr _ => Adj.reachable (by simp)
  exact (hr x).trans (hr y).symm

private lemma isTwin_completeBipartiteGraph_inl {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    (completeBipartiteGraph V W).IsTwin (Sum.inl v₁) (Sum.inl v₂) :=
  Or.inl ⟨Sum.inl_injective.ne hne, Set.ext fun z ↦ by cases z <;> simp⟩

private lemma isTwin_completeBipartiteGraph_inr {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    (completeBipartiteGraph V W).IsTwin (Sum.inr w₁) (Sum.inr w₂) :=
  Or.inl ⟨Sum.inr_injective.ne hne, Set.ext fun z ↦ by cases z <;> simp⟩

private lemma isDomMetricGenerator_completeBipartiteGraph_compl_pair [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (v₀ : V) (w₀ : W) :
    IsDomMetricGenerator (completeBipartiteGraph V W)
      (((Finset.univ.erase (Sum.inl v₀)).erase (Sum.inr w₀) : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_ne v₀; obtain ⟨w₁, hw₁⟩ := exists_ne w₀
  let S : Finset (V ⊕ W) := (Finset.univ.erase (Sum.inl v₀)).erase (Sum.inr w₀)
  have hv₁S : Sum.inl v₁ ∈ S := by simp [S, hv₁]
  have hw₁S : Sum.inr w₁ ∈ S := by simp [S, hw₁]
  have hconn := connected_completeBipartiteGraph (V := V) (W := W)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, not_and_or, not_not] at hx
    rcases hx with rfl | rfl
    · exact ⟨.inr w₁, hw₁S, by simp⟩
    · exact ⟨.inl v₁, hv₁S, by simp⟩
  · rw [hconn.isMetricGenerator_iff_dist]; intro x y hxy
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne.symm⟩
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hxS hyS
    have hd1 : (completeBipartiteGraph V W).dist (.inl v₁) (.inr w₀) = 1 :=
      dist_eq_one_iff_adj.mpr (by simp)
    have hd2 : (completeBipartiteGraph V W).dist (.inl v₁) (.inl v₀) = 2 := by
      have hle : (completeBipartiteGraph V W).dist (.inl v₁) (.inl v₀) ≤ 2 := (dist_le
        (Walk.cons (by simp : (completeBipartiteGraph V W).Adj (.inl v₁) (.inr w₀))
          (Walk.cons (by simp : (completeBipartiteGraph V W).Adj (.inr w₀) (.inl v₀))
            .nil))).trans_eq rfl
      have hlt := hconn.one_lt_dist_of_ne_of_not_adj (Sum.inl_injective.ne hv₁) (by simp)
      omega
    rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨Sum.inl v₁, hv₁S, by rw [hd1, hd2]; decide⟩
    · exact ⟨Sum.inl v₁, hv₁S, by rw [hd2, hd1]; decide⟩
    · exact (hxy rfl).elim

private lemma card_add_card_sub_two_le_of_bipartite_twins [Fintype V] [Fintype W]
    (S : Finset (V ⊕ W))
    (hL : ∀ v₁ v₂ : V, v₁ ≠ v₂ → ((S : Set (V ⊕ W)) ∩ {Sum.inl v₁, Sum.inl v₂}).Nonempty)
    (hR : ∀ w₁ w₂ : W, w₁ ≠ w₂ → ((S : Set (V ⊕ W)) ∩ {Sum.inr w₁, Sum.inr w₂}).Nonempty) :
    Fintype.card V + Fintype.card W - 2 ≤ S.card := by
  classical
  let A : Finset (V ⊕ W) := Finset.univ.image Sum.inl
  let B : Finset (V ⊕ W) := Finset.univ.image Sum.inr
  have hleA := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := A) (S := S)
    fun x hx y hy hne ↦ by
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact hL v₁ v₂ (hne <| congrArg Sum.inl ·)
  have hleB := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := B) (S := S)
    fun x hx y hy hne ↦ by
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hy
      exact hR w₁ w₂ (hne <| congrArg Sum.inr ·)
  have hdisj : Disjoint (A ∩ S) (B ∩ S) := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxA).1
    obtain ⟨w, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxB).1
    exact nomatch heq
  have hunion : (A ∩ S).card + (B ∩ S).card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hA : A.card = Fintype.card V := Finset.card_image_of_injective _ Sum.inl_injective
  have hB : B.card = Fintype.card W := Finset.card_image_of_injective _ Sum.inr_injective
  omega

/-- Susilowati et al.: `domMetricDim (completeBipartiteGraph V W) = card V + card W - 2` (`2 ≤`). -/
theorem domMetricDim_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    domMetricDim (completeBipartiteGraph V W) = Fintype.card V + Fintype.card W - 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  apply le_antisymm
  · refine (domMetricDim_le_of_isDomMetricGenerator
      (isDomMetricGenerator_completeBipartiteGraph_compl_pair hV hW v₀ w₀)).trans_eq ?_
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_sum]; omega
  · obtain ⟨S, hcard, _, hmet⟩ := exists_finset_card_eq_domMetricDim (completeBipartiteGraph V W)
    exact hcard ▸ card_add_card_sub_two_le_of_bipartite_twins S
      (fun _ _ hne ↦ hmet.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inl hne))
      (fun _ _ hne ↦ hmet.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inr hne))

/-- Susilowati et al.: `(completeBipartiteGraph V W).metricDim = card V + card W - 2` (`2 ≤`). -/
theorem metricDim_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    (completeBipartiteGraph V W).metricDim = Fintype.card V + Fintype.card W - 2 := by
  classical
  refine le_antisymm ((metricDim_le_domMetricDim _).trans_eq
    (domMetricDim_completeBipartiteGraph hV hW)) ?_
  obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph V W).exists_finset_card_eq_metricDim
  exact hcard ▸ card_add_card_sub_two_le_of_bipartite_twins S
    (fun _ _ hne ↦ hS.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inl hne))
    (fun _ _ hne ↦ hS.inter_pair_nonempty_of_isTwin (isTwin_completeBipartiteGraph_inr hne))

/-- Dominant metric dimension of `completeBipartiteGraph (Fin n) (Fin m)` for `2 ≤ n, m`. -/
theorem domMetricDim_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    domMetricDim (completeBipartiteGraph (Fin n) (Fin m)) = n + m - 2 := by
  simpa using domMetricDim_completeBipartiteGraph (V := Fin n) (W := Fin m)
    (by simp [hn]) (by simp [hm])

/-- Metric dimension of `completeBipartiteGraph (Fin n) (Fin m)` for `2 ≤ n, m`. -/
theorem metricDim_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).metricDim = n + m - 2 := by
  simpa using metricDim_completeBipartiteGraph (V := Fin n) (W := Fin m)
    (by simp [hn]) (by simp [hm])

/-- Kelenc et al.: `(completeBipartiteGraph V W).edgeMetricDim = card V + card W - 2` (`2 ≤`). -/
theorem edgeMetricDim_completeBipartiteGraph [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    (completeBipartiteGraph V W).edgeMetricDim = Fintype.card V + Fintype.card W - 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hconn := connected_completeBipartiteGraph (V := V) (W := W)
  refine le_antisymm ((hconn.edgeMetricDim_le_metricDim_of_isBipartite
    (IsBipartite.completeBipartiteGraph V W)).trans_eq (metricDim_completeBipartiteGraph hV hW)) ?_
  obtain ⟨S, hcard, hS⟩ := (completeBipartiteGraph V W).exists_finset_card_eq_edgeMetricDim
  obtain ⟨a, b, c, hab, hac, hbc⟩ :=
    Fintype.two_lt_card_iff.mp (by rw [Fintype.card_sum]; omega : 2 < Fintype.card (V ⊕ W))
  exact hcard ▸ card_add_card_sub_two_le_of_bipartite_twins S
    (fun _ _ hne ↦ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin
      ⟨a, b, c, hab, hbc, hac⟩ hS (isTwin_completeBipartiteGraph_inl hne))
    (fun _ _ hne ↦ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin
      ⟨a, b, c, hab, hbc, hac⟩ hS (isTwin_completeBipartiteGraph_inr hne))

/-- Edge metric dimension of `completeBipartiteGraph (Fin n) (Fin m)` for `2 ≤ n, m`. -/
theorem edgeMetricDim_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).edgeMetricDim = n + m - 2 := by
  simpa using edgeMetricDim_completeBipartiteGraph (V := Fin n) (W := Fin m)
    (by simp [hn]) (by simp [hm])

/-- Peters: `veDomNum (completeBipartiteGraph V W) = 1` for nonempty finite `V, W`. -/
theorem veDomNum_completeBipartiteGraph [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] :
    veDomNum (completeBipartiteGraph V W) = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hne_bot : completeBipartiteGraph V W ≠ ⊥ := fun h ↦ by
    have hadj : (completeBipartiteGraph V W).Adj (.inl v₀) (.inr w₀) := by simp
    rw [h] at hadj; exact hadj
  refine le_antisymm ?_ (one_le_veDomNum_of_ne_bot hne_bot)
  have hiso : (completeBipartiteGraph V W).IsIsolatingSet
      (({Sum.inl v₀} : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]; rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, completeBipartiteGraph_adj] at he
      refine ⟨Sum.inl v₀, Finset.mem_singleton_self _, ?_⟩
      rcases x with v | w <;> rcases y with v' | w'
      · simp at he
      · exact (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inr (by simp)))
      · exact (veDominatesEdge_mk _ _ _ _).mpr (Or.inr (Or.inl (by simp)))
      · simp at he
  exact (veDomNum_le_of_isIsolatingSet hiso).trans_eq (Finset.card_singleton _)

/-- Peters: `veDomNum (completeBipartiteGraph (Fin m) (Fin n)) = 1` for `1 ≤ m, n`. -/
theorem veDomNum_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    veDomNum (completeBipartiteGraph (Fin m) (Fin n)) = 1 :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  veDomNum_completeBipartiteGraph

end ClassicalPreliminaryFamilies

/-! ### 3. Universal Vertices (Kelenc et al.) -/

section UniversalVertices

variable {V : Type*}

private lemma isUniversal_of_degree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = Fintype.card V - 1) : G.IsUniversal v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hdeg])
  exact fun u huv ↦ (G.mem_neighborFinset v u).mp
    (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩)

private lemma spoke_pair_inter_nonempty {G : SimpleGraph V} {v a b : V} (huniv : G.IsUniversal v)
    (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) {S : Set V} (hS : G.IsEdgeMetricGenerator S) :
    (S ∩ {a, b}).Nonempty := by
  have hconn : G.Connected := .of_isUniversal huniv
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have haS : a ∉ S := fun h ↦ Set.notMem_empty a (hemp ▸ ⟨h, by simp⟩)
  have hbS : b ∉ S := fun h ↦ Set.notMem_empty b (hemp ▸ ⟨h, by simp⟩)
  let e₁ : G.edgeSet := ⟨s(v, a), huniv hav.symm⟩; let e₂ : G.edgeSet := ⟨s(v, b), huniv hbv.symm⟩
  have hne : e₁ ≠ e₂ := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun ⟨_, h2⟩ ↦ hab h2) fun ⟨h1, _⟩ ↦ hbv.symm h1
  obtain ⟨z, hzS, hdiff⟩ := (hconn.isEdgeMetricGenerator_iff_dist S).mp hS hne
  apply hdiff
  by_cases hzv : z = v
  · subst hzv; simp [e₁, e₂]
  · have hza : 1 ≤ G.dist z a := hconn.pos_dist_of_ne fun h ↦ haS (h ▸ hzS)
    have hzb : 1 ≤ G.dist z b := hconn.pos_dist_of_ne fun h ↦ hbS (h ▸ hzS)
    have hdv : G.dist z v = 1 := dist_eq_one_iff_adj.mpr (huniv (Ne.symm hzv)).symm
    simp [e₁, e₂, edgeDist_mk, hdv, min_eq_left hza, min_eq_left hzb]

/-- If some vertex of a finite graph `G` has degree `Fintype.card V - 1`, then
`G.edgeMetricDim = Fintype.card V - 1 ∨ G.edgeMetricDim = Fintype.card V - 2`. -/
theorem edgeMetricDim_eq_sub_one_or_sub_two_of_degree_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hv : ∃ v : V, G.degree v = Fintype.card V - 1) :
    G.edgeMetricDim = Fintype.card V - 1 ∨ G.edgeMetricDim = Fintype.card V - 2 := by
  classical
  obtain ⟨v, hdeg⟩ := hv; have : Nonempty V := ⟨v⟩
  have hupper := edgeMetricDim_le_card_sub_one_of_nonempty G
  by_cases hV : 3 ≤ Fintype.card V
  · have huniv := isUniversal_of_degree_eq_card_sub_one hdeg
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim; let A := Finset.univ.erase v
    have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := A) (S := S)
      fun a ha b hb hab ↦
        spoke_pair_inter_nonempty huniv (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hab hS
    have hinter : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    have hA : A.card = Fintype.card V - 1 := by simp [A]
    omega
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    omega

/-- If `G.maxDegree = Fintype.card V - 1` on a nonempty finite graph `G`, then
`G.edgeMetricDim = Fintype.card V - 1 ∨ G.edgeMetricDim = Fintype.card V - 2`. -/
theorem edgeMetricDim_eq_of_maxDegree_eq_card_sub_one [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = Fintype.card V - 1) :
    G.edgeMetricDim = Fintype.card V - 1 ∨ G.edgeMetricDim = Fintype.card V - 2 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact edgeMetricDim_eq_sub_one_or_sub_two_of_degree_eq ⟨v, hv.symm.trans hΔ⟩

/-- If `3 ≤ Fintype.card V` and two distinct vertices have degree `Fintype.card V - 1`, then
`G.edgeMetricDim = Fintype.card V - 1`. -/
theorem edgeMetricDim_eq_card_sub_one_of_two_degree_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (hdeg₁ : G.degree v₁ = Fintype.card V - 1) (hdeg₂ : G.degree v₂ = Fintype.card V - 1) :
    G.edgeMetricDim = Fintype.card V - 1 := by
  classical
  have : Nonempty V := ⟨v₁⟩
  have hu₁ := isUniversal_of_degree_eq_card_sub_one hdeg₁
  have hu₂ := isUniversal_of_degree_eq_card_sub_one hdeg₂
  have hconn : G.Connected := .of_isUniversal hu₁
  have htwin12 : G.IsTwin v₁ v₂ := Or.inr ⟨hne, Set.ext fun w ↦ by
    by_cases hw₁ : w = v₁; · subst hw₁; simp [(hu₁ hne).symm]
    by_cases hw₂ : w = v₂; · subst hw₂; simp [hu₁ hne]
    simp [hw₁, hw₂, hu₁ (Ne.symm hw₁), hu₂ (Ne.symm hw₂)]⟩
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  have h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨a, b, c, hab, hbc, hac⟩
  apply le_antisymm (edgeMetricDim_le_card_sub_one_of_nonempty G)
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  have hle := card_sub_one_le_inter_of_pairwise_inter_nonempty (A := Finset.univ) (S := S)
    fun x _ y _ hxy ↦ by
      by_cases hx1 : x = v₁
      · subst hx1
        exact if hy2 : y = v₂ then
          hy2 ▸ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS htwin12
        else spoke_pair_inter_nonempty hu₂ hne hy2 hxy hS
      · by_cases hy1 : y = v₁
        · subst hy1
          exact if hx2 : x = v₂ then
            hx2 ▸ hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin h3 hS htwin12.symm
          else spoke_pair_inter_nonempty hu₂ hx2 hne hxy hS
        · exact spoke_pair_inter_nonempty hu₁ hx1 hy1 hxy hS
  simp only [Finset.univ_inter, Finset.card_univ] at hle; omega

end UniversalVertices

/-! ### 4. Path Characterization of $\beta_e = 1$ and Grid Identity (Kelenc et al.) -/

section PathCharacterizationAndGrids

variable {V : Type*}

private def mkPathEdge {n : ℕ} (i : ℕ) (hi : i + 1 < n) : Sym2 (Fin n) :=
  s(⟨i, by omega⟩, ⟨i + 1, hi⟩)

private lemma exists_mkPathEdge {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ (pathGraph n).edgeSet) :
    ∃ (i : ℕ) (hi : i + 1 < n), e = mkPathEdge i hi := by
  induction e using Sym2.ind with | _ a b =>
    have := a.isLt; have := b.isLt
    rcases pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp he) with hab | hba
    · exact ⟨a.val, by omega,
        by simp [mkPathEdge, show b = ⟨a.val + 1, by omega⟩ from Fin.ext hab.symm]⟩
    · refine ⟨b.val, by omega, ?_⟩
      rw [mkPathEdge, ← (Fin.ext hba.symm : a = ⟨b.val + 1, by omega⟩)]; exact Sym2.eq_swap

private lemma edgeDist_pathGraph_zero_mkPathEdge {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (hi : i + 1 < n) :
    (pathGraph n).edgeDist ⟨0, hn⟩ (mkPathEdge i hi) = i := by
  simp only [mkPathEdge, edgeDist_mk, dist_pathGraph]; omega

private lemma edgeMetricDim_pathGraph_of_three_le_aux {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).edgeMetricDim = 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hnt : Nontrivial (pathGraph n).edgeSet :=
    ⟨⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), pathGraph_adj.mpr (Or.inl rfl)⟩,
     ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), pathGraph_adj.mpr (Or.inl rfl)⟩, fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        simp [Fin.ext_iff] at h1⟩
  refine le_antisymm ?_ (one_le_edgeMetricDim_of_nontrivial_edgeSet (pathGraph n))
  let v₀ : Fin n := ⟨0, by omega⟩
  have hgen : (pathGraph n).IsEdgeMetricGenerator (({v₀} : Finset (Fin n)) : Set (Fin n)) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]; rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
    refine ⟨v₀, Finset.mem_singleton_self v₀, fun heq ↦ hne (Subtype.ext ?_)⟩
    obtain ⟨i₁, hi₁, heq₁⟩ := exists_mkPathEdge he₁; obtain ⟨i₂, hi₂, heq₂⟩ := exists_mkPathEdge he₂
    dsimp only at heq ⊢
    rw [heq₁, heq₂, edgeDist_pathGraph_zero_mkPathEdge, edgeDist_pathGraph_zero_mkPathEdge] at heq
    subst heq; exact heq₁.trans heq₂.symm
  exact ((pathGraph n).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq
    (Finset.card_singleton v₀)

/-- On `pathGraph n` with `n ≤ 2`, at most one edge exists, so `(pathGraph n).edgeMetricDim = 0`. -/
theorem edgeMetricDim_pathGraph_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (pathGraph n).edgeMetricDim = 0 := by
  have : Subsingleton (pathGraph n).edgeSet := ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext <| by
    obtain ⟨i₁, _, heq₁⟩ := exists_mkPathEdge he₁; obtain ⟨i₂, _, heq₂⟩ := exists_mkPathEdge he₂
    obtain rfl : i₁ = i₂ := by omega
    exact heq₁.trans heq₂.symm⟩
  exact edgeMetricDim_eq_zero_of_subsingleton_edgeSet (pathGraph n)

private lemma exists_adj_dist_eq_sub_one {G : SimpleGraph V} (hconn : G.Connected) {v₀ x : V}
    (hx : x ≠ v₀) : ∃ y : V, G.Adj x y ∧ G.dist v₀ y = G.dist v₀ x - 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x v₀
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ y _ hadj q =>
    have hq_ge := G.dist_le q
    obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist y v₀
    have hx_le : G.dist x v₀ ≤ G.dist y v₀ + 1 :=
      (G.dist_le (Walk.cons hadj r)).trans_eq (by simp [hr])
    simp only [Walk.length_cons] at hp
    exact ⟨y, hadj, by rw [G.dist_comm (u := v₀), G.dist_comm (u := v₀) (v := x)]; omega⟩

/-- For any finite connected graph `G`, `G.edgeMetricDim = 1` if and only if `G` is isomorphic
to `pathGraph n` for some `n ≥ 3`. -/
theorem edgeMetricDim_eq_one_iff_nonempty_iso_pathGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.edgeMetricDim = 1 ↔ ∃ n ≥ 3, Nonempty (G ≃g pathGraph n) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun h1 ↦ ?_,
    fun ⟨n, hn, ⟨f⟩⟩ ↦ f.edgeMetricDim_eq ▸ edgeMetricDim_pathGraph_of_three_le_aux hn⟩
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [h1, Finset.card_eq_one] at hScard; obtain ⟨v₀, rfl⟩ := hScard
  have hnt_edge : Nontrivial G.edgeSet := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have := edgeMetricDim_eq_zero_of_subsingleton_edgeSet G; omega
  have hcard3 : 3 ≤ Fintype.card V := by
    by_contra hlt3; obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hne⟩ := exists_pair_ne G.edgeSet
    apply hne; apply Subtype.ext
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      have hab := (G.mem_edgeSet.mp he₁).ne; have hcd := (G.mem_edgeSet.mp he₂).ne
      have huniv : ({a, b} : Finset V) = Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by rw [Finset.card_pair hab, Finset.card_univ]; omega)
      have hc : c = a ∨ c = b := by
        simpa using (huniv ▸ Finset.mem_univ c : c ∈ ({a, b} : Finset V))
      have hd : d = a ∨ d = b := by
        simpa using (huniv ▸ Finset.mem_univ d : d ∈ ({a, b} : Finset V))
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first | exact (hcd rfl).elim | rfl | exact Sym2.eq_swap
  have hinj_edge : Function.Injective (fun e : G.edgeSet ↦ G.edgeDist v₀ e.1) := fun e₁ e₂ heq ↦ by
    by_contra hne
    obtain ⟨z, hz, hdiff⟩ := (hconn.isEdgeMetricGenerator_iff_dist _).mp hS hne
    exact hdiff ((Finset.mem_singleton.mp (Finset.mem_coe.mp hz)) ▸ heq)
  have hinj_dist : Function.Injective (G.dist v₀) := fun x₁ x₂ hd ↦ by
    by_contra hne
    have hx₁ : x₁ ≠ v₀ := fun h ↦
      hne ((hconn x₁ x₂).dist_eq_zero_iff.mp (by subst h; simpa using hd.symm))
    have hx₂ : x₂ ≠ v₀ := fun h ↦
      hne ((hconn x₂ x₁).dist_eq_zero_iff.mp (by subst h; simpa using hd)).symm
    obtain ⟨y₁, hadj₁, hdy₁⟩ := exists_adj_dist_eq_sub_one hconn hx₁
    obtain ⟨y₂, hadj₂, hdy₂⟩ := exists_adj_dist_eq_sub_one hconn hx₂
    have := hconn.pos_dist_of_ne hx₁.symm
    have he_eq : (⟨s(x₁, y₁), hadj₁⟩ : G.edgeSet) = ⟨s(x₂, y₂), hadj₂⟩ :=
      hinj_edge (by simp only [edgeDist_mk, hdy₁, hdy₂, hd])
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he_eq) with ⟨_, _⟩ | ⟨rfl, rfl⟩
    · contradiction
    · omega
  let n := Fintype.card V
  have hdist_lt : ∀ x : V, G.dist v₀ x < n := fun x ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x
    have hlen := (p.isPath_of_length_eq_dist hp).support_nodup.length_le_card
    rw [Walk.length_support, hp] at hlen; omega
  let φ : V → Fin n := fun x ↦ ⟨G.dist v₀ x, hdist_lt x⟩
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨fun x y h ↦ hinj_dist (congrArg Fin.val h), by simp [n]⟩
  refine ⟨n, hcard3, ⟨⟨Equiv.ofBijective φ hφ_bij, fun {a b} ↦ ?_⟩⟩⟩
  change (pathGraph n).Adj (φ a) (φ b) ↔ G.Adj a b; rw [pathGraph_adj]; dsimp only [φ]; constructor
  · intro hstep
    wlog hlt : G.dist v₀ a + 1 = G.dist v₀ b generalizing a b
    · exact (this hstep.symm (hstep.resolve_left hlt)).symm
    have hb_ne : b ≠ v₀ := fun h ↦ by subst h; simp at hlt
    obtain ⟨y, hadj_by, hdy⟩ := exists_adj_dist_eq_sub_one hconn hb_ne
    exact (hinj_dist (by omega) : y = a) ▸ hadj_by.symm
  · intro hab; have := hinj_dist.ne hab.ne; have := hab.diff_dist_adj (u := v₀); omega

private lemma dist_pathGraph_boxProd_pathGraph {r t : ℕ} (x y : Fin r × Fin t) :
    (pathGraph r □ pathGraph t).dist x y =
      Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) +
        Int.natAbs ((x.2.val : ℤ) - (y.2.val : ℤ)) := by
  have hconn : (pathGraph r □ pathGraph t).Connected :=
    (connected_pathGraph.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt x.1.isLt))).boxProd
      (connected_pathGraph.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.isLt)))
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hconn x y).coe_dist_eq_edist, edist_boxProd, edist_pathGraph, edist_pathGraph, Nat.cast_add]

private def mkHorizEdge {r t : ℕ} (i : ℕ) (hi : i + 1 < r) (j : ℕ) (hj : j < t) :
    Sym2 (Fin r × Fin t) := s((⟨i, by omega⟩, ⟨j, hj⟩), (⟨i + 1, hi⟩, ⟨j, hj⟩))

private def mkVertEdge {r t : ℕ} (i : ℕ) (hi : i < r) (j : ℕ) (hj : j + 1 < t) :
    Sym2 (Fin r × Fin t) := s((⟨i, hi⟩, ⟨j, by omega⟩), (⟨i, hi⟩, ⟨j + 1, hj⟩))

private lemma classify_boxProd_pathGraph_edge {r t : ℕ}
    (e : (pathGraph r □ pathGraph t).edgeSet) :
    (∃ (i : ℕ) (hi : i + 1 < r) (j : ℕ) (hj : j < t), e.1 = mkHorizEdge i hi j hj) ∨
    (∃ (i : ℕ) (hi : i < r) (j : ℕ) (hj : j + 1 < t), e.1 = mkVertEdge i hi j hj) := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    have hx₁ := x₁.isLt; have hx₂ := x₂.isLt; have hy₁ := y₁.isLt; have hy₂ := y₂.isLt
    rw [mem_edgeSet, boxProd_adj] at hs; rcases hs with ⟨hadj₁, h₂⟩ | ⟨hadj₂, h₁⟩
    · dsimp only at hadj₁ h₂; subst h₂; rcases pathGraph_adj.mp hadj₁ with hxy | hyx
      · exact Or.inl ⟨x₁.val, by omega, x₂.val, hx₂,
          by simp [mkHorizEdge, show y₁ = ⟨x₁.val + 1, by omega⟩ from Fin.ext hxy.symm]⟩
      · exact Or.inl ⟨y₁.val, by omega, x₂.val, hx₂, by
          simp [mkHorizEdge, show x₁ = ⟨y₁.val + 1, by omega⟩ from Fin.ext hyx.symm, Sym2.eq_swap]⟩
    · dsimp only at hadj₂ h₁; subst h₁; rcases pathGraph_adj.mp hadj₂ with hxy | hyx
      · exact Or.inr ⟨x₁.val, hx₁, x₂.val, by omega,
          by simp [mkVertEdge, show y₂ = ⟨x₂.val + 1, by omega⟩ from Fin.ext hxy.symm]⟩
      · exact Or.inr ⟨x₁.val, hx₁, y₂.val, by omega, by
          simp [mkVertEdge, show x₂ = ⟨y₂.val + 1, by omega⟩ from Fin.ext hyx.symm, Sym2.eq_swap]⟩

/-- For `2 ≤ r` and `2 ≤ t`, `(pathGraph r □ pathGraph t).edgeMetricDim = 2`. -/
theorem edgeMetricDim_pathGraph_boxProd_pathGraph {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (pathGraph r □ pathGraph t).edgeMetricDim = 2 := by
  classical
  have hconn : (pathGraph r □ pathGraph t).Connected :=
    (connected_pathGraph.mpr (by omega)).boxProd (connected_pathGraph.mpr (by omega))
  apply le_antisymm
  · let u₀ : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let u₁ : Fin r × Fin t := (⟨0, by omega⟩, ⟨t - 1, by omega⟩)
    let S : Finset (Fin r × Fin t) := {u₀, u₁}
    have hgen : (pathGraph r □ pathGraph t).IsEdgeMetricGenerator (S : Set (Fin r × Fin t)) := by
      rw [hconn.isEdgeMetricGenerator_iff_dist]; intro e₁ e₂ hne
      by_contra hcoll; push Not at hcoll
      have hd₀ := hcoll u₀ (by simp [S]); have hd₁ := hcoll u₁ (by simp [S])
      have hhor_d₀ : ∀ (i : ℕ) (hi : i + 1 < r) (j : ℕ) (hj : j < t),
          (pathGraph r □ pathGraph t).edgeDist u₀ (mkHorizEdge i hi j hj) = i + j :=
        fun _ _ _ _ ↦ by
          simp only [mkHorizEdge, edgeDist_mk, dist_pathGraph_boxProd_pathGraph, u₀]; omega
      have hhor_d₁ : ∀ (i : ℕ) (hi : i + 1 < r) (j : ℕ) (hj : j < t),
          (pathGraph r □ pathGraph t).edgeDist u₁ (mkHorizEdge i hi j hj) = i + (t - 1 - j) :=
        fun _ _ _ _ ↦ by
          simp only [mkHorizEdge, edgeDist_mk, dist_pathGraph_boxProd_pathGraph, u₁]; omega
      have hver_d₀ : ∀ (i : ℕ) (hi : i < r) (j : ℕ) (hj : j + 1 < t),
          (pathGraph r □ pathGraph t).edgeDist u₀ (mkVertEdge i hi j hj) = i + j :=
        fun _ _ _ _ ↦ by
          simp only [mkVertEdge, edgeDist_mk, dist_pathGraph_boxProd_pathGraph, u₀]; omega
      have hver_d₁ : ∀ (i : ℕ) (hi : i < r) (j : ℕ) (hj : j + 1 < t),
          (pathGraph r □ pathGraph t).edgeDist u₁ (mkVertEdge i hi j hj) = i + (t - 2 - j) :=
        fun _ _ _ _ ↦ by
          simp only [mkVertEdge, edgeDist_mk, dist_pathGraph_boxProd_pathGraph, u₁]; omega
      apply hne; apply Subtype.ext
      rcases classify_boxProd_pathGraph_edge e₁ with
          ⟨i₁, hi₁, j₁, hj₁, he₁⟩ | ⟨i₁, hi₁, j₁, hj₁, he₁⟩ <;>
        rcases classify_boxProd_pathGraph_edge e₂ with
          ⟨i₂, hi₂, j₂, hj₂, he₂⟩ | ⟨i₂, hi₂, j₂, hj₂, he₂⟩
      · rw [he₁, he₂, hhor_d₀, hhor_d₀] at hd₀; rw [he₁, he₂, hhor_d₁, hhor_d₁] at hd₁
        obtain rfl : i₁ = i₂ := by omega
        obtain rfl : j₁ = j₂ := by omega
        exact he₁.trans he₂.symm
      · rw [he₁, he₂, hhor_d₀, hver_d₀] at hd₀; rw [he₁, he₂, hhor_d₁, hver_d₁] at hd₁; omega
      · rw [he₁, he₂, hver_d₀, hhor_d₀] at hd₀; rw [he₁, he₂, hver_d₁, hhor_d₁] at hd₁; omega
      · rw [he₁, he₂, hver_d₀, hver_d₀] at hd₀; rw [he₁, he₂, hver_d₁, hver_d₁] at hd₁
        obtain rfl : i₁ = i₂ := by omega
        obtain rfl : j₁ = j₂ := by omega
        exact he₁.trans he₂.symm
    exact ((pathGraph r □ pathGraph t).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans
      (Finset.card_insert_le _ _)
  · let p₀₀ : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p₁₀ : Fin r × Fin t := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let p₁₁ : Fin r × Fin t := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let p₀₁ : Fin r × Fin t := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hnt : Nontrivial (pathGraph r □ pathGraph t).edgeSet :=
      ⟨⟨s(p₀₀, p₁₀), Or.inl ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩⟩,
       ⟨s(p₀₀, p₀₁), Or.inr ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩⟩, fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
        · simp [p₁₀, p₀₁] at h2
        · simp [p₀₀, p₀₁] at h1⟩
    have hge1 := one_le_edgeMetricDim_of_nontrivial_edgeSet (pathGraph r □ pathGraph t)
    have hne1 : (pathGraph r □ pathGraph t).edgeMetricDim ≠ 1 := fun h1 ↦ by
      obtain ⟨n, _, ⟨f⟩⟩ := (edgeMetricDim_eq_one_iff_nonempty_iso_pathGraph hconn).mp h1
      have h12 := pathGraph_adj.mp
        (f.map_adj_iff.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩) :
          (pathGraph n).Adj (f p₀₀) (f p₁₀))
      have h23 := pathGraph_adj.mp
        (f.map_adj_iff.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inl rfl), rfl⟩) :
          (pathGraph n).Adj (f p₁₀) (f p₁₁))
      have h34 := pathGraph_adj.mp
        (f.map_adj_iff.mpr (Or.inl ⟨pathGraph_adj.mpr (Or.inr rfl), rfl⟩) :
          (pathGraph n).Adj (f p₁₁) (f p₀₁))
      have h41 := pathGraph_adj.mp
        (f.map_adj_iff.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inr rfl), rfl⟩) :
          (pathGraph n).Adj (f p₀₁) (f p₀₀))
      have hne_ac : (f p₀₀).val ≠ (f p₁₁).val :=
        Fin.val_ne_of_ne (f.injective.ne fun h ↦ by simp [p₀₀, p₁₁] at h)
      have hne_bd : (f p₁₀).val ≠ (f p₀₁).val :=
        Fin.val_ne_of_ne (f.injective.ne fun h ↦ by simp [p₁₀, p₀₁] at h)
      omega
    omega

/-- Specialization of `edgeMetricDim_pathGraph_boxProd_pathGraph` for `2 ≤ t` and `t ≤ r`. -/
theorem edgeMetricDim_pathGraph_boxProd_pathGraph_of_le {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) :
    (pathGraph r □ pathGraph t).edgeMetricDim = 2 :=
  edgeMetricDim_pathGraph_boxProd_pathGraph (ht.trans htr) ht

end PathCharacterizationAndGrids

end Papers.arxiv_2211_09327
