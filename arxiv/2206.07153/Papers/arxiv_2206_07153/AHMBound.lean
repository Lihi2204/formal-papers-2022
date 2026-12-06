module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Exoo, "A Mixed Graph Achieving A
   Moore-like Bound", arXiv:2206.07153, https://arxiv.org/abs/2206.07153. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07153.Defs

import Mathlib.Tactic.Ring
import Papers.arxiv_2206_07153.PrismExistence
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# The AHM Lower Bound for Mixed Cages with Out-Degree One

This module formalizes Theorem 1 (the Araujo-Pardo–Hernández-Cruz–Montellano-Ballesteros
lower bound) from Geoffrey Exoo, *"A Mixed Graph Achieving a Moore-like Bound"*
(`arXiv:2206.07153v1`):

$$f(r, 1, g) \ge \sum_{i=0}^{g-1} n(r, \min(i, g - i - 1)).$$

For `3 ≤ g`, given any finite `(r, 1)`-regular simple mixed graph `X` of extended mixed girth
at least `g`, we follow a directed arc-walk `v₀ → v₁ → … → v_{g-1}` of length `g - 1`, prove that
the digon Moore balls of radius `min i (g - 1 - i)` centered at `vᵢ` are pairwise disjoint and
each contain at least `SimpleGraph.mooreBoundOdd r (min i (g - 1 - i))` vertices, and deduce
`ahmBound r g ≤ |V(X)|` (`ahm_bound_of_mixedGraph`). Lifting via the `toMixedGraph` bridge for
`3 ≤ g`, combined with the `1`-cycle (`g = 1`) and `2`-cycle (`g = 2`) arguments on
`GeneralMixedGraph`, gives `ahm_bound_of_generalMixedGraph` and `ahm_bound_of_existsRZGOrder` for
all `r, g : ℕ`. Combining this with `Papers.arxiv_2206_07153.exists_isRZG_one` from
`PrismExistence.lean` yields Theorem 1 (`ahmBound r g ≤ mixedCageOrder r 1 g`) for all `r g : ℕ`
without any `3 ≤ g` restriction.

## Main declarations

- `Papers.arxiv_2206_07153.ahm_bound_of_mixedGraph`: every finite `(r, 1)`-regular simple mixed
  graph with `(g : ℕ∞) ≤ X.mixedEgirth` has order at least `ahmBound r g`.
- `Papers.arxiv_2206_07153.ahm_bound_of_generalMixedGraph`: every finite `(r, 1)`-regular
  general mixed graph with `(g : ℕ∞) ≤ G.mixedEgirth` has order at least `ahmBound r g`.
- `Papers.arxiv_2206_07153.ahm_bound_of_existsRZGOrder`: every `n` admitting a general
  `(r, 1, g)`-graph satisfies `ahmBound r g ≤ n`.
- `Papers.arxiv_2206_07153.ahm_bound`: Theorem 1, `ahmBound r g ≤ mixedCageOrder r 1 g` for all
  `r g : ℕ` (using `exists_isRZG_one` from `PrismExistence.lean`).
- `Papers.arxiv_2206_07153.ahm_bound_simple`: specialization on `PaperLib`'s simple
  `MixedGraph.mixedCageOrder` for `3 ≤ g`.

## Source correspondence

- `note.tex` (`arXiv:2206.07153v1`, lines 89–112):
  Theorem 1 (The AHM Bound).

## Formalization notes

- `note.tex` (lines 69–70) allows `1`-cycles (loops) and `2`-cycles in general mixed graphs and
  states Theorem 1 unconditionally without `3 ≤ g`. Formalizing mixed cages over
  `GeneralMixedGraph` captures `g = 1` (`ahmBound r 1 = 1`) and `g = 2` (`ahmBound r 2 = 2`)
  directly while agreeing identically with `PaperLib`'s simple `MixedGraph` for all `g ≥ 3` and
  `z = 1` (`mixedCageOrder_one_eq_simple`).
-/

public section

open Finset Function TauCeti

namespace Papers.arxiv_2206_07153

/-! ### 1. Local Moore-Ball Lower Bound in `X.digon` -/

section MooreBalls

private lemma eq_of_isPath_of_length_add_lt_egirth {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : (p.length + q.length : ℕ∞) < G.egirth) : p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)
  have hpq : p = q := eq_of_isPath_of_length_add_lt_egirth hp hq hsum
  rw [hpq, hq_dist, p.reachable.coe_dist_eq_edist]

private lemma penultimate_append_of_not_nil {V : Type*} {G : SimpleGraph V} {u w v : V}
    (q : G.Walk u w) {r : G.Walk w v} (hr : ¬ r.Nil) :
    (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons hadj q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with
      | nil => exact hr hnil
      | cons _ _ => exact SimpleGraph.Walk.not_nil_cons hnil
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

private lemma isPath_concat_of_ne_penultimate {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by
    cases hnil
    exact hadj.ne rfl
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦ by
    have hpen : w = r.penultimate := hr.eq_penultimate_of_mem_edges he
    have hp_pen : p.penultimate = r.penultimate := by
      rw [hp_eq, penultimate_append_of_not_nil q hr_not_nil]
    exact hw (hpen.trans hp_pen.symm)
  have hc : (SimpleGraph.Walk.cons hadj r).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg SimpleGraph.Walk.length hp_eq
    rw [SimpleGraph.Walk.length_append] at this
    omega
  have hcl : ((SimpleGraph.Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [SimpleGraph.Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

private noncomputable def mooreSphere {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist u v = k

private lemma mem_mooreSphere {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {k : ℕ} :
    v ∈ mooreSphere G u k ↔ G.edist u v = k := by
  classical simp [mooreSphere]

private lemma disjoint_mooreSphere {V : Type*} [Fintype V] {G : SimpleGraph V} (u : V)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (mooreSphere G u i) (mooreSphere G u j) := by
  rw [Finset.disjoint_left]
  intro v hi hj
  rw [mem_mooreSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

private lemma card_mooreSphere_zero {V : Type*} [Fintype V] {G : SimpleGraph V} (u : V) :
    #(mooreSphere G u 0) = 1 := by
  have heq : mooreSphere G u 0 = {u} := by
    ext v
    simp only [mem_mooreSphere, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
      Finset.mem_singleton]
    exact eq_comm
  rw [heq, Finset.card_singleton]

private lemma card_mooreSphere_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) :
    #(mooreSphere G u 1) = G.degree u := by
  have heq : mooreSphere G u 1 = G.neighborFinset u := by
    ext v
    simp [mem_mooreSphere, SimpleGraph.mem_neighborFinset]
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree]

private lemma card_mooreSphere_succ_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k) (hd : ∀ v : V, d ≤ G.degree v)
    (hg : (2 * k + 3 : ℕ∞) ≤ G.egirth) :
    (d - 1) * #(mooreSphere G u k) ≤ #(mooreSphere G u (k + 1)) := by
  classical
  have hex : ∀ v ∈ mooreSphere G u k,
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := fun v hv ↦ by
    have hed : G.edist u v = k := mem_mooreSphere.mp hv
    have hr : G.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
    have hdist : G.dist u v = k := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
    exact ⟨p, hp, hpl.trans hdist⟩
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ mooreSphere G u k then
      (G.neighborFinset v).erase (Classical.choose (hex v hv)).penultimate
    else ∅
  have hfwd_sub : (mooreSphere G u k).biUnion fwd ⊆ mooreSphere G u (k + 1) := by
    intro w hw
    obtain ⟨v, hv, hwf⟩ := Finset.mem_biUnion.mp hw
    simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwf
    set p := Classical.choose (hex v hv)
    obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hlt1 : (2 * p.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [hpl']
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hp_cat : (p.concat hwf.2).IsPath :=
      isPath_concat_of_ne_penultimate hp hwf.2 hwf.1 hlt1
    have hlt2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [SimpleGraph.Walk.length_concat, hpl']
      exact_mod_cast (by omega : 2 * (k + 1) < 2 * k + 3)
    have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlt2
    rw [SimpleGraph.Walk.length_concat, hpl'] at hed
    exact mem_mooreSphere.mpr (by exact_mod_cast hed)
  have hdisj : (mooreSphere G u k : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨hp₁, hpl₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    have hpl₁' : p₁.length = k := hpl₁
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨hp₂, hpl₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hpl₂' : p₂.length = k := hpl₂
    have hlt1 : (2 * p₁.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₁']; exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hlt2 : (2 * p₂.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₂']; exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hc₁ : (p₁.concat hw₁.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₁ hw₁.2 hw₁.1 hlt1
    have hc₂ : (p₂.concat hw₂.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₂ hw₂.2 hw₂.1 hlt2
    have hsum :
        ((p₁.concat hw₁.2).length + (p₂.concat hw₂.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat, hpl₁', hpl₂']
      exact_mod_cast (by omega : (k + 1) + (k + 1) < 2 * k + 3)
    have heq := eq_of_isPath_of_length_add_lt_egirth hc₁ hc₂ hsum
    have hpen := congrArg SimpleGraph.Walk.penultimate heq
    rw [SimpleGraph.Walk.penultimate_concat, SimpleGraph.Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ v ∈ mooreSphere G u k, d - 1 ≤ #(fwd v) := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hne0 : ¬ p.Nil := fun hn ↦ by
      have hz := SimpleGraph.Walk.Nil.length_eq_zero hn
      omega
    have hadj_pen : G.Adj p.penultimate v := p.adj_penultimate hne0
    have hmem_pen : p.penultimate ∈ G.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset G v p.penultimate).mpr hadj_pen.symm
    rw [Finset.card_erase_of_mem hmem_pen, SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd v) 1
  calc (d - 1) * #(mooreSphere G u k)
    _ = ∑ v ∈ mooreSphere G u k, (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ mooreSphere G u k, #(fwd v) := Finset.sum_le_sum hcard_fwd
    _ = #((mooreSphere G u k).biUnion fwd) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(mooreSphere G u (k + 1)) := Finset.card_le_card hfwd_sub

private lemma card_mooreSphere_ge_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k) (hd : ∀ v : V, d ≤ G.degree v)
    (hg : (2 * k + 1 : ℕ∞) ≤ G.egirth) :
    d * (d - 1) ^ (k - 1) ≤ #(mooreSphere G u k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, card_mooreSphere_one]
    exact hd u
  | succ n ih =>
    have hg_prev : (2 * (n + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hg_step : (2 * (n + 1) + 3 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 3 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hprev := ih (Nat.succ_pos n) hg_prev
    have hstep := card_mooreSphere_succ_ge (u := u) (Nat.succ_pos n) hd hg_step
    calc d * (d - 1) ^ (n + 1)
      _ = (d - 1) * (d * (d - 1) ^ n) := by rw [pow_succ']; ring
      _ ≤ (d - 1) * #(mooreSphere G u (n + 1)) := Nat.mul_le_mul_left (d - 1) hprev
      _ ≤ #(mooreSphere G u (n + 1 + 1)) := hstep

private lemma card_digonBall_ge_mooreBoundOdd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {r t : ℕ} (hd : ∀ v : V, r ≤ G.degree v)
    (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    SimpleGraph.mooreBoundOdd r t ≤
      (by classical exact (Finset.univ.filter fun v : V ↦ G.edist u v ≤ (t : ℕ∞)).card) := by
  classical
  let ball : Finset V := (Finset.range (t + 1)).biUnion (mooreSphere G u)
  have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint (mooreSphere G u) :=
    fun i _ j _ hij ↦ disjoint_mooreSphere u hij
  have hsub : ball ⊆ Finset.univ.filter fun v : V ↦ G.edist u v ≤ (t : ℕ∞) := by
    intro v hv
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.mp hv
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    rw [mem_mooreSphere.mp hvk]
    exact Nat.cast_le.mpr hkt
  have hball_eq : #ball = 1 + ∑ k ∈ Finset.range t, #(mooreSphere G u (k + 1)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', card_mooreSphere_zero, add_comm]
  have hsum_le : r * ∑ k ∈ Finset.range t, (r - 1) ^ k ≤
      ∑ k ∈ Finset.range t, #(mooreSphere G u (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    have hgk : (2 * (k + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * t + 1)) hg
    simpa using card_mooreSphere_ge_of_pos (u := u) (Nat.succ_pos k) hd hgk
  have hle_card : #ball ≤ (Finset.univ.filter fun v : V ↦ G.edist u v ≤ (t : ℕ∞)).card :=
    Finset.card_le_card hsub
  rw [SimpleGraph.mooreBoundOdd_def]
  omega

end MooreBalls

/-! ### 2. Directed Path Construction and Ball Disjointness -/

section DirectedDisjointness

private def castTarget {V : Type*} {Q : V → V → Type*} {u w₁ w₂ : V} (h : w₁ = w₂)
    (p : ArrowWalk Q u w₁) : ArrowWalk Q u w₂ :=
  h ▸ p

private lemma length_castTarget {V : Type*} {Q : V → V → Type*} {u w₁ w₂ : V} (h : w₁ = w₂)
    (p : ArrowWalk Q u w₁) : (castTarget h p).length = p.length := by
  subst h; rfl

private lemma arrows_castTarget {V : Type*} {Q : V → V → Type*} {u w₁ w₂ : V} (h : w₁ = w₂)
    (p : ArrowWalk Q u w₁) : (castTarget h p).arrows = p.arrows := by
  subst h; rfl

private def arcWalk {V : Type*} {X : MixedGraph V} (v : ℕ → V)
    (hv : ∀ k : ℕ, X.arc (v k) (v (k + 1))) (i : ℕ) :
    ∀ d : ℕ, ArrowWalk X.toDigraph.AdjHom (v i) (v (i + d))
  | 0 => ArrowWalk.nil (v i)
  | d + 1 => (arcWalk v hv i d).cons ⟨(X.toDigraph_adj _ _).mpr (.inr (hv (i + d)))⟩

private lemma length_arcWalk {V : Type*} {X : MixedGraph V} (v : ℕ → V)
    (hv : ∀ k : ℕ, X.arc (v k) (v (k + 1))) (i d : ℕ) :
    (arcWalk v hv i d).length = d := by
  induction d with
  | zero => rfl
  | succ m ih =>
    change (arcWalk v hv i m).length + 1 = m + 1
    rw [ih]

private lemma arc_of_mem_arrows_arcWalk {V : Type*} {X : MixedGraph V} (v : ℕ → V)
    (hv : ∀ k : ℕ, X.arc (v k) (v (k + 1))) (i d : ℕ)
    {a : Σ x y, X.toDigraph.AdjHom x y} (ha : a ∈ (arcWalk v hv i d).arrows) :
    X.arc a.1 a.2.1 := by
  induction d with
  | zero => simp [arcWalk, ArrowWalk.arrows_nil] at ha
  | succ m ih =>
    rw [arcWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih ha
    · exact hv (i + m)

private lemma map_sym2_arrows_digonWalk {V : Type*} {X : MixedGraph V} {a b : V}
    (w : X.digon.Walk a b) :
    (MixedGraph.digonWalkToMixedWalk w).arrows.map (fun e ↦ s(e.1, e.2.1)) = w.edges := by
  induction w with
  | nil => simp only [MixedGraph.digonWalkToMixedWalk_nil, ArrowWalk.arrows_nil, List.map_nil,
      SimpleGraph.Walk.edges_nil]
  | cons hadj q ih =>
    rw [MixedGraph.digonWalkToMixedWalk_cons, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.map_append, List.map_singleton,
      List.singleton_append, ih, SimpleGraph.Walk.edges_cons]

private lemma adj_of_mem_arrows_digonWalk {V : Type*} {X : MixedGraph V} {a b : V}
    (w : X.digon.Walk a b) {e : Σ x y, X.toDigraph.AdjHom x y}
    (he : e ∈ (MixedGraph.digonWalkToMixedWalk w).arrows) : X.digon.Adj e.1 e.2.1 := by
  induction w with
  | nil => simp only [MixedGraph.digonWalkToMixedWalk_nil, ArrowWalk.arrows_nil,
      List.not_mem_nil] at he
  | cons hadj q ih =>
    rw [MixedGraph.digonWalkToMixedWalk_cons, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact hadj
    · exact ih he

private lemma arrowWalk_length_two_arrows {V : Type*} {Q : V → V → Type*} {v : V}
    (c : ArrowWalk Q v v) (hlen : c.length = 2) :
    ∃ (u : V) (e₁ : Q v u) (e₂ : Q u v),
      c.arrows = [⟨v, u, e₁⟩, ⟨u, v, e₂⟩] := by
  cases c with
  | nil => simp [ArrowWalk.length] at hlen
  | @cons u₁ _ p e₂ =>
    cases p with
    | nil => simp [ArrowWalk.length] at hlen
    | @cons u₂ _ q e₁ =>
      cases q with
      | nil =>
        refine ⟨u₁, e₁, e₂, ?_⟩
        simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
      | cons _ _ =>
        change _ + 1 + 1 + 1 = 2 at hlen
        omega

private lemma list_inj_of_map_nodup {α β : Type*} {l : List α} {f : α → β}
    (hn : (l.map f).Nodup) : ∀ ⦃x y : α⦄, x ∈ l → y ∈ l → f x = f y → x = y := by
  induction l with
  | nil => intro _ _ hx; simp at hx
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    intro x y hx hy hxy
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (hn.1 (hxy ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)).elim
    · exact (hn.1 (hxy.symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)).elim
    · exact ih hn.2 hx hy hxy

private lemma disjoint_digonBalls_along_arcPath {V : Type*} {X : MixedGraph V}
    (v : ℕ → V) (hv : ∀ k : ℕ, X.arc (v k) (v (k + 1))) {g : ℕ}
    (hg : (g : ℕ∞) ≤ X.mixedEgirth) {i j : ℕ} (hij : i < j) (hjg : j < g) (w : V)
    (hiw : X.digon.edist (v i) w ≤ ((min i (g - 1 - i) : ℕ) : ℕ∞))
    (hjw : X.digon.edist (v j) w ≤ ((min j (g - 1 - j) : ℕ) : ℕ∞)) : False := by
  classical
  have hne_top_j : X.digon.edist (v j) w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hjw
  have hne_top_i : X.digon.edist w (v i) ≠ ⊤ := by
    rw [SimpleGraph.edist_comm]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hiw
  obtain ⟨q₁, hq₁⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top_j
  obtain ⟨q₂, hq₂⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top_i
  have hlen₁ : q₁.length ≤ min j (g - 1 - j) := Nat.cast_le.mp (hq₁ ▸ hjw)
  have hlen₂ : q₂.length ≤ min i (g - 1 - i) := by
    have hle : (q₂.length : ℕ∞) ≤ ((min i (g - 1 - i) : ℕ) : ℕ∞) := by
      rw [hq₂, SimpleGraph.edist_comm]
      exact hiw
    exact Nat.cast_le.mp hle
  let q := (q₁.append q₂).toPath
  have hq_len : q.1.length ≤ min j (g - 1 - j) + min i (g - 1 - i) := by
    calc q.1.length = (q₁.append q₂).bypass.length := rfl
      _ ≤ (q₁.append q₂).length := SimpleGraph.Walk.length_bypass_le_length _
      _ = q₁.length + q₂.length := SimpleGraph.Walk.length_append _ _
      _ ≤ min j (g - 1 - j) + min i (g - 1 - i) := Nat.add_le_add hlen₁ hlen₂
  have hji : v (i + (j - i)) = v j := congrArg v (by omega)
  let pArc := castTarget hji (arcWalk v hv i (j - i))
  let W : ArrowWalk X.toDigraph.AdjHom (v i) (v i) :=
    pArc.comp (MixedGraph.digonWalkToMixedWalk q.1)
  have hW_len : W.length = (j - i) + q.1.length := by
    have hcomp : W.length = pArc.length + (MixedGraph.digonWalkToMixedWalk q.1).length :=
      @Quiver.Path.length_comp V ⟨X.toDigraph.AdjHom⟩ _ _ pArc _ _
    rw [hcomp, length_castTarget, length_arcWalk, MixedGraph.length_digonWalkToMixedWalk]
  have hW_pos : 0 < W.length := by omega
  have hW_lt : W.length < g := by
    have hmin_i : min i (g - 1 - i) ≤ i := min_le_left _ _
    have hmin_j : min j (g - 1 - j) ≤ g - 1 - j := min_le_right _ _
    omega
  obtain ⟨c, hc, hsub⟩ := W.exists_isCycle_arrows_subset hW_pos
  have hc_len : c.length ≤ W.length := by
    rw [← ArrowWalk.length_arrows c, ← ArrowWalk.length_arrows W]
    exact (hc.nodup_arrows.subperm hsub).length_le
  have hc3 : 3 ≤ c.length := by
    have hc2 := X.isLoopless_toDigraph.two_le_length_of_isCycle hc
    by_contra hlt3
    have hc_eq2 : c.length = 2 := by omega
    obtain ⟨u, e₁, e₂, har⟩ := arrowWalk_length_two_arrows c hc_eq2
    let a₁ : Σ x y, X.toDigraph.AdjHom x y := ⟨v i, u, e₁⟩
    let a₂ : Σ x y, X.toDigraph.AdjHom x y := ⟨u, v i, e₂⟩
    have ha₁ : a₁ ∈ W.arrows := hsub (by rw [har]; simp [a₁])
    have ha₂ : a₂ ∈ W.arrows := hsub (by rw [har]; simp [a₂])
    have hW_ar : W.arrows = pArc.arrows ++ (MixedGraph.digonWalkToMixedWalk q.1).arrows :=
      ArrowWalk.arrows_comp _ _
    rw [hW_ar, List.mem_append, arrows_castTarget] at ha₁ ha₂
    rcases ha₁ with ha₁_arc | ha₁_dig <;> rcases ha₂ with ha₂_arc | ha₂_dig
    · exact X.arc_asymm (arc_of_mem_arrows_arcWalk v hv i (j - i) ha₁_arc)
        (arc_of_mem_arrows_arcWalk v hv i (j - i) ha₂_arc)
    · exact X.disjoint_digon_arc_symm (adj_of_mem_arrows_digonWalk q.1 ha₂_dig)
        (arc_of_mem_arrows_arcWalk v hv i (j - i) ha₁_arc)
    · exact X.disjoint_digon_arc_symm (adj_of_mem_arrows_digonWalk q.1 ha₁_dig)
        (arc_of_mem_arrows_arcWalk v hv i (j - i) ha₂_arc)
    · have hnodup :
          ((MixedGraph.digonWalkToMixedWalk q.1).arrows.map fun a ↦ s(a.1, a.2.1)).Nodup := by
        rw [map_sym2_arrows_digonWalk]
        exact q.2.edges_nodup
      have haeq := list_inj_of_map_nodup hnodup ha₁_dig ha₂_dig
        (Sym2.eq_swap : s(v i, u) = s(u, v i))
      have hvu : v i = u := congrArg Sigma.fst haeq
      have hloop : X.toDigraph.Adj (v i) (v i) := hvu ▸ e₁.down
      exact X.isLoopless_toDigraph (v i) hloop
  have hmc : X.IsMixedCycle c :=
    MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length.mpr ⟨hc, hc3⟩
  have hge : (g : ℕ∞) ≤ c.length := hg.trans hmc.mixedEgirth_le_length
  have hgeN : g ≤ c.length := Nat.cast_le.mp hge
  omega

end DirectedDisjointness

/-! ### 3. Theorem 1 (The AHM Lower Bound) -/

section AHMTheorem

/-- **AHM bound on any `(r, 1)`-regular mixed graph**: every finite nonempty mixed graph `X`
satisfying `IsRegularParams X r 1` and `(g : ℕ∞) ≤ X.mixedEgirth` has order at least
`ahmBound r g`. -/
theorem ahm_bound_of_mixedGraph {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r g : ℕ}
    (hreg : IsRegularParams X r 1) (hg : (g : ℕ∞) ≤ X.mixedEgirth) :
    ahmBound r g ≤ Fintype.card V := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [ahmBound_def]
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
  rcases isRegularParams_iff.mp hreg with ⟨⟨v₀⟩, hdeg, hout, _⟩
  have hex_arc : ∀ u : V, ∃ w : V, X.arc u w := fun u ↦ by
    have hpos : 0 < (Finset.univ.filter (X.arc u)).card := by
      rw [← MixedGraph.outArcDegree_def, hout u]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let nextArc : V → V := fun u ↦ Classical.choose (hex_arc u)
  let v : ℕ → V := Nat.rec v₀ fun _ cur ↦ nextArc cur
  have hv : ∀ k : ℕ, X.arc (v k) (v (k + 1)) := fun k ↦ Classical.choose_spec (hex_arc (v k))
  classical
  let ball : ℕ → Finset V := fun i ↦
    Finset.univ.filter fun w : V ↦ X.digon.edist (v i) w ≤ ((min i (g - 1 - i) : ℕ) : ℕ∞)
  have hdisj : (Finset.range g : Set ℕ).PairwiseDisjoint ball := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hiw hjw
    have hig : i < g := Finset.mem_range.mp hi
    have hjg : j < g := Finset.mem_range.mp hj
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hiw hjw
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact disjoint_digonBalls_along_arcPath v hv hg hlt hjg w hiw hjw
    · exact disjoint_digonBalls_along_arcPath v hv hg hlt hig w hjw hiw
  have hball_ge : ∀ i ∈ Finset.range g,
      SimpleGraph.mooreBoundOdd r (min i (g - 1 - i)) ≤ #(ball i) := by
    intro i hi
    have hig : i < g := Finset.mem_range.mp hi
    have h2 : 2 * min i (g - 1 - i) + 1 ≤ g := by omega
    have hdig_eg : ((2 * min i (g - 1 - i) + 1 : ℕ) : ℕ∞) ≤ X.digon.egirth :=
      (Nat.cast_le.mpr h2).trans (hg.trans X.mixedEgirth_le_digon_egirth)
    simpa [ball] using card_digonBall_ge_mooreBoundOdd X.digon (v i)
      (fun u ↦ (hdeg u).ge) (by simpa using hdig_eg)
  calc ahmBound r g
      = ∑ i ∈ Finset.range g, SimpleGraph.mooreBoundOdd r (min i (g - 1 - i)) := rfl
    _ ≤ ∑ i ∈ Finset.range g, #(ball i) := Finset.sum_le_sum hball_ge
    _ = #((Finset.range g).biUnion ball) := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- **AHM bound on any general `(r, 1)`-regular mixed graph**: every finite nonempty
`GeneralMixedGraph V` satisfying `IsGenRegularParams G r 1` and `(g : ℕ∞) ≤ G.mixedEgirth` has
order at least `ahmBound r g` (including `g = 0, 1, 2`). -/
theorem ahm_bound_of_generalMixedGraph {V : Type*} [Fintype V] (G : GeneralMixedGraph V)
    {r g : ℕ} (hreg : IsGenRegularParams G r 1) (hg : (g : ℕ∞) ≤ G.mixedEgirth) :
    ahmBound r g ≤ Fintype.card V := by
  rcases isGenRegularParams_iff.mp hreg with ⟨hne, _, hout, _⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [ahmBound_def]
  · by_cases hg1 : g = 1
    · subst hg1
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
      rw [ahmBound_def, Finset.sum_range_one]
      simp
      omega
    · by_cases hg2 : g = 2
      · subst hg2
        have h2 := GeneralMixedGraph.two_le_card_of_one_out_two_egirth hout hg
        rw [ahmBound_def, Finset.sum_range_succ, Finset.sum_range_one]
        simpa using h2
      · have hg3 : 3 ≤ g := by omega
        have heg3 : (3 : ℕ∞) ≤ G.mixedEgirth := le_trans (Nat.cast_le.mpr hg3) hg
        let X := GeneralMixedGraph.toMixedGraph heg3
        classical
        have hof : GeneralMixedGraph.ofMixedGraph X = G :=
          GeneralMixedGraph.ofMixedGraph_toMixedGraph hout heg3
        have hG_mix : G.IsMixedRegular 1 r := (isGenRegularParams_iff_isMixedRegular.mp hreg).2
        have hX_mix : X.IsMixedRegular 1 r :=
          (GeneralMixedGraph.isMixedRegular_ofMixedGraph_iff X 1 r).mp (hof ▸ hG_mix)
        have hX_reg : IsRegularParams X r 1 :=
          isRegularParams_iff_isMixedRegular.mpr ⟨hne, hX_mix⟩
        have hX_eg : (g : ℕ∞) ≤ X.mixedEgirth := by
          rwa [← GeneralMixedGraph.mixedEgirth_ofMixedGraph X, hof]
        exact ahm_bound_of_mixedGraph X hX_reg hX_eg

/-- Order-level AHM lower bound: any order `n` admitting a general `(r, 1, g)`-graph satisfies
`ahmBound r g ≤ n`. -/
theorem ahm_bound_of_existsRZGOrder {r g n : ℕ} (h : ExistsRZGOrder r 1 g n) :
    ahmBound r g ≤ n := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [ahmBound_def]
  · obtain ⟨hpos, G, hG⟩ := GeneralMixedGraph.existsMixedRegularGirthOfOrder_iff.mp h
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    obtain ⟨hG_reg, hG_mg⟩ := GeneralMixedGraph.isMixedRegularOfGirth_iff.mp hG
    have hreg : IsGenRegularParams G r 1 :=
      isGenRegularParams_iff_isMixedRegular.mpr ⟨this, hG_reg⟩
    have heg : G.mixedEgirth = g :=
      (GeneralMixedGraph.mixedGirth_eq_iff_mixedEgirth_eq hg0).mp hG_mg
    simpa only [Fintype.card_fin] using ahm_bound_of_generalMixedGraph G hreg (by rw [heg])

/-- **Theorem 1 (The AHM Bound)**: for all `r g : ℕ`, the minimum order `mixedCageOrder r 1 g`
of a general `(r, 1, g)`-graph is at least $\sum_{i=0}^{g-1} n(r, \min(i, g - i - 1))$. -/
theorem ahm_bound (r g : ℕ) : ahmBound r g ≤ mixedCageOrder r 1 g := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [ahmBound_def]
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    exact (GeneralMixedGraph.le_mixedCageOrder_iff (exists_isRZG_one r g hg1)).mpr
      fun _ h ↦ ahm_bound_of_existsRZGOrder h

/-- Simple-graph specialization of Theorem 1 on `PaperLib`'s `MixedGraph.mixedCageOrder` for
`3 ≤ g`. -/
theorem ahm_bound_simple (r g : ℕ) (hg : 3 ≤ g) :
    ahmBound r g ≤ MixedGraph.mixedCageOrder 1 r g := by
  rw [← mixedCageOrder_one_eq_simple hg]
  exact ahm_bound r g

end AHMTheorem

end Papers.arxiv_2206_07153
