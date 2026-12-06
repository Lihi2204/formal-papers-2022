module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249v1, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Papers.arxiv_2210_15249.Preliminaries

import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distance-Partition and Distance-Regular Stability Criteria

This module formalizes Surowski's updated distance-$2$/$3$ stability criterion without
vertex-transitivity and its distance-regular corollary from Section 3 of Ademir Hujdurović and
Đorđe Mitrović, *Some conditions implying stability of graphs* (`arXiv:2210.15249v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_15249.isStable_of_everyEdgeInTriangle_of_dist_two_three`,
  `Papers.arxiv_2210_15249.cycleGraph_eight_lexProd_completeGraph_fin_two_surowski_witness`:
  Surowski's updated sufficient condition for stability via triangles and distance-$2$/$3$ forward
  neighbors, together with a concrete diameter-$4$ witness on $C_8 \wr K_2$.
* `Papers.arxiv_2210_15249.isStable_of_isDistanceRegular`,
  `Papers.arxiv_2210_15249.johnsonGraph_fin_eight_four_distanceRegular_witness`: stability of
  distance-regular graphs of diameter $d \ge 4$ with $b_0 > b_1 + 1$ and $b_2, b_3 \ge 1$,
  certified non-vacuous on the Johnson graph $J(8, 4)$ (`johnsonGraph (Fin 8) 4`).

## Source correspondence

* `StabilityConditions2.tex`:
  * Proposition 3.2 (lines 268–314):
    `isStable_of_everyEdgeInTriangle_of_dist_two_three`,
    `cycleGraph_eight_lexProd_completeGraph_fin_two_surowski_witness`.
  * Corollary 3.3 (lines 320–325):
    `isStable_of_isDistanceRegular`, `johnsonGraph_fin_eight_four_distanceRegular_witness`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_15249

/-! ### 1. Surowski's Updated Stability Criterion -/

section SurowskiUpdated

variable {V : Type*} {X : SimpleGraph V}

private lemma bdc_walk_parity {x y : V ⊕ V} (p : X.bipartiteDoubleCover.Walk x y) :
    (x.isLeft = y.isLeft ↔ Even p.length) ∧
      ∃ r : X.Walk (Sum.elim id id x) (Sum.elim id id y), r.length = p.length := by
  induction p with
  | nil => exact ⟨by simp, Walk.nil, rfl⟩
  | @cons a b c hadj q ih =>
    have hstep : a.isLeft ≠ b.isLeft ∧ X.Adj (Sum.elim id id a) (Sum.elim id id b) := by
      rcases a with u | u <;> rcases b with v | v <;> simp_all
    obtain ⟨r, hr⟩ := ih.2
    refine ⟨?_, Walk.cons hstep.2 r, by rw [Walk.length_cons, Walk.length_cons, hr]⟩
    rw [Walk.length_cons, Nat.even_add_one, ← ih.1]
    cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;> simp_all

private lemma lift_even_walk_inl {a b : V} :
    ∀ {k : ℕ} (r : X.Walk a b), r.length = 2 * k →
      ∃ p : X.bipartiteDoubleCover.Walk (.inl a) (.inl b), p.length = 2 * k
  | 0, .nil, _ => ⟨.nil, rfl⟩
  | 0, .cons _ _, hlen => by simp at hlen
  | _ + 1, .nil, hlen => by simp at hlen
  | _ + 1, .cons _ .nil, hlen => by simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
  | k + 1, .cons h1 (.cons h2 r'), hlen => by
    have hlen' : r'.length = 2 * k := by simp only [Walk.length_cons] at hlen; omega
    obtain ⟨p', hp'⟩ := lift_even_walk_inl r' hlen'
    have e1 : X.bipartiteDoubleCover.Adj (.inl _) (.inr _) := h1
    have e2 : X.bipartiteDoubleCover.Adj (.inr _) (.inl _) := h2
    exact ⟨Walk.cons e1 (Walk.cons e2 p'), by rw [Walk.length_cons, Walk.length_cons, hp']; omega⟩

private lemma dist_le_bdc_dist (hBX : X.bipartiteDoubleCover.Connected) (x y : V ⊕ V) :
    X.dist (Sum.elim id id x) (Sum.elim id id y) ≤ X.bipartiteDoubleCover.dist x y := by
  obtain ⟨p, hp⟩ := hBX.exists_walk_length_eq_dist x y
  obtain ⟨r, hr⟩ := (bdc_walk_parity p).2
  exact (X.dist_le r).trans_eq (hr.trans hp)

private lemma bdc_dist_even_iff (hBX : X.bipartiteDoubleCover.Connected) (x y : V ⊕ V) :
    Even (X.bipartiteDoubleCover.dist x y) ↔ x.isLeft = y.isLeft := by
  obtain ⟨p, hp⟩ := hBX.exists_walk_length_eq_dist x y
  rw [← hp]
  exact (bdc_walk_parity p).1.symm

private lemma bdc_dist_inl_inl_of_adj (hBX : X.bipartiteDoubleCover.Connected)
    (htri : EveryEdgeInTriangle X) {x y : V} (hxy : X.Adj x y) :
    X.bipartiteDoubleCover.dist (.inl x) (.inl y) = 2 := by
  obtain ⟨w, hxw, hwy⟩ := htri hxy
  have h1 : X.bipartiteDoubleCover.Adj (.inl x) (.inr w) := hxw
  have h2 : X.bipartiteDoubleCover.Adj (.inr w) (.inl y) := hwy.symm
  have hle : X.bipartiteDoubleCover.dist (.inl x) (.inl y) ≤ 2 :=
    X.bipartiteDoubleCover.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hge1 : 1 ≤ X.bipartiteDoubleCover.dist (.inl x) (.inl y) := by
    have hx_dist : X.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
    have h := dist_le_bdc_dist hBX (.inl x) (.inl y)
    change X.dist x y ≤ X.bipartiteDoubleCover.dist (.inl x) (.inl y) at h
    omega
  obtain ⟨k, hk⟩ := (bdc_dist_even_iff hBX (.inl x) (.inl y)).mpr rfl
  omega

private lemma bdc_dist_inl_inr_self [Nontrivial V] (hconn : X.Connected)
    (hBX : X.bipartiteDoubleCover.Connected) (htri : EveryEdgeInTriangle X) (x : V) :
    X.bipartiteDoubleCover.dist (.inl x) (.inr x) = 3 := by
  obtain ⟨u, hxu⟩ := hconn.neighborSet_nonempty x
  obtain ⟨w, hxw, hwu⟩ := htri hxu
  have h1 : X.bipartiteDoubleCover.Adj (.inl x) (.inr u) := hxu
  have h2 : X.bipartiteDoubleCover.Adj (.inr u) (.inl w) := hwu
  have h3 : X.bipartiteDoubleCover.Adj (.inl w) (.inr x) := hxw.symm
  have hle : X.bipartiteDoubleCover.dist (.inl x) (.inr x) ≤ 3 :=
    X.bipartiteDoubleCover.dist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
  have hne_ev : ¬ Even (X.bipartiteDoubleCover.dist (.inl x) (.inr x)) := by
    rw [bdc_dist_even_iff hBX]; simp
  have hne1 : X.bipartiteDoubleCover.dist (.inl x) (.inr x) ≠ 1 := fun h1' ↦ by
    have hadj : X.bipartiteDoubleCover.Adj (.inl x) (.inr x) :=
      (X.bipartiteDoubleCover.dist_eq_one_iff_adj).mp h1'
    exact X.irrefl hadj
  rcases Nat.even_or_odd (X.bipartiteDoubleCover.dist (.inl x) (.inr x)) with hev | ⟨k, hk⟩
  · exact (hne_ev hev).elim
  · omega

private lemma bdc_no_dist_four_neighbor_inl_inr_self (hBX : X.bipartiteDoubleCover.Connected)
    (htri : EveryEdgeInTriangle X) (x : V) (s : V ⊕ V)
    (hs : X.bipartiteDoubleCover.Adj (.inr x) s) :
    X.bipartiteDoubleCover.dist (.inl x) s ≠ 4 := by
  rcases s with u | u
  · have hxu : X.Adj x u := hs
    rw [bdc_dist_inl_inl_of_adj hBX htri hxu]; decide
  · simp at hs

private lemma bdc_dist_inl_inl_eq_four_of_dist_four (hconn : X.Connected)
    (hBX : X.bipartiteDoubleCover.Connected) {x z : V} (hxz : X.dist x z = 4) :
    X.bipartiteDoubleCover.dist (.inl x) (.inl z) = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist x z
    obtain ⟨p, hp⟩ := lift_even_walk_inl (k := 2) r (hr.trans hxz)
    exact (X.bipartiteDoubleCover.dist_le p).trans_eq hp
  · have hge := dist_le_bdc_dist hBX (.inl x) (.inl z)
    change X.dist x z ≤ X.bipartiteDoubleCover.dist (.inl x) (.inl z) at hge
    omega

private lemma bdc_dist_inl_inl_eq_four_of_dist_three (hconn : X.Connected)
    (hBX : X.bipartiteDoubleCover.Connected) (htri : EveryEdgeInTriangle X) {x z : V}
    (hxz : X.dist x z = 3) :
    X.bipartiteDoubleCover.dist (.inl x) (.inl z) = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist x z
    rw [hxz] at hr
    cases r with
    | nil => simp at hr
    | @cons _ v₁ _ h1 r1 =>
      have hr1 : r1.length = 2 * 1 := by simp only [Walk.length_cons] at hr; omega
      obtain ⟨w, hxw, hwv1⟩ := htri h1
      obtain ⟨p1, hp1⟩ := lift_even_walk_inl r1 hr1
      have e1 : X.bipartiteDoubleCover.Adj (.inl x) (.inr w) := hxw
      have e2 : X.bipartiteDoubleCover.Adj (.inr w) (.inl v₁) := hwv1.symm
      exact (X.bipartiteDoubleCover.dist_le (Walk.cons e1 (Walk.cons e2 p1))).trans_eq
        (by rw [Walk.length_cons, Walk.length_cons, hp1])
  · have hge3 : 3 ≤ X.bipartiteDoubleCover.dist (.inl x) (.inl z) := by
      have h := dist_le_bdc_dist hBX (.inl x) (.inl z)
      change X.dist x z ≤ X.bipartiteDoubleCover.dist (.inl x) (.inl z) at h
      omega
    obtain ⟨k, hk⟩ := (bdc_dist_even_iff hBX (.inl x) (.inl z)).mpr rfl
    omega

private lemma bdc_eq_inr_of_dist_three_no_dist_four (hconn : X.Connected)
    (hBX : X.bipartiteDoubleCover.Connected) (htri : EveryEdgeInTriangle X)
    (hd2 : ∀ x y : V, X.dist x y = 2 → ∃ z : V, X.Adj y z ∧ X.dist x z = 3)
    (hd3 : ∀ x y : V, X.dist x y = 3 → ∃ z : V, X.Adj y z ∧ X.dist x z = 4)
    {y : V} {s : V ⊕ V} (hs3 : X.bipartiteDoubleCover.dist (.inl y) s = 3)
    (hno4 : ∀ t : V ⊕ V, X.bipartiteDoubleCover.Adj s t →
      X.bipartiteDoubleCover.dist (.inl y) t ≠ 4) : s = .inr y := by
  have hnot_ev : ¬ Even (X.bipartiteDoubleCover.dist (.inl y) s) := by rw [hs3]; decide
  rw [bdc_dist_even_iff hBX] at hnot_ev
  rcases s with u | u
  · simp at hnot_ev
  · have hle3 : X.dist y u ≤ 3 := by
      have h := dist_le_bdc_dist hBX (.inl y) (.inr u)
      change X.dist y u ≤ X.bipartiteDoubleCover.dist (.inl y) (.inr u) at h
      omega
    rcases (by omega : X.dist y u = 0 ∨ X.dist y u = 1 ∨ X.dist y u = 2 ∨ X.dist y u = 3) with
      hd | hd | hd | hd
    · exact congrArg Sum.inr (hconn.dist_eq_zero_iff.mp hd).symm
    · exfalso
      have hadj : X.bipartiteDoubleCover.Adj (.inl y) (.inr u) :=
        (X.dist_eq_one_iff_adj).mp hd
      have hd1 : X.bipartiteDoubleCover.dist (.inl y) (.inr u) = 1 :=
        (X.bipartiteDoubleCover.dist_eq_one_iff_adj).mpr hadj
      omega
    · exfalso
      obtain ⟨z, huz, hyz⟩ := hd2 y u hd
      exact hno4 (.inl z) huz (bdc_dist_inl_inl_eq_four_of_dist_three hconn hBX htri hyz)
    · exfalso
      obtain ⟨z, huz, hyz⟩ := hd3 y u hd
      exact hno4 (.inl z) huz (bdc_dist_inl_inl_eq_four_of_dist_four hconn hBX hyz)

/-- **Surowski's updated stability criterion**: if `X` is a nontrivial connected graph in which
every edge lies on a triangle, every vertex at distance `2` from `x` has a neighbor at distance `3`
from `x`, and every vertex at distance `3` from `x` has a neighbor at distance `4` from `x`, then
`X` is stable. -/
theorem isStable_of_everyEdgeInTriangle_of_dist_two_three [Nontrivial V] (hconn : X.Connected)
    (htri : EveryEdgeInTriangle X)
    (hd2 : ∀ x y : V, X.dist x y = 2 → ∃ z : V, X.Adj y z ∧ X.dist x z = 3)
    (hd3 : ∀ x y : V, X.dist x y = 3 → ∃ z : V, X.Adj y z ∧ X.dist x z = 4) :
    X.IsStable := by
  have hnb : ¬ X.IsBipartite := htri.not_isBipartite hconn
  have hBX : X.bipartiteDoubleCover.Connected :=
    (X.connected_bipartiteDoubleCover_iff).mpr ⟨hconn, hnb⟩
  rw [isStable_iff_forall_aut_fiber hconn hnb]
  intro α x
  obtain ⟨g₁, g₂, hpair, hdecomp⟩ := X.bipartiteDoubleCover_aut_decomp hconn hnb α
  let β := X.doubleCoverPairAut hpair
  have hβ_dist : ∀ a b : V ⊕ V,
      X.bipartiteDoubleCover.dist (β a) (β b) = X.bipartiteDoubleCover.dist a b :=
    fun a b ↦ by rw [SimpleGraph.dist, SimpleGraph.dist, β.edist_eq]
  have hs3 : X.bipartiteDoubleCover.dist (.inl (g₁ x)) (.inr (g₂ x)) = 3 := by
    change X.bipartiteDoubleCover.dist (β (.inl x)) (β (.inr x)) = 3
    rw [hβ_dist, bdc_dist_inl_inr_self hconn hBX htri x]
  have hno4 : ∀ t : V ⊕ V, X.bipartiteDoubleCover.Adj (.inr (g₂ x)) t →
      X.bipartiteDoubleCover.dist (.inl (g₁ x)) t ≠ 4 := fun t hadj ↦ by
    have hβ_inr : β (.inr x) = .inr (g₂ x) := rfl
    have hadj' : X.bipartiteDoubleCover.Adj (.inr x) (β.symm t) := by
      have h := β.symm.map_adj_iff.mpr hadj
      rwa [← hβ_inr, β.symm_apply_apply] at h
    have hd_eq : X.bipartiteDoubleCover.dist (.inl (g₁ x)) t =
        X.bipartiteDoubleCover.dist (.inl x) (β.symm t) := by
      conv_lhs => rw [show (Sum.inl (g₁ x) : V ⊕ V) = β (.inl x) from rfl,
        ← β.apply_symm_apply t, hβ_dist]
    rw [hd_eq]
    exact bdc_no_dist_four_neighbor_inl_inr_self hBX htri x (β.symm t) hadj'
  have hg_eq : g₂ x = g₁ x :=
    Sum.inr.inj (bdc_eq_inr_of_dist_three_no_dist_four hconn hBX htri hd2 hd3 hs3 hno4)
  refine ⟨g₁ x, ?_⟩
  rcases hdecomp with rfl | rfl
  · change ({Sum.inl (g₁ x), Sum.inr (g₂ x)} : Set (V ⊕ V)) = {.inl (g₁ x), .inr (g₁ x)}
    rw [hg_eq]
  · change ({Sum.inr (g₁ x), Sum.inl (g₂ x)} : Set (V ⊕ V)) = {.inl (g₁ x), .inr (g₁ x)}
    rw [hg_eq]
    exact Set.pair_comm _ _

private lemma cycleGraph_eight_step_two :
    ∀ i j : Fin 8, cycDist i j = 2 →
      ∃ k : Fin 8, (cycleGraph 8).Adj j k ∧ cycDist i k = 3 := by
  decide

private lemma cycleGraph_eight_step_three :
    ∀ i j : Fin 8, cycDist i j = 3 →
      ∃ k : Fin 8, (cycleGraph 8).Adj j k ∧ cycDist i k = 4 := by
  decide

private lemma cycDist_eight_le_four : ∀ i j : Fin 8, cycDist i j ≤ 4 := by
  decide

/-- Joint non-vacuity witness of diameter `4` for Surowski's updated criterion: the graph
`C_8 ≀ K_2` (`(cycleGraph 8).lexProd (completeGraph (Fin 2))`) is nontrivial and connected, has
diameter `4`, has every edge on a triangle, satisfies both distance-`2` and distance-`3` forward
neighbor hypotheses, and is stable. -/
theorem cycleGraph_eight_lexProd_completeGraph_fin_two_surowski_witness :
    let X := (cycleGraph 8).lexProd (completeGraph (Fin 2))
    Nontrivial (Fin 8 × Fin 2) ∧ X.Connected ∧ X.diam = 4 ∧ EveryEdgeInTriangle X ∧
      (∀ x y : Fin 8 × Fin 2, X.dist x y = 2 → ∃ z : Fin 8 × Fin 2, X.Adj y z ∧ X.dist x z = 3) ∧
      (∀ x y : Fin 8 × Fin 2, X.dist x y = 3 → ∃ z : Fin 8 × Fin 2, X.Adj y z ∧ X.dist x z = 4) ∧
      X.IsStable := by
  intro X
  have hconn_c : (cycleGraph 8).Connected := connected_cycleGraph_add_one
  have hconn : X.Connected := hconn_c.lexProd connected_top
  have hdiam_c : (cycleGraph 8).diam = 4 := by
    refine le_antisymm ?_ (four_le_diam_cycleGraph (by decide))
    rw [SimpleGraph.diam]
    have hed : (cycleGraph 8).ediam ≤ 4 := ediam_le_of_edist_le fun i j ↦ by
      rw [edist_cycleGraph_of_three_le (by decide)]
      exact Nat.cast_le.mpr (cycDist_eight_le_four i j)
    exact ENat.toNat_le_toNat hed (by decide)
  have hdiam : X.diam = 4 :=
    (diam_lexProd_of_two_le_diam hconn_c (by rw [hdiam_c]; decide) _).trans hdiam_c
  have htri : EveryEdgeInTriangle X := fun ⟨i₁, a₁⟩ ⟨i₂, _⟩ hadj ↦ by
    rcases lexProd_adj.mp hadj with hcyc | ⟨heq, _⟩
    · exact ⟨(i₁, 1 - a₁), Or.inr ⟨rfl, fin_two_adj_flip a₁⟩, Or.inl hcyc.symm⟩
    · subst heq
      have hc : (cycleGraph 8).Adj i₁ (i₁ + 1) := TauCeti.cycleGraph_adj_add_one (by decide) i₁
      exact ⟨(i₁ + 1, a₁), Or.inl hc, Or.inl hc⟩
  have hsame : ∀ x y : Fin 8 × Fin 2, x.1 = y.1 → X.dist x y ≤ 1 := fun ⟨i, a⟩ ⟨j, b⟩ hij ↦ by
    dsimp at hij; subst hij
    by_cases hab : a = b
    · subst hab; simp
    · rw [dist_lexProd_same_fst_of_adj (H := completeGraph (Fin 2)) hab]
  have hd2 : ∀ x y : Fin 8 × Fin 2, X.dist x y = 2 →
      ∃ z : Fin 8 × Fin 2, X.Adj y z ∧ X.dist x z = 3 := fun x y hxy ↦ by
    have hne : x.1 ≠ y.1 := fun heq ↦ by have := hsame x y heq; omega
    rw [dist_lexProd_of_ne_fst hne, dist_cycleGraph_of_three_le (by decide)] at hxy
    obtain ⟨k, hjk, hik⟩ := cycleGraph_eight_step_two x.1 y.1 hxy
    have hnek : x.1 ≠ k := fun heq ↦ by
      subst heq
      rw [← dist_cycleGraph_of_three_le (by decide), dist_self] at hik
      omega
    exact ⟨(k, 0), Or.inl hjk,
      by rw [dist_lexProd_of_ne_fst hnek, dist_cycleGraph_of_three_le (by decide), hik]⟩
  have hd3 : ∀ x y : Fin 8 × Fin 2, X.dist x y = 3 →
      ∃ z : Fin 8 × Fin 2, X.Adj y z ∧ X.dist x z = 4 := fun x y hxy ↦ by
    have hne : x.1 ≠ y.1 := fun heq ↦ by have := hsame x y heq; omega
    rw [dist_lexProd_of_ne_fst hne, dist_cycleGraph_of_three_le (by decide)] at hxy
    obtain ⟨k, hjk, hik⟩ := cycleGraph_eight_step_three x.1 y.1 hxy
    have hnek : x.1 ≠ k := fun heq ↦ by
      subst heq
      rw [← dist_cycleGraph_of_three_le (by decide), dist_self] at hik
      omega
    exact ⟨(k, 0), Or.inl hjk,
      by rw [dist_lexProd_of_ne_fst hnek, dist_cycleGraph_of_three_le (by decide), hik]⟩
  exact ⟨inferInstance, hconn, hdiam, htri, hd2, hd3,
    isStable_of_everyEdgeInTriangle_of_dist_two_three hconn htri hd2 hd3⟩

end SurowskiUpdated

/-! ### 2. Stability of Distance-Regular Graphs and the $J(8, 4)$ Witness -/

section DistanceRegularStability

/-- **Stability criterion for distance-regular graphs**: if `X` is a finite distance-regular graph
of valency `k` and diameter `d ≥ 4` with intersection array `arr` satisfying
`arr.bVal 1 + 1 < arr.bVal 0`, `1 ≤ arr.bVal 2`, and `1 ≤ arr.bVal 3`, then `X` is stable. -/
theorem isStable_of_isDistanceRegular {V : Type*} [Fintype V] {X : SimpleGraph V} {k d : ℕ}
    {arr : IntersectionArray d} (hX : X.IsDistanceRegular k d arr) (hd : 4 ≤ d)
    (hb0 : arr.bVal 1 + 1 < arr.bVal 0) (hb2 : 1 ≤ arr.bVal 2) (hb3 : 1 ≤ arr.bVal 3) :
    X.IsStable := by
  obtain ⟨u₀, v₀, huv₀⟩ := hX.connected.exists_dist_eq_of_le_diam (l := 4)
    (by rw [hX.diam_eq]; exact hd)
  have : Nontrivial V := ⟨u₀, v₀, fun heq ↦ by subst heq; simp at huv₀⟩
  have htri : EveryEdgeInTriangle X := fun x y hxy ↦ by
    have hdist1 : X.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
    have ha1_spec : X.neighborSphereCount x y 1 = arr.aVal k 1 := hX.aVal_spec hdist1
    have hc1 : arr.cVal 1 = 1 := hX.cVal_one (by omega)
    have hb0_eq : arr.bVal 0 = k := hX.bVal_zero
    have hsum := hX.bVal_add_cVal_add_aVal 1
    have ha1_pos : 0 < X.neighborSphereCount x y 1 := by omega
    rw [neighborSphereCount_def] at ha1_pos
    obtain ⟨w, hw_adj, hw_sph⟩ := Set.nonempty_of_ncard_ne_zero ha1_pos.ne'
    have hwx : X.Adj x w :=
      dist_eq_one_iff_adj.mp ((hX.connected.mem_distSphere_iff).mp hw_sph)
    exact ⟨w, hwx, hw_adj⟩
  have hstep : ∀ {l : ℕ}, 1 ≤ arr.bVal l →
      ∀ x y : V, X.dist x y = l → ∃ z : V, X.Adj y z ∧ X.dist x z = l + 1 := by
    intro l hbl x y hxy
    have hpos : 0 < X.neighborSphereCount x y (l + 1) := by rw [hX.bVal_spec hxy]; omega
    rw [neighborSphereCount_def] at hpos
    obtain ⟨z, hyz, hz_sph⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact ⟨z, hyz, (hX.connected.mem_distSphere_iff).mp hz_sph⟩
  exact isStable_of_everyEdgeInTriangle_of_dist_two_three hX.connected htri (hstep hb2) (hstep hb3)

private lemma neighborSphereCount_johnsonGraph_succ {V : Type*} [Fintype V] [DecidableEq V]
    {r l : ℕ} (hr : r ≤ Fintype.card V) {s t : {u : Finset V // u.card = r}}
    (hst : (johnsonGraph V r).dist s t = l) (hl : l < min r (Fintype.card V - r)) :
    (johnsonGraph V r).neighborSphereCount s t (l + 1) =
      (r - l) * (Fintype.card V - r - l) := by
  have hconn := connected_johnsonGraph hr
  rw [dist_johnsonGraph] at hst
  have hinter_le : (s.1 ∩ t.1).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  have hinter_card : (s.1 ∩ t.1).card = r - l := by omega
  have hunion_card : (s.1 ∪ t.1).card = r + l := by
    have h := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2, hinter_card] at h; omega
  have hcompl_card : ((s.1 ∪ t.1)ᶜ : Finset V).card = Fintype.card V - r - l := by
    rw [Finset.card_compl, hunion_card]; omega
  rw [neighborSphereCount_eq_card_neighborSphereFinset]
  let P : Finset (V × V) := (s.1 ∩ t.1) ×ˢ (s.1 ∪ t.1)ᶜ
  have hP_card : P.card = (r - l) * (Fintype.card V - r - l) := by
    rw [Finset.card_product, hinter_card, hcompl_card]
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun p hp ↦ ⟨insert p.2 (t.1.erase p.1), ?_⟩) ?_ ?_ ?_
  · simp only [P, Finset.mem_product, Finset.mem_inter, Finset.mem_compl, Finset.mem_union] at hp
    have hp2_not : p.2 ∉ t.1.erase p.1 := fun h ↦ hp.2 (Or.inr (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem hp2_not, Finset.card_erase_of_mem hp.1.2, t.2]
    omega
  · intro ⟨x, y⟩ hp
    simp only [P, Finset.mem_product, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
      not_or] at hp
    rw [hconn.mem_neighborSphereFinset_iff, johnsonGraph_adj, dist_johnsonGraph]
    have hinter_t : t.1 ∩ insert y (t.1.erase x) = t.1.erase x := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro ⟨hzt, rfl | ⟨hne, _⟩⟩; exacts [(hp.2.2 hzt).elim, ⟨hne, hzt⟩],
        fun ⟨hne, hzt⟩ ↦ ⟨hzt, Or.inr ⟨hne, hzt⟩⟩⟩
    have hinter_s : s.1 ∩ insert y (t.1.erase x) = (s.1 ∩ t.1).erase x := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro ⟨hzs, rfl | ⟨hne, hzt⟩⟩; exacts [(hp.2.1 hzs).elim, ⟨hne, hzs, hzt⟩],
        fun ⟨hne, hzs, hzt⟩ ↦ ⟨hzs, Or.inr ⟨hne, hzt⟩⟩⟩
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hinter_t, Finset.card_erase_add_one hp.1.2, t.2]
    · dsimp only
      rw [hinter_s, Finset.card_erase_of_mem (Finset.mem_inter.mpr hp.1), hinter_card]
      omega
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [P, Finset.mem_product, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
      not_or] at hp₁ hp₂
    have hset : insert y₁ (t.1.erase x₁) = insert y₂ (t.1.erase x₂) := congrArg Subtype.val heq
    have hy : y₁ = y₂ := by
      have hm : y₁ ∈ insert y₂ (t.1.erase x₂) := hset ▸ Finset.mem_insert_self y₁ _
      rcases Finset.mem_insert.mp hm with rfl | hmem
      · rfl
      · exact (hp₁.2.2 (Finset.mem_of_mem_erase hmem)).elim
    subst hy
    have hx : x₁ = x₂ := by
      by_contra hne
      have hx2_in : x₂ ∈ insert y₁ (t.1.erase x₁) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂.1.2⟩)
      rw [hset] at hx2_in
      rcases Finset.mem_insert.mp hx2_in with rfl | hmem
      · exact hp₁.2.2 hp₂.1.2
      · exact (Finset.mem_erase.mp hmem).1 rfl
    exact Prod.ext hx rfl
  · intro w hw
    rw [hconn.mem_neighborSphereFinset_iff, johnsonGraph_adj, dist_johnsonGraph] at hw
    obtain ⟨htw, hsw⟩ := hw
    have hs_inter_lt : (s.1 ∩ w.1).card < r := by omega
    have hsw_card : (s.1 ∩ w.1).card = r - (l + 1) := by omega
    have ht_diff_card : (t.1 \ w.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter t.1 w.1
      rw [t.2] at h; omega
    have hw_diff_card : (w.1 \ t.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter w.1 t.1
      rw [w.2, Finset.inter_comm] at h; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ht_diff_card
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hw_diff_card
    have hxt : x ∈ t.1 ∧ x ∉ w.1 := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
    have hyw : y ∈ w.1 ∧ y ∉ t.1 := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
    have hw_eq : w.1 = insert y (t.1.erase x) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hzw
        by_cases hzt : z ∈ t.1
        · exact Or.inr ⟨fun hzx ↦ hxt.2 (hzx ▸ hzw), hzt⟩
        · have hz_diff : z ∈ w.1 \ t.1 := Finset.mem_sdiff.mpr ⟨hzw, hzt⟩
          rw [hy, Finset.mem_singleton] at hz_diff; exact Or.inl hz_diff
      · rintro (rfl | ⟨hzx, hzt⟩)
        · exact hyw.1
        · by_contra hzw
          have hz_diff : z ∈ t.1 \ w.1 := Finset.mem_sdiff.mpr ⟨hzt, hzw⟩
          rw [hx, Finset.mem_singleton] at hz_diff; exact hzx hz_diff
    have hxs : x ∈ s.1 := by
      by_contra hnxs
      have hsub : s.1 ∩ t.1 ⊆ s.1 ∩ w.1 := fun z hz ↦ by
        obtain ⟨hzs, hzt⟩ := Finset.mem_inter.mp hz
        refine Finset.mem_inter.mpr ⟨hzs, ?_⟩
        rw [hw_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hzx ↦ hnxs (hzx ▸ hzs), hzt⟩)
      have hle := Finset.card_le_card hsub
      rw [hinter_card, hsw_card] at hle; omega
    have hys : y ∉ s.1 := fun hys ↦ by
      have hsub : insert y ((s.1 ∩ t.1).erase x) ⊆ s.1 ∩ w.1 := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hys, hyw.1⟩
        · obtain ⟨hzx, hzs_t⟩ := Finset.mem_erase.mp hz'
          obtain ⟨hzs, hzt⟩ := Finset.mem_inter.mp hzs_t
          refine Finset.mem_inter.mpr ⟨hzs, ?_⟩
          rw [hw_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzt⟩)
      have hy_not_erase : y ∉ (s.1 ∩ t.1).erase x :=
        fun h ↦ hyw.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hy_not_erase,
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxs, hxt.1⟩), hinter_card, hsw_card] at hle
      omega
    refine ⟨(x, y), ?_, Subtype.ext hw_eq.symm⟩
    simp only [P, Finset.mem_product, Finset.mem_inter, Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨⟨hxs, hxt.1⟩, hys, hyw.2⟩

/-- Joint intended-domain non-vacuity witness for the distance-regular stability criterion: the
Johnson graph `johnsonGraph (Fin 8) 4` ($J(8, 4)$ on $70$ vertices) is distance-regular of valency
`16` and diameter `4` with forward intersection numbers `b_0 = 16`, `b_1 = 9`, `b_2 = 4`, and
`b_3 = 1` satisfying `4 ≤ d`, `b_1 + 1 < b_0`, `1 ≤ b_2`, and `1 ≤ b_3`, and is therefore stable.
-/
theorem johnsonGraph_fin_eight_four_distanceRegular_witness :
    ∃ (k d : ℕ) (arr : IntersectionArray d),
      (johnsonGraph (Fin 8) 4).IsDistanceRegular k d arr ∧
        4 ≤ d ∧ arr.bVal 1 + 1 < arr.bVal 0 ∧ 1 ≤ arr.bVal 2 ∧ 1 ≤ arr.bVal 3 ∧
        (johnsonGraph (Fin 8) 4).IsStable := by
  have hr : 4 ≤ Fintype.card (Fin 8) := by decide
  obtain ⟨k, arr, hJ⟩ := exists_isDistanceRegular_johnsonGraph (V := Fin 8) (r := 4) hr
  have hd_eq : (johnsonGraph (Fin 8) 4).diam = 4 := by rw [diam_johnsonGraph hr]; decide
  have hval : ∀ l : ℕ, l < 4 → arr.bVal l = (4 - l) * (8 - 4 - l) := fun l hl ↦ by
    obtain ⟨s, t, hst⟩ := hJ.connected.exists_dist_eq_of_le_diam (l := l) (by omega)
    rw [← hJ.bVal_spec hst, neighborSphereCount_johnsonGraph_succ hr hst (by simp; omega)]
    rfl
  have hb0 : arr.bVal 0 = 16 := hval 0 (by decide)
  have hb1 : arr.bVal 1 = 9 := hval 1 (by decide)
  have hb2 : arr.bVal 2 = 4 := hval 2 (by decide)
  have hb3 : arr.bVal 3 = 1 := hval 3 (by decide)
  let arr4 : IntersectionArray 4 := arr.cast hd_eq
  have hJ4 : (johnsonGraph (Fin 8) 4).IsDistanceRegular k 4 arr4 := hJ.cast hd_eq
  have hb01 : arr4.bVal 1 + 1 < arr4.bVal 0 := by
    simp only [arr4, IntersectionArray.cast_bVal, hb0, hb1]; decide
  have hb2' : 1 ≤ arr4.bVal 2 := by
    simp only [arr4, IntersectionArray.cast_bVal, hb2]; decide
  have hb3' : 1 ≤ arr4.bVal 3 := by
    simp only [arr4, IntersectionArray.cast_bVal, hb3]; decide
  exact ⟨k, 4, arr4, hJ4, le_rfl, hb01, hb2', hb3',
    isStable_of_isDistanceRegular hJ4 le_rfl hb01 hb2' hb3'⟩

end DistanceRegularStability

end Papers.arxiv_2210_15249
