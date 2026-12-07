module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v2),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Conditional Edge-Switching Bound for Uniform Prescribed-Degree Graphs

This module establishes the one-step conditional 2-edge switching inequality on the uniform
prescribed-degree graph measure `SimpleGraph.uniformPrescribedDegreeMeasure`: for a prescribed edge
set `F : Set (Sym2 V)` of non-diagonal edges and a new non-diagonal edge `s(u, v) ∉ F`, a 2-edge
switching double-counting argument bounds the ratio of
`(SimpleGraph.uniformPrescribedDegreeMeasure r).real {G | insert s(u, v) F ⊆ G.edgeSet}` to
`(SimpleGraph.uniformPrescribedDegreeMeasure r).real {G | F ⊆ G.edgeSet}` in terms of the residual
vertex degrees `r u - edgeDegreeIn F u` and `r v - edgeDegreeIn F v`.

## Main declarations

- `Papers.arxiv_2210_15162.edgeDegreeIn`, `Papers.arxiv_2210_15162.edgeDegreeIn_def`,
  `Papers.arxiv_2210_15162.edgeDegreeIn_empty`: number of edges in a prescribed set
  `F : Set (Sym2 V)` incident to a vertex `u : V`.
- `Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_eq_card_div`: finite-cardinality
  formula for `(SimpleGraph.uniformPrescribedDegreeMeasure r).real S`.
- `Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_insert_edge_le`: one-step
  conditional 2-switching upper bound for inserting a non-diagonal edge `s(u, v) ∉ F`.

## Source correspondence

`arXiv:2210.15162v2`, Section 2 ("Results"):
- `\label{thm:one}` (one-step conditional edge-switching bound via residual half-edge counting):
  `edgeDegreeIn`, `uniformPrescribedDegreeMeasure_real_insert_edge_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15162

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

public section

/-! ### 1. Edge degree in a prescribed edge set and 2-switching helpers -/

/-- The number of vertices `w : V` forming an edge `s(u, w) ∈ F` with `u` in a prescribed edge set
`F : Set (Sym2 V)`. -/
noncomputable def edgeDegreeIn {V : Type*} (F : Set (Sym2 V)) (u : V) : ℕ :=
  {w : V | s(u, w) ∈ F}.ncard

/-- Definitional equality for `Papers.arxiv_2210_15162.edgeDegreeIn`. -/
theorem edgeDegreeIn_def {V : Type*} (F : Set (Sym2 V)) (u : V) :
    edgeDegreeIn F u = {w : V | s(u, w) ∈ F}.ncard := by rfl

@[simp, grind =]
theorem edgeDegreeIn_empty {V : Type*} (u : V) :
    edgeDegreeIn (∅ : Set (Sym2 V)) u = 0 := by
  simp [edgeDegreeIn_def]

private def switchGraph {V : Type*} (G : SimpleGraph V) (u v x y : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      ((G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨
        s(a, b) = s(u, x) ∨ s(a, b) = s(v, y))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap]
    rcases h.2 with ⟨hadj, h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨hadj.symm, h1, h2⟩
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def IsGoodSwitch {V : Type*} (G : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj u v ∧ G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ¬ G.Adj u x ∧ ¬ G.Adj v y

private instance instDecidableIsGoodSwitch {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v x y : V) :
    Decidable (IsGoodSwitch G u v x y) :=
  inferInstanceAs
    (Decidable
      (G.Adj u v ∧ G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ¬ G.Adj u x ∧ ¬ G.Adj v y))

private lemma switchGraph_swap_pair {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    switchGraph G v u y x = switchGraph G u v x y := by
  ext a b
  simp only [switchGraph, Sym2.eq_swap (a := v) (b := u), Sym2.eq_swap (a := y) (b := x)]
  tauto

private lemma switchGraph_swap_edges {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    switchGraph G x y u v = switchGraph G u v x y := by
  ext a b
  simp only [switchGraph, Sym2.eq_swap (a := x) (b := u), Sym2.eq_swap (a := y) (b := v)]
  tauto

private lemma isGoodSwitch_swap_pair {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : IsGoodSwitch G v u y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.2,
    h.2.2.2.2.2.2.1⟩

private lemma isGoodSwitch_swap_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : IsGoodSwitch G x y u v :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    fun h' ↦ h.2.2.2.2.2.2.1 h'.symm, fun h' ↦ h.2.2.2.2.2.2.2 h'.symm⟩

private lemma switchGraph_not_adj_uv {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : ¬ (switchGraph G u v x y).Adj u v := by
  obtain ⟨huv, _, hxu, hxv, hyu, _, _, _⟩ := h
  intro ⟨_, hdisj⟩
  rcases hdisj with ⟨_, hne, _⟩ | hux | hvy
  · exact hne rfl
  · rcases Sym2.eq_iff.mp hux with ⟨_, hvx⟩ | ⟨hux', _⟩
    · exact hxv hvx.symm
    · exact hxu hux'.symm
  · rcases Sym2.eq_iff.mp hvy with ⟨huv', _⟩ | ⟨huy, _⟩
    · exact huv.ne huv'
    · exact hyu huy.symm

private lemma switchGraph_adj_ux {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : (switchGraph G u v x y).Adj u x :=
  ⟨h.2.2.1.symm, Or.inr (Or.inl rfl)⟩

private lemma switchGraph_adj_vy {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : (switchGraph G u v x y).Adj v y :=
  ⟨h.2.2.2.2.2.1.symm, Or.inr (Or.inr rfl)⟩

private lemma switchGraph_edgeSet_subset {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}
    {u v x y : V} (hFG : F ⊆ G.edgeSet) (hnot : s(u, v) ∉ F) (hnxy : s(x, y) ∉ F) :
    F ⊆ (switchGraph G u v x y).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp (hFG he)
    exact (switchGraph G u v x y).mem_edgeSet.mpr
      ⟨hab.ne, Or.inl ⟨hab, fun h ↦ hnot (h ▸ he), fun h ↦ hnxy (h ▸ he)⟩⟩

private lemma switchGraph_involution {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) :
    switchGraph (switchGraph G u v x y) u x v y = G := by
  obtain ⟨huv, hxy, _, _, _, _, hnux, hnvy⟩ := h
  ext a b
  simp only [switchGraph]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨hG, _, _⟩ | hux' | hvy'⟩, hux, hvy⟩ | huv' | hxy'⟩
    · exact hG
    · exact absurd hux' hux
    · exact absurd hvy' hvy
    · rcases Sym2.eq_iff.mp huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    · rcases Sym2.eq_iff.mp hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro hab
    refine ⟨hab.ne, ?_⟩
    by_cases h1 : s(a, b) = s(u, v)
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : s(a, b) = s(x, y)
      · exact Or.inr (Or.inr h2)
      · have h3 : s(a, b) ≠ s(u, x) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnux hab
          · exact hnux hab.symm
        have h4 : s(a, b) ≠ s(v, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnvy hab
          · exact hnvy hab.symm
        exact Or.inl ⟨⟨hab.ne, Or.inl ⟨hab, h1, h2⟩⟩, h3, h4⟩

private lemma switchGraph_degree_fst {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V} (h : IsGoodSwitch G u v x y) :
    ((switchGraph G u v x y).neighborSet u).ncard = G.degree u := by
  classical
  obtain ⟨huv, _, hxu, _, hyu, _, hnux, _⟩ := h
  rw [SimpleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hnb : (switchGraph G u v x y).neighborFinset u =
      insert x ((G.neighborFinset u).erase v) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    simp only [switchGraph]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hGz, h1, _⟩ | hux | hvy⟩
      · exact Or.inr ⟨fun hzv ↦ h1 (hzv ▸ rfl), hGz⟩
      · rcases Sym2.eq_iff.mp hux with ⟨_, rfl⟩ | ⟨hux', _⟩ <;>
          [exact Or.inl rfl; exact (hxu hux'.symm).elim]
      · rcases Sym2.eq_iff.mp hvy with ⟨huv', _⟩ | ⟨huy, _⟩ <;>
          [exact (huv.ne huv').elim; exact (hyu huy.symm).elim]
    · rintro (rfl | ⟨hzv, hGz⟩)
      · exact ⟨hxu.symm, Or.inr (Or.inl rfl)⟩
      · refine ⟨hGz.ne, Or.inl ⟨hGz, fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
        · rcases Sym2.eq_iff.mp h1 with ⟨_, hzv'⟩ | ⟨huv', _⟩ <;>
            [exact hzv hzv'; exact huv.ne huv']
        · rcases Sym2.eq_iff.mp h2 with ⟨hux', _⟩ | ⟨huy', _⟩ <;>
            [exact hxu hux'.symm; exact hyu huy'.symm]
  have hvin : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hxnot : x ∉ (G.neighborFinset u).erase v := fun hx ↦
    hnux ((G.mem_neighborFinset u x).mp (Finset.mem_of_mem_erase hx))
  rw [hnb, Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem hvin]
  have hpos : 0 < #(G.neighborFinset u) := Finset.card_pos.mpr ⟨v, hvin⟩
  omega

private lemma switchGraph_preserves_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V} (h : IsGoodSwitch G u v x y) (w : V) :
    ((switchGraph G u v x y).neighborSet w).ncard = G.degree w := by
  classical
  by_cases hwu : w = u
  · subst hwu; exact switchGraph_degree_fst h
  · by_cases hwv : w = v
    · rw [hwv, ← switchGraph_swap_pair]; exact switchGraph_degree_fst (isGoodSwitch_swap_pair h)
    · by_cases hwx : w = x
      · rw [hwx, ← switchGraph_swap_edges]
        exact switchGraph_degree_fst (isGoodSwitch_swap_edges h)
      · by_cases hwy : w = y
        · rw [hwy, ← switchGraph_swap_edges, ← switchGraph_swap_pair]
          exact switchGraph_degree_fst (isGoodSwitch_swap_pair (isGoodSwitch_swap_edges h))
        · rw [SimpleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree,
            ← card_neighborFinset_eq_degree]
          congr 1; ext z
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          simp only [switchGraph]
          refine ⟨?_, fun hGz ↦ ⟨hGz.ne, Or.inl ⟨hGz, fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩⟩
          · rintro ⟨_, ⟨hGz, _, _⟩ | hux | hvy⟩
            · exact hGz
            · rcases Sym2.eq_iff.mp hux with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                [exact (hwu h1).elim; exact (hwx h1).elim]
            · rcases Sym2.eq_iff.mp hvy with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                [exact (hwv h1).elim; exact (hwy h1).elim]
          · rcases Sym2.eq_iff.mp h1 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact hwu he; exact hwv he]
          · rcases Sym2.eq_iff.mp h2 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact hwx he; exact hwy he]

private lemma card_oriented_swap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P] :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ P p.2)) =
      #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ P p.1)) :=
  Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1.symm, hp.2⟩)
    (fun _ _ _ _ h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.symm, hq.2], rfl⟩)

private lemma card_oriented_fst_eq_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (a : V) :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = a)) ≤ G.degree a :=
  (Finset.card_le_card_of_injOn Prod.snd
    (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (G.mem_neighborFinset a p.2).mpr (hp.2 ▸ hp.1))
    (fun _ hp₁ _ hp₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)).trans (by rw [card_neighborFinset_eq_degree])

private lemma card_oriented_adj_fst_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ w, G.degree w ≤ Δ) (a : V) :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj a p.1)) ≤ Δ ^ 2 := by
  let T : Finset (Σ x : V, V) := (G.neighborFinset a).sigma (fun x ↦ G.neighborFinset x)
  have hle : #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj a p.1)) ≤ #T :=
    Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_sigma.mpr ⟨(G.mem_neighborFinset a p.1).mpr hp.2,
        (G.mem_neighborFinset p.1 p.2).mpr hp.1⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  calc _ ≤ #T := hle
    _ = ∑ x ∈ G.neighborFinset a, G.degree x := by
      simp [T, Finset.card_sigma, card_neighborFinset_eq_degree]
    _ ≤ ∑ _x ∈ G.neighborFinset a, Δ := Finset.sum_le_sum fun x _ ↦ hΔ x
    _ = G.degree a * Δ := by rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hΔ a)
    _ = Δ ^ 2 := (sq Δ).symm

private lemma card_oriented_mem_eq_two_mul_ncard {V : Type*} [Fintype V]
    {S : Set (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    have := Classical.decEq V
    have := Classical.decPred (· ∈ S)
    #((Finset.univ : Finset (V × V)).filter fun p ↦ s(p.1, p.2) ∈ S) = 2 * S.ncard := by
  classical
  let S₀ : Finset (Sym2 V) := Finset.univ.filter (· ∈ S)
  have hS₀coe : (S₀ : Set (Sym2 V)) = S := by ext e; simp [S₀]
  have hncard : S.ncard = #S₀ := by rw [← hS₀coe, Set.ncard_coe_finset]
  let P : Finset (V × V) := Finset.univ.filter fun p ↦ s(p.1, p.2) ∈ S
  have hmaps : Set.MapsTo (fun p : V × V ↦ s(p.1, p.2)) (P : Set (V × V)) (S₀ : Set (Sym2 V)) := by
    intro p hp
    simp only [P, S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  change #P = 2 * S.ncard
  rw [Finset.card_eq_sum_card_fiberwise hmaps, hncard]
  have hfib : ∀ e ∈ S₀, #(P.filter fun p ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hsab : s(a, b) ∈ S := (Finset.mem_filter.mp he).2
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hS _ hsab)
      have heq : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hsab
        · rwa [Sym2.eq_swap]
      rw [heq, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_goodSwitch_notMem_ge {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {F : Set (Sym2 V)}
    [DecidablePred (· ∈ F)] {u v : V} (hG : ∀ w, G.degree w = r w)
    (huv : u ≠ v) (hadj : G.Adj u v) (hnot : s(u, v) ∉ F) (hnodiag : ∀ e ∈ F, ¬ e.IsDiag) :
    (∑ w : V, r w) - (8 * (Finset.univ.sup r) ^ 2 + 2 * F.ncard) ≤
      #((Finset.univ : Finset (V × V)).filter
        fun p ↦ IsGoodSwitch G u v p.1 p.2 ∧ s(p.1, p.2) ∉ F) := by
  classical
  set Δ : ℕ := Finset.univ.sup r
  have hleΔ : ∀ w : V, G.degree w ≤ Δ := fun w ↦ hG w ▸ Finset.le_sup (Finset.mem_univ w)
  have hΔpos : 1 ≤ Δ := by
    have hdu : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    exact hdu.trans_le (hleΔ u)
  let E : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  let GoodF : Finset (V × V) :=
    Finset.univ.filter fun p ↦ IsGoodSwitch G u v p.1 p.2 ∧ s(p.1, p.2) ∉ F
  let B₁ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = u
  let B₂ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = v
  let B₃ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 = u
  let B₄ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 = v
  let B₅ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj u p.1
  let B₆ := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj v p.2
  let BadF := Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ insert s(u, v) F
  have hEcard : #E = ∑ w : V, r w := by
    have hbij : #E = #(Finset.univ.sigma fun x : V ↦ G.neighborFinset x) :=
      Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset p.1 p.2).mpr hp⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        (fun s hs ↦ ⟨(s.1, s.2), by
          simp [E, (G.mem_neighborFinset s.1 s.2).mp (Finset.mem_sigma.mp hs).2], rfl⟩)
    rw [hbij, Finset.card_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [card_neighborFinset_eq_degree, hG w]
  have hcov : E ⊆ GoodF ∪ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ BadF) := by
    intro ⟨x, y⟩ hxy
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    by_cases hx1 : x = u
    · subst hx1; exact Finset.mem_union_right _ (by simp [B₁, hxy])
    · by_cases hx2 : x = v
      · subst hx2; exact Finset.mem_union_right _ (by simp [B₂, hxy])
      · by_cases hy1 : y = u
        · subst hy1; exact Finset.mem_union_right _ (by simp [B₃, hxy])
        · by_cases hy2 : y = v
          · subst hy2; exact Finset.mem_union_right _ (by simp [B₄, hxy])
          · by_cases hux : G.Adj u x
            · exact Finset.mem_union_right _ (by simp [B₅, hxy, hux])
            · by_cases hvy : G.Adj v y
              · exact Finset.mem_union_right _ (by simp [B₆, hxy, hvy])
              · by_cases hmem : s(x, y) ∈ insert s(u, v) F
                · have hxymem : (x, y) ∈ BadF :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hmem⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ hxymem)
                · have hnF : s(x, y) ∉ F := fun h ↦ hmem (Set.mem_insert_of_mem _ h)
                  exact Finset.mem_union_left _
                    (by simp [GoodF, IsGoodSwitch, hadj, hxy, hx1, hx2, hy1, hy2, hux, hvy, hnF])
  have hnodiag' : ∀ e ∈ insert s(u, v) F, ¬ e.IsDiag := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | heF
    · exact Sym2.mk_isDiag_iff.not.mpr huv
    · exact hnodiag e heF
  have hBadF : #BadF = 2 * (F.ncard + 1) := by
    have hcard := card_oriented_mem_eq_two_mul_ncard hnodiag'
    dsimp only at hcard
    convert hcard.trans (congrArg (2 * ·) (Set.ncard_insert_of_notMem hnot (Set.toFinite F)))
  have hB1 : #B₁ ≤ Δ := (card_oriented_fst_eq_le u).trans (hleΔ u)
  have hB2 : #B₂ ≤ Δ := (card_oriented_fst_eq_le v).trans (hleΔ v)
  have hB3 : #B₃ ≤ Δ := (card_oriented_swap (G := G) (· = u)).le.trans
    ((card_oriented_fst_eq_le u).trans (hleΔ u))
  have hB4 : #B₄ ≤ Δ := (card_oriented_swap (G := G) (· = v)).le.trans
    ((card_oriented_fst_eq_le v).trans (hleΔ v))
  have hB5 : #B₅ ≤ Δ ^ 2 := card_oriented_adj_fst_le hleΔ u
  have hB6 : #B₆ ≤ Δ ^ 2 := (card_oriented_swap (G := G) (G.Adj v ·)).le.trans
    (card_oriented_adj_fst_le hleΔ v)
  have hbad : #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ BadF) ≤ 8 * Δ ^ 2 + 2 * F.ncard := by
    have hunion : #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ BadF) ≤
        #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ + #BadF :=
      calc _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) + #BadF := Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) + #B₆ + #BadF := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄) + #B₅ + #B₆ + #BadF := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂ ∪ B₃) + #B₄ + #B₅ + #B₆ + #BadF := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂) + #B₃ + #B₄ + #B₅ + #B₆ + #BadF := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ + #BadF := by gcongr; exact Finset.card_union_le _ _
    have h4Δ : 4 * Δ + 2 * Δ ^ 2 + 2 ≤ 8 * Δ ^ 2 := by nlinarith
    omega
  have hE_le : #E ≤ #GoodF + #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ BadF) :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [hEcard] at hE_le
  change (∑ w : V, r w) - (8 * Δ ^ 2 + 2 * F.ncard) ≤ #GoodF
  omega

private lemma card_neighborFinset_notMem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Set (Sym2 V)} [DecidablePred (· ∈ F)]
    (hFG : F ⊆ G.edgeSet) (u : V) :
    #((G.neighborFinset u).filter fun w ↦ s(u, w) ∉ F) = G.degree u - edgeDegreeIn F u := by
  classical
  let S : Finset V := Finset.univ.filter fun w ↦ s(u, w) ∈ F
  have hScoe : (S : Set V) = {w : V | s(u, w) ∈ F} := by ext w; simp [S]
  have hSncard : #S = edgeDegreeIn F u := by
    rw [edgeDegreeIn_def, ← hScoe, Set.ncard_coe_finset]
  have hsub : S ⊆ G.neighborFinset u := fun w hw ↦
    (G.mem_neighborFinset u w).mpr (G.mem_edgeSet.mp (hFG (Finset.mem_filter.mp hw).2))
  have hfilt : ((G.neighborFinset u).filter fun w ↦ s(u, w) ∉ F) = G.neighborFinset u \ S := by
    ext w; simp [S]
  rw [hfilt, Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hSncard]

/-! ### 2. Finite cardinality formula and one-step conditional switching bound -/

/-- The real probability `(SimpleGraph.uniformPrescribedDegreeMeasure r).real S` equals the ratio
of the number of graphs in `prescribedDegreeSet r` belonging to `S` to the total cardinality of
`prescribedDegreeSet r`. -/
theorem uniformPrescribedDegreeMeasure_real_eq_card_div
    {V : Type*} [Finite V] (r : V → ℕ) (S : Set (SimpleGraph V)) [DecidablePred (· ∈ S)] :
    let Ω : Finset (SimpleGraph V) := (Set.toFinite (prescribedDegreeSet r)).toFinset
    (uniformPrescribedDegreeMeasure r).real S =
      (#(Ω.filter (· ∈ S)) : ℝ) / (#Ω : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro Ω
  have hΩcoe : (Ω : Set (SimpleGraph V)) = prescribedDegreeSet r :=
    (Set.toFinite (prescribedDegreeSet r)).coe_toFinset
  have hS : S = ((Finset.univ.filter (· ∈ S) : Finset (SimpleGraph V)) : Set (SimpleGraph V)) := by
    ext G; simp
  have hinter : Ω ∩ Finset.univ.filter (· ∈ S) = Ω.filter (· ∈ S) := by ext G; simp
  conv_lhs =>
    rw [measureReal_def, uniformPrescribedDegreeMeasure_def, ← hΩcoe, hS,
      ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- **One-step conditional edge-switching inequality**: for any degree sequence `r : V → ℕ`,
prescribed set of non-diagonal edges `F : Set (Sym2 V)`, and distinct vertices `u ≠ v` with
`s(u, v) ∉ F` and `8 * Δ ^ 2 + 2 * F.ncard < L` (`L = ∑ w, r w`, `Δ = Finset.univ.sup r`),
inserting `s(u, v)` into `F` multiplies the subgraph-containment probability under
`SimpleGraph.uniformPrescribedDegreeMeasure r` by at most
`((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v)) / (L - 8 * Δ ^ 2 - 2 * F.ncard)`. -/
theorem uniformPrescribedDegreeMeasure_real_insert_edge_le
    {V : Type*} [Fintype V] {r : V → ℕ} {F : Set (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : s(u, v) ∉ F) (hnodiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hL : 8 * (Finset.univ.sup r) ^ 2 + 2 * F.ncard < ∑ w : V, r w) :
    (uniformPrescribedDegreeMeasure r).real
        {G : SimpleGraph V | insert s(u, v) F ⊆ G.edgeSet} ≤
      (((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v) : ℕ) : ℝ) /
        (((∑ w : V, r w : ℕ) : ℝ) - 8 * ((Finset.univ.sup r : ℕ) : ℝ) ^ 2 -
          2 * (F.ncard : ℝ)) *
        (uniformPrescribedDegreeMeasure r).real {G : SimpleGraph V | F ⊆ G.edgeSet} := by
  classical
  set L : ℕ := ∑ w : V, r w
  set Δ : ℕ := Finset.univ.sup r
  set D : ℝ := (L : ℝ) - 8 * (Δ : ℝ) ^ 2 - 2 * (F.ncard : ℝ)
  have hDpos : 0 < D := by
    have hcast : (8 * (Δ : ℝ) ^ 2 + 2 * (F.ncard : ℝ)) < (L : ℝ) := by exact_mod_cast hL
    dsimp only [D]; linarith
  let Ω : Finset (SimpleGraph V) := (Set.toFinite (prescribedDegreeSet r)).toFinset
  have hΩcoe : (Ω : Set (SimpleGraph V)) = prescribedDegreeSet r :=
    (Set.toFinite (prescribedDegreeSet r)).coe_toFinset
  let Ω₁ : Finset (SimpleGraph V) :=
    Ω.filter fun G ↦ G ∈ {G : SimpleGraph V | insert s(u, v) F ⊆ G.edgeSet}
  let ΩF : Finset (SimpleGraph V) :=
    Ω.filter fun G ↦ G ∈ {G : SimpleGraph V | F ⊆ G.edgeSet}
  let Ω₀ : Finset (SimpleGraph V) :=
    Ω.filter fun G ↦ F ⊆ G.edgeSet ∧ ¬ G.Adj u v
  let A : Finset (Σ _ : SimpleGraph V, V × V) :=
    Ω₁.sigma fun G ↦ Finset.univ.filter fun p : V × V ↦
      IsGoodSwitch G u v p.1 p.2 ∧ s(p.1, p.2) ∉ F
  let B : Finset (Σ _ : SimpleGraph V, V × V) :=
    Ω₀.sigma fun G ↦
      ((G.neighborFinset u).filter fun x ↦ s(u, x) ∉ F) ×ˢ
        ((G.neighborFinset v).filter fun y ↦ s(v, y) ∉ F)
  have hAB : #A ≤ #B := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨switchGraph q.1 u v q.2.1 q.2.2, q.2⟩) ?_ ?_
    · intro ⟨G, x, y⟩ hq
      simp only [A, Ω₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq] at hq
      obtain ⟨⟨hGΩ, hins⟩, hgood, hnxy⟩ := hq
      have hFG : F ⊆ G.edgeSet := (Set.subset_insert _ _).trans hins
      have hGdeg : ∀ w, G.degree w = r w :=
        mem_prescribedDegreeSet_iff_degree.mp (hΩcoe ▸ Finset.mem_coe.mpr hGΩ)
      have hG'Ω : switchGraph G u v x y ∈ Ω := by
        rw [← Finset.mem_coe, hΩcoe, mem_prescribedDegreeSet]
        exact fun w ↦ by rw [switchGraph_preserves_degree hgood w, hGdeg w]
      have hnuxF : s(u, x) ∉ F := fun h ↦ hgood.2.2.2.2.2.2.1 (G.mem_edgeSet.mp (hFG h))
      have hnvyF : s(v, y) ∉ F := fun h ↦ hgood.2.2.2.2.2.2.2 (G.mem_edgeSet.mp (hFG h))
      simp only [B, Ω₀, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
        mem_neighborFinset]
      exact ⟨⟨hG'Ω, switchGraph_edgeSet_subset hFG hnot hnxy, switchGraph_not_adj_uv hgood⟩,
        ⟨switchGraph_adj_ux hgood, hnuxF⟩, switchGraph_adj_vy hgood, hnvyF⟩
    · intro ⟨G₁, x₁, y₁⟩ hq₁ ⟨G₂, x₂, y₂⟩ hq₂ hEq
      simp only [A, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq₁ hq₂
      have h1 : switchGraph G₁ u v x₁ y₁ = switchGraph G₂ u v x₂ y₂ :=
        (Sigma.mk.inj_iff.mp hEq).1
      rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2) with ⟨rfl, rfl⟩
      have hG : G₁ = G₂ := by
        rw [← switchGraph_involution hq₁.2.1, ← switchGraph_involution hq₂.2.1, h1]
      subst hG; rfl
  have hA_ge : #Ω₁ * (L - (8 * Δ ^ 2 + 2 * F.ncard)) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun G hG ↦ ?_
    obtain ⟨hGΩ, hins⟩ := Finset.mem_filter.mp hG
    have hadj : G.Adj u v := G.mem_edgeSet.mp (hins (Set.mem_insert _ _))
    exact card_goodSwitch_notMem_ge
      (mem_prescribedDegreeSet_iff_degree.mp (hΩcoe ▸ Finset.mem_coe.mpr hGΩ))
      huv hadj hnot hnodiag
  have hB_eq : #B = #Ω₀ * ((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v)) := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    obtain ⟨hGΩ, hFG, -⟩ := Finset.mem_filter.mp hG
    have hGdeg : ∀ w, G.degree w = r w :=
      mem_prescribedDegreeSet_iff_degree.mp (hΩcoe ▸ Finset.mem_coe.mpr hGΩ)
    rw [Finset.card_product, card_neighborFinset_notMem hFG u, card_neighborFinset_notMem hFG v,
      hGdeg u, hGdeg v]
  have hΩ₀_le : #Ω₀ ≤ #ΩF := Finset.card_le_card fun G hG ↦ by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hG
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hnat : #Ω₁ * (L - (8 * Δ ^ 2 + 2 * F.ncard)) ≤
      #ΩF * ((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v)) :=
    hA_ge.trans (hAB.trans (hB_eq ▸ Nat.mul_le_mul_right _ hΩ₀_le))
  have hreal : (#Ω₁ : ℝ) * D ≤
      (#ΩF : ℝ) * (((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v) : ℕ) : ℝ) := by
    have hcast : (#Ω₁ : ℝ) * ((L - (8 * Δ ^ 2 + 2 * F.ncard) : ℕ) : ℝ) ≤
        (#ΩF : ℝ) * (((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((L - (8 * Δ ^ 2 + 2 * F.ncard) : ℕ) : ℝ) = D := by
      rw [Nat.cast_sub hL.le]; dsimp only [D]; push_cast; ring
    rwa [hsub] at hcast
  rw [uniformPrescribedDegreeMeasure_real_eq_card_div,
    uniformPrescribedDegreeMeasure_real_eq_card_div]
  change (#Ω₁ : ℝ) / (#Ω : ℝ) ≤
    (((r u - edgeDegreeIn F u) * (r v - edgeDegreeIn F v) : ℕ) : ℝ) / D *
      ((#ΩF : ℝ) / (#Ω : ℝ))
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hDpos]
  linarith

end

end Papers.arxiv_2210_15162
