module

/- Source paper attribution (adapted work):
   Adapted from: Ralph Keusch, "Vertex-Coloring Graphs with 4-Edge-Weightings",
   arXiv:2202.02788, https://arxiv.org/abs/2202.02788 (Combinatorica, 2023,
   https://doi.org/10.1007/s00493-023-00027-6). Copyright (c) 2022-2023 Ralph Keusch,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting

import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-Vertex Edge-Weight Adjustment Lemma

This file formalizes the single-vertex edge-weight adjustment lemma from Ralph Keusch's
"Vertex-Coloring Graphs with 4-Edge-Weightings" (arXiv:2202.02788): given a finite simple graph
`G` on at least `3` vertices, a universal vertex `v₀` (of degree `|V| - 1`), and an assignment
`g : V → ℕ` that properly colors the induced subgraph on `N(v₀)`, there exists an edge weighting
`h : E(G) → {0, 1, 2}` satisfying smallness bounds on edges not incident to `v₀`, even
`{0, 2}`-valued weighted degrees on `N(v₀)`, and such that `v ↦ g(v) + h.weightedDegree v`
properly colors the entire graph `G`.

## Main declarations

- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_singleVertex_adjustment`: existence of the
  `{0, 1, 2}`-valued edge-weight adjustment `h` satisfying conditions (i)–(iv) in terms of
  `SimpleGraph.EdgeLabeling.weightedDegree`.
- `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph_adj_def`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph_adj_iff`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph_ne_bot`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph_ne_top`,
  `Papers.arxiv_2202_02788.FourEdgeWeighting.degree_pawGraph_zero`, and
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_pawGraph_adjustment`: concrete non-degenerate
  intended-domain witness on the 4-vertex paw graph with universal vertex `0` and vertex
  assignment `(2, 2, 4, 2)`.

## Source correspondence

Corresponds to Keusch's paper (`arXiv:2202.02788v2`):
- Lemma 3 (Section 2): `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_singleVertex_adjustment`,
  together with the concrete witness
  `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_pawGraph_adjustment` on
  `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2202_02788.FourEdgeWeighting

variable {V : Type*}

section Helpers

private lemma adj_of_degree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1) {v : V}
    (hv : v ≠ v₀) : G.Adj v₀ v := by
  classical
  have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm,
      Finset.mem_univ w⟩
  have hcard : #(G.neighborFinset v₀) = #(Finset.univ.erase v₀) := by
    rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ]
  have heq : G.neighborFinset v₀ = Finset.univ.erase v₀ :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : v ∈ G.neighborFinset v₀ := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
  exact (G.mem_neighborFinset v₀ v).mp hmem

private lemma exists_sorted_equiv (s : Finset V) (g : V → ℕ) :
    ∃ e : Fin #s ≃ s, ∀ i j : Fin #s, i ≤ j → g (e i) ≤ g (e j) := by
  classical
  induction hn : #s generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hn
    subst hs
    refine ⟨Equiv.mk (fun i ↦ Fin.elim0 i) (fun x ↦ absurd x.2 (Finset.notMem_empty x.1))
      (fun i ↦ Fin.elim0 i) (fun x ↦ absurd x.2 (Finset.notMem_empty x.1)), fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm_mem, hm_min⟩ := s.exists_min_image g hne
    have hcard_erase : #(s.erase m) = k := by
      rw [Finset.card_erase_of_mem hm_mem, hn]
      simp
    obtain ⟨e', he'⟩ := ih (s.erase m) hcard_erase
    let toFun : Fin (k + 1) → s := fun i ↦
      if h0 : i.1 = 0 then ⟨m, hm_mem⟩
      else
        let x := e' ⟨i.1 - 1, by omega⟩
        ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hbij : Function.Bijective toFun := by
      constructor
      · intro i j hij
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact Fin.ext (by omega)
        · simp only [toFun, hi, ↓reduceDIte, hj, Subtype.mk.injEq] at hij
          exact False.elim ((Finset.mem_erase.mp (e' ⟨j.1 - 1, by omega⟩).2).1 hij.symm)
        · simp only [toFun, hi, ↓reduceDIte, hj, Subtype.mk.injEq] at hij
          exact False.elim ((Finset.mem_erase.mp (e' ⟨i.1 - 1, by omega⟩).2).1 hij)
        · simp only [toFun, hi, ↓reduceDIte, hj, Subtype.mk.injEq] at hij
          have hsub : e' ⟨i.1 - 1, by omega⟩ = e' ⟨j.1 - 1, by omega⟩ := Subtype.ext hij
          have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val (e'.injective hsub)
          exact Fin.ext (by omega)
      · intro ⟨x, hx⟩
        by_cases hxm : x = m
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp [toFun, hxm]
        · have hx' : x ∈ s.erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
          let idx := e'.symm ⟨x, hx'⟩
          refine ⟨⟨idx.1 + 1, by omega⟩, ?_⟩
          have hne0 : idx.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [toFun, hne0, ↓reduceDIte, Nat.add_sub_cancel]
          apply Subtype.ext
          change (e' ⟨idx.1, by omega⟩).1 = x
          have hfin : (⟨idx.1, by omega⟩ : Fin k) = idx := Fin.ext rfl
          rw [hfin]
          exact congrArg Subtype.val (e'.apply_symm_apply ⟨x, hx'⟩)
    refine ⟨Equiv.ofBijective toFun hbij, ?_⟩
    intro i j hij
    change g (toFun i).1 ≤ g (toFun j).1
    by_cases hi : i.1 = 0
    · simp only [toFun, hi, ↓reduceDIte]
      exact hm_min _ (toFun j).2
    · have hj : j.1 ≠ 0 := by
        have : i.1 ≤ j.1 := hij
        omega
      simp only [toFun, hi, ↓reduceDIte, hj]
      exact he' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by
        change i.1 - 1 ≤ j.1 - 1
        have : i.1 ≤ j.1 := hij
        omega)

/-- Star edge labeling assigning weight `2` to edges `{v₀, w}` with `w ∈ A` and `0` elsewhere. -/
private def starWeighting [DecidableEq V] {G : SimpleGraph V} (v₀ : V) (A : Finset V) :
    G.EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦ if (x = v₀ ∧ y ∈ A) ∨ (y = v₀ ∧ x ∈ A) then 2 else 0)
    (fun x y _ ↦ by
      by_cases h1 : x = v₀ ∧ y ∈ A <;> by_cases h2 : y = v₀ ∧ x ∈ A <;> simp [h1, h2])

private lemma starWeighting_get [DecidableEq V] {G : SimpleGraph V} (v₀ : V) (A : Finset V)
    (x y : V) (hadj : G.Adj x y) :
    (starWeighting (G := G) v₀ A).get x y hadj =
      if (x = v₀ ∧ y ∈ A) ∨ (y = v₀ ∧ x ∈ A) then 2 else 0 :=
  rfl

private lemma starWeighting_le_two [DecidableEq V] {G : SimpleGraph V} (v₀ : V) (A : Finset V)
    (e : G.edgeSet) : starWeighting (G := G) v₀ A e ≤ 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : G.Adj x y := he
    change (starWeighting (G := G) v₀ A).get x y hadj ≤ 2
    rw [starWeighting_get]
    split_ifs <;> omega

private lemma starWeighting_get_of_ne [DecidableEq V] {G : SimpleGraph V} (v₀ : V) (A : Finset V)
    {u v : V} (hadj : G.Adj u v) (hu : u ≠ v₀) (hv : v ≠ v₀) :
    (starWeighting (G := G) v₀ A).get u v hadj = 0 := by
  rw [starWeighting_get]
  simp [hu, hv]

private lemma weightedDegree_starWeighting_center [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1)
    {A : Finset V} (hv₀A : v₀ ∉ A) :
    (starWeighting (G := G) v₀ A).weightedDegree v₀ = 2 * #A := by
  rw [EdgeLabeling.weightedDegree_def]
  have hterm :
      (∑ w ∈ (G.neighborFinset v₀).attach,
        (starWeighting (G := G) v₀ A).get v₀ w.1 ((G.mem_neighborFinset v₀ w.1).mp w.2)) =
      ∑ w ∈ G.neighborFinset v₀, if w ∈ A then 2 else 0 := by
    rw [← Finset.sum_attach (G.neighborFinset v₀) (fun w ↦ if w ∈ A then 2 else 0)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [starWeighting_get]
    have hne : w.1 ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w.1).mp w.2)).symm
    simp [hne]
  rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_comm]
  congr 1
  have hsub : A ⊆ G.neighborFinset v₀ := fun w hw ↦
    (G.mem_neighborFinset v₀ w).mpr (adj_of_degree_eq_card_sub_one hdeg (fun h ↦ hv₀A (h ▸ hw)))
  have hfilt : (G.neighborFinset v₀).filter (· ∈ A) = A := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [hfilt]

private lemma weightedDegree_starWeighting_of_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1)
    {A : Finset V} {v : V} (hv : v ≠ v₀) :
    (starWeighting (G := G) v₀ A).weightedDegree v = if v ∈ A then 2 else 0 := by
  rw [EdgeLabeling.weightedDegree_def]
  have hterm :
      (∑ w ∈ (G.neighborFinset v).attach,
        (starWeighting (G := G) v₀ A).get v w.1 ((G.mem_neighborFinset v w.1).mp w.2)) =
      ∑ w ∈ G.neighborFinset v, if w = v₀ ∧ v ∈ A then 2 else 0 := by
    rw [← Finset.sum_attach (G.neighborFinset v) (fun w ↦ if w = v₀ ∧ v ∈ A then 2 else 0)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [starWeighting_get]
    simp [hv]
  rw [hterm]
  have hv₀_mem : v₀ ∈ G.neighborFinset v :=
    (G.mem_neighborFinset v v₀).mpr (adj_of_degree_eq_card_sub_one hdeg hv).symm
  rw [Finset.sum_eq_single v₀]
  · simp
  · intro w _ hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot hv₀_mem)

/-- Triangle plus star weighting for the odd-`m'` adjacent case: weight `1` on the triangle
`{v₀, a, b}`, weight `2` on `{v₀, w}` for `w ∈ A`, and `0` elsewhere. -/
private def triStarWeighting [DecidableEq V] {G : SimpleGraph V}
    (v₀ a b : V) (A : Finset V) : G.EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦
      if (x = v₀ ∧ y ∈ A) ∨ (y = v₀ ∧ x ∈ A) then 2
      else if (x = v₀ ∧ (y = a ∨ y = b)) ∨ (y = v₀ ∧ (x = a ∨ x = b)) ∨
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1
      else 0)
    (fun x y _ ↦ by
      have hp1 : ((y = v₀ ∧ x ∈ A) ∨ (x = v₀ ∧ y ∈ A)) ↔
          ((x = v₀ ∧ y ∈ A) ∨ (y = v₀ ∧ x ∈ A)) := or_comm
      have hp2 : ((y = v₀ ∧ (x = a ∨ x = b)) ∨ (x = v₀ ∧ (y = a ∨ y = b)) ∨
            (y = a ∧ x = b) ∨ (y = b ∧ x = a)) ↔
          ((x = v₀ ∧ (y = a ∨ y = b)) ∨ (y = v₀ ∧ (x = a ∨ x = b)) ∨
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by tauto
      simp only [hp1, hp2])

private lemma triStarWeighting_get [DecidableEq V] {G : SimpleGraph V}
    (v₀ a b : V) (A : Finset V) (x y : V) (hadj : G.Adj x y) :
    (triStarWeighting (G := G) v₀ a b A).get x y hadj =
      if (x = v₀ ∧ y ∈ A) ∨ (y = v₀ ∧ x ∈ A) then 2
      else if (x = v₀ ∧ (y = a ∨ y = b)) ∨ (y = v₀ ∧ (x = a ∨ x = b)) ∨
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1
      else 0 :=
  rfl

private lemma triStarWeighting_le_two [DecidableEq V] {G : SimpleGraph V}
    (v₀ a b : V) (A : Finset V) (e : G.edgeSet) :
    triStarWeighting (G := G) v₀ a b A e ≤ 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : G.Adj x y := he
    change (triStarWeighting (G := G) v₀ a b A).get x y hadj ≤ 2
    rw [triStarWeighting_get]
    split_ifs <;> omega

private lemma weightedDegree_triStarWeighting_center [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ a b : V}
    (hdeg : G.degree v₀ = Fintype.card V - 1) {A : Finset V} (hv₀A : v₀ ∉ A) (ha : a ≠ v₀)
    (hb : b ≠ v₀) (hab : a ≠ b) (haA : a ∉ A) (hbA : b ∉ A) :
    (triStarWeighting (G := G) v₀ a b A).weightedDegree v₀ = 2 * #A + 2 := by
  rw [EdgeLabeling.weightedDegree_def]
  let f : V → ℕ := fun w ↦ if w ∈ A then 2 else if w = a ∨ w = b then 1 else 0
  have hterm :
      (∑ w ∈ (G.neighborFinset v₀).attach,
        (triStarWeighting (G := G) v₀ a b A).get v₀ w.1 ((G.mem_neighborFinset v₀ w.1).mp w.2)) =
      ∑ w ∈ G.neighborFinset v₀, f w := by
    rw [← Finset.sum_attach (G.neighborFinset v₀) f]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [triStarWeighting_get]
    have hne : w.1 ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w.1).mp w.2)).symm
    have hnot1 : ¬(v₀ = a ∧ w.1 = b) := fun h ↦ ha h.1.symm
    have hnot2 : ¬(v₀ = b ∧ w.1 = a) := fun h ↦ hb h.1.symm
    simp [f, hne, hnot1, hnot2]
  rw [hterm]
  have hsub : insert a (insert b A) ⊆ G.neighborFinset v₀ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwa | hw
    · rw [hwa]
      exact (G.mem_neighborFinset v₀ a).mpr (adj_of_degree_eq_card_sub_one hdeg ha)
    · rcases Finset.mem_insert.mp hw with hwb | hw
      · rw [hwb]
        exact (G.mem_neighborFinset v₀ b).mpr (adj_of_degree_eq_card_sub_one hdeg hb)
      · exact (G.mem_neighborFinset v₀ w).mpr
          (adj_of_degree_eq_card_sub_one hdeg (fun h ↦ hv₀A (h ▸ hw)))
  have hsum_eq :
      ∑ w ∈ G.neighborFinset v₀, f w = ∑ w ∈ insert a (insert b A), f w := by
    symm
    refine Finset.sum_subset hsub ?_
    intro w _ hnot
    simp only [Finset.mem_insert, not_or] at hnot
    simp [f, hnot.1, hnot.2.1, hnot.2.2]
  rw [hsum_eq, Finset.sum_insert (by simp [hab, haA]), Finset.sum_insert hbA]
  have hfa : f a = 1 := by simp [f, haA]
  have hfb : f b = 1 := by simp [f, hbA]
  have hsumA : ∑ w ∈ A, f w = 2 * #A := by
    have : ∑ w ∈ A, f w = ∑ _w ∈ A, 2 :=
      Finset.sum_congr rfl fun w hw ↦ by simp [f, hw]
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hfa, hfb, hsumA]
  omega

private lemma weightedDegree_triStarWeighting_of_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ a b : V}
    (hdeg : G.degree v₀ = Fintype.card V - 1) (hadj_ab : G.Adj a b) {A : Finset V}
    (ha : a ≠ v₀) (hb : b ≠ v₀) (haA : a ∉ A) (hbA : b ∉ A) {v : V} (hv : v ≠ v₀) :
    (triStarWeighting (G := G) v₀ a b A).weightedDegree v =
      if v ∈ A ∨ v = a ∨ v = b then 2 else 0 := by
  rw [EdgeLabeling.weightedDegree_def]
  have hv₀_mem : v₀ ∈ G.neighborFinset v :=
    (G.mem_neighborFinset v v₀).mpr (adj_of_degree_eq_card_sub_one hdeg hv).symm
  by_cases hvA : v ∈ A
  · have hva : v ≠ a := fun h ↦ haA (h ▸ hvA)
    have hvb : v ≠ b := fun h ↦ hbA (h ▸ hvA)
    have hterm :
        (∑ w ∈ (G.neighborFinset v).attach,
          (triStarWeighting (G := G) v₀ a b A).get v w.1 ((G.mem_neighborFinset v w.1).mp w.2)) =
        ∑ w ∈ G.neighborFinset v, if w = v₀ then 2 else 0 := by
      rw [← Finset.sum_attach (G.neighborFinset v) (fun w ↦ if w = v₀ then 2 else 0)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [triStarWeighting_get]
      simp [hv, hvA, hva, hvb]
    rw [hterm, Finset.sum_eq_single v₀]
    · simp [hvA]
    · intro w _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hv₀_mem)
  · by_cases hva : v = a
    · subst v
      have hab : a ≠ b := G.ne_of_adj hadj_ab
      have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj_ab
      have hterm :
          (∑ w ∈ (G.neighborFinset a).attach,
            (triStarWeighting (G := G) v₀ a b A).get a w.1
              ((G.mem_neighborFinset a w.1).mp w.2)) =
          ∑ w ∈ G.neighborFinset a, if w = v₀ ∨ w = b then 1 else 0 := by
        rw [← Finset.sum_attach (G.neighborFinset a) (fun w ↦ if w = v₀ ∨ w = b then 1 else 0)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [triStarWeighting_get]
        simp [ha, haA, hab]
      rw [hterm]
      have hsub : ({v₀, b} : Finset V) ⊆ G.neighborFinset a := by
        intro w hw
        rcases Finset.mem_insert.mp hw with h1 | hw
        · rw [h1]; exact hv₀_mem
        · rw [Finset.mem_singleton.mp hw]; exact hb_mem
      have hsum_eq :
          (∑ w ∈ G.neighborFinset a, if w = v₀ ∨ w = b then 1 else 0) =
          ∑ w ∈ ({v₀, b} : Finset V), if w = v₀ ∨ w = b then 1 else 0 := by
        symm
        refine Finset.sum_subset hsub ?_
        intro w _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
      rw [hsum_eq, Finset.sum_pair hb.symm]
      simp
    · by_cases hvb : v = b
      · subst v
        have hab : b ≠ a := (G.ne_of_adj hadj_ab).symm
        have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj_ab.symm
        have hterm :
            (∑ w ∈ (G.neighborFinset b).attach,
              (triStarWeighting (G := G) v₀ a b A).get b w.1
                ((G.mem_neighborFinset b w.1).mp w.2)) =
            ∑ w ∈ G.neighborFinset b, if w = v₀ ∨ w = a then 1 else 0 := by
          rw [← Finset.sum_attach (G.neighborFinset b) (fun w ↦ if w = v₀ ∨ w = a then 1 else 0)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [triStarWeighting_get]
          simp [hb, hbA, hab]
        rw [hterm]
        have hsub : ({v₀, a} : Finset V) ⊆ G.neighborFinset b := by
          intro w hw
          rcases Finset.mem_insert.mp hw with h1 | hw
          · rw [h1]; exact hv₀_mem
          · rw [Finset.mem_singleton.mp hw]; exact ha_mem
        have hsum_eq :
            (∑ w ∈ G.neighborFinset b, if w = v₀ ∨ w = a then 1 else 0) =
            ∑ w ∈ ({v₀, a} : Finset V), if w = v₀ ∨ w = a then 1 else 0 := by
          symm
          refine Finset.sum_subset hsub ?_
          intro w _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, hnot.2]
        rw [hsum_eq, Finset.sum_pair ha.symm]
        simp
      · have hzero :
            (∑ w ∈ (G.neighborFinset v).attach,
              (triStarWeighting (G := G) v₀ a b A).get v w.1
                ((G.mem_neighborFinset v w.1).mp w.2)) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [triStarWeighting_get]
          simp [hv, hvA, hva, hvb]
        rw [hzero]
        simp [hvA, hva, hvb]

/-- General proper-coloring reduction: if an edge labeling `h` has even `{0, 2}` weighted degrees on
`N(v₀)`, vanishes on weighted degrees outside `V' ∪ {v₀}`, has even `h.weightedDegree v₀`, and
`v ↦ g v + h.weightedDegree v` properly colors `V' ∪ {v₀}`, then it properly colors all of `G`. -/
private lemma proper_coloring_of_parity_split [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1)
    {g : V → ℕ}
    (hg : ∀ ⦃u v : V⦄, u ∈ G.neighborFinset v₀ → v ∈ G.neighborFinset v₀ → G.Adj u v → g u ≠ g v)
    {V' : Finset V} (hV' : ∀ v : V, v ∈ V' ↔ v ≠ v₀ ∧ g v % 2 = g v₀ % 2)
    {h : G.EdgeLabeling ℕ}
    (hwdeg_v₀ : h.weightedDegree v₀ % 2 = 0)
    (hwdeg_V' : ∀ v ∈ V', h.weightedDegree v % 2 = 0)
    (hwdeg_out : ∀ v : V, v ≠ v₀ → v ∉ V' → h.weightedDegree v = 0)
    (hcol_v₀ : ∀ v ∈ V', g v₀ + h.weightedDegree v₀ ≠ g v + h.weightedDegree v)
    (hcol_V' : ∀ ⦃u v : V⦄, u ∈ V' → v ∈ V' → G.Adj u v →
      g u + h.weightedDegree u ≠ g v + h.weightedDegree v) :
    ∀ ⦃u v : V⦄, G.Adj u v → g u + h.weightedDegree u ≠ g v + h.weightedDegree v := by
  intro u v hadj
  by_cases hu0 : u = v₀
  · subst u
    have hvne : v ≠ v₀ := (G.ne_of_adj hadj).symm
    by_cases hvV' : v ∈ V'
    · exact hcol_v₀ v hvV'
    · have hpar : g v₀ % 2 ≠ g v % 2 := fun heq ↦ hvV' ((hV' v).mpr ⟨hvne, heq.symm⟩)
      have hv0 := hwdeg_out v hvne hvV'
      omega
  · by_cases hv0 : v = v₀
    · subst v
      by_cases huV' : u ∈ V'
      · exact (hcol_v₀ u huV').symm
      · have hpar : g u % 2 ≠ g v₀ % 2 := fun heq ↦ huV' ((hV' u).mpr ⟨hu0, heq⟩)
        have huw := hwdeg_out u hu0 huV'
        omega
    · by_cases huV' : u ∈ V' <;> by_cases hvV' : v ∈ V'
      · exact hcol_V' huV' hvV' hadj
      · have hu_par := ((hV' u).mp huV').2
        have hpar : g u % 2 ≠ g v % 2 := fun heq ↦
          hvV' ((hV' v).mpr ⟨hv0, heq.symm.trans hu_par⟩)
        have huw := hwdeg_V' u huV'
        have hvw := hwdeg_out v hv0 hvV'
        omega
      · have hv_par := ((hV' v).mp hvV').2
        have hpar : g u % 2 ≠ g v % 2 := fun heq ↦
          huV' ((hV' u).mpr ⟨hu0, heq.trans hv_par⟩)
        have huw := hwdeg_out u hu0 huV'
        have hvw := hwdeg_V' v hvV'
        omega
      · rw [hwdeg_out u hu0 huV', hwdeg_out v hv0 hvV', add_zero, add_zero]
        exact hg ((G.mem_neighborFinset v₀ u).mpr (adj_of_degree_eq_card_sub_one hdeg hu0))
          ((G.mem_neighborFinset v₀ v).mpr (adj_of_degree_eq_card_sub_one hdeg hv0)) hadj

/-- Verification helper for star weightings supported on an upward-closed subset `A ⊆ V'`. -/
private lemma starWeighting_satisfies [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1)
    {g : V → ℕ}
    (hg : ∀ ⦃u v : V⦄, u ∈ G.neighborFinset v₀ → v ∈ G.neighborFinset v₀ → G.Adj u v → g u ≠ g v)
    {V' A : Finset V}
    (hV' : ∀ v : V, v ∈ V' ↔ v ≠ v₀ ∧ g v % 2 = g v₀ % 2)
    (hAV' : A ⊆ V')
    (hmono : ∀ u ∈ V', ∀ v ∈ V', g u < g v → u ∈ A → v ∈ A)
    (hsep : ∀ v ∈ V', g v₀ + 2 * #A ≠ g v + if v ∈ A then 2 else 0) :
    let h := starWeighting (G := G) v₀ A
    (∀ e : G.edgeSet, h e ≤ 2) ∧
    (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Even (g u + g v) → h.get u v hadj ≤ 1) ∧
    (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Odd (g u + g v) → h.get u v hadj = 0) ∧
    (∀ v ∈ G.neighborFinset v₀, h.weightedDegree v = 0 ∨ h.weightedDegree v = 2) ∧
    (∀ ⦃u v : V⦄, G.Adj u v → g u + h.weightedDegree u ≠ g v + h.weightedDegree v) := by
  intro h
  have hv₀A : v₀ ∉ A := fun hm ↦ ((hV' v₀).mp (hAV' hm)).1 rfl
  refine ⟨starWeighting_le_two v₀ A, ?_, ?_, ?_, ?_⟩
  · intro u v hadj hu hv _
    rw [starWeighting_get_of_ne v₀ A hadj hu hv]
    omega
  · intro u v hadj hu hv _
    exact starWeighting_get_of_ne v₀ A hadj hu hv
  · intro v hv
    have hvne : v ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ v).mp hv)).symm
    rw [weightedDegree_starWeighting_of_ne hdeg hvne]
    split_ifs <;> simp
  · refine proper_coloring_of_parity_split hdeg hg hV' ?_ ?_ ?_ ?_ ?_
    · rw [weightedDegree_starWeighting_center hdeg hv₀A]; omega
    · intro v hv
      rw [weightedDegree_starWeighting_of_ne hdeg ((hV' v).mp hv).1]
      split_ifs <;> omega
    · intro v hv hvV'
      rw [weightedDegree_starWeighting_of_ne hdeg hv]
      have hvA : v ∉ A := fun hm ↦ hvV' (hAV' hm)
      simp [hvA]
    · intro v hv
      rw [weightedDegree_starWeighting_center hdeg hv₀A,
        weightedDegree_starWeighting_of_ne hdeg ((hV' v).mp hv).1]
      exact hsep v hv
    · intro u v huV' hvV' hadj
      have hu0 : u ≠ v₀ := ((hV' u).mp huV').1
      have hv0 : v ≠ v₀ := ((hV' v).mp hvV').1
      rw [weightedDegree_starWeighting_of_ne hdeg hu0, weightedDegree_starWeighting_of_ne hdeg hv0]
      have hne : g u ≠ g v :=
        hg ((G.mem_neighborFinset v₀ u).mpr (adj_of_degree_eq_card_sub_one hdeg hu0))
          ((G.mem_neighborFinset v₀ v).mpr (adj_of_degree_eq_card_sub_one hdeg hv0)) hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases huA : u ∈ A
        · have hvA : v ∈ A := hmono u huV' v hvV' hlt huA
          simp only [huA, ↓reduceIte, hvA]; omega
        · split_ifs <;> omega
      · by_cases hvA : v ∈ A
        · have huA : u ∈ A := hmono v hvV' u huV' hgt hvA
          simp only [huA, ↓reduceIte, hvA]; omega
        · split_ifs <;> omega

/-- Case 1 (`#V' = 1`): place weight `2` on `{v₀, u₀}` for `u₀ ∈ N(v₀) \ V'` maximizing `g`. -/
private lemma case_card_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) {v₀ : V}
    (hdeg : G.degree v₀ = Fintype.card V - 1) {g : V → ℕ}
    (hg : ∀ ⦃u v : V⦄, u ∈ G.neighborFinset v₀ → v ∈ G.neighborFinset v₀ → G.Adj u v → g u ≠ g v)
    {V' : Finset V} (hV' : ∀ v : V, v ∈ V' ↔ v ≠ v₀ ∧ g v % 2 = g v₀ % 2)
    {vstar : V} (hvstar_mem : vstar ∈ V') (hvstar_eq : g v₀ = g vstar) (hm'1 : #V' = 1) :
    ∃ h : G.EdgeLabeling ℕ,
      (∀ e : G.edgeSet, h e ≤ 2) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Even (g u + g v) → h.get u v hadj ≤ 1) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Odd (g u + g v) → h.get u v hadj = 0) ∧
      (∀ v ∈ G.neighborFinset v₀, h.weightedDegree v = 0 ∨ h.weightedDegree v = 2) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → g u + h.weightedDegree u ≠ g v + h.weightedDegree v) := by
  classical
  have hV'_eq : V' = {vstar} :=
    (Finset.card_eq_one.mp hm'1).elim fun a ha ↦ by
      have : vstar = a := Finset.mem_singleton.mp (ha ▸ hvstar_mem)
      exact this ▸ ha
  let U : Finset V := G.neighborFinset v₀ \ V'
  have hU_nonempty : U.Nonempty := by
    have hcard_N : #(G.neighborFinset v₀) = Fintype.card V - 1 := by
      rw [G.card_neighborFinset_eq_degree, hdeg]
    have hsub : V' ⊆ G.neighborFinset v₀ := fun w hw ↦
      (G.mem_neighborFinset v₀ w).mpr (adj_of_degree_eq_card_sub_one hdeg ((hV' w).mp hw).1)
    have hcard_U : #U = #(G.neighborFinset v₀) - #V' := Finset.card_sdiff_of_subset hsub
    exact Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := U.exists_max_image g hU_nonempty
  have hu₀_N : u₀ ∈ G.neighborFinset v₀ := (Finset.mem_sdiff.mp hu₀_mem).1
  have hu₀_notV' : u₀ ∉ V' := (Finset.mem_sdiff.mp hu₀_mem).2
  have hu₀_ne : u₀ ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ u₀).mp hu₀_N)).symm
  have hu₀_par : g u₀ % 2 ≠ g v₀ % 2 := fun heq ↦ hu₀_notV' ((hV' u₀).mpr ⟨hu₀_ne, heq⟩)
  have hv₀_not : v₀ ∉ ({u₀} : Finset V) := by simp [hu₀_ne.symm]
  refine ⟨starWeighting v₀ {u₀}, starWeighting_le_two v₀ {u₀}, ?_, ?_, ?_, ?_⟩
  · intro u v hadj hu hv _; rw [starWeighting_get_of_ne v₀ {u₀} hadj hu hv]; omega
  · intro u v hadj hu hv _; exact starWeighting_get_of_ne v₀ {u₀} hadj hu hv
  · intro v hv
    have hvne : v ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ v).mp hv)).symm
    rw [weightedDegree_starWeighting_of_ne hdeg hvne]
    split_ifs <;> simp
  · intro u v hadj
    by_cases hu0 : u = v₀
    · subst u
      have hvne : v ≠ v₀ := (G.ne_of_adj hadj).symm
      rw [weightedDegree_starWeighting_center hdeg hv₀_not,
        weightedDegree_starWeighting_of_ne hdeg hvne]
      simp only [Finset.card_singleton, mul_one, Finset.mem_singleton]
      by_cases hvV' : v ∈ V'
      · have hv_eq : v = vstar := Finset.mem_singleton.mp (hV'_eq ▸ hvV')
        have hv_ne_u₀ : v ≠ u₀ := fun h ↦ hu₀_notV' (h ▸ hvV')
        simp only [hv_ne_u₀, ↓reduceIte, add_zero]
        rw [hv_eq, hvstar_eq]; omega
      · have hpar : g v % 2 ≠ g v₀ % 2 := fun heq ↦ hvV' ((hV' v).mpr ⟨hvne, heq⟩)
        split_ifs <;> omega
    · by_cases hv0 : v = v₀
      · subst v
        rw [weightedDegree_starWeighting_of_ne hdeg hu0,
          weightedDegree_starWeighting_center hdeg hv₀_not]
        simp only [Finset.card_singleton, mul_one, Finset.mem_singleton]
        by_cases huV' : u ∈ V'
        · have hu_eq : u = vstar := Finset.mem_singleton.mp (hV'_eq ▸ huV')
          have hu_ne_u₀ : u ≠ u₀ := fun h ↦ hu₀_notV' (h ▸ huV')
          simp only [hu_ne_u₀, ↓reduceIte, add_zero]
          rw [hu_eq, hvstar_eq]; omega
        · have hpar : g u % 2 ≠ g v₀ % 2 := fun heq ↦ huV' ((hV' u).mpr ⟨hu0, heq⟩)
          split_ifs <;> omega
      · rw [weightedDegree_starWeighting_of_ne hdeg hu0,
          weightedDegree_starWeighting_of_ne hdeg hv0]
        simp only [Finset.mem_singleton]
        by_cases hu_eq : u = u₀
        · subst u
          have hv_ne : v ≠ u₀ := (G.ne_of_adj hadj).symm
          simp only [↓reduceIte, hv_ne, add_zero]
          by_cases hvV' : v ∈ V'
          · have hv_par : g v % 2 = g v₀ % 2 := ((hV' v).mp hvV').2; omega
          · have hv_U : v ∈ U := Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset v₀ v).mpr (adj_of_degree_eq_card_sub_one hdeg hv0), hvV'⟩
            have hle : g v ≤ g u₀ := hu₀_max v hv_U; omega
        · by_cases hv_eq : v = u₀
          · subst v
            simp only [hu_eq, ↓reduceIte, add_zero]
            by_cases huV' : u ∈ V'
            · have hu_par : g u % 2 = g v₀ % 2 := ((hV' u).mp huV').2; omega
            · have hu_U : u ∈ U := Finset.mem_sdiff.mpr
                ⟨(G.mem_neighborFinset v₀ u).mpr (adj_of_degree_eq_card_sub_one hdeg hu0), huV'⟩
              have hle : g u ≤ g u₀ := hu₀_max u hu_U; omega
          · simp only [hu_eq, ↓reduceIte, hv_eq, add_zero]
            exact hg ((G.mem_neighborFinset v₀ u).mpr (adj_of_degree_eq_card_sub_one hdeg hu0))
              ((G.mem_neighborFinset v₀ v).mpr (adj_of_degree_eq_card_sub_one hdeg hv0)) hadj

/-- Subcase 2c when `m' = 2 * q + 1` is odd and `g (idx i) = g v₀ + 2 * i.1` for all `i`. -/
private lemma case_odd_progression [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hdeg : G.degree v₀ = Fintype.card V - 1) {g : V → ℕ}
    (hg : ∀ ⦃u v : V⦄, u ∈ G.neighborFinset v₀ → v ∈ G.neighborFinset v₀ → G.Adj u v → g u ≠ g v)
    {V' : Finset V} (hV' : ∀ v : V, v ∈ V' ↔ v ≠ v₀ ∧ g v % 2 = g v₀ % 2)
    {m' q : ℕ} (hq_eq : m' = 2 * q + 1) (hq_pos : 1 ≤ q)
    {idx : Fin m' → V} (hidx_mem : ∀ i, idx i ∈ V') (hidx_inj : Function.Injective idx)
    (hidx_surj : ∀ v ∈ V', ∃ i : Fin m', idx i = v)
    (hg_exact : ∀ i : Fin m', g (idx i) = g v₀ + 2 * i.1) :
    ∃ h : G.EdgeLabeling ℕ,
      (∀ e : G.edgeSet, h e ≤ 2) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Even (g u + g v) → h.get u v hadj ≤ 1) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Odd (g u + g v) → h.get u v hadj = 0) ∧
      (∀ v ∈ G.neighborFinset v₀, h.weightedDegree v = 0 ∨ h.weightedDegree v = 2) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → g u + h.weightedDegree u ≠ g v + h.weightedDegree v) := by
  classical
  let p₀ : Fin m' := ⟨q, by omega⟩
  let p₁ : Fin m' := ⟨q + 1, by omega⟩
  let a : V := idx p₀
  let b : V := idx p₁
  have ha_V' : a ∈ V' := hidx_mem p₀
  have hb_V' : b ∈ V' := hidx_mem p₁
  have ha_ne : a ≠ v₀ := ((hV' a).mp ha_V').1
  have hb_ne : b ≠ v₀ := ((hV' b).mp hb_V').1
  have hab_ne : a ≠ b := fun h ↦ by
    have := congrArg Fin.val (hidx_inj h)
    simp [p₀, p₁] at this
  let Atop : Finset V := (Finset.univ.filter (fun i : Fin m' ↦ q + 2 ≤ i.1)).image idx
  have hAtop_sub : Atop ⊆ V' := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hidx_mem i
  have hAtop_mem : ∀ i : Fin m', idx i ∈ Atop ↔ q + 2 ≤ i.1 := by
    intro i
    simp only [Atop, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ (hidx_inj heq) ▸ hk, fun hi ↦ ⟨i, hi, rfl⟩⟩
  have hv₀_not_Atop : v₀ ∉ Atop := fun hm ↦ ((hV' v₀).mp (hAtop_sub hm)).1 rfl
  have ha_not_Atop : a ∉ Atop := by rw [show a = idx p₀ from rfl, hAtop_mem]; simp [p₀]
  have hb_not_Atop : b ∉ Atop := by rw [show b = idx p₁ from rfl, hAtop_mem]; simp [p₁]
  have hcard_Atop : #Atop = q - 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj]
    have hbij :
        #(Finset.univ.filter (fun i : Fin m' ↦ q + 2 ≤ i.1)) = #(Finset.Ico (q + 2) m') := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨hjk, hkm⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkm⟩, by simp [hjk], rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  by_cases hadj_ab : G.Adj a b
  · -- Subcase 2c(ii): `G.Adj a b`. Use `triStarWeighting v₀ a b Atop`.
    let h := triStarWeighting (G := G) v₀ a b Atop
    refine ⟨h, triStarWeighting_le_two v₀ a b Atop, ?_, ?_, ?_, ?_⟩
    · intro u v hadj hu hv _
      rw [triStarWeighting_get]
      split_ifs with h1
      · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by assumption)
      · omega
      · omega
    · intro u v hadj hu hv hodd
      rw [triStarWeighting_get]
      have hnot_ab : ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have ha_par := ((hV' a).mp ha_V').2
          have hb_par := ((hV' b).mp hb_V').2
          rcases hodd with ⟨k, hk⟩; omega
        · have ha_par := ((hV' a).mp ha_V').2
          have hb_par := ((hV' b).mp hb_V').2
          rcases hodd with ⟨k, hk⟩; omega
      simp [hu, hv, hnot_ab]
    · intro v hv
      have hvne : v ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ v).mp hv)).symm
      rw [weightedDegree_triStarWeighting_of_ne hdeg hadj_ab ha_ne hb_ne ha_not_Atop
        hb_not_Atop hvne]
      split_ifs <;> simp
    · have hval_center : h.weightedDegree v₀ = 2 * q := by
        rw [weightedDegree_triStarWeighting_center hdeg hv₀_not_Atop ha_ne hb_ne hab_ne
          ha_not_Atop hb_not_Atop, hcard_Atop]; omega
      have hval_idx : ∀ i : Fin m',
          g (idx i) + h.weightedDegree (idx i) =
            if i.1 < q then g v₀ + 2 * i.1 else g v₀ + 2 * i.1 + 2 := by
        intro i
        have hine : idx i ≠ v₀ := ((hV' (idx i)).mp (hidx_mem i)).1
        rw [weightedDegree_triStarWeighting_of_ne hdeg hadj_ab ha_ne hb_ne ha_not_Atop
          hb_not_Atop hine, hg_exact i]
        have hcond : (idx i ∈ Atop ∨ idx i = a ∨ idx i = b) ↔ q ≤ i.1 := by
          rw [hAtop_mem]
          constructor
          · rintro (h1 | h2 | h3)
            · omega
            · have := congrArg Fin.val (hidx_inj h2); simp [p₀] at this; omega
            · have := congrArg Fin.val (hidx_inj h3); simp [p₁] at this; omega
          · intro hle
            by_cases h1 : i.1 = q
            · exact Or.inr (Or.inl (congrArg idx (Fin.ext h1)))
            · by_cases h2 : i.1 = q + 1
              · exact Or.inr (Or.inr (congrArg idx (Fin.ext h2)))
              · exact Or.inl (by omega)
        by_cases hlt : i.1 < q
        · have hn : ¬(idx i ∈ Atop ∨ idx i = a ∨ idx i = b) := by rw [hcond]; omega
          simp [hlt, hn]
        · have hy : idx i ∈ Atop ∨ idx i = a ∨ idx i = b := hcond.mpr (by omega)
          simp [hlt, hy]
      refine proper_coloring_of_parity_split hdeg hg hV' (by omega) ?_ ?_ ?_ ?_
      · intro v hv
        rw [weightedDegree_triStarWeighting_of_ne hdeg hadj_ab ha_ne hb_ne ha_not_Atop hb_not_Atop
          ((hV' v).mp hv).1]
        split_ifs <;> omega
      · intro v hv hvV'
        rw [weightedDegree_triStarWeighting_of_ne hdeg hadj_ab ha_ne hb_ne ha_not_Atop
          hb_not_Atop hv]
        have hnot : ¬(v ∈ Atop ∨ v = a ∨ v = b) := by
          rintro (h1 | rfl | rfl)
          · exact hvV' (hAtop_sub h1)
          · exact hvV' ha_V'
          · exact hvV' hb_V'
        simp [hnot]
      · intro v hv
        obtain ⟨i, rfl⟩ := hidx_surj v hv
        rw [hval_center, hval_idx i]; split_ifs <;> omega
      · intro u v huV' hvV' hadj
        obtain ⟨iu, rfl⟩ := hidx_surj u huV'
        obtain ⟨iv, rfl⟩ := hidx_surj v hvV'
        have hne : iu.1 ≠ iv.1 := fun heq ↦ G.ne_of_adj hadj (congrArg idx (Fin.ext heq))
        rw [hval_idx iu, hval_idx iv]; split_ifs <;> omega
  · -- Subcase 2c(i): `¬G.Adj a b`. Use `starWeighting v₀ (insert a Atop)`.
    let A' : Finset V := insert a Atop
    have hA'_sub : A' ⊆ V' := Finset.insert_subset ha_V' hAtop_sub
    have hv₀_not_A' : v₀ ∉ A' := fun hm ↦ ((hV' v₀).mp (hA'_sub hm)).1 rfl
    have hcard_A' : #A' = q := by
      rw [Finset.card_insert_of_notMem ha_not_Atop, hcard_Atop]; omega
    let h := starWeighting (G := G) v₀ A'
    refine ⟨h, starWeighting_le_two v₀ A', ?_, ?_, ?_, ?_⟩
    · intro u v hadj hu hv _; rw [starWeighting_get_of_ne v₀ A' hadj hu hv]; omega
    · intro u v hadj hu hv _; exact starWeighting_get_of_ne v₀ A' hadj hu hv
    · intro v hv
      have hvne : v ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ v).mp hv)).symm
      rw [weightedDegree_starWeighting_of_ne hdeg hvne]; split_ifs <;> simp
    · have hval_center : h.weightedDegree v₀ = 2 * q := by
        rw [weightedDegree_starWeighting_center hdeg hv₀_not_A', hcard_A']
      have hval_idx : ∀ i : Fin m',
          g (idx i) + h.weightedDegree (idx i) =
            if i.1 = q ∨ q + 2 ≤ i.1 then g v₀ + 2 * i.1 + 2 else g v₀ + 2 * i.1 := by
        intro i
        have hine : idx i ≠ v₀ := ((hV' (idx i)).mp (hidx_mem i)).1
        rw [weightedDegree_starWeighting_of_ne hdeg hine, hg_exact i]
        have hmemA' : idx i ∈ A' ↔ i.1 = q ∨ q + 2 ≤ i.1 := by
          simp only [A', Finset.mem_insert, hAtop_mem]
          constructor
          · rintro (heq | hge)
            · left; have := congrArg Fin.val (hidx_inj heq); simpa [p₀] using this
            · exact Or.inr hge
          · rintro (heq | hge)
            · exact Or.inl (congrArg idx (Fin.ext heq))
            · exact Or.inr hge
        by_cases hc : i.1 = q ∨ q + 2 ≤ i.1
        · simp [hmemA'.mpr hc, hc]
        · have hn : idx i ∉ A' := fun hm ↦ hc (hmemA'.mp hm)
          simp [hn, hc]
      refine proper_coloring_of_parity_split hdeg hg hV' (by omega) ?_ ?_ ?_ ?_
      · intro v hv
        rw [weightedDegree_starWeighting_of_ne hdeg ((hV' v).mp hv).1]; split_ifs <;> omega
      · intro v hv hvV'
        rw [weightedDegree_starWeighting_of_ne hdeg hv]
        have hvA : v ∉ A' := fun hm ↦ hvV' (hA'_sub hm)
        simp [hvA]
      · intro v hv
        obtain ⟨i, rfl⟩ := hidx_surj v hv
        rw [hval_center, hval_idx i]; split_ifs <;> omega
      · intro u v huV' hvV' hadj
        obtain ⟨iu, rfl⟩ := hidx_surj u huV'
        obtain ⟨iv, rfl⟩ := hidx_surj v hvV'
        have hne : iu.1 ≠ iv.1 := fun heq ↦ G.ne_of_adj hadj (congrArg idx (Fin.ext heq))
        have hnot_ab : ¬(iu.1 = q ∧ iv.1 = q + 1) := by
          rintro ⟨hiu, hiv⟩
          have h1 : idx iu = a := congrArg idx (Fin.ext (show iu.1 = p₀.1 from hiu))
          have h2 : idx iv = b := congrArg idx (Fin.ext (show iv.1 = p₁.1 from hiv))
          exact hadj_ab (h1 ▸ h2 ▸ hadj)
        have hnot_ba : ¬(iu.1 = q + 1 ∧ iv.1 = q) := by
          rintro ⟨hiu, hiv⟩
          have h1 : idx iu = b := congrArg idx (Fin.ext (show iu.1 = p₁.1 from hiu))
          have h2 : idx iv = a := congrArg idx (Fin.ext (show iv.1 = p₀.1 from hiv))
          exact hadj_ab (h1 ▸ h2 ▸ hadj).symm
        rw [hval_idx iu, hval_idx iv]; split_ifs <;> omega

/-- If a monotone map `f : Fin m' → ℕ` hits every value `b + 2 * y` for `y < m'`, then
`f i = b + 2 * i.1` for all `i : Fin m'`. -/
private lemma eq_arithmetic_progression_of_monotone {m' b : ℕ} {f : Fin m' → ℕ}
    (hf_mono : ∀ i j : Fin m', i ≤ j → f i ≤ f j)
    (hf_hit : ∀ y < m', ∃ i : Fin m', f i = b + 2 * y) :
    ∀ i : Fin m', f i = b + 2 * i.1 := by
  have hsub :
      (Finset.range m').image (fun y ↦ b + 2 * y) ⊆ Finset.univ.image f := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hf_hit y (Finset.mem_range.mp hy)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hinj_y : Function.Injective (fun y ↦ b + 2 * y) := by
    intro y₁ y₂ hab
    dsimp only at hab
    omega
  have hcard_lhs : #((Finset.range m').image (fun y ↦ b + 2 * y)) = m' := by
    rw [Finset.card_image_of_injective _ hinj_y, Finset.card_range]
  have hcard_rhs : #(Finset.univ.image f) ≤ m' := (Finset.card_image_le).trans (by simp)
  have him_eq : Finset.univ.image f = (Finset.range m').image (fun y ↦ b + 2 * y) :=
    (Finset.eq_of_subset_of_card_le hsub (hcard_lhs.symm ▸ hcard_rhs)).symm
  have hcard_eq : #(Finset.univ.image f) = #(Finset.univ : Finset (Fin m')) := by
    rw [him_eq, hcard_lhs, Finset.card_univ, Fintype.card_fin]
  have hfinj : Function.Injective f := by
    intro i j hij
    exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hstrict : ∀ i j : Fin m', i < j → f i < f j := fun i j hij ↦
    lt_of_le_of_ne (hf_mono i j (le_of_lt hij)) fun heq ↦ ne_of_lt hij (hfinj heq)
  have hform : ∀ i : Fin m', ∃ y < m', f i = b + 2 * y := by
    intro i
    have hmem : f i ∈ (Finset.range m').image (fun y ↦ b + 2 * y) := by
      rw [← him_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
    exact ⟨y, Finset.mem_range.mp hy, hy_eq.symm⟩
  have hge : ∀ (k : ℕ) (hk : k < m'), b + 2 * k ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨y, _, hy⟩ := hform ⟨0, hk⟩
      omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt := hstrict ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      obtain ⟨y₁, _, hy₁⟩ := hform ⟨k, by omega⟩
      obtain ⟨y₂, _, hy₂⟩ := hform ⟨k + 1, hk⟩
      omega
  have hle : ∀ (k : ℕ) (hk : k < m'), f ⟨k, hk⟩ ≤ b + 2 * k := by
    suffices ∀ (d : ℕ) (hd : d < m'), f ⟨m' - 1 - d, by omega⟩ ≤ b + 2 * (m' - 1 - d) by
      intro k hk
      have h := this (m' - 1 - k) (by omega)
      have hidx_eq : (⟨m' - 1 - (m' - 1 - k), by omega⟩ : Fin m') = ⟨k, hk⟩ :=
        Fin.ext (show m' - 1 - (m' - 1 - k) = k by omega)
      rw [hidx_eq] at h
      omega
    intro d
    induction d with
    | zero =>
      intro hd
      obtain ⟨y, _, hy⟩ := hform ⟨m' - 1 - 0, by omega⟩
      omega
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      have hlt := hstrict ⟨m' - 1 - (d + 1), by omega⟩ ⟨m' - 1 - d, by omega⟩
        (by change m' - 1 - (d + 1) < m' - 1 - d; omega)
      obtain ⟨y₁, _, hy₁⟩ := hform ⟨m' - 1 - (d + 1), by omega⟩
      obtain ⟨y₂, _, hy₂⟩ := hform ⟨m' - 1 - d, by omega⟩
      omega
  intro ⟨k, hk⟩
  exact le_antisymm (hle k hk) (hge k hk)

/-- A downward-closed subset `S ⊆ Fin m'` coincides with `{i | i.1 < #S}`. -/
private lemma mem_downward_closed_fin_iff {m' : ℕ} {S : Finset (Fin m')}
    (hdown : ∀ i j : Fin m', i ≤ j → j ∈ S → i ∈ S) (i : Fin m') :
    i ∈ S ↔ i.1 < #S := by
  set c := #S
  have hc_le : c ≤ m' := (Finset.card_le_univ S).trans (by simp)
  have hcard_c : #(Finset.univ.filter (fun j : Fin m' ↦ j.1 < c)) = c := by
    have hbij : #(Finset.univ.filter (fun j : Fin m' ↦ j.1 < c)) = #(Finset.range c) := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have hkc : k < c := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, by simp [hkc], rfl⟩
    rw [hbij, Finset.card_range]
  have hSeq : S = Finset.univ.filter (fun j : Fin m' ↦ j.1 < c) := by
    by_contra hne
    have hnot_sub : ¬(S ⊆ Finset.univ.filter (fun j : Fin m' ↦ j.1 < c)) := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_c))
    rw [Finset.subset_iff] at hnot_sub
    push Not at hnot_sub
    obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := hnot_sub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀_not
    have hle_sub : Finset.univ.filter (fun j : Fin m' ↦ j.1 ≤ j₀.1) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown j j₀ hj hj₀_mem
    have hcard_le_j : #(Finset.univ.filter (fun j : Fin m' ↦ j.1 ≤ j₀.1)) = j₀.1 + 1 := by
      have hbij :
          #(Finset.univ.filter (fun j : Fin m' ↦ j.1 ≤ j₀.1)) = #(Finset.range (j₀.1 + 1)) := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hkj : k < j₀.1 + 1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hle_sub
    rw [hcard_le_j] at hle
    omega
  rw [hSeq]
  simp

end Helpers

/-- Let `G` be a finite simple graph on at least `3` vertices with a vertex `v₀` of degree
`|V| - 1`, and let `g : V → ℕ` satisfy `g u ≠ g v` for every edge `{u, v}` inside the
neighborhood `N(v₀)`. Then there exists an edge weighting `h : E(G) → {0, 1, 2}` such that:
- `h(e) ≤ 1` on edges `e = {u, v}` not incident to `v₀` with `g u + g v` even,
- `h(e) = 0` on edges `e = {u, v}` not incident to `v₀` with `g u + g v` odd,
- every neighbor `v` of `v₀` has weighted degree `0` or `2` under `h`, and
- `v ↦ g v + h.weightedDegree v` is a proper vertex coloring of `G`. -/
theorem exists_singleVertex_adjustment [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) (v₀ : V)
    (hdeg : G.degree v₀ = Fintype.card V - 1) (g : V → ℕ)
    (hg : ∀ ⦃u v : V⦄, u ∈ G.neighborFinset v₀ → v ∈ G.neighborFinset v₀ → G.Adj u v → g u ≠ g v) :
    ∃ h : G.EdgeLabeling ℕ,
      (∀ e : G.edgeSet, h e ≤ 2) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Even (g u + g v) →
        h.get u v hadj ≤ 1) ∧
      (∀ ⦃u v : V⦄ (hadj : G.Adj u v), u ≠ v₀ → v ≠ v₀ → Odd (g u + g v) →
        h.get u v hadj = 0) ∧
      (∀ v ∈ G.neighborFinset v₀, h.weightedDegree v = 0 ∨ h.weightedDegree v = 2) ∧
      (∀ ⦃u v : V⦄, G.Adj u v →
        g u + h.weightedDegree u ≠ g v + h.weightedDegree v) := by
  classical
  let V' : Finset V := Finset.univ.filter (fun v ↦ v ≠ v₀ ∧ g v % 2 = g v₀ % 2)
  have hV'_mem : ∀ v : V, v ∈ V' ↔ v ≠ v₀ ∧ g v % 2 = g v₀ % 2 := fun v ↦ by simp [V']
  -- Case 0: `g v₀` already differs from `g v` for every `v ≠ v₀`; take `h ≡ 0`.
  by_cases h0 : ∀ v : V, v ≠ v₀ → g v₀ ≠ g v
  · refine ⟨starWeighting v₀ ∅, starWeighting_satisfies hdeg hg hV'_mem (Finset.empty_subset V')
      (fun _ _ _ _ _ h ↦ nomatch h) ?_⟩
    intro v hv
    simpa using h0 v ((hV'_mem v).mp hv).1
  -- Otherwise there exists some `vstar ≠ v₀` with `g v₀ = g vstar`.
  push Not at h0
  obtain ⟨vstar, hvstar_ne, hvstar_eq⟩ := h0
  have hvstar_mem : vstar ∈ V' := (hV'_mem vstar).mpr ⟨hvstar_ne, by rw [hvstar_eq]⟩
  have hm'_pos : 0 < #V' := Finset.card_pos.mpr ⟨vstar, hvstar_mem⟩
  -- Case 1: `#V' = 1`.
  by_cases hm'1 : #V' = 1
  · exact case_card_eq_one hcard hdeg hg hV'_mem hvstar_mem hvstar_eq hm'1
  -- Case 2: `m' := #V' ≥ 2`. Sort `V'` in nondecreasing order of `g`.
  set m' := #V' with hm'_def
  have hm'2 : 2 ≤ m' := by omega
  obtain ⟨e, he_mono⟩ := exists_sorted_equiv V' g
  let idx : Fin m' → V := fun i ↦ (e i).1
  have hidx_mem : ∀ i : Fin m', idx i ∈ V' := fun i ↦ (e i).2
  have hidx_inj : Function.Injective idx := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hidx_mono : ∀ i j : Fin m', i ≤ j → g (idx i) ≤ g (idx j) := he_mono
  have hidx_surj : ∀ v ∈ V', ∃ i : Fin m', idx i = v := fun v hv ↦
    ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  let A_of : ℕ → Finset V := fun j ↦ (Finset.univ.filter (fun i : Fin m' ↦ j ≤ i.1)).image idx
  have hA_sub : ∀ j, A_of j ⊆ V' := by
    intro j w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hidx_mem i
  have hA_mem : ∀ j (i : Fin m'), idx i ∈ A_of j ↔ j ≤ i.1 := by
    intro j i
    simp only [A_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ (hidx_inj heq) ▸ hk, fun hi ↦ ⟨i, hi, rfl⟩⟩
  have hA_card : ∀ j ≤ m', #(A_of j) = m' - j := by
    intro j hj
    rw [Finset.card_image_of_injective _ hidx_inj]
    have hbij : #(Finset.univ.filter (fun i : Fin m' ↦ j ≤ i.1)) = #(Finset.Ico j m') := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨hjk, hkm⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkm⟩, by simp [hjk], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hA_mono : ∀ j, ∀ u ∈ V', ∀ v ∈ V', g u < g v → u ∈ A_of j → v ∈ A_of j := by
    intro j u hu v hv hlt huA
    obtain ⟨iu, rfl⟩ := hidx_surj u hu
    obtain ⟨iv, rfl⟩ := hidx_surj v hv
    have hi_le : iu ≤ iv := by
      by_contra hnot
      have := hidx_mono iv iu (le_of_not_ge hnot); omega
    exact (hA_mem j iv).mpr (le_trans ((hA_mem j iu).mp huA) hi_le)
  -- Define `x ≥ 1` minimal such that `∀ i, g (idx i) ≠ g v₀ + 2 * x`.
  have hx_exists : ∃ x : ℕ, 1 ≤ x ∧ ∀ i : Fin m', g (idx i) ≠ g v₀ + 2 * x := by
    have hnot_surj : ¬(∀ y ∈ Finset.range (m' + 1), ∃ i : Fin m', g (idx i) = g v₀ + 2 * y) := by
      intro hsurj
      have hsub :
          (Finset.range (m' + 1)).image (fun y ↦ g v₀ + 2 * y) ⊆
            Finset.univ.image (fun i : Fin m' ↦ g (idx i)) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        obtain ⟨i, hi⟩ := hsurj y hy
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      have hinj : Function.Injective (fun y ↦ g v₀ + 2 * y) := by
        intro y₁ y₂ hab; dsimp only at hab; omega
      have hcard_le :
          #(Finset.range (m' + 1)) ≤ #(Finset.univ.image (fun i : Fin m' ↦ g (idx i))) :=
        (Finset.card_image_of_injective _ hinj).symm ▸ Finset.card_le_card hsub
      have hcard_im : #(Finset.univ.image (fun i : Fin m' ↦ g (idx i))) ≤ m' :=
        (Finset.card_image_le).trans (by simp)
      rw [Finset.card_range] at hcard_le; omega
    push Not at hnot_surj
    obtain ⟨y, _, hy⟩ := hnot_surj
    have hy_pos : 1 ≤ y := by
      by_contra h0
      have hy0 : y = 0 := by omega
      subst hy0
      obtain ⟨istar, histar⟩ := hidx_surj vstar hvstar_mem
      have := hy istar; rw [histar] at this; omega
    exact ⟨y, hy_pos, hy⟩
  let x : ℕ := Nat.find hx_exists
  have hx_spec : 1 ≤ x ∧ ∀ i : Fin m', g (idx i) ≠ g v₀ + 2 * x := Nat.find_spec hx_exists
  have hx_min : ∀ y : ℕ, y < x → ∃ i : Fin m', g (idx i) = g v₀ + 2 * y := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      obtain ⟨istar, histar⟩ := hidx_surj vstar hvstar_mem
      exact ⟨istar, by rw [histar]; omega⟩
    · have hnot := Nat.find_min hx_exists hy
      push Not at hnot; exact hnot (by omega)
  have hx_le : x ≤ m' := by
    by_contra hgt
    have hsub :
        (Finset.range (m' + 1)).image (fun y ↦ g v₀ + 2 * y) ⊆
          Finset.univ.image (fun i : Fin m' ↦ g (idx i)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hx_min y (by have := Finset.mem_range.mp hy; omega)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hinj : Function.Injective (fun y ↦ g v₀ + 2 * y) := by
      intro y₁ y₂ hab; dsimp only at hab; omega
    have hcard_le :
        #(Finset.range (m' + 1)) ≤ #(Finset.univ.image (fun i : Fin m' ↦ g (idx i))) :=
      (Finset.card_image_of_injective _ hinj).symm ▸ Finset.card_le_card hsub
    have hcard_im : #(Finset.univ.image (fun i : Fin m' ↦ g (idx i))) ≤ m' :=
      (Finset.card_image_le).trans (by simp)
    rw [Finset.card_range] at hcard_le; omega
  let Slt : Finset (Fin m') := Finset.univ.filter (fun i : Fin m' ↦ g (idx i) < g v₀ + 2 * x)
  let c : ℕ := #Slt
  have hSlt_iff : ∀ i : Fin m', g (idx i) < g v₀ + 2 * x ↔ i.1 < c := by
    intro i
    have hdown : ∀ j k : Fin m', j ≤ k → k ∈ Slt → j ∈ Slt := by
      intro j k hjk hk
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_le_of_lt (hidx_mono j k hjk) hk
    simpa [Slt] using mem_downward_closed_fin_iff hdown i
  -- Subcase 2a: `c ≤ m' - x`. Use `h_{m' - x}`.
  by_cases h2a : c ≤ m' - x
  · refine ⟨starWeighting v₀ (A_of (m' - x)),
      starWeighting_satisfies hdeg hg hV'_mem (hA_sub _) (hA_mono _) ?_⟩
    have hcardA : #(A_of (m' - x)) = x := by rw [hA_card (m' - x) (by omega)]; omega
    intro v hv
    obtain ⟨i, rfl⟩ := hidx_surj v hv
    rw [hcardA]
    simp only [hA_mem]
    by_cases hi : m' - x ≤ i.1
    · simp only [hi, ↓reduceIte]
      have hnotlt : ¬(g (idx i) < g v₀ + 2 * x) := by rw [hSlt_iff]; omega
      omega
    · simp only [hi, ↓reduceIte, add_zero]
      exact (hx_spec.2 i).symm
  -- Subcase 2b: `c > m' - x` and `x < m'`. Use `h_{m' - x - 1}`.
  by_cases h2b : x < m'
  · refine ⟨starWeighting v₀ (A_of (m' - x - 1)),
      starWeighting_satisfies hdeg hg hV'_mem (hA_sub _) (hA_mono _) ?_⟩
    have hcardA : #(A_of (m' - x - 1)) = x + 1 := by rw [hA_card (m' - x - 1) (by omega)]; omega
    intro v hv
    obtain ⟨i, rfl⟩ := hidx_surj v hv
    rw [hcardA]
    simp only [hA_mem]
    by_cases hi : m' - x - 1 ≤ i.1
    · simp only [hi, ↓reduceIte]
      have hne := hx_spec.2 i; omega
    · simp only [hi, ↓reduceIte, add_zero]
      have hlt : g (idx i) < g v₀ + 2 * x := (hSlt_iff i).mpr (by omega)
      omega
  -- Subcase 2c: `x = m'`, so `g (idx i) = g v₀ + 2 * i.1`.
  have hxm' : x = m' := by omega
  have hg_exact : ∀ i : Fin m', g (idx i) = g v₀ + 2 * i.1 :=
    eq_arithmetic_progression_of_monotone hidx_mono (fun y hy ↦ hx_min y (by omega))
  by_cases hm'_even : Even m'
  · obtain ⟨q, hq⟩ := hm'_even
    refine ⟨starWeighting v₀ (A_of q),
      starWeighting_satisfies hdeg hg hV'_mem (hA_sub _) (hA_mono _) ?_⟩
    have hcardA : #(A_of q) = q := by rw [hA_card q (by omega)]; omega
    intro v hv
    obtain ⟨i, rfl⟩ := hidx_surj v hv
    rw [hcardA, hg_exact i]
    simp only [hA_mem]
    split_ifs <;> omega
  · have hm'_odd : m' % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m' with h0 | h1
      · exact False.elim (hm'_even ⟨m' / 2, by omega⟩)
      · exact h1
    exact case_odd_progression hdeg hg hV'_mem (q := m' / 2) (by omega) (by omega)
      hidx_mem hidx_inj hidx_surj hg_exact

section Witness

/-- The 4-vertex paw graph on `Fin 4`: vertex `0` is universal (adjacent to `1`, `2`, and `3`),
while inside the neighborhood `{1, 2, 3}` only `1` and `2` are adjacent and `3` has degree `1`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Defining characterization of adjacency in `pawGraph`. -/
theorem pawGraph_adj_def (u v : Fin 4) :
    pawGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) :=
  Iff.rfl

@[simp, grind =]
theorem pawGraph_adj_iff {u v : Fin 4} :
    pawGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) :=
  Iff.rfl

/-- Decidable adjacency instance for `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))))

/-- The paw graph on `Fin 4` is non-edgeless (`pawGraph.Adj 0 1` holds). -/
theorem pawGraph_ne_bot : pawGraph ≠ ⊥ := by
  intro h
  have hadj : pawGraph.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- The paw graph on `Fin 4` is non-complete (`1` and `3` are non-adjacent in `N(0)`). -/
theorem pawGraph_ne_top : pawGraph ≠ ⊤ := by
  intro h
  have hnot : ¬ pawGraph.Adj 1 3 := by decide
  rw [h] at hnot
  exact hnot (by decide)

/-- Vertex `0` is universal in `pawGraph`, with degree `3 = Fintype.card (Fin 4) - 1`. -/
theorem degree_pawGraph_zero : pawGraph.degree 0 = 3 := by
  decide

/-- Concrete non-degenerate witness on `Fin 4`: on the non-complete, non-edgeless paw graph
`pawGraph` with universal vertex `0` (`pawGraph.degree 0 = 3 = Fintype.card (Fin 4) - 1`) and
vertex assignment `g = (2, 2, 4, 2)` (which properly colors the non-complete neighborhood
`{1, 2, 3}` while having color conflicts with `0` at `1` and `3`), there exists a `{0, 1, 2}`-edge
weighting `h : pawGraph.EdgeLabeling ℕ` satisfying all four single-vertex adjustment conditions. -/
theorem exists_pawGraph_adjustment :
    let g : Fin 4 → ℕ := fun i ↦ if i = 2 then 4 else 2
    ∃ h : pawGraph.EdgeLabeling ℕ,
      (∀ e : pawGraph.edgeSet, h e ≤ 2) ∧
      (∀ ⦃u v : Fin 4⦄ (hadj : pawGraph.Adj u v), u ≠ 0 → v ≠ 0 → Even (g u + g v) →
        h.get u v hadj ≤ 1) ∧
      (∀ ⦃u v : Fin 4⦄ (hadj : pawGraph.Adj u v), u ≠ 0 → v ≠ 0 → Odd (g u + g v) →
        h.get u v hadj = 0) ∧
      (∀ v ∈ pawGraph.neighborFinset 0, h.weightedDegree v = 0 ∨ h.weightedDegree v = 2) ∧
      (∀ ⦃u v : Fin 4⦄, pawGraph.Adj u v →
        g u + h.weightedDegree u ≠ g v + h.weightedDegree v) :=
  exists_singleVertex_adjustment (G := pawGraph) (by decide) 0 (by decide)
    (fun i ↦ if i = 2 then 4 else 2) (by decide)

end Witness

end Papers.arxiv_2202_02788.FourEdgeWeighting
