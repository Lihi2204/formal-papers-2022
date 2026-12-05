module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09993.BridgeExtremal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle-Rerouting Degree-Reduction Bounds ($\gamma$-, $\alpha$-, and Vertex-Merge Switches)

Establishes strict Sombor index decrease lemmas for the generalized cycle-rerouting switches used
in Lemma 1 and Claim 1 of Sakander Hayat, Muhammad
Arshad, and Kinkar Chandra Das, *On the Sombor index of graphs with given connectivity and number
of bridges* (`arXiv:2208.09993`, Section 3):

- `cycle_exists_two_neighbors`: any vertex on a cycle `C` has two distinct incident edges in
  `C.edges`.
- `somborIndex_gammaSwitch_general_lt`: generalized $\gamma$-switch strictly
  decreases `somborIndex`.
- `somborIndex_vertexCycleMerge_lt`: replacing two incident cycle edges `s(u_1, u_2)` and
  `s(u_1, v_2)` by `s(u_2, v_2)` strictly decreases `somborIndex`.
- `somborIndex_alphaSwitch_general_lt`: generalized $\alpha$-switch strictly
  decreases `somborIndex`.

## Main declarations

- `Papers.arxiv_2208_09993.cycle_exists_two_neighbors`
- `Papers.arxiv_2208_09993.somborIndex_gammaSwitch_general_lt`
- `Papers.arxiv_2208_09993.somborIndex_vertexCycleMerge_lt`
- `Papers.arxiv_2208_09993.somborIndex_alphaSwitch_general_lt`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3:
  `somborIndex_gammaSwitch_general_lt`, `somborIndex_vertexCycleMerge_lt`,
  `somborIndex_alphaSwitch_general_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Cycle Neighbors and Generalized $\gamma$-, Merge-, and $\alpha$-Switches -/

section CycleSwitches

/-- Any vertex `u₁` on a cycle `C` has two distinct neighbors `w_a ≠ w_b` with edges in
`C.edges`. -/
theorem cycle_exists_two_neighbors {V : Type*} {G : SimpleGraph V}
    {u₀ u₁ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hu₁ : u₁ ∈ C.support) :
    ∃ w_a w_b : V, w_a ≠ w_b ∧ s(u₁, w_a) ∈ C.edges ∧ s(u₁, w_b) ∈ C.edges := by
  classical
  obtain ⟨hC', hedges_iff⟩ := rotate_isCycle hC hu₁
  let C' : G.Walk u₁ u₁ := (C.dropUntil u₁ hu₁).append (C.takeUntil u₁ hu₁)
  rw [show (C.dropUntil u₁ hu₁).append (C.takeUntil u₁ hu₁) = C' from rfl] at hC' hedges_iff
  rcases hC'_eq : C' with _ | @⟨_, w_a, _, hadj_a, q⟩
  · exfalso; exact hC'.ne_nil hC'_eq
  rw [hC'_eq] at hC' hedges_iff
  rcases hq_rev : q.reverse with _ | @⟨_, w_b, _, hadj_b, q'⟩
  · have hq_nil : q = Walk.nil := by
      have := congrArg Walk.reverse hq_rev
      simpa using this
    subst hq_nil
    exact absurd rfl (G.ne_of_adj hadj_a)
  have hq_eq : q = q'.reverse.append (Walk.cons hadj_b.symm Walk.nil) := by
    have := congrArg Walk.reverse hq_rev
    simpa [Walk.reverse_cons] using this
  have hwa_mem : s(u₁, w_a) ∈ C.edges := (hedges_iff _).mp (by simp [Walk.edges_cons])
  have hwb_mem : s(u₁, w_b) ∈ C.edges := by
    refine (hedges_iff _).mp ?_
    rw [Walk.edges_cons, List.mem_cons]
    right
    rw [hq_eq, Walk.edges_append, List.mem_append]
    right
    simp [Sym2.eq_swap]
  have hne_ab : w_a ≠ w_b := by
    rintro rfl
    have htr := hC'.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at htr
    apply htr.1
    rw [hq_eq, Walk.edges_append, List.mem_append]
    right
    simp [Sym2.eq_swap]
  exact ⟨w_a, w_b, hne_ab, hwa_mem, hwb_mem⟩

private lemma edgeFinset_sdiff_eq_of_switchEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (D A : Finset (Sym2 V))
    (hadj' : ∀ a b : V, G'.Adj a b ↔ (G.Adj a b ∧ s(a, b) ∉ D) ∨ (s(a, b) ∈ A ∧ a ≠ b))
    (hA_notG : ∀ e ∈ A, e ∉ G.edgeSet) :
    G.edgeFinset \ D = G'.edgeFinset \ A := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
      mem_edgeSet, mem_edgeSet, hadj']
    constructor
    · rintro ⟨hadj, hnotD⟩
      exact ⟨Or.inl ⟨hadj, hnotD⟩, fun hA ↦ hA_notG s(a, b) hA hadj⟩
    · rintro ⟨⟨hadj, hnotD⟩ | ⟨hA, _⟩, hnotA⟩
      · exact ⟨hadj, hnotD⟩
      · exact absurd hA hnotA

/-- Generalized $\gamma$-operation: deleting two non-adjacent edges
`s(u_prev, u_r)` and `s(u_1, u_l)` and adding `s(u_prev, u_l)` strictly decreases `somborIndex`. -/
theorem somborIndex_gammaSwitch_general_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_prev u_r u_1 u_l : V}
    [DecidableRel (gammaSwitch G u_prev u_r u_1 u_l).Adj]
    (h_adj_pr : G.Adj u_prev u_r) (h_adj_1l : G.Adj u_1 u_l)
    (h_not_pl : ¬ G.Adj u_prev u_l)
    (h_nodup : ([u_prev, u_r, u_1, u_l] : List V).Nodup) :
    (gammaSwitch G u_prev u_r u_1 u_l).somborIndex < G.somborIndex := by
  classical
  let G' := gammaSwitch G u_prev u_r u_1 u_l
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_prev, u_r) ∨ s(a, b) = s(u_1, u_l))) ∨
      (s(a, b) = s(u_prev, u_l) ∧ a ≠ b) :=
    fun a b ↦ by simp only [G', gammaSwitch_adj]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h_nodup
  rcases h_nodup with ⟨⟨hpr, hp1, hpl⟩, ⟨hr1, hrl⟩, h1l, _⟩
  have h_deg_le : ∀ z, G'.degree z ≤ G.degree z := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hz_p : z = u_prev
    · rw [hz_p]
      have heq : G'.neighborFinset u_prev = insert u_l ((G.neighborFinset u_prev).erase u_r) := by
        ext w
        rw [mem_neighborFinset, hadj'_iff]
        simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨fun hwur ↦ hnot (Or.inl (by rw [hwur])), hw⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 hpl
        · rintro (rfl | ⟨hwur, hw⟩)
          · exact Or.inr ⟨rfl, hpl⟩
          · refine Or.inl ⟨hw, ?_⟩
            rintro (h1 | h2)
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact hwur h2'
              · exact hpr h1'
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hp1 h1'
              · exact hpl h1'
      rw [heq, Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u_prev u_r).mpr h_adj_pr)]
      · have hpos : 1 ≤ (G.neighborFinset u_prev).card :=
          Finset.one_le_card.mpr ⟨u_r, (G.mem_neighborFinset u_prev u_r).mpr h_adj_pr⟩
        omega
      · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
        exact fun _ h ↦ h_not_pl h
    · by_cases hz_l : z = u_l
      · rw [hz_l]
        have heq : G'.neighborFinset u_l = insert u_prev ((G.neighborFinset u_l).erase u_1) := by
          ext w
          rw [mem_neighborFinset, hadj'_iff]
          simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
            · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inr (by rw [hwu1, Sym2.eq_swap])), hw⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm hpl
              · exact Or.inl h2
          · rintro (rfl | ⟨hwu1, hw⟩)
            · exact Or.inr ⟨Sym2.eq_swap, Ne.symm hpl⟩
            · refine Or.inl ⟨hw, ?_⟩
              rintro (h1 | h2)
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hpl h1'.symm
                · exact hrl h1'.symm
              · rw [Sym2.eq_iff] at h2
                rcases h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact h1l h1'.symm
                · exact hwu1 h2'
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ((G.mem_neighborFinset u_l u_1).mpr h_adj_1l.symm)]
        · have hpos : 1 ≤ (G.neighborFinset u_l).card :=
            Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset u_l u_1).mpr h_adj_1l.symm⟩
          omega
        · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
          exact fun _ h ↦ h_not_pl h.symm
      · refine Finset.card_le_card fun w hw ↦ ?_
        rw [mem_neighborFinset, hadj'_iff] at hw
        rw [mem_neighborFinset]
        rcases hw with ⟨hw, _⟩ | ⟨heq, _⟩
        · exact hw
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hz_p h1
          · exact hz_l h1
  let KG : Finset (Sym2 V) := {s(u_prev, u_r), s(u_1, u_l)}
  let KG' : Finset (Sym2 V) := {s(u_prev, u_l)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_singleton] at he
    subst he
    exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, hpl⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' :=
    edgeFinset_sdiff_eq_of_switchEdges G G' KG KG'
      (fun a b ↦ by
        simp only [hadj'_iff, KG, KG', Finset.mem_insert, Finset.mem_singleton])
      fun e he ↦ by simp only [KG', Finset.mem_singleton] at he; subst he; exact h_not_pl
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq
    (fun u v _ ↦ ⟨h_deg_le u, h_deg_le v⟩) ?_
  have h12 : s(u_prev, u_r) ≠ s(u_1, u_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hp1 h
    · exact hpl h
  have hsum_KG :
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G.degree u_prev : ℝ) ^ 2 + (G.degree u_r : ℝ) ^ 2) +
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_l : ℝ) ^ 2) := by
    simp only [KG]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) := by
    simp only [KG', Finset.sum_singleton, Sym2.lift_mk]
  rw [hsum_KG, hsum_KG']
  have h_le_add :
      Real.sqrt ((G'.degree u_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_prev : ℝ) ^ 2 + (G.degree u_l : ℝ) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le u_prev)) 2
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le u_l)) 2
  have hur_pos : 1 ≤ G.degree u_r := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u_prev, (G.mem_neighborFinset u_r u_prev).mpr h_adj_pr.symm⟩
  have hu1_pos : 1 ≤ G.degree u_1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u_l, (G.mem_neighborFinset u_1 u_l).mpr h_adj_1l⟩
  have htri := somborIndex_triangle_switch_lt (a := G.degree u_prev) (b := G.degree u_l)
    hur_pos hu1_pos
  linarith

/-- Merging two incident cycle edges `s(u_1, u_2)` and `s(u_1, v_2)` into `s(u_2, v_2)` strictly
decreases `somborIndex`. -/
theorem somborIndex_vertexCycleMerge_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_1 u_2 v_2 : V}
    [DecidableRel (switchEdges G {s(u_1, u_2), s(u_1, v_2)} {s(u_2, v_2)}).Adj]
    (h_adj_u12 : G.Adj u_1 u_2) (h_adj_u1v2 : G.Adj u_1 v_2)
    (h_not_u2v2 : ¬ G.Adj u_2 v_2)
    (h_nodup : ([u_1, u_2, v_2] : List V).Nodup) :
    (switchEdges G {s(u_1, u_2), s(u_1, v_2)} {s(u_2, v_2)}).somborIndex < G.somborIndex := by
  classical
  let G' := switchEdges G {s(u_1, u_2), s(u_1, v_2)} {s(u_2, v_2)}
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_1, u_2) ∨ s(a, b) = s(u_1, v_2))) ∨
      (s(a, b) = s(u_2, v_2) ∧ a ≠ b) :=
    fun a b ↦ by
      simp only [G', switchEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h_nodup
  rcases h_nodup with ⟨⟨hu12, hu1v2⟩, hu2v2, _⟩
  have h_deg_le : ∀ z, G'.degree z ≤ G.degree z := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hz_u2 : z = u_2
    · rw [hz_u2]
      have heq : G'.neighborFinset u_2 = insert v_2 ((G.neighborFinset u_2).erase u_1) := by
        ext w
        rw [mem_neighborFinset, hadj'_iff]
        simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inl (by rw [hwu1, Sym2.eq_swap])), hw⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 hu2v2
        · rintro (rfl | ⟨hwu1, hw⟩)
          · exact Or.inr ⟨rfl, hu2v2⟩
          · refine Or.inl ⟨hw, ?_⟩
            rintro (h1 | h2)
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h1', _⟩ | ⟨_, h2'⟩
              · exact hu12 h1'.symm
              · exact hwu1 h2'
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hu12 h1'.symm
              · exact hu2v2 h1'
      rw [heq, Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm)]
      · have hpos : 1 ≤ (G.neighborFinset u_2).card :=
          Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm⟩
        omega
      · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
        exact fun _ h ↦ h_not_u2v2 h
    · by_cases hz_v2 : z = v_2
      · rw [hz_v2]
        have heq : G'.neighborFinset v_2 = insert u_2 ((G.neighborFinset v_2).erase u_1) := by
          ext w
          rw [mem_neighborFinset, hadj'_iff]
          simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
            · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inr (by rw [hwu1, Sym2.eq_swap])), hw⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm hu2v2
              · exact Or.inl h2
          · rintro (rfl | ⟨hwu1, hw⟩)
            · exact Or.inr ⟨Sym2.eq_swap, Ne.symm hu2v2⟩
            · refine Or.inl ⟨hw, ?_⟩
              rintro (h1 | h2)
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hu1v2 h1'.symm
                · exact hu2v2 h1'.symm
              · rw [Sym2.eq_iff] at h2
                rcases h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact hu1v2 h1'.symm
                · exact hwu1 h2'
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ((G.mem_neighborFinset v_2 u_1).mpr h_adj_u1v2.symm)]
        · have hpos : 1 ≤ (G.neighborFinset v_2).card :=
            Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset v_2 u_1).mpr h_adj_u1v2.symm⟩
          omega
        · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
          exact fun _ h ↦ h_not_u2v2 h.symm
      · refine Finset.card_le_card fun w hw ↦ ?_
        rw [mem_neighborFinset, hadj'_iff] at hw
        rw [mem_neighborFinset]
        rcases hw with ⟨hw, _⟩ | ⟨heq, _⟩
        · exact hw
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hz_u2 h1
          · exact hz_v2 h1
  let KG : Finset (Sym2 V) := {s(u_1, u_2), s(u_1, v_2)}
  let KG' : Finset (Sym2 V) := {s(u_2, v_2)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_singleton] at he
    subst he
    exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, hu2v2⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' :=
    edgeFinset_sdiff_eq_of_switchEdges G G' KG KG'
      (fun a b ↦ by
        simp only [hadj'_iff, KG, KG', Finset.mem_insert, Finset.mem_singleton])
      fun e he ↦ by simp only [KG', Finset.mem_singleton] at he; subst he; exact h_not_u2v2
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq
    (fun u v _ ↦ ⟨h_deg_le u, h_deg_le v⟩) ?_
  have h12 : s(u_1, u_2) ≠ s(u_1, v_2) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hu2v2 h
    · exact hu1v2 h
  have hsum_KG :
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) +
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) := by
    simp only [KG]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) := by
    simp only [KG', Finset.sum_singleton, Sym2.lift_mk]
  rw [hsum_KG, hsum_KG']
  have h_le_add :
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_2 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le u_2)) 2
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le v_2)) 2
  have hu1_pos : 1 ≤ G.degree u_1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u_2, (G.mem_neighborFinset u_1 u_2).mpr h_adj_u12⟩
  have htri := somborIndex_triangle_switch_lt (a := G.degree u_2) (b := G.degree v_2)
    hu1_pos hu1_pos
  have hcomm1 : Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) =
      Real.sqrt ((G.degree u_2 : ℝ) ^ 2 + (G.degree u_1 : ℝ) ^ 2) := by
    rw [add_comm ((G.degree u_1 : ℝ) ^ 2)]
  linarith

/-- Generalized $\alpha$-operation: when `G.degree u_1 ≤ G.degree v_1`,
replacing `{s(u_1, u_2), s(v_1, v_2), s(v_1, v_l)}` by `{s(u_2, v_2), s(u_1, v_l)}` strictly
decreases `somborIndex`. -/
theorem somborIndex_alphaSwitch_general_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_1 u_2 v_1 v_2 v_l : V}
    [DecidableRel (alphaSwitch G u_1 u_2 v_1 v_2 v_l).Adj]
    (h_adj_u12 : G.Adj u_1 u_2) (h_adj_v12 : G.Adj v_1 v_2) (h_adj_v1l : G.Adj v_1 v_l)
    (h_not_u2v2 : ¬ G.Adj u_2 v_2) (h_not_u1vl : ¬ G.Adj u_1 v_l)
    (h_nodup : ([u_1, u_2, v_1, v_2, v_l] : List V).Nodup)
    (h_deg_le_u1_v1 : G.degree u_1 ≤ G.degree v_1) :
    (alphaSwitch G u_1 u_2 v_1 v_2 v_l).somborIndex < G.somborIndex := by
  classical
  let G' := alphaSwitch G u_1 u_2 v_1 v_2 v_l
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_1, u_2) ∨ s(a, b) = s(v_1, v_2) ∨ s(a, b) = s(v_1, v_l))) ∨
      ((s(a, b) = s(u_2, v_2) ∨ s(a, b) = s(u_1, v_l)) ∧ a ≠ b) :=
    fun a b ↦ by simp only [G', alphaSwitch_adj]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h_nodup
  rcases h_nodup with ⟨⟨hu12, hu1v1, hu1v2, hu1vl⟩, ⟨hu2v1, hu2v2, hu2vl⟩,
    ⟨hv1v2, hv1vl⟩, hv2vl, _⟩
  have h_deg_le : ∀ z, G'.degree z ≤ G.degree z := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hz_u1 : z = u_1
    · rw [hz_u1]
      have heq : G'.neighborFinset u_1 = insert v_l ((G.neighborFinset u_1).erase u_2) := by
        ext w
        rw [mem_neighborFinset, hadj'_iff]
        simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨fun hwu2 ↦ hnot (Or.inl (by rw [hwu2])), hw⟩
          · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hu12
              · exact absurd h1 hu1v2
            · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inl h2
              · exact absurd h1 hu1vl
        · rintro (rfl | ⟨hwu2, hw⟩)
          · exact Or.inr ⟨Or.inr rfl, hu1vl⟩
          · refine Or.inl ⟨hw, ?_⟩
            rintro (h1 | h2 | h3)
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact hwu2 h2'
              · exact hu12 h1'
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hu1v1 h1'
              · exact hu1v2 h1'
            · rw [Sym2.eq_iff] at h3
              rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hu1v1 h1'
              · exact hu1vl h1'
      rw [heq, Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u_1 u_2).mpr h_adj_u12)]
      · have hpos : 1 ≤ (G.neighborFinset u_1).card :=
          Finset.one_le_card.mpr ⟨u_2, (G.mem_neighborFinset u_1 u_2).mpr h_adj_u12⟩
        omega
      · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
        exact fun _ h ↦ h_not_u1vl h
    · by_cases hz_u2 : z = u_2
      · rw [hz_u2]
        have heq : G'.neighborFinset u_2 = insert v_2 ((G.neighborFinset u_2).erase u_1) := by
          ext w
          rw [mem_neighborFinset, hadj'_iff]
          simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
            · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inl (by rw [hwu1, Sym2.eq_swap])), hw⟩
            · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inl h2
                · exact absurd h1 hu2v2
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 (Ne.symm hu12)
                · exact absurd h1 hu2vl
          · rintro (rfl | ⟨hwu1, hw⟩)
            · exact Or.inr ⟨Or.inl rfl, hu2v2⟩
            · refine Or.inl ⟨hw, ?_⟩
              rintro (h1 | h2 | h3)
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact hu12 h1'.symm
                · exact hwu1 h2'
              · rw [Sym2.eq_iff] at h2
                rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hu2v1 h1'
                · exact hu2v2 h1'
              · rw [Sym2.eq_iff] at h3
                rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hu2v1 h1'
                · exact hu2vl h1'
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ((G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm)]
        · have hpos : 1 ≤ (G.neighborFinset u_2).card :=
            Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm⟩
          omega
        · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
          exact fun _ h ↦ h_not_u2v2 h
      · by_cases hz_v2 : z = v_2
        · rw [hz_v2]
          have heq : G'.neighborFinset v_2 = insert u_2 ((G.neighborFinset v_2).erase v_1) := by
            ext w
            rw [mem_neighborFinset, hadj'_iff]
            simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
            constructor
            · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
              · refine Or.inr ⟨fun hwv1 ↦ hnot (Or.inr (Or.inl (by rw [hwv1, Sym2.eq_swap]))), hw⟩
              · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
                · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1.symm hu2v2
                  · exact Or.inl h2
                · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 (Ne.symm hu1v2)
                  · exact absurd h1 hv2vl
            · rintro (rfl | ⟨hwv1, hw⟩)
              · exact Or.inr ⟨Or.inl Sym2.eq_swap, Ne.symm hu2v2⟩
              · refine Or.inl ⟨hw, ?_⟩
                rintro (h1 | h2 | h3)
                · rw [Sym2.eq_iff] at h1
                  rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hu1v2 h1'.symm
                  · exact hu2v2 h1'.symm
                · rw [Sym2.eq_iff] at h2
                  rcases h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
                  · exact hv1v2 h1'.symm
                  · exact hwv1 h2'
                · rw [Sym2.eq_iff] at h3
                  rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hv1v2 h1'.symm
                  · exact hv2vl h1'
          rw [heq, Finset.card_insert_of_notMem,
            Finset.card_erase_of_mem ((G.mem_neighborFinset v_2 v_1).mpr h_adj_v12.symm)]
          · have hpos : 1 ≤ (G.neighborFinset v_2).card :=
              Finset.one_le_card.mpr ⟨v_1, (G.mem_neighborFinset v_2 v_1).mpr h_adj_v12.symm⟩
            omega
          · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
            exact fun _ h ↦ h_not_u2v2 h.symm
        · by_cases hz_vl : z = v_l
          · rw [hz_vl]
            have heq : G'.neighborFinset v_l = insert u_1 ((G.neighborFinset v_l).erase v_1) := by
              ext w
              rw [mem_neighborFinset, hadj'_iff]
              simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
              constructor
              · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
                · refine Or.inr ⟨fun hwv1 ↦ hnot (Or.inr (Or.inr (by rw [hwv1, Sym2.eq_swap]))), hw⟩
                · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
                  · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact absurd h1.symm hu2vl
                    · exact absurd h1.symm hv2vl
                  · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd h1 (Ne.symm hu1vl)
                    · exact Or.inl h2
              · rintro (rfl | ⟨hwv1, hw⟩)
                · exact Or.inr ⟨Or.inr Sym2.eq_swap, Ne.symm hu1vl⟩
                · refine Or.inl ⟨hw, ?_⟩
                  rintro (h1 | h2 | h3)
                  · rw [Sym2.eq_iff] at h1
                    rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                    · exact hu1vl h1'.symm
                    · exact hu2vl h1'.symm
                  · rw [Sym2.eq_iff] at h2
                    rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
                    · exact hv1vl h1'.symm
                    · exact hv2vl h1'.symm
                  · rw [Sym2.eq_iff] at h3
                    rcases h3 with ⟨h1', _⟩ | ⟨_, h2'⟩
                    · exact hv1vl h1'.symm
                    · exact hwv1 h2'
            rw [heq, Finset.card_insert_of_notMem,
              Finset.card_erase_of_mem ((G.mem_neighborFinset v_l v_1).mpr h_adj_v1l.symm)]
            · have hpos : 1 ≤ (G.neighborFinset v_l).card :=
                Finset.one_le_card.mpr ⟨v_1, (G.mem_neighborFinset v_l v_1).mpr h_adj_v1l.symm⟩
              omega
            · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
              exact fun _ h ↦ h_not_u1vl h.symm
          · refine Finset.card_le_card fun w hw ↦ ?_
            rw [mem_neighborFinset, hadj'_iff] at hw
            rw [mem_neighborFinset]
            rcases hw with ⟨hw, _⟩ | ⟨heq, _⟩
            · exact hw
            · exfalso
              rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hz_u2 h1
                · exact hz_v2 h1
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hz_u1 h1
                · exact hz_vl h1
  let KG : Finset (Sym2 V) := {s(u_1, u_2), s(v_1, v_2), s(v_1, v_l)}
  let KG' : Finset (Sym2 V) := {s(u_2, v_2), s(u_1, v_l)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨Or.inl rfl, hu2v2⟩))
    · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨Or.inr rfl, hu1vl⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' :=
    edgeFinset_sdiff_eq_of_switchEdges G G' KG KG'
      (fun a b ↦ by
        simp only [hadj'_iff, KG, KG', Finset.mem_insert, Finset.mem_singleton])
      fun e he ↦ by
        simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h_not_u2v2
        · exact h_not_u1vl
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq
    (fun u v _ ↦ ⟨h_deg_le u, h_deg_le v⟩) ?_
  have h12 : s(u_1, u_2) ≠ s(v_1, v_2) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hu1v1 h
    · exact hu1v2 h
  have h13 : s(u_1, u_2) ≠ s(v_1, v_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hu1v1 h
    · exact hu1vl h
  have h23 : s(v_1, v_2) ≠ s(v_1, v_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hv2vl h
    · exact hv1vl h
  have h12' : s(u_2, v_2) ≠ s(u_1, v_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hu12 h.symm
    · exact hu2vl h
  have hsum_KG :
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) +
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) +
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_l : ℝ) ^ 2) := by
    simp only [KG]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [Sym2.lift_mk]; ring
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) +
      Real.sqrt ((G'.degree u_1 : ℝ) ^ 2 + (G'.degree v_l : ℝ) ^ 2) := by
    simp only [KG']
    rw [Finset.sum_insert (by simp [h12']), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  rw [hsum_KG, hsum_KG']
  have h_u1vl_le :
      Real.sqrt ((G'.degree u_1 : ℝ) ^ 2 + (G'.degree v_l : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_l : ℝ) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ((h_deg_le u_1).trans h_deg_le_u1_v1)) 2
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le v_l)) 2
  have h_u2v2_le :
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_2 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le u_2)) 2
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h_deg_le v_2)) 2
  have hu1_pos : 1 ≤ G.degree u_1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u_2, (G.mem_neighborFinset u_1 u_2).mpr h_adj_u12⟩
  have hv1_pos : 1 ≤ G.degree v_1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v_2, (G.mem_neighborFinset v_1 v_2).mpr h_adj_v12⟩
  have htri := somborIndex_triangle_switch_lt (a := G.degree u_2) (b := G.degree v_2)
    hu1_pos hv1_pos
  have hcomm1 : Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) =
      Real.sqrt ((G.degree u_2 : ℝ) ^ 2 + (G.degree u_1 : ℝ) ^ 2) := by
    rw [add_comm ((G.degree u_1 : ℝ) ^ 2)]
  linarith

end CycleSwitches

end Papers.arxiv_2208_09993
