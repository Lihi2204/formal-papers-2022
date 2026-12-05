module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Han, Dachuan Xu, Yicheng Xu, Ping Yang,
   "Approximate the individually fair k-center with outliers", arXiv:2201.04849,
   https://arxiv.org/abs/2201.04849. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04849.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Shared Greedy Center-Selection Loop

This module formalizes the greedy radius-minimizing center-selection loop shared by Algorithms
1–4 of Lu Han, Dachuan Xu, Yicheng Xu, and Ping Yang, *Approximate the individually fair
k-center with outliers* (`arXiv:2201.04849`, `main.tex`).

## Main definitions

* `IsGreedyTrace`: inductive specification of all valid center-selection traces under arbitrary
  tie-breaking of `s := arg min_{i ∈ P} r(i)` and update `P := {i ∈ P | dist i s > β * r(i)}`.
* `greedyLoop`: a concrete functional realization of the greedy loop (either unbounded until
  `P = ∅` or capped at `|S| < k`), proved terminating by recursion on `P.card`.

## Main results

* `IsGreedyTrace.nodup`, `IsGreedyTrace.not_mem_rem_of_mem`: selected centers are distinct and
  always removed from `P`.
* `IsGreedyTrace.exists_center_dist_le`: every removed vertex `i ∉ P` has a center `s ∈ L` with
  `dist i s ≤ β * r i`.
* `IsGreedyTrace.not_mem_rem_of_mem_neighborBall`: for `1 ≤ β`, every selected center's
  neighborhood ball `V(s, r(s))` is disjoint from the remaining set `P`.
* `IsGreedyTrace.disjoint_neighborBall`, `IsGreedyTrace.other_neighbor_not_mem_centers`: for
  `2 ≤ β`, distinct selected centers have disjoint neighborhood balls and no other vertex in
  `V(s, r(s))` can be selected as a center.
* `IsGreedyTrace.sum_card_neighborBall_le_card_compl`: the packing cardinality inequality
  `∑_{s ∈ S} |V(s, r(s))| ≤ |V \ P|`, unifying the feasibility proofs of Lemmas 1 and 2.
* `isGreedyTrace_greedyLoop`, `greedyLoop_none_rem_empty`, `greedyLoop_some_stop`: correctness
  of the concrete functional realization.
-/

public section

namespace Papers.arxiv_2201_04849

open Finset

section GreedyTrace

/-- `IsGreedyTrace r β L P` means that starting from `L = []` and `P = Finset.univ`, repeatedly
choosing a vertex `s ∈ P` minimizing `r` on `P` and filtering `P` to
`{i ∈ P | β * r i < dist i s}` yields the ordered center list `L` and remaining set `P`. -/
inductive IsGreedyTrace {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) : List V → Finset V → Prop where
  /-- Initial state `L = []`, `P = V`. -/
  | init : IsGreedyTrace r β [] Finset.univ
  /-- One greedy iteration picking `s ∈ P` minimizing `r` and updating `P` to `P'`. -/
  | step {L : List V} {P P' : Finset V} {s : V} :
      IsGreedyTrace r β L P →
      s ∈ P →
      (∀ i ∈ P, r s ≤ r i) →
      (∀ i, i ∈ P' ↔ i ∈ P ∧ β * r i < dist i s) →
      IsGreedyTrace r β (L ++ [s]) P'

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]
variable {r : V → ℝ} {β : ℝ} {L : List V} {P : Finset V}

/-- Every already-selected center has been removed from the remaining set `P`. -/
theorem IsGreedyTrace.not_mem_rem_of_mem (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) : ∀ s ∈ L, s ∉ P := by
  induction htr with
  | init =>
    intro s hs
    exact (List.not_mem_nil hs).elim
  | step htr_prev hs hmin hupd ih =>
    rename_i L₀ P₀ P' s₀
    intro x hx hxP'
    have hxP : x ∈ P₀ := (hupd x).1 hxP' |>.1
    have hlt : β * r x < dist x s₀ := (hupd x).1 hxP' |>.2
    rcases List.mem_append.1 hx with hxL | hxs
    · exact ih x hxL hxP
    · rw [List.mem_singleton] at hxs
      subst hxs
      rw [dist_self] at hlt
      exact not_lt_of_ge (mul_nonneg hβ (hr x)) hlt

/-- No vertex is selected as a center more than once during a greedy trace. -/
theorem IsGreedyTrace.nodup (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) : L.Nodup := by
  induction htr with
  | init => exact List.nodup_nil
  | step htr_prev hs hmin hupd ih =>
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact htr_prev.not_mem_rem_of_mem hβ hr x hx hs

/-- Every vertex removed from `P` lies within distance `β * r i` of some selected center. -/
theorem IsGreedyTrace.exists_center_dist_le (htr : IsGreedyTrace r β L P) {i : V} (hi : i ∉ P) :
    ∃ s ∈ L, dist i s ≤ β * r i := by
  induction htr with
  | init =>
    exact (hi (Finset.mem_univ i)).elim
  | step htr_prev hs hmin hupd ih =>
    rename_i L₀ P₀ P' s₀
    by_cases hiP : i ∈ P₀
    · have hnot : ¬ β * r i < dist i s₀ := fun hlt => hi ((hupd i).2 ⟨hiP, hlt⟩)
      exact ⟨s₀, List.mem_append_right _ (List.mem_singleton_self _), not_lt.1 hnot⟩
    · obtain ⟨c, hc, hdist⟩ := ih hiP
      exact ⟨c, List.mem_append_left _ hc, hdist⟩

/-- If at least one vertex has been removed from `P`, then `L` is nonempty. -/
theorem IsGreedyTrace.centers_nonempty_of_not_mem (htr : IsGreedyTrace r β L P)
    (hne : ∃ i : V, i ∉ P) : L ≠ [] := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨s, hs, -⟩ := htr.exists_center_dist_le hi
  intro hnil
  rw [hnil] at hs
  exact List.not_mem_nil hs

/-- For `1 ≤ β` and nonnegative `r`, the closed neighborhood ball `V(s, r(s))` of every selected
center `s ∈ L` is disjoint from the remaining set `P`. -/
theorem IsGreedyTrace.not_mem_rem_of_mem_neighborBall (hβ : 1 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) {s i : V} (hs : s ∈ L) (hi : i ∈ neighborBall s (r s)) :
    i ∉ P := by
  induction htr with
  | init => exact (List.not_mem_nil hs).elim
  | step htr_prev hs₀ hmin hupd ih =>
    intro hiP'
    obtain ⟨hiP, hlt⟩ := (hupd i).1 hiP'
    rcases List.mem_append.1 hs with hsL | hseq
    · exact ih hsL hiP
    · rw [List.mem_singleton] at hseq
      subst hseq
      have hdist : dist i s ≤ r s := by
        rw [dist_comm]
        exact mem_neighborBall.1 hi
      have hle : r s ≤ r i := hmin i hiP
      have hri : 0 ≤ r i := hr i
      nlinarith

private theorem IsGreedyTrace.disjoint_neighborBall_aux (hβ : 2 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) :
    (∀ s ∈ L, ∀ v ∈ P, Disjoint (neighborBall s (r s)) (neighborBall v (r v))) ∧
      L.Pairwise fun s s' ↦ Disjoint (neighborBall s (r s)) (neighborBall s' (r s')) := by
  induction htr with
  | init =>
    exact ⟨fun _ hs => (List.not_mem_nil hs).elim, List.Pairwise.nil⟩
  | step htr_prev hs hmin hupd ih =>
    rename_i L₀ P₀ P' s₀
    obtain ⟨hLP, hLL⟩ := ih
    refine ⟨?_, ?_⟩
    · intro s hs' v hvP'
      obtain ⟨hvP₀, hlt⟩ := (hupd v).1 hvP'
      rcases List.mem_append.1 hs' with hsL | hseq
      · exact hLP s hsL v hvP₀
      · rw [List.mem_singleton] at hseq
        subst hseq
        rw [Finset.disjoint_left]
        intro w hws hwv
        have h1 : dist s w ≤ r s := mem_neighborBall.1 hws
        have h2 : dist v w ≤ r v := mem_neighborBall.1 hwv
        have h3 : r s ≤ r v := hmin v hvP₀
        have htri : dist v s ≤ dist v w + dist w s := dist_triangle v w s
        rw [dist_comm w s] at htri
        have hrv : 0 ≤ r v := hr v
        nlinarith
    · rw [List.pairwise_append]
      refine ⟨hLL, List.pairwise_singleton _ _, fun s hsL s' hs' => ?_⟩
      rw [List.mem_singleton] at hs'
      subst hs'
      exact hLP s hsL s' hs

/-- For `2 ≤ β` and nonnegative `r`, distinct selected centers have disjoint neighborhood balls
`V(s, r(s))` and `V(s', r(s'))`. -/
theorem IsGreedyTrace.disjoint_neighborBall (hβ : 2 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) {s s' : V} (hs : s ∈ L) (hs' : s' ∈ L) (hne : s ≠ s') :
    Disjoint (neighborBall s (r s)) (neighborBall s' (r s')) := by
  have hpw := (htr.disjoint_neighborBall_aux hβ hr).2
  let _ : Std.Symm (fun a b : V ↦ Disjoint (neighborBall a (r a)) (neighborBall b (r b))) :=
    ⟨fun _ _ h => h.symm⟩
  exact hpw.forall hs hs' hne

/-- For `2 ≤ β` and nonnegative `r`, no vertex in `V(s, r(s))` other than `s` itself can be
selected as a center. -/
theorem IsGreedyTrace.other_neighbor_not_mem_centers (hβ : 2 ≤ β) (hr : ∀ v, 0 ≤ r v)
    (htr : IsGreedyTrace r β L P) {s i : V} (hs : s ∈ L) (hi : i ∈ neighborBall s (r s))
    (hne : i ≠ s) : i ∉ L := by
  intro hiL
  have hdisj := htr.disjoint_neighborBall hβ hr hs hiL hne.symm
  exact Finset.disjoint_left.1 hdisj hi (self_mem_neighborBall (hr i))

/-- Packing cardinality inequality: for `2 ≤ β` and nonnegative `r`, the sum of sizes of the
neighborhood balls of all selected centers is at most `|V \ P|`. -/
theorem IsGreedyTrace.sum_card_neighborBall_le_card_compl [DecidableEq V]
    (hβ : 2 ≤ β) (hr : ∀ v, 0 ≤ r v) (htr : IsGreedyTrace r β L P) :
    (∑ s ∈ L.toFinset, (neighborBall s (r s)).card) ≤ (Finset.univ \ P).card := by
  have hdisj : Set.PairwiseDisjoint (L.toFinset : Set V) (fun s ↦ neighborBall s (r s)) := by
    intro s hs s' hs' hne
    exact htr.disjoint_neighborBall hβ hr (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs') hne
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card ?_
  intro i hi
  obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 hi
  refine Finset.mem_sdiff.2 ⟨Finset.mem_univ i, ?_⟩
  exact htr.not_mem_rem_of_mem_neighborBall (by linarith) hr (List.mem_toFinset.1 hs) his

end GreedyTrace

section FunctionalGreedy

private def capAllows (cap : Option ℕ) (len : ℕ) : Bool :=
  match cap with
  | none => true
  | some k => decide (len < k)

private theorem capAllows_none (len : ℕ) : capAllows none len = true := rfl

private theorem capAllows_some_eq_true (k len : ℕ) :
    capAllows (some k) len = true ↔ len < k := by
  simp only [capAllows, decide_eq_true_eq]

private theorem card_greedyFilter_lt {V : Type*} [PseudoMetricSpace V]
    {r : V → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v)
    {P : Finset V} {s : V} (hs : s ∈ P) :
    (@Finset.filter V (fun i ↦ β * r i < dist i s) (Classical.decPred _) P).card < P.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hs_mem : s ∈ @Finset.filter V (fun i ↦ β * r i < dist i s) (Classical.decPred _) P := by
    rw [heq]
    exact hs
  have hlt : β * r s < dist s s := (Finset.mem_filter.1 hs_mem).2
  rw [dist_self] at hlt
  exact not_lt_of_ge (mul_nonneg hβ (hr s)) hlt

/-- Helper recursion for the concrete greedy center-selection loop. Terminates by strict decrease
of `P.card` since the chosen vertex `s ∈ P` satisfies `dist s s = 0 ≤ β * r s` and is removed. -/
noncomputable def greedyLoopAux {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (cap : Option ℕ)
    (L : List V) (P : Finset V) : List V × Finset V :=
  if hP : P.Nonempty then
    if capAllows cap L.length then
      let s : V := (Finset.exists_min_image P r hP).choose
      let P' : Finset V := @Finset.filter V (fun i ↦ β * r i < dist i s) (Classical.decPred _) P
      greedyLoopAux r β hβ hr cap (L ++ [s]) P'
    else (L, P)
  else (L, P)
termination_by P.card
decreasing_by
  exact card_greedyFilter_lt hβ hr (Finset.exists_min_image P r hP).choose_spec.1

/-- Concrete functional realization of the greedy center-selection loop starting from `L = []`
and `P = Finset.univ`. -/
noncomputable def greedyLoop {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (cap : Option ℕ) :
    List V × Finset V :=
  greedyLoopAux r β hβ hr cap [] Finset.univ

private theorem greedyLoopAux_isGreedyTrace {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (cap : Option ℕ)
    (L : List V) (P : Finset V) (htr : IsGreedyTrace r β L P) :
    IsGreedyTrace r β (greedyLoopAux r β hβ hr cap L P).1
      (greedyLoopAux r β hβ hr cap L P).2 := by
  unfold greedyLoopAux
  split_ifs with hP hcap
  · set s := (Finset.exists_min_image P r hP).choose
    have hs_spec := (Finset.exists_min_image P r hP).choose_spec
    set P' := @Finset.filter V (fun i ↦ β * r i < dist i s) (Classical.decPred _) P
    have htr' : IsGreedyTrace r β (L ++ [s]) P' :=
      htr.step hs_spec.1 hs_spec.2 fun i => by
        simp only [P', Finset.mem_filter]
    exact greedyLoopAux_isGreedyTrace r β hβ hr cap (L ++ [s]) P' htr'
  · exact htr
  · exact htr
termination_by P.card
decreasing_by
  exact card_greedyFilter_lt hβ hr (Finset.exists_min_image P r hP).choose_spec.1

/-- The output of `greedyLoop` always satisfies the relational specification `IsGreedyTrace`. -/
theorem isGreedyTrace_greedyLoop {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (cap : Option ℕ) :
    IsGreedyTrace r β (greedyLoop r β hβ hr cap).1 (greedyLoop r β hβ hr cap).2 :=
  greedyLoopAux_isGreedyTrace r β hβ hr cap [] Finset.univ IsGreedyTrace.init

private theorem greedyLoopAux_none_rem_empty {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (L : List V) (P : Finset V) :
    (greedyLoopAux r β hβ hr none L P).2 = ∅ := by
  unfold greedyLoopAux
  split_ifs with hP hcap
  · exact greedyLoopAux_none_rem_empty r β hβ hr _ _
  · exact (hcap (capAllows_none L.length)).elim
  · exact Finset.not_nonempty_iff_eq_empty.1 hP
termination_by P.card
decreasing_by
  exact card_greedyFilter_lt hβ hr (Finset.exists_min_image P r hP).choose_spec.1

/-- With `cap = none`, `greedyLoop` empties the remaining set `P`. -/
theorem greedyLoop_none_rem_empty {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) :
    (greedyLoop r β hβ hr none).2 = ∅ :=
  greedyLoopAux_none_rem_empty r β hβ hr [] Finset.univ

private theorem greedyLoopAux_some_stop {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (k : ℕ)
    (L : List V) (P : Finset V) (hL : L.length ≤ k) :
    (greedyLoopAux r β hβ hr (some k) L P).1.length ≤ k ∧
      ((greedyLoopAux r β hβ hr (some k) L P).2 = ∅ ∨
        (greedyLoopAux r β hβ hr (some k) L P).1.length = k) := by
  unfold greedyLoopAux
  split_ifs with hP hcap
  · have hlt : L.length < k := (capAllows_some_eq_true k L.length).1 hcap
    have hL' : (L ++ [(Finset.exists_min_image P r hP).choose]).length ≤ k := by
      simp only [List.length_append, List.length_singleton]
      omega
    exact greedyLoopAux_some_stop r β hβ hr k _ _ hL'
  · refine ⟨hL, Or.inr ?_⟩
    have hnotlt : ¬ L.length < k := fun h => hcap ((capAllows_some_eq_true k L.length).2 h)
    dsimp only
    omega
  · exact ⟨hL, Or.inl (Finset.not_nonempty_iff_eq_empty.1 hP)⟩
termination_by P.card
decreasing_by
  exact card_greedyFilter_lt hβ hr (Finset.exists_min_image P r hP).choose_spec.1

/-- With `cap = some k`, `greedyLoop` terminates with `|L| ≤ k` and either `P = ∅` or `|L| = k`. -/
theorem greedyLoop_some_stop {V : Type*} [Fintype V] [PseudoMetricSpace V]
    (r : V → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hr : ∀ v, 0 ≤ r v) (k : ℕ) :
    (greedyLoop r β hβ hr (some k)).1.length ≤ k ∧
      ((greedyLoop r β hβ hr (some k)).2 = ∅ ∨
        (greedyLoop r β hβ hr (some k)).1.length = k) :=
  greedyLoopAux_some_stop r β hβ hr k [] Finset.univ (Nat.zero_le k)

end FunctionalGreedy

end Papers.arxiv_2201_04849
