module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.MaxMinConsensus
public import Papers.arxiv_2207_08232.QuantizedConsensus

/-!
# Reset-Spine Digraph Family, Round-Robin Order, and Step Recurrence

This module defines the parametric strongly connected loopless reset-spine digraph family
`resetSpineDigraph L` (`n = L + 3` vertices, `m = 3 * L + 3` arcs), its explicit round-robin
outgoing-arc ordering `resetSpineOrder L`, the 1-dimensional initial state `resetSpineInitY L`, the
exponential step-counting recurrences `spineFromZeroSteps` and `reachSpineSteps`, and shared
step-update / sum-reduction helpers for packet-transport analysis of Algorithm 1 in Apostolos I.
Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite
Time $k$-means Clustering with Quantized Communucation and Transmission Stopping"*
(`arXiv:2207.08232v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08232.resetSpineAdj`, `Papers.arxiv_2207_08232.resetSpineDigraph`,
  `Papers.arxiv_2207_08232.isLoopless_resetSpineDigraph`,
  `Papers.arxiv_2207_08232.isStronglyConnected_resetSpineDigraph`,
  `Papers.arxiv_2207_08232.outDegree_resetSpineDigraph_spine`,
  `Papers.arxiv_2207_08232.outDegree_resetSpineDigraph_tail`,
  `Papers.arxiv_2207_08232.arcCount_resetSpineDigraph`: reset-spine digraph family and invariants.
- `Papers.arxiv_2207_08232.resetSpineOrder`,
  `Papers.arxiv_2207_08232.resetSpineOrder_target_spine`,
  `Papers.arxiv_2207_08232.resetSpineOrder_target_tail`: explicit round-robin ordering.
- `Papers.arxiv_2207_08232.resetSpineInitY`,
  `Papers.arxiv_2207_08232.exactAverage_resetSpineInitY`,
  `Papers.arxiv_2207_08232.spineFromZeroSteps`,
  `Papers.arxiv_2207_08232.pow_three_le_spineFromZeroSteps`,
  `Papers.arxiv_2207_08232.reachSpineSteps`,
  `Papers.arxiv_2207_08232.spineFromZeroSteps_le_reachSpineSteps`: initial state and exponential
  step recurrences.
- `Papers.arxiv_2207_08232.sum_inNeighborSet_eq_sum_univ_of_adj`,
  `Papers.arxiv_2207_08232.sum_ite_one_msg`,
  `Papers.arxiv_2207_08232.alg1Step_fields_of_fires_iff`: shared step-field helpers.

## Source correspondence

- `Paper.tex`:
  - Section V-A, Theorem 1: construction of the counterexample
    family refuting the polynomial `n * m ^ 2` bound.

## Formalization Notes

See `Papers.arxiv_2207_08232.ExponentialLowerBound` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function Relation

/-! ### Reset-Spine Digraph Family and Graph Invariants -/

section ResetSpineDigraph

/-- Adjacency relation of the reset-spine digraph on `Fin (L + 3)`: spine vertices `u < L` point
to both reset bridges `L + 1`, `L + 2` and the successor `u + 1`; tail vertices `L ≤ u` (`L`,
`L + 1`, `L + 2`) point to `0`. -/
def resetSpineAdj (L : ℕ) (u v : Fin (L + 3)) : Prop :=
  if u.1 < L then v.1 = L + 1 ∨ v.1 = L + 2 ∨ v.1 = u.1 + 1 else v.1 = 0

/-- Definitional unfolding of `resetSpineAdj`. -/
lemma resetSpineAdj_def (L : ℕ) (u v : Fin (L + 3)) :
    resetSpineAdj L u v =
      (if u.1 < L then v.1 = L + 1 ∨ v.1 = L + 2 ∨ v.1 = u.1 + 1 else v.1 = 0) := by rfl

/-- Characterization of `resetSpineAdj`. -/
@[simp, grind =] theorem resetSpineAdj_iff (L : ℕ) (u v : Fin (L + 3)) :
    resetSpineAdj L u v ↔
      if u.1 < L then v.1 = L + 1 ∨ v.1 = L + 2 ∨ v.1 = u.1 + 1 else v.1 = 0 := by rfl

/-- Adjacency characterization at spine vertices `u.1 < L`. -/
theorem resetSpineAdj_spine_iff {L : ℕ} {u v : Fin (L + 3)} (hu : u.1 < L) :
    resetSpineAdj L u v ↔ v.1 = L + 1 ∨ v.1 = L + 2 ∨ v.1 = u.1 + 1 := by
  simp [resetSpineAdj_iff, hu]

/-- Adjacency characterization at tail vertices `L ≤ u.1`. -/
theorem resetSpineAdj_tail_iff {L : ℕ} {u v : Fin (L + 3)} (hu : L ≤ u.1) :
    resetSpineAdj L u v ↔ v.1 = 0 := by
  have hnot : ¬ u.1 < L := by omega
  simp [resetSpineAdj_iff, hnot]

/-- Parametric reset-spine digraph `resetSpineDigraph L` on `L + 3` vertices (`Fin (L + 3)`). -/
def resetSpineDigraph (L : ℕ) : Digraph (Fin (L + 3)) := ⟨resetSpineAdj L⟩

/-- Definitional unfolding of `resetSpineDigraph`. -/
lemma resetSpineDigraph_def (L : ℕ) : resetSpineDigraph L = ⟨resetSpineAdj L⟩ := by rfl

/-- Adjacency characterization of `resetSpineDigraph`. -/
@[simp, grind =] theorem resetSpineDigraph_adj (L : ℕ) (u v : Fin (L + 3)) :
    (resetSpineDigraph L).Adj u v ↔ resetSpineAdj L u v := by rfl

/-- For `1 ≤ L`, `resetSpineDigraph L` is loopless. -/
theorem isLoopless_resetSpineDigraph {L : ℕ} (hL : 1 ≤ L) :
    (resetSpineDigraph L).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro u hadj
  rw [resetSpineDigraph_adj] at hadj
  by_cases hu : u.1 < L
  · rw [resetSpineAdj_spine_iff hu] at hadj; omega
  · rw [resetSpineAdj_tail_iff (by omega)] at hadj; omega

private lemma resetSpineDigraph_reaches_zero {L : ℕ} (u : Fin (L + 3)) :
    ReflTransGen (resetSpineDigraph L).Adj u 0 := by
  by_cases hu : u.1 < L
  · have h1 : (resetSpineDigraph L).Adj u ⟨L + 1, by omega⟩ := by
      rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff hu]; exact .inl rfl
    have h2 : (resetSpineDigraph L).Adj ⟨L + 1, by omega⟩ 0 := by
      rw [resetSpineDigraph_adj, resetSpineAdj_tail_iff (by simp)]; rfl
    exact ReflTransGen.trans (.single h1) (.single h2)
  · have h1 : (resetSpineDigraph L).Adj u 0 := by
      rw [resetSpineDigraph_adj, resetSpineAdj_tail_iff (by omega)]; rfl
    exact .single h1

private lemma resetSpineDigraph_zero_reaches_spine (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ L), ReflTransGen (resetSpineDigraph L).Adj 0 ⟨k, by omega⟩
  | 0, _ => .refl
  | k + 1, hk => by
    have hprev := resetSpineDigraph_zero_reaches_spine L k (by omega)
    have hlt : (⟨k, by omega⟩ : Fin (L + 3)).1 < L := by change k < L; omega
    have hadj : (resetSpineDigraph L).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff hlt]; exact .inr (.inr rfl)
    exact ReflTransGen.trans hprev (.single hadj)

/-- For `1 ≤ L`, `resetSpineDigraph L` is strongly connected. -/
theorem isStronglyConnected_resetSpineDigraph {L : ℕ} (hL : 1 ≤ L) :
    (resetSpineDigraph L).IsStronglyConnected := by
  intro u v
  refine ReflTransGen.trans (resetSpineDigraph_reaches_zero u) ?_
  by_cases hv : v.1 ≤ L
  · simpa using resetSpineDigraph_zero_reaches_spine L v.1 hv
  · have h0lt : (0 : Fin (L + 3)).1 < L := by simp only [Fin.val_zero]; omega
    have hadj : (resetSpineDigraph L).Adj 0 v := by
      rw [resetSpineDigraph_adj, resetSpineAdj_spine_iff h0lt]; omega
    exact .single hadj

private lemma outNeighborSet_resetSpineDigraph_spine {L : ℕ} {u : Fin (L + 3)} (hu : u.1 < L) :
    (resetSpineDigraph L).outNeighborSet u =
      (({⟨L + 1, by omega⟩, ⟨L + 2, by omega⟩, ⟨u.1 + 1, by omega⟩} :
        Finset (Fin (L + 3))) : Set (Fin (L + 3))) := by
  ext w
  simp only [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_spine_iff hu,
    Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.ext_iff]

private lemma outNeighborSet_resetSpineDigraph_tail {L : ℕ} {u : Fin (L + 3)} (hu : L ≤ u.1) :
    (resetSpineDigraph L).outNeighborSet u =
      (({(0 : Fin (L + 3))} : Finset (Fin (L + 3))) : Set (Fin (L + 3))) := by
  ext w
  simp only [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_tail_iff hu,
    Finset.coe_singleton, Set.mem_singleton_iff, Fin.ext_iff]
  rfl

/-- Every spine vertex `u.1 < L` has out-degree `3`. -/
theorem outDegree_resetSpineDigraph_spine {L : ℕ} {u : Fin (L + 3)} (hu : u.1 < L) :
    (resetSpineDigraph L).outDegree u = 3 := by
  rw [Digraph.outDegree_def, outNeighborSet_resetSpineDigraph_spine hu, Set.ncard_coe_finset]
  have h12 : (⟨L + 1, by omega⟩ : Fin (L + 3)) ∉
      ({⟨L + 2, by omega⟩, ⟨u.1 + 1, by omega⟩} : Finset (Fin (L + 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h23 : (⟨L + 2, by omega⟩ : Fin (L + 3)) ∉
      ({⟨u.1 + 1, by omega⟩} : Finset (Fin (L + 3))) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23, Finset.card_singleton]

/-- Every tail vertex `L ≤ u.1` has out-degree `1`. -/
theorem outDegree_resetSpineDigraph_tail {L : ℕ} {u : Fin (L + 3)} (hu : L ≤ u.1) :
    (resetSpineDigraph L).outDegree u = 1 := by
  rw [Digraph.outDegree_def, outNeighborSet_resetSpineDigraph_tail hu, Set.ncard_coe_finset,
    Finset.card_singleton]

/-- Total number of directed arcs in `resetSpineDigraph L` is `3 * L + 3`. -/
theorem arcCount_resetSpineDigraph (L : ℕ) :
    (resetSpineDigraph L).arcCount = 3 * L + 3 := by
  rw [← (resetSpineDigraph L).sum_outDegree_eq_arcCount, Fin.sum_univ_add]
  have hspine :
      (∑ i : Fin L, (resetSpineDigraph L).outDegree (Fin.castAdd 3 i)) = 3 * L := by
    have hconst : ∀ i : Fin L, (resetSpineDigraph L).outDegree (Fin.castAdd 3 i) = 3 :=
      fun i ↦ outDegree_resetSpineDigraph_spine (by simp)
    simp [hconst, mul_comm]
  have htail :
      (∑ j : Fin 3, (resetSpineDigraph L).outDegree (Fin.natAdd L j)) = 3 := by
    have hconst : ∀ j : Fin 3, (resetSpineDigraph L).outDegree (Fin.natAdd L j) = 1 :=
      fun j ↦ outDegree_resetSpineDigraph_tail (by simp)
    simp [hconst]
  rw [hspine, htail]

end ResetSpineDigraph

/-! ### Explicit Round-Robin Order on `resetSpineDigraph` -/

section ResetSpineOrder

private def spineOutEquiv {L : ℕ} {u : Fin (L + 3)} (hu : u.1 < L) :
    (resetSpineDigraph L).outNeighborSet u ≃ Fin 3 where
  toFun w := if w.1.1 = L + 1 then 0 else if w.1.1 = L + 2 then 1 else 2
  invFun k := match k with
    | ⟨0, _⟩ => ⟨⟨L + 1, by omega⟩, by
        rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_spine_iff hu]
        exact .inl rfl⟩
    | ⟨1, _⟩ => ⟨⟨L + 2, by omega⟩, by
        rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_spine_iff hu]
        exact .inr (.inl rfl)⟩
    | ⟨2, _⟩ => ⟨⟨u.1 + 1, by omega⟩, by
        rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_spine_iff hu]
        exact .inr (.inr rfl)⟩
  left_inv w := by
    have hw := w.2
    rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_spine_iff hu] at hw
    apply Subtype.ext; apply Fin.ext
    rcases hw with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · have hu1 : u.1 ≠ L := by omega
      have hu2 : u.1 ≠ L + 1 := by omega
      simp [h3, hu1, hu2]
  right_inv k := by
    fin_cases k
    · change (if L + 1 = L + 1 then 0 else _) = 0; simp
    · change (if L + 2 = L + 1 then 0 else if L + 2 = L + 2 then 1 else 2) = 1; simp
    · have hu1 : u.1 ≠ L := by omega
      have hu2 : u.1 ≠ L + 1 := by omega
      change (if u.1 + 1 = L + 1 then 0 else if u.1 + 1 = L + 2 then 1 else 2) = 2
      simp [hu1, hu2]

private def tailOutEquiv {L : ℕ} {u : Fin (L + 3)} (hu : L ≤ u.1) :
    (resetSpineDigraph L).outNeighborSet u ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨0, by
    rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_tail_iff hu]; rfl⟩
  left_inv w := by
    have hw := w.2
    rw [Digraph.mem_outNeighborSet_iff, resetSpineDigraph_adj, resetSpineAdj_tail_iff hu] at hw
    exact Subtype.ext (Fin.ext hw.symm)
  right_inv k := by fin_cases k; rfl

/-- Explicit round-robin outgoing-arc ordering on `resetSpineDigraph L`: at spine nodes `u < L`,
cycles `L + 1`, `L + 2`, `u + 1` in order; at tail nodes `L ≤ u`, selects `0`. -/
noncomputable def resetSpineOrder (L : ℕ) : RoundRobinOrder (resetSpineDigraph L) where
  order u :=
    if hu : u.1 < L then
      (spineOutEquiv hu).trans
        (Fin.castOrderIso (outDegree_resetSpineDigraph_spine hu).symm).toEquiv
    else
      (tailOutEquiv (by omega)).trans
        (Fin.castOrderIso (outDegree_resetSpineDigraph_tail (by omega)).symm).toEquiv

private lemma resetSpineOrder_order_spine {L : ℕ} {u : Fin (L + 3)} (hu : u.1 < L) :
    (resetSpineOrder L).order u =
      (spineOutEquiv hu).trans
        (Fin.castOrderIso (outDegree_resetSpineDigraph_spine hu).symm).toEquiv := by
  change (if h : u.1 < L then _ else _) = _; simp [hu]

private lemma resetSpineOrder_order_tail {L : ℕ} {u : Fin (L + 3)} (hu : L ≤ u.1) :
    (resetSpineOrder L).order u =
      (tailOutEquiv hu).trans
        (Fin.castOrderIso (outDegree_resetSpineDigraph_tail hu).symm).toEquiv := by
  have hnot : ¬ u.1 < L := by omega
  change (if h : u.1 < L then _ else _) = _; simp [hnot]

/-- Explicit round-robin target at spine vertices `u.1 < L`: `tr % 3 = 0 ↦ L + 1`,
`tr % 3 = 1 ↦ L + 2`, and `tr % 3 = 2 ↦ u.1 + 1`. -/
theorem resetSpineOrder_target_spine {L : ℕ} {u : Fin (L + 3)} (hu : u.1 < L) (tr : ℕ) :
    (resetSpineOrder L).target u tr =
      if tr % 3 = 0 then ⟨L + 1, by omega⟩
      else if tr % 3 = 1 then ⟨L + 2, by omega⟩
      else ⟨u.1 + 1, by omega⟩ := by
  have hpos : 0 < (resetSpineDigraph L).outDegree u := by
    rw [outDegree_resetSpineDigraph_spine hu]; omega
  rw [RoundRobinOrder.target_of_pos _ hpos tr, resetSpineOrder_order_spine hu,
    Equiv.symm_trans_apply]
  have hcast :
      (Fin.castOrderIso (outDegree_resetSpineDigraph_spine hu).symm).toEquiv.symm
          ⟨tr % (resetSpineDigraph L).outDegree u, Nat.mod_lt tr hpos⟩ =
        ⟨tr % 3, Nat.mod_lt tr (by omega)⟩ := by
    ext; simp [outDegree_resetSpineDigraph_spine hu]
  rw [hcast]
  have hmod : tr % 3 = 0 ∨ tr % 3 = 1 ∨ tr % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0, spineOutEquiv]
  · simp [h1, spineOutEquiv]
  · simp [h2, spineOutEquiv]

/-- Explicit round-robin target at tail vertices `L ≤ u.1`: always `0`. -/
theorem resetSpineOrder_target_tail {L : ℕ} {u : Fin (L + 3)} (hu : L ≤ u.1) (tr : ℕ) :
    (resetSpineOrder L).target u tr = 0 := by
  have hpos : 0 < (resetSpineDigraph L).outDegree u := by
    rw [outDegree_resetSpineDigraph_tail hu]; omega
  rw [RoundRobinOrder.target_of_pos _ hpos tr, resetSpineOrder_order_tail hu,
    Equiv.symm_trans_apply]
  rfl

end ResetSpineOrder

/-! ### Initial State, Step Recurrences, and Shared Transport Helpers -/

section StepRecurrenceAndHelpers

/-- Standard 1-dimensional initial vector state for Algorithm 1 on `resetSpineDigraph L`:
`y₀ j = ![1]` at the target node `j = L` and `![0]` everywhere else. -/
def resetSpineInitY (L : ℕ) (j : Fin (L + 3)) : Fin 1 → ℤ :=
  if j.1 = L then ![1] else 0

/-- Definitional unfolding of `resetSpineInitY`. -/
lemma resetSpineInitY_def (L : ℕ) (j : Fin (L + 3)) :
    resetSpineInitY L j = if j.1 = L then ![1] else 0 := by rfl

/-- Coordinate evaluation of `resetSpineInitY`. -/
@[simp, grind =] theorem resetSpineInitY_apply (L : ℕ) (j : Fin (L + 3)) (a : Fin 1) :
    resetSpineInitY L j a = if j.1 = L then 1 else 0 := by
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha; rw [resetSpineInitY_def]; split_ifs <;> simp

/-- Exact average of `resetSpineInitY L` equals `1 / (L + 3)`. -/
theorem exactAverage_resetSpineInitY (L : ℕ) :
    exactAverage (resetSpineInitY L) 0 = (1 : ℝ) / ((L + 3 : ℕ) : ℝ) := by
  rw [exactAverage_apply, Fintype.card_fin]
  have hsum : (∑ l : Fin (L + 3), (resetSpineInitY L l 0 : ℝ)) = 1 := by
    have hite : ∀ l : Fin (L + 3),
        (resetSpineInitY L l 0 : ℝ) = if l = ⟨L, by omega⟩ then (1 : ℝ) else 0 := by
      intro l; rw [resetSpineInitY_apply]
      by_cases hl : l.1 = L
      · have hle : l = ⟨L, by omega⟩ := Fin.ext hl; simp [hle]
      · have hne : l ≠ ⟨L, by omega⟩ := fun h ↦ hl (congrArg Fin.val h); simp [hl, hne]
    simp_rw [hite]; simp
  rw [hsum]

/-- Exponential step-counting recurrence for traversing from node `0` to `k + 1`:
`spineFromZeroSteps 0 = 5` and `spineFromZeroSteps (k + 1) = 3 * spineFromZeroSteps k + 5`. -/
def spineFromZeroSteps : ℕ → ℕ
  | 0 => 5
  | k + 1 => 3 * spineFromZeroSteps k + 5

@[simp] theorem spineFromZeroSteps_zero : spineFromZeroSteps 0 = 5 := by rfl

@[simp] theorem spineFromZeroSteps_succ (k : ℕ) :
    spineFromZeroSteps (k + 1) = 3 * spineFromZeroSteps k + 5 := by rfl

/-- Exponential lower bound `3 ^ (k + 1) ≤ spineFromZeroSteps k` for all `k : ℕ`. -/
theorem pow_three_le_spineFromZeroSteps (k : ℕ) : 3 ^ (k + 1) ≤ spineFromZeroSteps k := by
  induction k with
  | zero => decide
  | succ k ih => rw [spineFromZeroSteps_succ, pow_succ']; omega

/-- Cumulative step count until the single packet first arrives at spine node `2 + m` (reaching
target node `L` at `m = L - 2`). -/
def reachSpineSteps : ℕ → ℕ
  | 0 => 10
  | m + 1 => reachSpineSteps m + spineFromZeroSteps (m + 1) + 3

@[simp] theorem reachSpineSteps_zero : reachSpineSteps 0 = 10 := by rfl

@[simp] theorem reachSpineSteps_succ (m : ℕ) :
    reachSpineSteps (m + 1) = reachSpineSteps m + spineFromZeroSteps (m + 1) + 3 := by rfl

/-- For `1 ≤ m`, `spineFromZeroSteps m ≤ reachSpineSteps m`. -/
theorem spineFromZeroSteps_le_reachSpineSteps {m : ℕ} (hm : 1 ≤ m) :
    spineFromZeroSteps m ≤ reachSpineSteps m := by
  cases m with
  | zero => omega
  | succ m => rw [reachSpineSteps_succ]; omega

/-- Rewrites an in-neighbor sum as a full vertex sum when `f i ≠ 0 → G.Adj i j`. -/
theorem sum_inNeighborSet_eq_sum_univ_of_adj {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : Digraph V) (j : V) [Fintype (G.inNeighborSet j)] (f : V → M)
    (hf : ∀ i, f i ≠ 0 → G.Adj i j) :
    ∑ i ∈ (G.inNeighborSet j).toFinset, f i = ∑ i : V, f i := by
  classical
  have hsub : (G.inNeighborSet j).toFinset = Finset.univ.filter (fun i ↦ G.Adj i j) := by
    ext i; simp [Digraph.mem_inNeighborSet_iff]
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp [hadj]
  · have h0 : f i = 0 := by by_contra hne; exact hadj (hf i hne)
    simp [hadj, h0]

/-- Simplifies a single-message indicator sum over `V`. -/
theorem sum_ite_one_msg {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (j v u : V) (c : M) :
    (∑ i : V, if j = v ∧ i = u then c else 0) = if j = v then c else 0 := by
  by_cases hj : j = v
  · subst hj; simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [hj]

/-- Componentwise field update equations for one step `alg1Step G rr st` given a firing
characterization `∀ j, alg1Fires G st j ↔ P j`. -/
theorem alg1Step_fields_of_fires_iff {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) (st : QuantizedConsensusState V d)
    (P : V → Prop) [DecidablePred P] (hf : ∀ j, alg1Fires G st j ↔ P j) :
    let st' := alg1Step G rr st
    (∀ j, st'.yBuf j = if P j then 0 else alg1PostReceiveY G st j) ∧
      (∀ j, st'.zBuf j = if P j then 0 else alg1PostReceiveZ G st j) ∧
      (∀ j i, st'.yMsg j i =
        if j = rr i (st.tr i) ∧ P i then alg1PostReceiveY G st i else 0) ∧
      (∀ j i, st'.zMsg j i =
        if j = rr i (st.tr i) ∧ P i then alg1PostReceiveZ G st i else 0) ∧
      (∀ j, st'.zState j = if P j then alg1PostReceiveZ G st j else st.zState j) ∧
      (∀ j, st'.yState j = if P j then alg1PostReceiveY G st j else st.yState j) ∧
      (∀ j, st'.tr j = if P j then st.tr j + 1 else st.tr j) := by
  classical
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_, fun j i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [alg1Step_yBuf]; split_ifs with h1 h2 h2
    exacts [rfl, absurd ((hf j).mp h1) h2, absurd ((hf j).mpr h2) h1, rfl]
  · rw [alg1Step_zBuf]; split_ifs with h1 h2 h2
    exacts [rfl, absurd ((hf j).mp h1) h2, absurd ((hf j).mpr h2) h1, rfl]
  · rw [alg1Step_yMsg]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.2.symm, (hf i).mp h1.1⟩ h2
    · exact absurd ⟨(hf i).mpr h2.2, h2.1.symm⟩ h1
    · rfl
  · rw [alg1Step_zMsg]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.2.symm, (hf i).mp h1.1⟩ h2
    · exact absurd ⟨(hf i).mpr h2.2, h2.1.symm⟩ h1
    · rfl
  · rw [alg1Step_zState]; split_ifs with h1 h2 h2
    exacts [rfl, absurd ((hf j).mp h1) h2, absurd ((hf j).mpr h2) h1, rfl]
  · rw [alg1Step_yState]; split_ifs with h1 h2 h2
    exacts [rfl, absurd ((hf j).mp h1) h2, absurd ((hf j).mpr h2) h1, rfl]
  · rw [alg1Step_tr]; split_ifs with h1 h2 h2
    exacts [rfl, absurd ((hf j).mp h1) h2, absurd ((hf j).mpr h2) h1, rfl]

end StepRecurrenceAndHelpers

end Papers.arxiv_2207_08232
