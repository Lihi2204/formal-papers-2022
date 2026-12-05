module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, "Distributed Subgraph
   Finding: Progress and Challenges", arXiv:2203.06597, https://arxiv.org/abs/2203.06597.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06597.Locality

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Deterministic `O(√n)`-Round `4`-Cycle Detection in `CONGEST`

This module formalizes the deterministic `O(n^{1/2})`-round `CONGEST` (in fact `BROADCAST CONGEST`)
upper bound for `4`-cycle detection due to Drucker, Kuhn, and Oshman, as presented in Section 4
(`main.tex:220`) of Keren Censor-Hillel, *Distributed Subgraph Finding: Progress and Challenges*
(`arXiv:2203.06597`).

## Main definitions

- `heavyThreshold`: degree threshold `T(n) = 2 * (Nat.sqrt n + 1)` separating heavy and non-heavy
  nodes (`main.tex:220`).
- `fourCycleCongestProtocol`: three-phase deterministic `BROADCAST CONGEST` protocol using
  `Nat.clog 2 (n + 1)`-bit messages and `2 * heavyThreshold n + 1 = 4 * Nat.sqrt n + 5` rounds.

## Main results

- `fourCycle_of_two_common_neighbors`: two distinct common neighbors of distinct vertices `v` and
  `w` yield a `4`-cycle (`cycleGraph 4 ⊑ G`).
- `fourCycle_of_many_heavy_neighbors`: any vertex with more than `T(n)` heavy neighbors witnesses
  a `4`-cycle by the pigeonhole principle (`main.tex:220`).
- `fourCycleCongest_solves`: full soundness and completeness of `fourCycleCongestProtocol` in
  `4 * Nat.sqrt n + 5` rounds (`main.tex:220`).
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph

/-! ### Heavy-Vertex Threshold & Combinatorial `4`-Cycle Lemmas (`main.tex:220`) -/

/-- Degree threshold `T(n) = 2 * (Nat.sqrt n + 1) > 2 √n` separating heavy nodes (`degree ≥ T`)
from non-heavy nodes (`degree < T`) in the `4`-cycle detection algorithm (`main.tex:220`). -/
@[expose]
def heavyThreshold (n : ℕ) : ℕ :=
  2 * (Nat.sqrt n + 1)

/-- Two distinct vertices `v ≠ w` sharing two distinct common neighbors `a ≠ c` form a copy of
`cycleGraph 4` in `G`. -/
theorem fourCycle_of_two_common_neighbors {V : Type*} {G : SimpleGraph V}
    {v a c w : V} (hac : a ≠ c) (hvw : v ≠ w)
    (hva : G.Adj v a) (hvc : G.Adj v c) (haw : G.Adj a w) (hcw : G.Adj c w) :
    cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => w
    | ⟨3, _⟩ => c
  have hne_va : v ≠ a := G.ne_of_adj hva
  have hne_vc : v ≠ c := G.ne_of_adj hvc
  have hne_aw : a ≠ w := G.ne_of_adj haw
  have hne_cw : c ≠ w := G.ne_of_adj hcw
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first
      | rfl
      | exact absurd hij hne_va
      | exact absurd hij.symm hne_va
      | exact absurd hij hvw
      | exact absurd hij.symm hvw
      | exact absurd hij hne_vc
      | exact absurd hij.symm hne_vc
      | exact absurd hij hne_aw
      | exact absurd hij.symm hne_aw
      | exact absurd hij hac
      | exact absurd hij.symm hac
      | exact absurd hij hne_cw
      | exact absurd hij.symm hne_cw
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals simp only [cycleGraph_adj] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact hva
      | exact hva.symm
      | exact hvc
      | exact hvc.symm
      | exact haw
      | exact haw.symm
      | exact hcw
      | exact hcw.symm
  exact ⟨⟨⟨f, @hmap⟩, hinj⟩⟩

/-- **Heavy-neighbor pigeonhole lemma (`main.tex:220`)**: if a vertex `v` in an `n`-vertex graph
has strictly more than `heavyThreshold n` neighbors each of degree at least `heavyThreshold n`,
then the graph contains a `4`-cycle (`cycleGraph 4 ⊑ G`). -/
theorem fourCycle_of_many_heavy_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n)
    (hmany : heavyThreshold n <
      ((G.neighborFinset v).filter fun u ↦ heavyThreshold n ≤ G.degree u).card) :
    cycleGraph 4 ⊑ G := by
  set H := (G.neighborFinset v).filter fun u ↦ heavyThreshold n ≤ G.degree u
  let A : Fin n → Finset (Fin n) := fun u ↦ (G.neighborFinset u).erase v
  -- If the neighborhoods `A u` (`u ∈ H`) were pairwise disjoint, their cardinalities would sum
  -- to at most `n - 1`, contradicting `|H| * (T - 1) > T * (T - 1) ≥ 2 * (n + 1) > n`.
  have hnot_disj : ¬ Set.PairwiseDisjoint (H : Set (Fin n)) A := by
    intro hdisj
    have hsum_eq : (H.biUnion A).card = ∑ u ∈ H, (A u).card :=
      Finset.card_biUnion fun u hu w hw hne ↦ hdisj hu hw hne
    have hsub : H.biUnion A ⊆ Finset.univ := Finset.subset_univ _
    have hbi_le : (H.biUnion A).card ≤ n := by
      simpa using Finset.card_le_card hsub
    have hterm : ∀ u ∈ H, heavyThreshold n - 1 ≤ (A u).card := by
      intro u hu
      have hmem := Finset.mem_filter.mp hu
      have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hmem.1).symm
      have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hcard : (A u).card = G.degree u - 1 := by
        dsimp only [A]
        rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
      have hdeg := hmem.2
      omega
    have hsum_ge : H.card * (heavyThreshold n - 1) ≤ ∑ u ∈ H, (A u).card := by
      calc H.card * (heavyThreshold n - 1)
          = ∑ _u ∈ H, (heavyThreshold n - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ H, (A u).card := Finset.sum_le_sum hterm
    have hsqrt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hT : heavyThreshold n = 2 * (Nat.sqrt n + 1) := rfl
    have hmul : heavyThreshold n * (heavyThreshold n - 1) ≤ H.card * (heavyThreshold n - 1) :=
      Nat.mul_le_mul_right _ (le_of_lt hmany)
    have hbig : n < heavyThreshold n * (heavyThreshold n - 1) := by
      rw [hT]
      set s := Nat.sqrt n + 1
      have hs1 : 1 ≤ s := Nat.succ_pos _
      have heq : 2 * s * (2 * s - 1) = 4 * (s * s) - 2 * s := by
        have h1 : 2 * s * (2 * s - 1) + 2 * s = 2 * s * (2 * s) := by
          have : 2 * s - 1 + 1 = 2 * s := by omega
          calc 2 * s * (2 * s - 1) + 2 * s = 2 * s * (2 * s - 1 + 1) := by ring
            _ = 2 * s * (2 * s) := by rw [this]
        have h2 : 2 * s * (2 * s) = 4 * (s * s) := by ring
        omega
      have hss : s ≤ s * s := Nat.le_mul_self s
      omega
    omega
  -- Extract two distinct heavy neighbors `u₁ ≠ u₂` of `v` with a common neighbor `w ≠ v`.
  rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hndisj⟩ := hnot_disj
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨w, hw₁, hw₂⟩ := hndisj
  have hmem₁ := Finset.mem_erase.mp hw₁
  have hmem₂ := Finset.mem_erase.mp hw₂
  have hvu₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (Finset.mem_filter.mp hu₁).1
  have hvu₂ : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (Finset.mem_filter.mp hu₂).1
  have hu₁w : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hmem₁.2
  have hu₂w : G.Adj u₂ w := (G.mem_neighborFinset u₂ w).mp hmem₂.2
  exact fourCycle_of_two_common_neighbors hne hmem₁.1.symm hvu₁ hvu₂ hu₁w hu₂w

/-! ### Three-Phase Deterministic `BROADCAST CONGEST` `4`-Cycle Detection (`main.tex:220`) -/

/-- State type for `fourCycleCongestProtocol`: `(nbrs, heavyNbrs, heard)`. -/
abbrev FourCycleState (n : ℕ) : Type :=
  Finset (Fin n) × Finset (Fin n) × (Fin n → Finset (Fin n))

/-- Decode whether an incoming round-`0` message carries a heavy-vertex tag. -/
@[expose]
noncomputable def isHeavyMsg (n : ℕ) :
    Option (Cslib.BitString (Nat.clog 2 (n + 1))) → Bool
  | none => false
  | some bs => (decodeOptionFin n bs).isSome

/-- Three-phase deterministic `BROADCAST CONGEST` protocol for `4`-cycle detection
(`main.tex:220`) using `Nat.clog 2 (n + 1)`-bit messages and `2 * heavyThreshold n + 1` rounds:
- Round `0`: each vertex broadcasts whether it is heavy (`degree ≥ T`).
- Rounds `1 .. T` (Phase 1): every non-heavy vertex broadcasts all of its neighbors one per round.
- Rounds `T + 1 .. 2 * T` (Phase 3): every heavy vertex with at most `T` heavy neighbors
  broadcasts all of its heavy neighbors one per round.
- Output: `true` iff either the vertex is heavy with `> T` heavy neighbors (Phase 2) or it
  received the same vertex `w ≠ u` from two distinct neighbors `a ≠ c`. -/
@[expose]
noncomputable def fourCycleCongestProtocol (n : ℕ) :
    BroadcastNetworkProtocol (Fin n) (FourCycleState n)
      (Cslib.BitString (Nat.clog 2 (n + 1))) Bool where
  init _ nbrs := (nbrs, ∅, fun _ ↦ ∅)
  send r u st :=
    let T := heavyThreshold n
    if r = 0 then
      if T ≤ st.1.card then encodeOptionFin n (some u) else encodeOptionFin n none
    else if r ≤ T then
      if st.1.card < T then
        encodeOptionFin n ((st.1.sort (· ≤ ·))[r - 1]?)
      else
        encodeOptionFin n none
    else if r ≤ 2 * T then
      if T ≤ st.1.card ∧ st.2.1.card ≤ T then
        encodeOptionFin n ((st.2.1.sort (· ≤ ·))[r - (T + 1)]?)
      else
        encodeOptionFin n none
    else
      encodeOptionFin n none
  recv r _ st incoming :=
    if r = 0 then
      (st.1, Finset.univ.filter fun w ↦ isHeavyMsg n (incoming w), st.2.2)
    else
      (st.1,
        st.2.1,
        fun w ↦
          match incoming w with
          | none => st.2.2 w
          | some bs =>
            match decodeOptionFin n bs with
            | none => st.2.2 w
            | some x => insert x (st.2.2 w))
  output u st :=
    let T := heavyThreshold n
    decide (
      (T ≤ st.1.card ∧ T < st.2.1.card) ∨
      ∃ a ∈ st.1, ∃ c ∈ st.1, a ≠ c ∧ ∃ w : Fin n, w ≠ u ∧ w ∈ st.2.2 a ∧ w ∈ st.2.2 c)

private theorem fourCycle_send_eq (n r : ℕ) (u : Fin n) (st : FourCycleState n) :
    (fourCycleCongestProtocol n).send r u st =
      let T := heavyThreshold n
      if r = 0 then
        if T ≤ st.1.card then encodeOptionFin n (some u) else encodeOptionFin n none
      else if r ≤ T then
        if st.1.card < T then
          encodeOptionFin n ((st.1.sort (· ≤ ·))[r - 1]?)
        else
          encodeOptionFin n none
      else if r ≤ 2 * T then
        if T ≤ st.1.card ∧ st.2.1.card ≤ T then
          encodeOptionFin n ((st.2.1.sort (· ≤ ·))[r - (T + 1)]?)
        else
          encodeOptionFin n none
      else
        encodeOptionFin n none := rfl

private theorem fourCycle_recv_eq (n r : ℕ) (u : Fin n) (st : FourCycleState n)
    (incoming : Fin n → Option (Cslib.BitString (Nat.clog 2 (n + 1)))) :
    (fourCycleCongestProtocol n).recv r u st incoming =
      if r = 0 then
        (st.1, Finset.univ.filter fun w ↦ isHeavyMsg n (incoming w), st.2.2)
      else
        (st.1,
          st.2.1,
          fun w ↦
            match incoming w with
            | none => st.2.2 w
            | some bs =>
              match decodeOptionFin n bs with
              | none => st.2.2 w
              | some x => insert x (st.2.2 w)) := rfl

private theorem fourCycle_output_eq (n : ℕ) (u : Fin n) (st : FourCycleState n) :
    (fourCycleCongestProtocol n).output u st =
      let T := heavyThreshold n
      decide (
        (T ≤ st.1.card ∧ T < st.2.1.card) ∨
        ∃ a ∈ st.1, ∃ c ∈ st.1, a ≠ c ∧ ∃ w : Fin n, w ≠ u ∧ w ∈ st.2.2 a ∧ w ∈ st.2.2 c) := rfl

private theorem fourCycle_state_nbrs (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (u : Fin n) :
    ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r u).1 =
      G.neighborFinset u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [NetworkProtocol.stateCongest_succ]
    simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv, fourCycle_recv_eq]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [↓reduceIte]; exact ih u
    · simp only [hr0, ↓reduceIte]; exact ih u

private theorem fourCycle_state_heavyNbrs (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : 1 ≤ r) (u : Fin n) :
    ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r u).2.1 =
      (G.neighborFinset u).filter fun w ↦ heavyThreshold n ≤ G.degree w := by
  induction r generalizing u with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [NetworkProtocol.stateCongest_succ]
      simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv,
        BroadcastNetworkProtocol.toNetworkProtocol_send, fourCycle_recv_eq, ↓reduceIte]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      by_cases hadj : G.Adj u w
      · simp only [hadj, ↓reduceIte, isHeavyMsg, fourCycle_send_eq,
        NetworkProtocol.stateCongest_zero,
          BroadcastNetworkProtocol.toNetworkProtocol_init, true_and]
        change (decodeOptionFin n (if heavyThreshold n ≤ (G.neighborFinset w).card then
          encodeOptionFin n (some w) else encodeOptionFin n none)).isSome = true ↔
          heavyThreshold n ≤ G.degree w
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hdeg : heavyThreshold n ≤ G.degree w
        · simp [hdeg, decodeOptionFin_encodeOptionFin]
        · simp [hdeg, decodeOptionFin_encodeOptionFin]
      · simp [hadj, isHeavyMsg]
    · rw [NetworkProtocol.stateCongest_succ]
      simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv, fourCycle_recv_eq, hr0,
        ↓reduceIte]
      exact ih (by omega) u

private theorem fourCycle_heard_sound (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (u w x : Fin n)
    (hx : x ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r u).2.2 w) :
    G.Adj u w ∧ G.Adj w x := by
  induction r generalizing u with
  | zero =>
    change x ∈ (∅ : Finset (Fin n)) at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ r ih =>
    rw [NetworkProtocol.stateCongest_succ] at hx
    simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv,
      BroadcastNetworkProtocol.toNetworkProtocol_send, fourCycle_recv_eq] at hx
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [↓reduceIte] at hx
      exact ih u hx
    · simp only [hr0, ↓reduceIte] at hx
      by_cases hadj : G.Adj u w
      · simp only [hadj, ↓reduceIte, fourCycle_send_eq] at hx
        have hnbrs := fourCycle_state_nbrs n G r w
        have hheavy := fourCycle_state_heavyNbrs n G r (by omega) w
        rw [hnbrs, hheavy] at hx
        by_cases hr1 : r ≤ heavyThreshold n
        · simp only [hr0, hr1, ↓reduceIte] at hx
          by_cases hlt : (G.neighborFinset w).card < heavyThreshold n
          · simp only [hlt, ↓reduceIte, decodeOptionFin_encodeOptionFin] at hx
            cases hget : ((G.neighborFinset w).sort (· ≤ ·))[r - 1]? with
            | none =>
              rw [hget] at hx
              exact ih u hx
            | some y =>
              rw [hget] at hx
              simp only [Finset.mem_insert] at hx
              rcases hx with rfl | hprev
              · refine ⟨hadj, (G.mem_neighborFinset w x).mp ?_⟩
                exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? hget)
              · exact ih u hprev
          · simp only [hlt, ↓reduceIte, decodeOptionFin_encodeOptionFin] at hx
            exact ih u hx
        · by_cases hr2 : r ≤ 2 * heavyThreshold n
          · simp only [hr0, hr1, hr2, ↓reduceIte] at hx
            by_cases hcond : heavyThreshold n ≤ (G.neighborFinset w).card ∧
                ((G.neighborFinset w).filter fun z ↦ heavyThreshold n ≤ G.degree z).card ≤
                  heavyThreshold n
            · simp only [hcond.1, hcond.2, and_self, ↓reduceIte,
                decodeOptionFin_encodeOptionFin] at hx
              cases hget : (((G.neighborFinset w).filter
                  fun z ↦ heavyThreshold n ≤ G.degree z).sort
                    (· ≤ ·))[r - (heavyThreshold n + 1)]? with
              | none =>
                rw [hget] at hx
                exact ih u hx
              | some y =>
                rw [hget] at hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | hprev
                · have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? hget)
                  exact ⟨hadj, (G.mem_neighborFinset w x).mp (Finset.mem_filter.mp hmem).1⟩
                · exact ih u hprev
            · simp only [hcond, ↓reduceIte, decodeOptionFin_encodeOptionFin] at hx
              exact ih u hx
          · simp only [hr0, hr1, hr2, ↓reduceIte, decodeOptionFin_encodeOptionFin] at hx
            exact ih u hx
      · simp only [hadj, ↓reduceIte] at hx
        exact ih u hx

private theorem fourCycle_heard_mono (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (u w : Fin n) :
    ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r u).2.2 w ⊆
      ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G (r + 1) u).2.2 w := by
  intro x hx
  rw [NetworkProtocol.stateCongest_succ]
  simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv,
    BroadcastNetworkProtocol.toNetworkProtocol_send, fourCycle_recv_eq]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte]
    exact hx
  · simp only [hr0, ↓reduceIte]
    by_cases hadj : G.Adj u w
    · simp only [hadj, ↓reduceIte]
      cases decodeOptionFin n ((fourCycleCongestProtocol n).send r w
          ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r w)) with
      | none => exact hx
      | some y => exact Finset.mem_insert_of_mem hx
    · simp only [hadj, ↓reduceIte]
      exact hx

private theorem fourCycle_heard_mono_le (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (u w : Fin n) :
    ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r₁ u).2.2 w ⊆
      ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G r₂ u).2.2 w := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (fourCycle_heard_mono n G _ u w)

/-- Phase 1 delivery: every non-heavy vertex `w` delivers all its neighbors `x` to every
neighbor `u` by round `2 * heavyThreshold n + 1`. -/
private theorem fourCycle_heard_of_light (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u w x : Fin n} (huw : G.Adj u w) (hwx : G.Adj w x)
    (hlight : G.degree w < heavyThreshold n) :
    x ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G
      (2 * heavyThreshold n + 1) u).2.2 w := by
  have hx_sort : x ∈ (G.neighborFinset w).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr ((G.mem_neighborFinset w x).mpr hwx)
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx_sort
  have hj_T : j < heavyThreshold n := by
    have hlen : ((G.neighborFinset w).sort (· ≤ ·)).length = G.degree w := by
      rw [Finset.length_sort, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hr_le : j + 2 ≤ 2 * heavyThreshold n + 1 := by omega
  apply fourCycle_heard_mono_le n G hr_le u w
  rw [NetworkProtocol.stateCongest_succ]
  simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv,
    BroadcastNetworkProtocol.toNetworkProtocol_send, fourCycle_recv_eq]
  have hr0 : j + 1 ≠ 0 := by omega
  have hr1 : j + 1 ≤ heavyThreshold n := by omega
  have hnbrs := fourCycle_state_nbrs n G (j + 1) w
  have hlt_card : (G.neighborFinset w).card < heavyThreshold n := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hlight
  simp only [hr0, ↓reduceIte, huw, fourCycle_send_eq, hnbrs, hr1, hlt_card,
    decodeOptionFin_encodeOptionFin, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem hj_lt, hj_eq]
  exact Finset.mem_insert_self x _

/-- Phase 3 delivery: every heavy vertex `w` with at most `T` heavy neighbors delivers every heavy
neighbor `x` to every neighbor `u` by round `2 * heavyThreshold n + 1`. -/
private theorem fourCycle_heard_of_heavy (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u w x : Fin n} (huw : G.Adj u w) (hwx : G.Adj w x)
    (hheavy_w : heavyThreshold n ≤ G.degree w)
    (hheavy_x : heavyThreshold n ≤ G.degree x)
    (hsmall : ((G.neighborFinset w).filter fun z ↦ heavyThreshold n ≤ G.degree z).card ≤
      heavyThreshold n) :
    x ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G
      (2 * heavyThreshold n + 1) u).2.2 w := by
  set Hw := (G.neighborFinset w).filter fun z ↦ heavyThreshold n ≤ G.degree z
  have hx_mem : x ∈ Hw := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w x).mpr hwx, hheavy_x⟩
  have hx_sort : x ∈ Hw.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx_mem
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx_sort
  have hj_T : j < heavyThreshold n := by
    have hlen : (Hw.sort (· ≤ ·)).length = Hw.card := Finset.length_sort _
    omega
  set r := heavyThreshold n + 1 + j
  have hr_le : r + 1 ≤ 2 * heavyThreshold n + 1 := by omega
  apply fourCycle_heard_mono_le n G hr_le u w
  rw [NetworkProtocol.stateCongest_succ]
  simp only [BroadcastNetworkProtocol.toNetworkProtocol_recv,
    BroadcastNetworkProtocol.toNetworkProtocol_send, fourCycle_recv_eq]
  have hr0 : r ≠ 0 := by omega
  have hr1 : ¬ r ≤ heavyThreshold n := by omega
  have hr2 : r ≤ 2 * heavyThreshold n := by omega
  have hnbrs := fourCycle_state_nbrs n G r w
  have hheavy := fourCycle_state_heavyNbrs n G r (by omega) w
  have hdeg_card : heavyThreshold n ≤ (G.neighborFinset w).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hheavy_w
  have hsmall' : ((G.neighborFinset w).filter fun z ↦ heavyThreshold n ≤ G.degree z).card ≤
      heavyThreshold n := hsmall
  simp only [hr0, ↓reduceIte, huw, fourCycle_send_eq, hnbrs, hheavy, hr1, hr2, hdeg_card,
    hsmall', and_self, decodeOptionFin_encodeOptionFin]
  have hsub : r - (heavyThreshold n + 1) = j := by omega
  rw [hsub, List.getElem?_eq_getElem hj_lt, hj_eq]
  exact Finset.mem_insert_self x _

/-- **Drucker–Kuhn–Oshman `O(√n)` deterministic `CONGEST` `4`-cycle detection upper bound**
(`main.tex:220`): `fourCycleCongestProtocol n` solves `cycleGraph 4` detection in
`2 * heavyThreshold n + 1 = 4 * Nat.sqrt n + 5` rounds in `BROADCAST CONGEST` (hence `CONGEST`)
with `Nat.clog 2 (n + 1)`-bit messages. -/
theorem fourCycleCongest_solves (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SolvesDetection (cycleGraph 4) G
      ((fourCycleCongestProtocol n).toNetworkProtocol.runCongest G (2 * heavyThreshold n + 1)) := by
  rw [solvesDetection_iff_exists_eq_true]
  set R := 2 * heavyThreshold n + 1
  have hR1 : 1 ≤ R := by omega
  constructor
  · -- Soundness: if some node outputs `true`, then `cycleGraph 4 ⊑ G`.
    rintro ⟨u, hu⟩
    simp only [NetworkProtocol.runCongest_eq,
      BroadcastNetworkProtocol.toNetworkProtocol_output, fourCycle_output_eq,
      decide_eq_true_eq] at hu
    have hnbrs := fourCycle_state_nbrs n G R u
    have hheavy := fourCycle_state_heavyNbrs n G R hR1 u
    rw [hnbrs, hheavy] at hu
    rcases hu with ⟨_, hmany⟩ | ⟨a, ha, c, hc, hac, w, hwu, hwa, hwc⟩
    · exact fourCycle_of_many_heavy_neighbors G u hmany
    · have hua : G.Adj u a := (G.mem_neighborFinset u a).mp ha
      have huc : G.Adj u c := (G.mem_neighborFinset u c).mp hc
      have haw : G.Adj a w := (fourCycle_heard_sound n G R u a w hwa).2
      have hcw : G.Adj c w := (fourCycle_heard_sound n G R u c w hwc).2
      exact fourCycle_of_two_common_neighbors hac hwu.symm hua huc haw hcw
  · -- Completeness: if `cycleGraph 4 ⊑ G`, some node outputs `true`.
    rintro ⟨f⟩
    -- Case 0: Some heavy node has `> T` heavy neighbors (detected in Phase 2).
    by_cases hmany : ∃ v : Fin n, heavyThreshold n ≤ G.degree v ∧
        heavyThreshold n <
          ((G.neighborFinset v).filter fun z ↦ heavyThreshold n ≤ G.degree z).card
    · obtain ⟨v, hdeg, hcard⟩ := hmany
      refine ⟨v, ?_⟩
      simp only [NetworkProtocol.runCongest_eq,
        BroadcastNetworkProtocol.toNetworkProtocol_output, fourCycle_output_eq,
        decide_eq_true_eq]
      have hnbrs := fourCycle_state_nbrs n G R v
      have hheavy := fourCycle_state_heavyNbrs n G R hR1 v
      rw [hnbrs, hheavy, SimpleGraph.card_neighborFinset_eq_degree]
      exact Or.inl ⟨hdeg, hcard⟩
    · -- Every heavy node has at most `T` heavy neighbors.
      have hall_small : ∀ v : Fin n, heavyThreshold n ≤ G.degree v →
          ((G.neighborFinset v).filter fun z ↦ heavyThreshold n ≤ G.degree z).card ≤
            heavyThreshold n := by
        intro v hv
        by_contra hgt
        push Not at hgt
        exact hmany ⟨v, hv, hgt⟩
      -- Helper: if vertex `u` has two distinct neighbors `a ≠ c` that both deliver `w ≠ u`,
      -- then `u` outputs `true`.
      have hdetect : ∀ u a c w : Fin n,
          G.Adj u a → G.Adj u c → a ≠ c → w ≠ u →
          w ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G R u).2.2 a →
          w ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G R u).2.2 c →
          (fourCycleCongestProtocol n).toNetworkProtocol.runCongest G R u = true := by
        intro u a c w hua huc hac hwu hwa hwc
        simp only [NetworkProtocol.runCongest_eq,
          BroadcastNetworkProtocol.toNetworkProtocol_output, fourCycle_output_eq,
          decide_eq_true_eq]
        have hnbrs := fourCycle_state_nbrs n G R u
        rw [hnbrs]
        exact Or.inr ⟨a, (G.mem_neighborFinset u a).mpr hua,
          c, (G.mem_neighborFinset u c).mpr huc, hac, w, hwu, hwa, hwc⟩
      -- Extract the 4 vertices `v0 - v1 - v2 - v3 - v0` of the cycle `f`.
      let v0 := f (0 : Fin 4)
      let v1 := f (1 : Fin 4)
      let v2 := f (2 : Fin 4)
      let v3 := f (3 : Fin 4)
      have h01 : G.Adj v0 v1 := f.toHom.map_rel (by decide)
      have h12 : G.Adj v1 v2 := f.toHom.map_rel (by decide)
      have h23 : G.Adj v2 v3 := f.toHom.map_rel (by decide)
      have h30 : G.Adj v3 v0 := f.toHom.map_rel (by decide)
      have hne02 : v0 ≠ v2 := fun h ↦ absurd (f.injective h) (by decide)
      have hne13 : v1 ≠ v3 := fun h ↦ absurd (f.injective h) (by decide)
      -- Helper: any neighbor `x` of a heavy vertex `y` delivers `y` to any neighbor `u` of `x`.
      have hsend_heavy : ∀ u x y : Fin n, G.Adj u x → G.Adj x y →
          heavyThreshold n ≤ G.degree y →
          y ∈ ((fourCycleCongestProtocol n).toNetworkProtocol.stateCongest G R u).2.2 x := by
        intro u x y hux hxy hy
        by_cases hx : G.degree x < heavyThreshold n
        · exact fourCycle_heard_of_light n G hux hxy hx
        · push Not at hx
          exact fourCycle_heard_of_heavy n G hux hxy hx hy (hall_small x hx)
      -- Complete case analysis on which of `{v0, v1, v2, v3}` are heavy vs. non-heavy:
      by_cases h0 : G.degree v0 < heavyThreshold n
      · by_cases h2 : G.degree v2 < heavyThreshold n
        · -- `v0` and `v2` are both non-heavy: `v1` receives `v3` from both in Phase 1.
          exact ⟨v1, hdetect v1 v0 v2 v3 h01.symm h12 hne02 hne13.symm
            (fourCycle_heard_of_light n G h01.symm h30.symm h0)
            (fourCycle_heard_of_light n G h12 h23 h2)⟩
        · push Not at h2
          by_cases h1 : G.degree v1 < heavyThreshold n
          · by_cases h3 : G.degree v3 < heavyThreshold n
            · -- `v1` and `v3` are both non-heavy: `v0` receives `v2` from both in Phase 1.
              exact ⟨v0, hdetect v0 v1 v3 v2 h01 h30.symm hne13 hne02.symm
                (fourCycle_heard_of_light n G h01 h12 h1)
                (fourCycle_heard_of_light n G h30.symm h23.symm h3)⟩
            · -- `v2` and `v3` are adjacent heavy nodes: `v0` receives `v2` from `v1` and `v3`.
              exact ⟨v0, hdetect v0 v1 v3 v2 h01 h30.symm hne13 hne02.symm
                (hsend_heavy v0 v1 v2 h01 h12 h2)
                (hsend_heavy v0 v3 v2 h30.symm h23.symm h2)⟩
          · -- `v1` and `v2` are adjacent heavy nodes: `v0` receives `v2` from `v1` and `v3`.
            exact ⟨v0, hdetect v0 v1 v3 v2 h01 h30.symm hne13 hne02.symm
              (hsend_heavy v0 v1 v2 h01 h12 h2)
              (hsend_heavy v0 v3 v2 h30.symm h23.symm h2)⟩
      · push Not at h0
        -- `v0` is heavy.
        by_cases h1 : G.degree v1 < heavyThreshold n
        · by_cases h3 : G.degree v3 < heavyThreshold n
          · -- `v1` and `v3` are both non-heavy: `v0` receives `v2` from both in Phase 1.
            exact ⟨v0, hdetect v0 v1 v3 v2 h01 h30.symm hne13 hne02.symm
              (fourCycle_heard_of_light n G h01 h12 h1)
              (fourCycle_heard_of_light n G h30.symm h23.symm h3)⟩
          · -- `v0` and `v3` are adjacent heavy nodes: `v2` receives `v0` from `v1` and `v3`.
            exact ⟨v2, hdetect v2 v1 v3 v0 h12.symm h23 hne13 hne02
              (hsend_heavy v2 v1 v0 h12.symm h01.symm h0)
              (hsend_heavy v2 v3 v0 h23 h30 h0)⟩
        · -- `v0` and `v1` are adjacent heavy nodes: `v2` receives `v0` from `v1` and `v3`.
          exact ⟨v2, hdetect v2 v1 v3 v0 h12.symm h23 hne13 hne02
            (hsend_heavy v2 v1 v0 h12.symm h01.symm h0)
            (hsend_heavy v2 v3 v0 h23 h30 h0)⟩

/-- Exact round count `2 * heavyThreshold n + 1 = 4 * Nat.sqrt n + 5 = O(√n)`. -/
theorem fourCycleCongest_rounds_eq (n : ℕ) :
    2 * heavyThreshold n + 1 = 4 * Nat.sqrt n + 5 := by
  unfold heavyThreshold
  omega

end Papers.arxiv_2203_06597
