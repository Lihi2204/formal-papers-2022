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
# Small-Network `n m²` Convergence Bounds for Multidimensional Quantized Consensus

This module establishes the unconditional finite-time `n m²` convergence bounds of Algorithm 1
(Section V-A, Theorem 1) on arbitrary 2-node strongly connected loopless digraphs (`Fin 2`,
converging in at most `3 ≤ n m² = 8` steps) and on the directed 3-cycle `Digraph.cycleFinThree`
(converging in at most `7 ≤ n m² = 27` steps) of Apostolos I. Rikos, Gabriele Oliva, Christoforos
N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with
Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_08232.convergesWithinSteps_fin_two_all`: unconditional convergence of
  Algorithm 1 within `Fintype.card (Fin 2) * G.arcCount ^ 2 = 8` steps on every 2-node strongly
  connected loopless digraph `G` for all dimensions `d`, schedules `rr`, and initial vectors `y₀`.
- `Papers.arxiv_2207_08232.weightedConvergesWithinSteps_cycleFinThree_all`: unconditional
  weighted convergence within `Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2 = 27`
  steps on `Digraph.cycleFinThree` for all dimensions `d`, initial vectors `y₀`, and nonnegative
  nonzero mass weights `z₀`.
- `Papers.arxiv_2207_08232.convergesWithinSteps_cycleFinThree_all`,
  `Papers.arxiv_2207_08232.convergesWithinSteps_cycleFinThree_of_order`,
  `Papers.arxiv_2207_08232.achievesExactQuantizedAverageConsensus_cycleFinThree_all`:
  unconditional unit-weight convergence within `27` steps on `Digraph.cycleFinThree` (both for
  `cycleFinThreeTarget` and for any `RoundRobinOrder Digraph.cycleFinThree`) and exact quantized
  average consensus.

## Source correspondence

- `Paper.tex`:
  - Section V-A, Theorem 1:
    `convergesWithinSteps_fin_two_all`, `weightedConvergesWithinSteps_cycleFinThree_all`,
    `convergesWithinSteps_cycleFinThree_all`, `convergesWithinSteps_cycleFinThree_of_order`, and
    `achievesExactQuantizedAverageConsensus_cycleFinThree_all`.

## Formalization Notes

None. For these small networks, the claimed `n m²` step bound of Theorem 1 holds unconditionally
on every 2-node strongly connected loopless digraph (`n = 2, m = 2`) and on
`Digraph.cycleFinThree` (`n = 3, m = 3`), whereas on general graphs (`n ≥ 13`) the polynomial
`n m²` bound is refuted in `Papers.arxiv_2207_08232.ExponentialLowerBound`.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function Relation

/-! ### Proportional Mass-Ratio Invariant -/

section ProportionalInvariant
variable {V : Type*} {d : ℕ}

private def IsProportionalState (Z : ℤ) (Y : Fin d → ℤ) (st : QuantizedConsensusState V d) :
    Prop :=
  0 < Z ∧
    (∀ j, ∃ c : ℤ, 0 < c ∧ st.zState j = c * Z ∧ st.yState j = c • Y) ∧
    (∀ j, ∃ c : ℤ, 0 ≤ c ∧ st.zBuf j = c * Z ∧ st.yBuf j = c • Y) ∧
    (∀ j i, ∃ c : ℤ, 0 ≤ c ∧ st.zMsg j i = c * Z ∧ st.yMsg j i = c • Y)

private lemma IsProportionalState.alg1Step_preserved [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} {Z : ℤ} {Y : Fin d → ℤ} {st : QuantizedConsensusState V d}
    (hst : IsProportionalState Z Y st) : IsProportionalState Z Y (alg1Step G rr st) := by
  classical
  have hpr : ∀ j, ∃ c : ℤ, 0 ≤ c ∧
      alg1PostReceiveZ G st j = c * Z ∧ alg1PostReceiveY G st j = c • Y := by
    intro j
    obtain ⟨cb, hcb, hzb, hyb⟩ := hst.2.2.1 j
    choose cm hcm using hst.2.2.2 j
    refine ⟨cb + ∑ i ∈ (G.inNeighborSet j).toFinset, cm i,
      add_nonneg hcb (Finset.sum_nonneg fun i _ ↦ (hcm i).1), ?_, ?_⟩
    · rw [alg1PostReceiveZ_def, hzb, add_mul, Finset.sum_mul]
      exact congrArg (cb * Z + ·) (Finset.sum_congr rfl fun i _ ↦ (hcm i).2.1)
    · rw [alg1PostReceiveY_def, hyb, add_smul, Finset.sum_smul]
      exact congrArg (cb • Y + ·) (Finset.sum_congr rfl fun i _ ↦ (hcm i).2.2)
  refine ⟨hst.1, fun j ↦ ?_, fun j ↦ ?_, fun j i ↦ ?_⟩
  · simp only [alg1Step_zState, alg1Step_yState]; split_ifs with h
    · rw [alg1Fires_iff] at h
      obtain ⟨c, _, hz, hy⟩ := hpr j
      have hcz : 0 < c * Z := hz ▸ h.1
      exact ⟨c, Int.pos_of_mul_pos_left hcz hst.1, hz, hy⟩
    · exact hst.2.1 j
  · simp only [alg1Step_zBuf, alg1Step_yBuf]; split_ifs
    · exact ⟨0, le_rfl, (zero_mul Z).symm, (zero_smul ℤ Y).symm⟩
    · exact hpr j
  · simp only [alg1Step_zMsg, alg1Step_yMsg]; split_ifs
    · exact hpr i
    · exact ⟨0, le_rfl, (zero_mul Z).symm, (zero_smul ℤ Y).symm⟩

private lemma weightedConvergesWithinSteps_of_proportional_at [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) {S_t bound : ℕ}
    (hS : S_t ≤ bound) (Z : ℤ) (Y : Fin d → ℤ) (k : ℤ) (hk : 0 < k)
    (hprop : IsProportionalState Z Y (alg1WeightedRun G rr y₀ z₀ S_t))
    (hz : ∑ i : V, z₀ i = k * Z) (hy : ∑ i : V, y₀ i = k • Y) :
    WeightedConvergesWithinSteps G rr y₀ z₀ bound := by
  have hinv : ∀ t : ℕ, IsProportionalState Z Y (alg1WeightedRun G rr y₀ z₀ (S_t + t)) := by
    intro t
    induction t with
    | zero => exact hprop
    | succ t ih => rw [← Nat.add_assoc, alg1WeightedRun_succ]; exact ih.alg1Step_preserved
  rw [weightedConvergesWithinSteps_iff]
  refine ⟨hz ▸ mul_pos hk hprop.1, S_t, hS, fun μ hμ j ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hμ
  obtain ⟨c, hc, hzc, hyc⟩ := (hinv t).2.1 j
  refine ⟨hzc ▸ mul_pos hc hprop.1, ?_⟩
  ext a
  rw [QuantizedConsensusState.qState_apply, exactWeightedAverage_apply, hzc, hyc, Pi.smul_apply,
    smul_eq_mul]
  have hy_a : ∑ i : V, (y₀ i a : ℝ) = (k : ℝ) * (Y a : ℝ) := by
    have h1 := congrFun hy a; rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact_mod_cast h1
  have hz_r : ∑ i : V, (z₀ i : ℝ) = (k : ℝ) * (Z : ℝ) := by exact_mod_cast hz
  have hc_ne : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hc)
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hk)
  push_cast
  rw [hy_a, hz_r, mul_div_mul_left _ _ hc_ne, mul_div_mul_left _ _ hk_ne]

end ProportionalInvariant

/-! ### Two-Node Strongly Connected Loopless Digraphs (`n = 2, m = 2`) -/

section FinTwo
variable {d : ℕ}

private lemma fin_two_adj_iff {G : Digraph (Fin 2)} (hSC : G.IsStronglyConnected)
    (hL : G.IsLoopless) (u v : Fin 2) : G.Adj u v ↔ u ≠ v := by
  refine ⟨fun h ↦ hL.ne_of_adj h, fun hne ↦ ?_⟩
  obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp
    ((reflTransGen_iff_eq_or_transGen.mp (hSC u v)).resolve_left hne.symm)
  have hwu : w ≠ u := (hL.ne_of_adj hadj).symm
  have hfin : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c = b := by decide
  exact (hfin u v w hne hwu) ▸ hadj

private lemma fin_two_arcCount {G : Digraph (Fin 2)} (hSC : G.IsStronglyConnected)
    (hL : G.IsLoopless) : G.arcCount = 2 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfil : ({p : Fin 2 × Fin 2 | G.Adj p.1 p.2} : Finset (Fin 2 × Fin 2)) =
      {(0, 1), (1, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, fin_two_adj_iff hSC hL]
    revert u v; decide
  rw [hfil]; decide

private def finTwoStep (st : QuantizedConsensusState (Fin 2) d) :
    QuantizedConsensusState (Fin 2) d :=
  let zNew : Fin 2 → ℤ := fun j ↦ st.zBuf j + st.zMsg j (j + 1)
  let yNew : Fin 2 → Fin d → ℤ := fun j ↦ st.yBuf j + st.yMsg j (j + 1)
  let pass : Fin 2 → Prop := fun j ↦
    0 < zNew j ∧ eventTriggerPass (zNew j) (yNew j) (st.zState j) (st.yState j)
  { yBuf := fun j ↦ if pass j then 0 else yNew j,
    zBuf := fun j ↦ if pass j then 0 else zNew j,
    yState := fun j ↦ if pass j then yNew j else st.yState j,
    zState := fun j ↦ if pass j then zNew j else st.zState j,
    tr := fun j ↦ if pass j then st.tr j + 1 else st.tr j,
    yMsg := fun j i ↦ if pass i ∧ i + 1 = j then yNew i else 0,
    zMsg := fun j i ↦ if pass i ∧ i + 1 = j then zNew i else 0 }

private lemma finTwoStep_zBuf (st : QuantizedConsensusState (Fin 2) d) (j : Fin 2) :
    (finTwoStep st).zBuf j =
      if 0 < st.zBuf j + st.zMsg j (j + 1) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
            (st.zState j) (st.yState j)
      then 0 else st.zBuf j + st.zMsg j (j + 1) := rfl

private lemma finTwoStep_yBuf (st : QuantizedConsensusState (Fin 2) d) (j : Fin 2) :
    (finTwoStep st).yBuf j =
      if 0 < st.zBuf j + st.zMsg j (j + 1) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
            (st.zState j) (st.yState j)
      then 0 else st.yBuf j + st.yMsg j (j + 1) := rfl

private lemma finTwoStep_zState (st : QuantizedConsensusState (Fin 2) d) (j : Fin 2) :
    (finTwoStep st).zState j =
      if 0 < st.zBuf j + st.zMsg j (j + 1) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
            (st.zState j) (st.yState j)
      then st.zBuf j + st.zMsg j (j + 1) else st.zState j := rfl

private lemma finTwoStep_yState (st : QuantizedConsensusState (Fin 2) d) (j : Fin 2) :
    (finTwoStep st).yState j =
      if 0 < st.zBuf j + st.zMsg j (j + 1) ∧
          eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
            (st.zState j) (st.yState j)
      then st.yBuf j + st.yMsg j (j + 1) else st.yState j := rfl

private lemma finTwoStep_zMsg (st : QuantizedConsensusState (Fin 2) d) (j i : Fin 2) :
    (finTwoStep st).zMsg j i =
      if (0 < st.zBuf i + st.zMsg i (i + 1) ∧
          eventTriggerPass (st.zBuf i + st.zMsg i (i + 1)) (st.yBuf i + st.yMsg i (i + 1))
            (st.zState i) (st.yState i)) ∧ i + 1 = j
      then st.zBuf i + st.zMsg i (i + 1) else 0 := rfl

private lemma finTwoStep_yMsg (st : QuantizedConsensusState (Fin 2) d) (j i : Fin 2) :
    (finTwoStep st).yMsg j i =
      if (0 < st.zBuf i + st.zMsg i (i + 1) ∧
          eventTriggerPass (st.zBuf i + st.zMsg i (i + 1)) (st.yBuf i + st.yMsg i (i + 1))
            (st.zState i) (st.yState i)) ∧ i + 1 = j
      then st.yBuf i + st.yMsg i (i + 1) else 0 := rfl

private lemma alg1Run_fin_two_eq {G : Digraph (Fin 2)} (hSC : G.IsStronglyConnected)
    (hL : G.IsLoopless) (rr : Fin 2 → ℕ → Fin 2) (hrr : ∀ j tr, G.Adj j (rr j tr))
    (y₀ : Fin 2 → Fin d → ℤ) (μ : ℕ) :
    alg1Run G rr y₀ μ = finTwoStep^[μ] (alg1Init (fun j _ ↦ j + 1) y₀) := by
  have hrr_eq : ∀ j tr, rr j tr = j + 1 := fun j tr ↦ by
    have hne : rr j tr ≠ j := ((fin_two_adj_iff hSC hL j (rr j tr)).mp (hrr j tr)).symm
    have hfin : ∀ a b : Fin 2, a ≠ b → a = b + 1 := by decide
    exact hfin (rr j tr) j hne
  have hin : ∀ j : Fin 2, [Fintype (G.inNeighborSet j)] →
      (G.inNeighborSet j).toFinset = {j + 1} := fun j _ ↦ by
    ext i
    simp only [Set.mem_toFinset, Digraph.mem_inNeighborSet_iff, Finset.mem_singleton,
      fin_two_adj_iff hSC hL]
    fin_cases j <;> fin_cases i <;> decide
  have hstep : ∀ st : QuantizedConsensusState (Fin 2) d, alg1Step G rr st = finTwoStep st := by
    intro st
    have hz : ∀ j, alg1PostReceiveZ G st j = st.zBuf j + st.zMsg j (j + 1) := fun j ↦ by
      classical rw [alg1PostReceiveZ_def, hin j, Finset.sum_singleton]
    have hy : ∀ j, alg1PostReceiveY G st j = st.yBuf j + st.yMsg j (j + 1) := fun j ↦ by
      classical rw [alg1PostReceiveY_def, hin j, Finset.sum_singleton]
    ext <;> simp [hz, hy, hrr_eq, finTwoStep]
  induction μ with
  | zero => ext <;> simp [hrr_eq]
  | succ μ ih => rw [alg1Run_succ, ih, hstep, Function.iterate_succ_apply' finTwoStep μ]

private def C2Node (st : QuantizedConsensusState (Fin 2) d) (j : Fin 2)
    (zb : ℤ) (yb : Fin d → ℤ) (zs : ℤ) (ys : Fin d → ℤ) (zm : ℤ) (ym : Fin d → ℤ) : Prop :=
  st.zBuf j = zb ∧ st.yBuf j = yb ∧ st.zState j = zs ∧ st.yState j = ys ∧
    st.zMsg (j + 1) j = zm ∧ st.yMsg (j + 1) j = ym

private lemma c2Node_init (y₀ : Fin 2 → Fin d → ℤ) (j : Fin 2) :
    C2Node (alg1Init (fun i _ ↦ i + 1) y₀) j 0 0 1 (y₀ j) 1 (y₀ j) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

private lemma c2Node_step_pass {st : QuantizedConsensusState (Fin 2) d} {j : Fin 2}
    {zb zs zm zb' zs' zmIn : ℤ} {yb ys ym yb' ys' ymIn : Fin d → ℤ}
    (hj : C2Node st j zb yb zs ys zm ym)
    (hin : C2Node st (j + 1) zb' yb' zs' ys' zmIn ymIn)
    (hz : 0 < zb + zmIn) (hp : eventTriggerPass (zb + zmIn) (yb + ymIn) zs ys) :
    C2Node (finTwoStep st) j 0 0 (zb + zmIn) (yb + ymIn) (zb + zmIn) (yb + ymIn) := by
  have hmod : (j + 1 : Fin 2) + 1 = j := by fin_cases j <;> rfl
  have hzm : st.zMsg j (j + 1) = zmIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.1
  have hym : st.yMsg j (j + 1) = ymIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.2
  have hcond : 0 < st.zBuf j + st.zMsg j (j + 1) ∧
      eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
        (st.zState j) (st.yState j) := by
    rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hzm, hym]
    exact ⟨hz, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finTwoStep_zBuf]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  · rw [finTwoStep_yBuf]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  · rw [finTwoStep_zState, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hj.1, hzm]
  · rw [finTwoStep_yState, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hj.2.1, hym]
  · rw [finTwoStep_zMsg, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond, rfl⟩ h, hj.1, hzm]
  · rw [finTwoStep_yMsg, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond, rfl⟩ h, hj.2.1, hym]

private lemma c2Node_step_hold {st : QuantizedConsensusState (Fin 2) d} {j : Fin 2}
    {zb zs zm zb' zs' zmIn : ℤ} {yb ys ym yb' ys' ymIn : Fin d → ℤ}
    (hj : C2Node st j zb yb zs ys zm ym)
    (hin : C2Node st (j + 1) zb' yb' zs' ys' zmIn ymIn)
    (hnp : ¬ (0 < zb + zmIn ∧ eventTriggerPass (zb + zmIn) (yb + ymIn) zs ys)) :
    C2Node (finTwoStep st) j (zb + zmIn) (yb + ymIn) zs ys 0 0 := by
  have hmod : (j + 1 : Fin 2) + 1 = j := by fin_cases j <;> rfl
  have hzm : st.zMsg j (j + 1) = zmIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.1
  have hym : st.yMsg j (j + 1) = ymIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.2
  have hcond : ¬ (0 < st.zBuf j + st.zMsg j (j + 1) ∧
      eventTriggerPass (st.zBuf j + st.zMsg j (j + 1)) (st.yBuf j + st.yMsg j (j + 1))
        (st.zState j) (st.yState j)) := by
    rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hzm, hym]
    exact hnp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finTwoStep_zBuf, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.1, hzm]
  · rw [finTwoStep_yBuf, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.1, hym]
  · rw [finTwoStep_zState, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.2.1]
  · rw [finTwoStep_yState, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.2.2.1]
  · rw [finTwoStep_zMsg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hcond
  · rw [finTwoStep_yMsg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hcond

private lemma finTwoStep_three_of_lt (y₀ : Fin 2 → Fin d → ℤ)
    (hlt : toLex (y₀ 0) < toLex (y₀ 1)) :
    let st₃ := finTwoStep^[3] (alg1Init (fun j _ ↦ j + 1) y₀)
    (∀ j : Fin 2, st₃.zState j = Fintype.card (Fin 2)) ∧
      (∀ j : Fin 2, st₃.yState j = ∑ i : Fin 2, y₀ i) := by
  have hle : eventTriggerPass (1 : ℤ) (y₀ 1) 1 (y₀ 0) := by
    rw [eventTriggerPass_iff]; exact .inr ⟨rfl, hlt.le⟩
  have hnot : ¬ eventTriggerPass (1 : ℤ) (y₀ 0) 1 (y₀ 1) := by
    rw [eventTriggerPass_iff]; simp [not_le.mpr hlt]
  have h00 := c2Node_init y₀ 0
  have h01 := c2Node_init y₀ 1
  have h10 := c2Node_step_pass h00 h01 zero_lt_one (by simpa using hle)
  have h11 := c2Node_step_hold h01 h00 (fun h ↦ hnot (by simpa using h.2))
  have h20 := c2Node_step_hold h10 h11 (fun h ↦ by omega)
  have h21 := c2Node_step_pass h11 h10 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  have h30 := c2Node_step_pass h20 h21 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  have h31 := c2Node_step_hold h21 h20 (fun h ↦ by omega)
  dsimp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> dsimp
    · rw [h30.2.2.1]; decide
    · rw [h31.2.2.1]; decide
  · rw [Fin.sum_univ_two]
    fin_cases j <;> dsimp
    · rw [h30.2.2.2.1]; abel
    · rw [h31.2.2.2.1]; abel

private lemma finTwoStep_three_of_gt (y₀ : Fin 2 → Fin d → ℤ)
    (hgt : toLex (y₀ 1) < toLex (y₀ 0)) :
    let st₃ := finTwoStep^[3] (alg1Init (fun j _ ↦ j + 1) y₀)
    (∀ j : Fin 2, st₃.zState j = Fintype.card (Fin 2)) ∧
      (∀ j : Fin 2, st₃.yState j = ∑ i : Fin 2, y₀ i) := by
  have hle : eventTriggerPass (1 : ℤ) (y₀ 0) 1 (y₀ 1) := by
    rw [eventTriggerPass_iff]; exact .inr ⟨rfl, hgt.le⟩
  have hnot : ¬ eventTriggerPass (1 : ℤ) (y₀ 1) 1 (y₀ 0) := by
    rw [eventTriggerPass_iff]; simp [not_le.mpr hgt]
  have h00 := c2Node_init y₀ 0
  have h01 := c2Node_init y₀ 1
  have h10 := c2Node_step_hold h00 h01 (fun h ↦ hnot (by simpa using h.2))
  have h11 := c2Node_step_pass h01 h00 zero_lt_one (by simpa using hle)
  have h20 := c2Node_step_pass h10 h11 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  have h21 := c2Node_step_hold h11 h10 (fun h ↦ by omega)
  have h30 := c2Node_step_hold h20 h21 (fun h ↦ by omega)
  have h31 := c2Node_step_pass h21 h20 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  dsimp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> dsimp
    · rw [h30.2.2.1]; decide
    · rw [h31.2.2.1]; decide
  · rw [Fin.sum_univ_two]
    fin_cases j <;> dsimp
    · rw [h30.2.2.2.1]; abel
    · rw [h31.2.2.2.1]; abel

/-- **Unconditional Theorem 1 on arbitrary 2-node strongly connected loopless digraphs
(`convergesWithinSteps_fin_two_all`)**: for any vector dimension `d : ℕ`, any 2-node strongly
connected loopless digraph `G`, any valid round-robin schedule `rr`, and every initial quantized
vector assignment `y₀ : Fin 2 → Fin d → ℤ`, Algorithm 1 converges within `3 ≤ n m² = 8` steps. -/
theorem convergesWithinSteps_fin_two_all {G : Digraph (Fin 2)} (hSC : G.IsStronglyConnected)
    (hL : G.IsLoopless) (rr : Fin 2 → ℕ → Fin 2) (hrr : ∀ j tr, G.Adj j (rr j tr))
    (y₀ : Fin 2 → Fin d → ℤ) :
    ConvergesWithinSteps G rr y₀ (Fintype.card (Fin 2) * G.arcCount ^ 2) := by
  have hbound : 3 ≤ Fintype.card (Fin 2) * G.arcCount ^ 2 := by
    rw [fin_two_arcCount hSC hL]; decide
  rcases lt_trichotomy (toLex (y₀ 0)) (toLex (y₀ 1)) with h01 | heq | h10
  · obtain ⟨hz3, hy3⟩ := finTwoStep_three_of_lt y₀ h01
    refine convergesWithinSteps_of_full_mass_at G rr hrr y₀ (S_t := 3) hbound ?_ ?_
    · intro j; rw [alg1Run_fin_two_eq hSC hL rr hrr y₀ 3]; exact hz3 j
    · intro j; rw [alg1Run_fin_two_eq hSC hL rr hrr y₀ 3]; exact hy3 j
  · have hy : y₀ = fun _ ↦ y₀ 0 := by
      ext j a
      fin_cases j
      · rfl
      · exact congrFun (toLex.injective heq).symm a
    rw [hy]; exact convergesWithinSteps_const G rr (y₀ 0)
  · obtain ⟨hz3, hy3⟩ := finTwoStep_three_of_gt y₀ h10
    refine convergesWithinSteps_of_full_mass_at G rr hrr y₀ (S_t := 3) hbound ?_ ?_
    · intro j; rw [alg1Run_fin_two_eq hSC hL rr hrr y₀ 3]; exact hz3 j
    · intro j; rw [alg1Run_fin_two_eq hSC hL rr hrr y₀ 3]; exact hy3 j

end FinTwo

/-! ### Directed 3-Cycle `Digraph.cycleFinThree` (`n = 3, m = 3`) -/

section CycleFinThree
variable {d : ℕ}

private def shiftFinThreeState (st : QuantizedConsensusState (Fin 3) d) :
    QuantizedConsensusState (Fin 3) d where
  yBuf j := st.yBuf (j + 1)
  zBuf j := st.zBuf (j + 1)
  yState j := st.yState (j + 1)
  zState j := st.zState (j + 1)
  tr j := st.tr (j + 1)
  yMsg j i := st.yMsg (j + 1) (i + 1)
  zMsg j i := st.zMsg (j + 1) (i + 1)

private lemma shiftFinThreeState_weightedInit (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ) :
    shiftFinThreeState (alg1WeightedInit cycleFinThreeTarget y₀ z₀) =
      alg1WeightedInit cycleFinThreeTarget (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1)) := by
  ext j i <;> simp [shiftFinThreeState]

private lemma shiftFinThreeState_step (st : QuantizedConsensusState (Fin 3) d) :
    shiftFinThreeState (cycleFinThreeStep st) = cycleFinThreeStep (shiftFinThreeState st) := by
  have hadd : ∀ j : Fin 3, (j + 1) + 2 = (j + 2) + 1 := fun j ↦ by fin_cases j <;> rfl
  have hrr : ∀ i j : Fin 3, (i + 1 + 1 = j + 1) ↔ (i + 1 = j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  ext j i <;> simp [shiftFinThreeState, hadd, hrr]

private lemma weightedConvergesWithinSteps_cycleFinThree_shift (y₀ : Fin 3 → Fin d → ℤ)
    (z₀ : Fin 3 → ℤ) {bound : ℕ}
    (h : WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget
      (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1)) bound) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ bound := by
  have hrun : ∀ μ : ℕ, shiftFinThreeState
      (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ) =
      alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget
        (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1)) μ := fun μ ↦ by
    rw [alg1WeightedRun_cycleFinThree_eq, alg1WeightedRun_cycleFinThree_eq]
    induction μ with
    | zero => exact shiftFinThreeState_weightedInit y₀ z₀
    | succ μ ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      rw [shiftFinThreeState_step, ih]
  have havg : exactWeightedAverage (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1)) =
      exactWeightedAverage y₀ z₀ := by
    ext a
    simp only [exactWeightedAverage_apply]
    have hs1 := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j ↦ (y₀ j a : ℝ))
    have hs2 := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j ↦ (z₀ j : ℝ))
    simp only [Equiv.coe_addRight] at hs1 hs2
    rw [hs1, hs2]
  rw [weightedConvergesWithinSteps_iff] at h ⊢
  obtain ⟨hz_pos, S_t, hS, hconv⟩ := h
  have hsumZ : ∑ l : Fin 3, z₀ (l + 1) = ∑ l : Fin 3, z₀ l := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) z₀
  refine ⟨hsumZ ▸ hz_pos, S_t, hS, fun μ hμ j ↦ ?_⟩
  have hj : (j + 2 : Fin 3) + 1 = j := by fin_cases j <;> rfl
  have hz : (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ).zState j =
      (shiftFinThreeState
        (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ)).zState (j + 2) := by
    simp [shiftFinThreeState, hj]
  have hq : (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ).qState j =
      (shiftFinThreeState
        (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ)).qState (j + 2) := by
    ext a; simp [shiftFinThreeState, hj]
  obtain ⟨hz', hq'⟩ := hconv μ hμ (j + 2)
  exact ⟨by rw [hz, hrun μ]; exact hz', by rw [hq, hrun μ, hq', havg]⟩

private def C3Node (st : QuantizedConsensusState (Fin 3) d) (j : Fin 3)
    (zb : ℤ) (yb : Fin d → ℤ) (zs : ℤ) (ys : Fin d → ℤ) (zm : ℤ) (ym : Fin d → ℤ) : Prop :=
  st.zBuf j = zb ∧ st.yBuf j = yb ∧ st.zState j = zs ∧ st.yState j = ys ∧
    st.zMsg (j + 1) j = zm ∧ st.yMsg (j + 1) j = ym

private lemma C3Node.congr {st : QuantizedConsensusState (Fin 3) d} {j : Fin 3}
    {zb zb' zs zs' zm zm' : ℤ} {yb yb' ys ys' ym ym' : Fin d → ℤ}
    (h : C3Node st j zb yb zs ys zm ym)
    (hzb : zb = zb') (hyb : yb = yb') (hzs : zs = zs') (hys : ys = ys')
    (hzm : zm = zm') (hym : ym = ym') :
    C3Node st j zb' yb' zs' ys' zm' ym' := by
  subst hzb hyb hzs hys hzm hym; exact h

private lemma c3Node_weightedInit (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ) (j : Fin 3) :
    C3Node (alg1WeightedInit cycleFinThreeTarget y₀ z₀) j
      0 0 (if 0 < z₀ j then z₀ j else 0) (if 0 < z₀ j then y₀ j else 0)
      (if 0 < z₀ j then z₀ j else 0) (if 0 < z₀ j then y₀ j else 0) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

private lemma c3Node_weightedInit_pos {y₀ : Fin 3 → Fin d → ℤ} {z₀ : Fin 3 → ℤ} {j : Fin 3}
    (hj : 0 < z₀ j) :
    C3Node (alg1WeightedInit cycleFinThreeTarget y₀ z₀) j
      0 0 (z₀ j) (y₀ j) (z₀ j) (y₀ j) := by
  simpa [hj] using c3Node_weightedInit y₀ z₀ j

private lemma c3Node_weightedInit_zero {y₀ : Fin 3 → Fin d → ℤ} {z₀ : Fin 3 → ℤ} {j : Fin 3}
    (hz : z₀ j = 0) :
    C3Node (alg1WeightedInit cycleFinThreeTarget y₀ z₀) j 0 0 0 0 0 0 := by
  simpa [hz] using c3Node_weightedInit y₀ z₀ j

private lemma c3Node_step_pass {st : QuantizedConsensusState (Fin 3) d} {j : Fin 3}
    {zb zs zm zb' zs' zmIn : ℤ} {yb ys ym yb' ys' ymIn : Fin d → ℤ}
    (hj : C3Node st j zb yb zs ys zm ym)
    (hin : C3Node st (j + 2) zb' yb' zs' ys' zmIn ymIn)
    (hz : 0 < zb + zmIn) (hp : eventTriggerPass (zb + zmIn) (yb + ymIn) zs ys) :
    C3Node (cycleFinThreeStep st) j 0 0 (zb + zmIn) (yb + ymIn) (zb + zmIn) (yb + ymIn) := by
  have hmod : (j + 2 : Fin 3) + 1 = j := by fin_cases j <;> rfl
  have hzm : st.zMsg j (j + 2) = zmIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.1
  have hym : st.yMsg j (j + 2) = ymIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.2
  have hcond : 0 < st.zBuf j + st.zMsg j (j + 2) ∧
      eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
        (st.zState j) (st.yState j) := by
    rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hzm, hym]
    exact ⟨hz, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cycleFinThreeStep_zBuf]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  · rw [cycleFinThreeStep_yBuf]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  · rw [cycleFinThreeStep_zState, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hj.1, hzm]
  · rw [cycleFinThreeStep_yState, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hj.2.1, hym]
  · rw [cycleFinThreeStep_zMsg, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond, rfl⟩ h, hj.1, hzm]
  · rw [cycleFinThreeStep_yMsg, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond, rfl⟩ h, hj.2.1, hym]

private lemma c3Node_step_hold {st : QuantizedConsensusState (Fin 3) d} {j : Fin 3}
    {zb zs zm zb' zs' zmIn : ℤ} {yb ys ym yb' ys' ymIn : Fin d → ℤ}
    (hj : C3Node st j zb yb zs ys zm ym)
    (hin : C3Node st (j + 2) zb' yb' zs' ys' zmIn ymIn)
    (hnp : ¬ (0 < zb + zmIn ∧ eventTriggerPass (zb + zmIn) (yb + ymIn) zs ys)) :
    C3Node (cycleFinThreeStep st) j (zb + zmIn) (yb + ymIn) zs ys 0 0 := by
  have hmod : (j + 2 : Fin 3) + 1 = j := by fin_cases j <;> rfl
  have hzm : st.zMsg j (j + 2) = zmIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.1
  have hym : st.yMsg j (j + 2) = ymIn := by nth_rw 1 [← hmod]; exact hin.2.2.2.2.2
  have hcond : ¬ (0 < st.zBuf j + st.zMsg j (j + 2) ∧
      eventTriggerPass (st.zBuf j + st.zMsg j (j + 2)) (st.yBuf j + st.yMsg j (j + 2))
        (st.zState j) (st.yState j)) := by
    rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hzm, hym]
    exact hnp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cycleFinThreeStep_zBuf, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.1, hzm]
  · rw [cycleFinThreeStep_yBuf, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.1, hym]
  · rw [cycleFinThreeStep_zState, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.2.1]
  · rw [cycleFinThreeStep_yState, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hj.2.2.2.1]
  · rw [cycleFinThreeStep_zMsg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hcond
  · rw [cycleFinThreeStep_yMsg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hcond

private lemma c3_proportional_of_nodes {st : QuantizedConsensusState (Fin 3) d}
    {Z : ℤ} {Y : Fin d → ℤ} (hZ : 0 < Z)
    {zm0 zm1 zm2 : ℤ} {ym0 ym1 ym2 : Fin d → ℤ}
    (h0 : C3Node st 0 0 0 Z Y zm0 ym0)
    (h1 : C3Node st 1 0 0 Z Y zm1 ym1)
    (h2 : C3Node st 2 0 0 Z Y zm2 ym2)
    (hm0 : (zm0 = 0 ∧ ym0 = 0) ∨ (zm0 = Z ∧ ym0 = Y))
    (hm1 : (zm1 = 0 ∧ ym1 = 0) ∨ (zm1 = Z ∧ ym1 = Y))
    (hm2 : (zm2 = 0 ∧ ym2 = 0) ∨ (zm2 = Z ∧ ym2 = Y))
    (hoff : ∀ j i : Fin 3, i + 1 ≠ j → st.zMsg j i = 0 ∧ st.yMsg j i = 0) :
    IsProportionalState Z Y st := by
  refine ⟨hZ, fun j ↦ ⟨1, zero_lt_one, ?_, ?_⟩, fun j ↦ ⟨0, le_rfl, ?_, ?_⟩,
    fun j i ↦ ?_⟩
  · fin_cases j <;> dsimp <;> [exact (one_mul Z).symm ▸ h0.2.2.1;
      exact (one_mul Z).symm ▸ h1.2.2.1; exact (one_mul Z).symm ▸ h2.2.2.1]
  · fin_cases j <;> dsimp <;> [exact (one_smul ℤ Y).symm ▸ h0.2.2.2.1;
      exact (one_smul ℤ Y).symm ▸ h1.2.2.2.1; exact (one_smul ℤ Y).symm ▸ h2.2.2.2.1]
  · fin_cases j <;> dsimp <;> [exact (zero_mul Z).symm ▸ h0.1;
      exact (zero_mul Z).symm ▸ h1.1; exact (zero_mul Z).symm ▸ h2.1]
  · fin_cases j <;> dsimp <;> [exact (zero_smul ℤ Y).symm ▸ h0.2.1;
      exact (zero_smul ℤ Y).symm ▸ h1.2.1; exact (zero_smul ℤ Y).symm ▸ h2.2.1]
  · by_cases hij : i + 1 = j
    · subst hij
      fin_cases i <;> dsimp
      · rcases hm0 with ⟨hza, hya⟩ | ⟨hza, hya⟩
        · exact ⟨0, le_rfl, h0.2.2.2.2.1.trans (hza.trans (zero_mul Z).symm),
            h0.2.2.2.2.2.trans (hya.trans (zero_smul ℤ Y).symm)⟩
        · exact ⟨1, zero_le_one, h0.2.2.2.2.1.trans (hza.trans (one_mul Z).symm),
            h0.2.2.2.2.2.trans (hya.trans (one_smul ℤ Y).symm)⟩
      · rcases hm1 with ⟨hza, hya⟩ | ⟨hza, hya⟩
        · exact ⟨0, le_rfl, h1.2.2.2.2.1.trans (hza.trans (zero_mul Z).symm),
            h1.2.2.2.2.2.trans (hya.trans (zero_smul ℤ Y).symm)⟩
        · exact ⟨1, zero_le_one, h1.2.2.2.2.1.trans (hza.trans (one_mul Z).symm),
            h1.2.2.2.2.2.trans (hya.trans (one_smul ℤ Y).symm)⟩
      · rcases hm2 with ⟨hza, hya⟩ | ⟨hza, hya⟩
        · exact ⟨0, le_rfl, h2.2.2.2.2.1.trans (hza.trans (zero_mul Z).symm),
            h2.2.2.2.2.2.trans (hya.trans (zero_smul ℤ Y).symm)⟩
        · exact ⟨1, zero_le_one, h2.2.2.2.2.1.trans (hza.trans (one_mul Z).symm),
            h2.2.2.2.2.2.trans (hya.trans (one_smul ℤ Y).symm)⟩
    · exact ⟨0, le_rfl, (hoff j i hij).1.trans (zero_mul Z).symm,
        (hoff j i hij).2.trans (zero_smul ℤ Y).symm⟩

private lemma cycleFinThreeStep_off_msg (st : QuantizedConsensusState (Fin 3) d)
    (j i : Fin 3) (h : i + 1 ≠ j) :
    (cycleFinThreeStep st).zMsg j i = 0 ∧ (cycleFinThreeStep st).yMsg j i = 0 := by
  simp [h]

private lemma c3_converges_of_nodes (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : 0 < ∑ i : Fin 3, z₀ i)
    (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0)
    {S_t : ℕ} (hS : S_t ≤ 27)
    {zb0 zb1 zb2 zs0 zs1 zs2 zm0 zm1 zm2 : ℤ}
    {yb0 yb1 yb2 ys0 ys1 ys2 ym0 ym1 ym2 : Fin d → ℤ}
    (h0 : C3Node (cycleFinThreeStep^[S_t] (alg1WeightedInit cycleFinThreeTarget y₀ z₀))
      0 zb0 yb0 zs0 ys0 zm0 ym0)
    (h1 : C3Node (cycleFinThreeStep^[S_t] (alg1WeightedInit cycleFinThreeTarget y₀ z₀))
      1 zb1 yb1 zs1 ys1 zm1 ym1)
    (h2 : C3Node (cycleFinThreeStep^[S_t] (alg1WeightedInit cycleFinThreeTarget y₀ z₀))
      2 zb2 yb2 zs2 ys2 zm2 ym2)
    (hz0 : zs0 = z₀ 0 + z₀ 1 + z₀ 2) (hz1 : zs1 = z₀ 0 + z₀ 1 + z₀ 2)
    (hz2 : zs2 = z₀ 0 + z₀ 1 + z₀ 2)
    (hy0 : ys0 = y₀ 0 + y₀ 1 + y₀ 2) (hy1 : ys1 = y₀ 0 + y₀ 1 + y₀ 2)
    (hy2 : ys2 = y₀ 0 + y₀ 1 + y₀ 2) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 27 := by
  refine weightedConvergesWithinSteps_of_full_mass_at Digraph.cycleFinThree cycleFinThreeTarget
    cycleFinThreeTarget_adj y₀ z₀ hz₀_nn hz₀_pos hy₀_zero hS ?_ ?_
  · intro j
    rw [alg1WeightedRun_cycleFinThree_eq, Fin.sum_univ_three]
    fin_cases j <;> dsimp
    · exact h0.2.2.1.trans hz0
    · exact h1.2.2.1.trans hz1
    · exact h2.2.2.1.trans hz2
  · intro j
    rw [alg1WeightedRun_cycleFinThree_eq, Fin.sum_univ_three]
    fin_cases j <;> dsimp
    · exact h0.2.2.2.1.trans hy0
    · exact h1.2.2.2.1.trans hy1
    · exact h2.2.2.2.1.trans hy2

private lemma cycleFinThree_weighted_one_active (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0)
    (h0 : z₀ 0 = 0) (h1 : 0 < z₀ 1) (h2 : z₀ 2 = 0) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 27 := by
  have hy0 : y₀ 0 = 0 := hy₀_zero 0 h0
  have hy2 : y₀ 2 = 0 := hy₀_zero 2 h2
  have a00 := c3Node_weightedInit_zero h0 (y₀ := y₀)
  have a01 := c3Node_weightedInit_pos h1 (y₀ := y₀)
  have a02 := c3Node_weightedInit_zero h2 (y₀ := y₀)
  have a10 := c3Node_step_hold a00 a02 (fun h ↦ by omega)
  have a11 := c3Node_step_hold a01 a00 (fun h ↦ by omega)
  have a12 := c3Node_step_pass a02 a01 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  have a20 := c3Node_step_pass a10 a12 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
  have a21 := c3Node_step_hold a11 a10 (fun h ↦ by omega)
  have a22 := c3Node_step_hold a12 a11 (fun h ↦ by omega)
  exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
    (S_t := 2) (by decide) a20 a21 a22
    (by omega) (by omega) (by omega) (by simp [hy0, hy2]) (by simp [hy0, hy2])
    (by simp [hy0, hy2])

private lemma cycleFinThree_weighted_two_active (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0)
    (h0 : 0 < z₀ 0) (h1 : 0 < z₀ 1) (h2 : z₀ 2 = 0) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 27 := by
  have hy2 : y₀ 2 = 0 := hy₀_zero 2 h2
  have a00 := c3Node_weightedInit_pos h0 (y₀ := y₀)
  have a01 := c3Node_weightedInit_pos h1 (y₀ := y₀)
  have a02 := c3Node_weightedInit_zero h2 (y₀ := y₀)
  by_cases h01 : eventTriggerPass (z₀ 1) (y₀ 1) (z₀ 0) (y₀ 0)
  · by_cases h10 : eventTriggerPass (z₀ 0) (y₀ 0) (z₀ 1) (y₀ 1)
    · obtain ⟨hz01, hy01⟩ := eventTriggerPass_antisymm h01 h10
      have a10 := c3Node_step_hold a00 a02 (fun h ↦ by omega)
      have a11 := c3Node_step_pass a01 a00 (by omega) (by simpa using h10)
      have a12 := c3Node_step_pass a02 a01 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a20 := c3Node_step_pass a10 a12 (by omega) (by simpa using h01)
      have a21 := c3Node_step_hold a11 a10 (fun h ↦ by omega)
      have a22 := c3Node_step_pass a12 a11 (by omega)
        (by simp [hz01, hy01])
      have b20 : C3Node _ 0 0 0 (z₀ 1) (y₀ 1) (z₀ 1) (y₀ 1) :=
        a20.congr (by omega) (by simp) (by omega) (by simp) (by omega) (by simp)
      have b21 : C3Node _ 1 0 0 (z₀ 1) (y₀ 1) 0 0 :=
        a21.congr (by omega) (by simp) (by rw [hz01]; omega) (by simp [hy01]) rfl rfl
      have b22 : C3Node _ 2 0 0 (z₀ 1) (y₀ 1) (z₀ 1) (y₀ 1) :=
        a22.congr (by omega) (by simp) (by rw [hz01]; omega) (by simp [hy01])
          (by rw [hz01]; omega) (by simp [hy01])
      have hprop : IsProportionalState (z₀ 1) (y₀ 1)
          (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 2) := by
        rw [alg1WeightedRun_cycleFinThree_eq]
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        exact c3_proportional_of_nodes h1 b20 b21 b22 (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
          (.inr ⟨rfl, rfl⟩) (fun j i hij ↦ cycleFinThreeStep_off_msg _ j i hij)
      refine weightedConvergesWithinSteps_of_proportional_at Digraph.cycleFinThree
        cycleFinThreeTarget y₀ z₀ (S_t := 2) (by decide) (z₀ 1) (y₀ 1) 2 (by decide) hprop ?_ ?_
      · rw [Fin.sum_univ_three, hz01, h2]; ring
      · rw [Fin.sum_univ_three, hy01, hy2]; simp [two_smul]
    · have a10 := c3Node_step_hold a00 a02 (fun h ↦ by omega)
      have a11 := c3Node_step_hold a01 a00 (fun h ↦ h10 (by simpa using h.2))
      have a12 := c3Node_step_pass a02 a01 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a20 := c3Node_step_pass a10 a12 (by omega) (by simpa using h01)
      have a21 := c3Node_step_hold a11 a10 (fun h ↦ h10 (by simpa using h.2))
      have a22 := c3Node_step_hold a12 a11 (fun h ↦ by omega)
      have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
      have a31 := c3Node_step_pass a21 a20 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a32 := c3Node_step_hold a22 a21 (fun h ↦ by omega)
      have a40 := c3Node_step_hold a30 a32 (fun h ↦ by omega)
      have a41 := c3Node_step_hold a31 a30 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
      have a42 := c3Node_step_pass a32 a31 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a50 := c3Node_step_pass a40 a42 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a51 := c3Node_step_hold a41 a40 (fun h ↦ by omega)
      have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
      exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
        (S_t := 5) (by decide) a50 a51 a52
        (by omega) (by omega) (by omega) (by rw [hy2]; abel) (by rw [hy2]; abel)
        (by rw [hy2]; abel)
  · have h10 : eventTriggerPass (z₀ 0) (y₀ 0) (z₀ 1) (y₀ 1) :=
      (eventTriggerPass_total (z₀ 1) (y₀ 1) (z₀ 0) (y₀ 0)).resolve_left h01
    have a10 := c3Node_step_hold a00 a02 (fun h ↦ by omega)
    have a11 := c3Node_step_pass a01 a00 (by omega) (by simpa using h10)
    have a12 := c3Node_step_pass a02 a01 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a20 := c3Node_step_hold a10 a12 (fun h ↦ h01 (by simpa using h.2))
    have a21 := c3Node_step_hold a11 a10 (fun h ↦ by omega)
    have a22 := c3Node_step_pass a12 a11 (by omega) (by simpa using h10)
    have a30 := c3Node_step_pass a20 a22 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a31 := c3Node_step_hold a21 a20 (fun h ↦ by omega)
    have a32 := c3Node_step_hold a22 a21 (fun h ↦ by omega)
    have a40 := c3Node_step_hold a30 a32 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a41 := c3Node_step_pass a31 a30 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a42 := c3Node_step_hold a32 a31 (fun h ↦ by omega)
    have a50 := c3Node_step_hold a40 a42 (fun h ↦ by omega)
    have a51 := c3Node_step_hold a41 a40 (fun h ↦ by omega)
    have a52 := c3Node_step_pass a42 a41 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
      (S_t := 5) (by decide) a50 a51 a52
      (by omega) (by omega) (by omega) (by rw [hy2]; abel) (by rw [hy2]; abel)
      (by rw [hy2]; abel)

private lemma cycleFinThree_weighted_three_active (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (h0 : 0 < z₀ 0) (h1 : 0 < z₀ 1) (h2 : 0 < z₀ 2)
    (h01 : eventTriggerPass (z₀ 1) (y₀ 1) (z₀ 0) (y₀ 0))
    (h21 : eventTriggerPass (z₀ 1) (y₀ 1) (z₀ 2) (y₀ 2)) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 27 := by
  have hz₀_nn : ∀ j, 0 ≤ z₀ j := fun j ↦ by fin_cases j <;> dsimp <;> omega
  have hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0 := fun j hj ↦ by fin_cases j <;> dsimp at hj <;> omega
  have a00 := c3Node_weightedInit_pos h0 (y₀ := y₀)
  have a01 := c3Node_weightedInit_pos h1 (y₀ := y₀)
  have a02 := c3Node_weightedInit_pos h2 (y₀ := y₀)
  by_cases h10 : eventTriggerPass (z₀ 0) (y₀ 0) (z₀ 1) (y₀ 1) <;>
    by_cases h12 : eventTriggerPass (z₀ 2) (y₀ 2) (z₀ 1) (y₀ 1)
  · obtain ⟨hz01, hy01⟩ := eventTriggerPass_antisymm h01 h10
    obtain ⟨hz21, hy21⟩ := eventTriggerPass_antisymm h21 h12
    have b00 := a00.congr rfl rfl hz01.symm hy01.symm hz01.symm hy01.symm
    have b02 := a02.congr rfl rfl hz21.symm hy21.symm hz21.symm hy21.symm
    have hprop : IsProportionalState (z₀ 1) (y₀ 1)
        (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 0) := by
      rw [alg1WeightedRun_zero]
      exact c3_proportional_of_nodes h1 b00 a01 b02 (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
        (.inr ⟨rfl, rfl⟩) fun j i hij ↦ by simp [hij]
    refine weightedConvergesWithinSteps_of_proportional_at Digraph.cycleFinThree
      cycleFinThreeTarget y₀ z₀ (S_t := 0) (by decide) (z₀ 1) (y₀ 1) 3 (by decide) hprop ?_ ?_
    · rw [Fin.sum_univ_three, ← hz01, ← hz21]; ring
    · rw [Fin.sum_univ_three, ← hy01, ← hy21]; ext a; simp; ring
  · obtain ⟨hz01, hy01⟩ := eventTriggerPass_antisymm h01 h10
    have h20_not : ¬ eventTriggerPass (z₀ 2) (y₀ 2) (z₀ 0) (y₀ 0) := by
      simpa [hz01, hy01] using h12
    have a10 := c3Node_step_hold a00 a02 (fun h ↦ h20_not (by simpa using h.2))
    have a11 := c3Node_step_pass a01 a00 (by omega) (by simpa using h10)
    have a12 := c3Node_step_pass a02 a01 (by omega) (by simpa using h21)
    have a20 := c3Node_step_pass a10 a12 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a21 := c3Node_step_hold a11 a10 (fun h ↦ by omega)
    have a22 := c3Node_step_pass a12 a11 (by omega)
      (by simp [hz01, hy01])
    have a30 := c3Node_step_hold a20 a22 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a31 := c3Node_step_pass a21 a20 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a32 := c3Node_step_hold a22 a21 (fun h ↦ by omega)
    have a40 := c3Node_step_hold a30 a32 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a41 := c3Node_step_hold a31 a30 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a42 := c3Node_step_pass a32 a31 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a50 := c3Node_step_pass a40 a42 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a51 := c3Node_step_hold a41 a40 (fun h ↦ by omega)
    have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
    have a60 := c3Node_step_hold a50 a52 (fun h ↦ by omega)
    have a61 := c3Node_step_pass a51 a50 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a62 := c3Node_step_hold a52 a51 (fun h ↦ by omega)
    have a70 := c3Node_step_hold a60 a62 (fun h ↦ by omega)
    have a71 := c3Node_step_hold a61 a60 (fun h ↦ by omega)
    have a72 := c3Node_step_pass a62 a61 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
      (S_t := 7) (by decide) a70 a71 a72
      (by omega) (by omega) (by omega) (by abel) (by abel) (by abel)
  · obtain ⟨hz21, hy21⟩ := eventTriggerPass_antisymm h21 h12
    have a10 := c3Node_step_pass a00 a02 (by omega) (by simpa [hz21, hy21] using h01)
    have a11 := c3Node_step_hold a01 a00 (fun h ↦ h10 (by simpa using h.2))
    have a12 := c3Node_step_pass a02 a01 (by omega) (by simpa using h21)
    have a20 := c3Node_step_pass a10 a12 (by omega)
      (by simp [hz21, hy21])
    have a21 := c3Node_step_pass a11 a10 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a22 := c3Node_step_hold a12 a11 (fun h ↦ by omega)
    have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
    have a31 := c3Node_step_hold a21 a20 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a32 := c3Node_step_pass a22 a21 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a40 := c3Node_step_pass a30 a32 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a41 := c3Node_step_hold a31 a30 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
    have a42 := c3Node_step_hold a32 a31 (fun h ↦ by omega)
    have a50 := c3Node_step_hold a40 a42 (fun h ↦ by omega)
    have a51 := c3Node_step_pass a41 a40 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
    have a60 := c3Node_step_hold a50 a52 (fun h ↦ by omega)
    have a61 := c3Node_step_hold a51 a50 (fun h ↦ by omega)
    have a62 := c3Node_step_pass a52 a51 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a70 := c3Node_step_pass a60 a62 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
    have a71 := c3Node_step_hold a61 a60 (fun h ↦ by omega)
    have a72 := c3Node_step_hold a62 a61 (fun h ↦ by omega)
    exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
      (S_t := 7) (by decide) a70 a71 a72
      (by omega) (by omega) (by omega) (by abel) (by abel) (by abel)
  · by_cases h02 : eventTriggerPass (z₀ 2) (y₀ 2) (z₀ 0) (y₀ 0)
    · have a10 := c3Node_step_pass a00 a02 (by omega) (by simpa using h02)
      have a11 := c3Node_step_hold a01 a00 (fun h ↦ h10 (by simpa using h.2))
      have a12 := c3Node_step_pass a02 a01 (by omega) (by simpa using h21)
      have a20 := c3Node_step_pass a10 a12 (by omega) (by simpa using h21)
      have a22 := c3Node_step_hold a12 a11 (fun h ↦ by omega)
      by_cases hsum_le : eventTriggerPass (z₀ 1) (y₀ 1) (z₀ 0 + z₀ 2) (y₀ 0 + y₀ 2)
      · by_cases hsum_ge : eventTriggerPass (z₀ 0 + z₀ 2) (y₀ 0 + y₀ 2) (z₀ 1) (y₀ 1)
        · obtain ⟨hz_eq, hy_eq⟩ := eventTriggerPass_antisymm hsum_ge hsum_le
          have a21 := c3Node_step_pass a11 a10 (by omega) (by simpa using hsum_ge)
          have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
          have a31 := c3Node_step_pass a21 a20 (by omega) (by simp [hz_eq, hy_eq])
          have a32 := c3Node_step_pass a22 a21 (by omega) (by simp [hz_eq, hy_eq])
          have b30 : C3Node _ 0 0 0 (z₀ 1) (y₀ 1) 0 0 :=
            a30.congr (by omega) (by simp) (by omega) (by simp) rfl rfl
          have b31 : C3Node _ 1 0 0 (z₀ 1) (y₀ 1) (z₀ 1) (y₀ 1) :=
            a31.congr rfl rfl (by omega) (by simp) (by omega) (by simp)
          have b32 : C3Node _ 2 0 0 (z₀ 1) (y₀ 1) (z₀ 1) (y₀ 1) :=
            a32.congr rfl rfl (by omega) (by simp [hy_eq]) (by omega) (by simp [hy_eq])
          have hprop : IsProportionalState (z₀ 1) (y₀ 1)
              (alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ 3) := by
            rw [alg1WeightedRun_cycleFinThree_eq]
            simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
            exact c3_proportional_of_nodes h1 b30 b31 b32 (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
              (.inr ⟨rfl, rfl⟩) (fun j i hij ↦ cycleFinThreeStep_off_msg _ j i hij)
          refine weightedConvergesWithinSteps_of_proportional_at Digraph.cycleFinThree
            cycleFinThreeTarget y₀ z₀ (S_t := 3) (by decide) (z₀ 1) (y₀ 1) 2 (by decide) hprop ?_
            ?_
          · rw [Fin.sum_univ_three]; linarith
          · rw [Fin.sum_univ_three, ← hy_eq]; simp [two_smul]; abel
        · have a21 := c3Node_step_hold a11 a10 (fun h ↦ hsum_ge (by simpa using h.2))
          have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
          have a31 := c3Node_step_pass a21 a20 (by omega)
            (eventTriggerPass_of_z_lt _ _ (by omega))
          have a32 := c3Node_step_hold a22 a21 (fun h ↦ by omega)
          have a40 := c3Node_step_hold a30 a32 (fun h ↦ by omega)
          have a41 := c3Node_step_hold a31 a30
            (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
          have a42 := c3Node_step_pass a32 a31 (by omega)
            (eventTriggerPass_of_z_lt _ _ (by omega))
          have a50 := c3Node_step_pass a40 a42 (by omega)
            (eventTriggerPass_of_z_lt _ _ (by omega))
          have a51 := c3Node_step_hold a41 a40 (fun h ↦ by omega)
          have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
          exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
            (S_t := 5) (by decide) a50 a51 a52
            (by omega) (by omega) (by omega) (by abel) (by abel) (by abel)
      · have hsum_gt : eventTriggerPass (z₀ 0 + z₀ 2) (y₀ 0 + y₀ 2) (z₀ 1) (y₀ 1) :=
          (eventTriggerPass_total (z₀ 1) (y₀ 1) (z₀ 0 + z₀ 2) (y₀ 0 + y₀ 2)).resolve_left hsum_le
        have hsum_z_ge : z₀ 1 ≤ z₀ 0 + z₀ 2 := eventTriggerPass_z_le hsum_gt
        have a21 := c3Node_step_pass a11 a10 (by omega) (by simpa using hsum_gt)
        have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
        have a31 := c3Node_step_hold a21 a20 (fun h ↦ hsum_le (by simpa using h.2))
        have a32 := c3Node_step_pass a22 a21 (by omega) (by simpa using hsum_gt)
        have a40 := c3Node_step_pass a30 a32 (by omega) (by simpa using hsum_gt)
        have a41 := c3Node_step_hold a31 a30 (fun h ↦ hsum_le (by simpa using h.2))
        have a42 := c3Node_step_hold a32 a31 (fun h ↦ by omega)
        have a50 := c3Node_step_hold a40 a42 (fun h ↦ by omega)
        have a51 := c3Node_step_pass a41 a40 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
        have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
        have a60 := c3Node_step_hold a50 a52 (fun h ↦ by omega)
        have a61 := c3Node_step_hold a51 a50 (fun h ↦ by omega)
        have a62 := c3Node_step_pass a52 a51 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
        have a70 := c3Node_step_pass a60 a62 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
        have a71 := c3Node_step_hold a61 a60 (fun h ↦ by omega)
        have a72 := c3Node_step_hold a62 a61 (fun h ↦ by omega)
        exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
          (S_t := 7) (by decide) a70 a71 a72
          (by omega) (by omega) (by omega) (by abel) (by abel) (by abel)
    · have h20 : eventTriggerPass (z₀ 0) (y₀ 0) (z₀ 2) (y₀ 2) :=
        (eventTriggerPass_total (z₀ 2) (y₀ 2) (z₀ 0) (y₀ 0)).resolve_left h02
      have hz2_le_z0 : z₀ 2 ≤ z₀ 0 := eventTriggerPass_z_le h20
      have hz0_le_z1 : z₀ 0 ≤ z₀ 1 := eventTriggerPass_z_le h01
      have a10 := c3Node_step_hold a00 a02 (fun h ↦ h02 (by simpa using h.2))
      have a11 := c3Node_step_hold a01 a00 (fun h ↦ h10 (by simpa using h.2))
      have a12 := c3Node_step_pass a02 a01 (by omega) (by simpa using h21)
      have a20 := c3Node_step_pass a10 a12 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a21 := c3Node_step_hold a11 a10 (fun h ↦ h10 (by simpa using h.2))
      have a22 := c3Node_step_hold a12 a11 (fun h ↦ by omega)
      have a30 := c3Node_step_hold a20 a22 (fun h ↦ by omega)
      have a31 := c3Node_step_pass a21 a20 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a32 := c3Node_step_hold a22 a21 (fun h ↦ by omega)
      have a40 := c3Node_step_hold a30 a32 (fun h ↦ by omega)
      have a41 := c3Node_step_hold a31 a30 (fun h ↦ by have := eventTriggerPass_z_le h.2; omega)
      have a42 := c3Node_step_pass a32 a31 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a50 := c3Node_step_pass a40 a42 (by omega) (eventTriggerPass_of_z_lt _ _ (by omega))
      have a51 := c3Node_step_hold a41 a40 (fun h ↦ by omega)
      have a52 := c3Node_step_hold a42 a41 (fun h ↦ by omega)
      exact c3_converges_of_nodes y₀ z₀ hz₀_nn (by rw [Fin.sum_univ_three]; omega) hy₀_zero
        (S_t := 5) (by decide) a50 a51 a52
        (by omega) (by omega) (by omega) (by abel) (by abel) (by abel)

/-- **Unconditional universal weighted Theorem 1 on `Digraph.cycleFinThree`
(`weightedConvergesWithinSteps_cycleFinThree_all`)**: for every vector dimension `d : ℕ`, every
initial quantized vector assignment `y₀ : Fin 3 → Fin d → ℤ`, and any nonnegative mass weights
`z₀ : Fin 3 → ℤ` with at least one positive weight and `z₀ j = 0 → y₀ j = 0`, weighted Algorithm 1
on `Digraph.cycleFinThree` converges within `7 ≤ n m² = 27` steps. -/
theorem weightedConvergesWithinSteps_cycleFinThree_all (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : ∃ j, 0 < z₀ j)
    (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0) :
    WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀
      (Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2) := by
  have hbound : Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2 = 27 := by
    rw [arcCount_cycleFinThree]; decide
  rw [hbound]
  have rot1 : ∀ (y' : Fin 3 → Fin d → ℤ) (z' : Fin 3 → ℤ),
      WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget
        (fun j ↦ y' (j + 1)) (fun j ↦ z' (j + 1)) 27 →
      WeightedConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y' z' 27 :=
    fun y' z' h ↦ weightedConvergesWithinSteps_cycleFinThree_shift y' z' h
  rcases lt_trichotomy (z₀ 0) 0 with h0 | h0 | h0 <;>
    rcases lt_trichotomy (z₀ 1) 0 with h1 | h1 | h1 <;>
    rcases lt_trichotomy (z₀ 2) 0 with h2 | h2 | h2
  all_goals try exact absurd (hz₀_nn 0) (not_le.mpr h0)
  all_goals try exact absurd (hz₀_nn 1) (not_le.mpr h1)
  all_goals try exact absurd (hz₀_nn 2) (not_le.mpr h2)
  · obtain ⟨j, hj⟩ := hz₀_pos; fin_cases j <;> simp_all
  · exact rot1 _ _ (cycleFinThree_weighted_one_active (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1))
      (fun j ↦ hz₀_nn _) (fun j hj ↦ hy₀_zero _ hj) h1 h2 h0)
  · exact cycleFinThree_weighted_one_active y₀ z₀ hz₀_nn hy₀_zero h0 h1 h2
  · exact rot1 _ _ (cycleFinThree_weighted_two_active (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1))
      (fun j ↦ hz₀_nn _) (fun j hj ↦ hy₀_zero _ hj) h1 h2 h0)
  · exact rot1 _ _ (rot1 _ _ (cycleFinThree_weighted_one_active
      (fun j ↦ y₀ ((j + 1) + 1)) (fun j ↦ z₀ ((j + 1) + 1))
      (fun j ↦ hz₀_nn _) (fun j hj ↦ hy₀_zero _ hj) h2 h0 h1))
  · exact rot1 _ _ (rot1 _ _ (cycleFinThree_weighted_two_active
      (fun j ↦ y₀ ((j + 1) + 1)) (fun j ↦ z₀ ((j + 1) + 1))
      (fun j ↦ hz₀_nn _) (fun j hj ↦ hy₀_zero _ hj) h2 h0 h1))
  · exact cycleFinThree_weighted_two_active y₀ z₀ hz₀_nn hy₀_zero h0 h1 h2
  · obtain ⟨j, hj⟩ := (hasLexLeadingMass_iff z₀ y₀).mp (exists_hasLexLeadingMass z₀ y₀)
    fin_cases j
    · exact rot1 _ _ (rot1 _ _ (cycleFinThree_weighted_three_active
        (fun j ↦ y₀ ((j + 1) + 1)) (fun j ↦ z₀ ((j + 1) + 1))
        h2 h0 h1 (hj 2) (hj 1)))
    · exact cycleFinThree_weighted_three_active y₀ z₀ h0 h1 h2 (hj 0) (hj 2)
    · exact rot1 _ _ (cycleFinThree_weighted_three_active
        (fun j ↦ y₀ (j + 1)) (fun j ↦ z₀ (j + 1))
        h1 h2 h0 (hj 1) (hj 0))

/-- **Unconditional universal Theorem 1 on `Digraph.cycleFinThree`
(`convergesWithinSteps_cycleFinThree_all`)**: for every vector dimension `d : ℕ` and every initial
quantized vector assignment `y₀ : Fin 3 → Fin d → ℤ` (with zero extra hypotheses on `y₀`),
Algorithm 1 on `Digraph.cycleFinThree` converges within `7 ≤ n m² = 27` steps. -/
theorem convergesWithinSteps_cycleFinThree_all (y₀ : Fin 3 → Fin d → ℤ) :
    ConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀
      (Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2) := by
  rw [← weightedConvergesWithinSteps_ones_iff]
  exact weightedConvergesWithinSteps_cycleFinThree_all y₀ (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    ⟨0, zero_lt_one⟩ (fun _ h ↦ absurd h one_ne_zero)

/-- **Unconditional Theorem 1 on `Digraph.cycleFinThree` for any round-robin order
(`convergesWithinSteps_cycleFinThree_of_order`)**: since every node of `Digraph.cycleFinThree` has
unique out-neighbor `j + 1` (`outDegree_cycleFinThree`), every `P : RoundRobinOrder
Digraph.cycleFinThree` satisfies `P.target = cycleFinThreeTarget` and hence converges within
`Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2 = 27` steps. -/
theorem convergesWithinSteps_cycleFinThree_of_order (P : RoundRobinOrder Digraph.cycleFinThree)
    (y₀ : Fin 3 → Fin d → ℤ) :
    ConvergesWithinSteps Digraph.cycleFinThree P.target y₀
      (Fintype.card (Fin 3) * Digraph.cycleFinThree.arcCount ^ 2) := by
  have htarget : P.target = cycleFinThreeTarget := by
    funext j tr
    have hpos : 0 < Digraph.cycleFinThree.outDegree j := by
      rw [outDegree_cycleFinThree]; omega
    have hadj : Digraph.cycleFinThree.Adj j (P.target j tr) := P.adj_target hpos tr
    rw [Digraph.cycleFinThree_adj] at hadj
    change P.target j tr = cycleFinThreeNext j
    rw [cycleFinThreeNext_apply]
    generalize P.target j tr = w at hadj ⊢
    fin_cases j <;> fin_cases w <;> simp_all
  rw [htarget]
  exact convergesWithinSteps_cycleFinThree_all y₀

/-- **Unconditional exact quantized average consensus on `Digraph.cycleFinThree`
(`achievesExactQuantizedAverageConsensus_cycleFinThree_all`)**: for every vector dimension `d : ℕ`
and every initial quantized vector assignment `y₀ : Fin 3 → Fin d → ℤ`, Algorithm 1 on
`Digraph.cycleFinThree` achieves `AchievesExactQuantizedAverageConsensus`. -/
theorem achievesExactQuantizedAverageConsensus_cycleFinThree_all (y₀ : Fin 3 → Fin d → ℤ) :
    AchievesExactQuantizedAverageConsensus
      (fun μ j ↦ (alg1Run Digraph.cycleFinThree cycleFinThreeTarget y₀ μ).qState j) y₀ :=
  achievesExactQuantizedAverageConsensus_of_convergesWithinSteps
    (convergesWithinSteps_cycleFinThree_all y₀)

end CycleFinThree

end Papers.arxiv_2207_08232
