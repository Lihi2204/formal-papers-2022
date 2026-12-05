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
# Finite-Time Convergence of Multidimensional Quantized Average Consensus

This module establishes unconditional finite-time exact convergence for the multidimensional
deterministic exact quantized average consensus protocol (Algorithm 1) of Apostolos I. Rikos,
Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time
$k$-means Clustering with Quantized Communucation and Transmission Stopping"*
(`arXiv:2207.08232v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08232.alg1PostReceiveZ_step_eq_sum_fiber`,
  `Papers.arxiv_2207_08232.alg1PostReceiveY_step_eq_sum_fiber`,
  `Papers.arxiv_2207_08232.alg1ActiveFinset`,
  `Papers.arxiv_2207_08232.alg1ActiveFinset_step_eq_image`,
  `Papers.arxiv_2207_08232.card_alg1ActiveFinset_step_le`,
  `Papers.arxiv_2207_08232.alg1PostReceive_dest_eq_of_card_eq`: fiberwise post-reception
  mass transport, non-increasing active-packet cardinality, and packet preservation upon
  active-set stabilization.
- `Papers.arxiv_2207_08232.exists_active_leadingMass_alg1WeightedRun`,
  `Papers.arxiv_2207_08232.exists_active_leadingMass_alg1Run`: inductive persistence and
  non-stalling of a lexicographic leading mass at every step of Algorithm 1.
- `Papers.arxiv_2207_08232.alg1WeightedRun_achievesExactWeightedQuantizedConsensus`,
  `Papers.arxiv_2207_08232.alg1Run_achievesExactQuantizedAverageConsensus`: unconditional
  finite-time exact quantized average consensus on arbitrary finite strongly connected digraphs
  with arbitrary round-robin schedules.

## Source correspondence

- `Paper.tex`:
  -  and : fiberwise mass-transport
    and active-packet semantics (`alg1PostReceiveZ_step_eq_sum_fiber`,
    `alg1PostReceiveY_step_eq_sum_fiber`, `alg1ActiveFinset`, `alg1ActiveFinset_step_eq_image`,
    `card_alg1ActiveFinset_step_le`, `alg1PostReceive_dest_eq_of_card_eq`).
  - , , : exact quantized
    consensus predicates (`alg1WeightedRun_achievesExactWeightedQuantizedConsensus`,
    `alg1Run_achievesExactQuantizedAverageConsensus`).
  - : Theorem 1 general convergence
    (`exists_active_leadingMass_alg1Run`, `alg1Run_achievesExactQuantizedAverageConsensus`).

## Formalization Notes

None (see `Papers.arxiv_2207_08232.QuantizedConsensus` for the Section V-A Setup 1 and
C2/C5 discrepancy counterexamples).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2207_08232

section FiberwiseEvolution
variable {V : Type*} {d : ℕ}

private lemma sum_postReceive_step_eq_sum_fiber [Fintype V] [DecidableEq V] {M : Type*}
    [AddCommMonoid M] (G : Digraph V) (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr))
    (st : QuantizedConsensusState V d) (val : V → M) (k : V)
    [Fintype (G.inNeighborSet k)] (P : V → Prop) [DecidablePred P]
    (hP : ∀ j, P j ↔ alg1Fires G st j) :
    ((if P k then 0 else val k) +
        ∑ i ∈ (G.inNeighborSet k).toFinset,
          if P i ∧ rr i (st.tr i) = k then val i else 0) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ alg1Dest G rr st j = k), val j := by
  classical
  have hin : (G.inNeighborSet k).toFinset = Finset.univ.filter (fun i ↦ G.Adj i k) := by
    ext i; simp [Digraph.mem_inNeighborSet_iff]
  have h1' : (if P k then (0 : M) else val k) =
      ∑ j : V, if ¬ P j ∧ j = k then val j else 0 := by
    calc
      (if P k then (0 : M) else val k) = if ¬ P k then val k else 0 := by
        split_ifs <;> simp
      _ = ∑ j : V, if k = j then (if ¬ P j then val j else 0) else 0 := by
        rw [Finset.sum_ite_eq Finset.univ k (fun j ↦ if ¬ P j then val j else 0)]
        simp
      _ = ∑ j : V, if ¬ P j ∧ j = k then val j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = k
        · subst hj; by_cases hPj : P j <;> simp [hPj]
        · have hkj : k ≠ j := fun h ↦ hj h.symm
          by_cases hPj : P j <;> simp [hj, hkj, hPj]
  have h2 : (∑ i ∈ (G.inNeighborSet k).toFinset,
        if P i ∧ rr i (st.tr i) = k then val i else 0) =
      ∑ j : V, if P j ∧ rr j (st.tr j) = k then val j else 0 := by
    rw [hin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj hcond hcond
    · rfl
    · rfl
    · exact absurd (hcond.2 ▸ hrr j (st.tr j)) hadj
    · rfl
  rw [h1', h2, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hf : alg1Fires G st j
  · have hPj : P j := (hP j).mpr hf
    rw [alg1Dest_of_fires G rr hf]
    by_cases hrrk : rr j (st.tr j) = k <;> simp [hPj, hrrk]
  · have hPj : ¬ P j := mt (hP j).mp hf
    rw [alg1Dest_of_not_fires G rr hf]
    by_cases hjk : j = k
    · subst hjk; simp [hPj]
    · simp [hPj, hjk]

/-- **Fiberwise mass-count evolution (`alg1PostReceiveZ_step_eq_sum_fiber`)**: assuming `rr j tr`
is always an out-neighbor of `j`, the post-reception mass count at node `k` after one step of
Algorithm 1 equals the sum of `alg1PostReceiveZ G st j` over all nodes `j` whose destination
`alg1Dest G rr st j` is `k`. -/
theorem alg1PostReceiveZ_step_eq_sum_fiber [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} (hrr : ∀ j tr, G.Adj j (rr j tr)) (st : QuantizedConsensusState V d)
    (k : V) :
    alg1PostReceiveZ G (alg1Step G rr st) k =
      ∑ j ∈ Finset.univ.filter (fun j ↦ alg1Dest G rr st j = k), alg1PostReceiveZ G st j := by
  classical
  rw [alg1PostReceiveZ_def, alg1Step_zBuf]
  simp_rw [alg1Step_zMsg]
  exact sum_postReceive_step_eq_sum_fiber G rr hrr st (alg1PostReceiveZ G st) k
    (alg1Fires G st) (fun _ ↦ Iff.rfl)

/-- **Fiberwise mass-vector evolution (`alg1PostReceiveY_step_eq_sum_fiber`)**: assuming `rr j tr`
is always an out-neighbor of `j`, the post-reception mass vector at node `k` after one step of
Algorithm 1 equals the sum of `alg1PostReceiveY G st j` over all nodes `j` whose destination
`alg1Dest G rr st j` is `k`. -/
theorem alg1PostReceiveY_step_eq_sum_fiber [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} (hrr : ∀ j tr, G.Adj j (rr j tr)) (st : QuantizedConsensusState V d)
    (k : V) :
    alg1PostReceiveY G (alg1Step G rr st) k =
      ∑ j ∈ Finset.univ.filter (fun j ↦ alg1Dest G rr st j = k), alg1PostReceiveY G st j := by
  classical
  rw [alg1PostReceiveY_def, alg1Step_yBuf]
  simp_rw [alg1Step_yMsg]
  exact sum_postReceive_step_eq_sum_fiber G rr hrr st (alg1PostReceiveY G st) k
    (alg1Fires G st) (fun _ ↦ Iff.rfl)

/-- The finite set of active nodes in state `st`, i.e., nodes holding strictly positive
post-reception mass count `0 < alg1PostReceiveZ G st j`. -/
noncomputable def alg1ActiveFinset [Fintype V] (G : Digraph V)
    (st : QuantizedConsensusState V d) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ 0 < alg1PostReceiveZ G st j)

/-- Definitional unfolding of `alg1ActiveFinset`. -/
lemma alg1ActiveFinset_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) :
    alg1ActiveFinset G st =
      by classical exact Finset.univ.filter (fun j ↦ 0 < alg1PostReceiveZ G st j) := by rfl

/-- Membership characterization for `alg1ActiveFinset`. -/
@[simp, grind =] theorem mem_alg1ActiveFinset_iff [Fintype V] (G : Digraph V)
    (st : QuantizedConsensusState V d) (j : V) :
    j ∈ alg1ActiveFinset G st ↔ 0 < alg1PostReceiveZ G st j := by
  classical simp [alg1ActiveFinset_def]

/-- **Image characterization of the updated active set (`alg1ActiveFinset_step_eq_image`)**:
when all post-reception mass counts in `st` are nonnegative and `rr` follows arcs of `G`, the
active set after one Algorithm 1 step is the exact image of `alg1ActiveFinset G st` under
`alg1Dest G rr st`. -/
theorem alg1ActiveFinset_step_eq_image [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} (hrr : ∀ j tr, G.Adj j (rr j tr)) {st : QuantizedConsensusState V d}
    (hnn : ∀ j, 0 ≤ alg1PostReceiveZ G st j) :
    alg1ActiveFinset G (alg1Step G rr st) = (alg1ActiveFinset G st).image (alg1Dest G rr st) := by
  classical
  ext k
  rw [mem_alg1ActiveFinset_iff, alg1PostReceiveZ_step_eq_sum_fiber hrr, Finset.mem_image]
  constructor
  · intro hpos
    by_contra! hno
    have hzero : ∀ j ∈ Finset.univ.filter (fun j ↦ alg1Dest G rr st j = k),
        alg1PostReceiveZ G st j = 0 := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hn : ¬ 0 < alg1PostReceiveZ G st j := fun hlt ↦
        hno j ((mem_alg1ActiveFinset_iff G st j).mpr hlt) hj.2
      exact le_antisymm (not_lt.mp hn) (hnn j)
    rw [Finset.sum_eq_zero hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨j, hj, rfl⟩
    rw [mem_alg1ActiveFinset_iff] at hj
    have hmem : j ∈ Finset.univ.filter (fun i ↦ alg1Dest G rr st i = alg1Dest G rr st j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
    have hle := Finset.single_le_sum (f := alg1PostReceiveZ G st)
      (fun i _ ↦ hnn i) hmem
    exact lt_of_lt_of_le hj hle

/-- **Monotonicity of active packet count (`card_alg1ActiveFinset_step_le`)**: one step of
Algorithm 1 never increases the number of active nodes. -/
theorem card_alg1ActiveFinset_step_le [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} (hrr : ∀ j tr, G.Adj j (rr j tr)) {st : QuantizedConsensusState V d}
    (hnn : ∀ j, 0 ≤ alg1PostReceiveZ G st j) :
    (alg1ActiveFinset G (alg1Step G rr st)).card ≤ (alg1ActiveFinset G st).card := by
  rw [alg1ActiveFinset_step_eq_image hrr hnn]
  exact Finset.card_image_le

/-- **Packet preservation upon active-set stabilization (`alg1PostReceive_dest_eq_of_card_eq`)**:
if one Algorithm 1 step preserves the cardinality of the active node set, then `alg1Dest G rr st`
is injective on `alg1ActiveFinset G st` and every active node's post-reception mass pair `(z, y)`
is transported intact to its destination `alg1Dest G rr st j`. -/
theorem alg1PostReceive_dest_eq_of_card_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    {rr : V → ℕ → V} (hrr : ∀ j tr, G.Adj j (rr j tr)) {st : QuantizedConsensusState V d}
    (hnn : ∀ j, 0 ≤ alg1PostReceiveZ G st j)
    (hy0 : ∀ j, alg1PostReceiveZ G st j = 0 → alg1PostReceiveY G st j = 0)
    (hcard : (alg1ActiveFinset G (alg1Step G rr st)).card = (alg1ActiveFinset G st).card) :
    Set.InjOn (alg1Dest G rr st) (alg1ActiveFinset G st) ∧
      ∀ j ∈ alg1ActiveFinset G st,
        alg1PostReceiveZ G (alg1Step G rr st) (alg1Dest G rr st j) =
            alg1PostReceiveZ G st j ∧
          alg1PostReceiveY G (alg1Step G rr st) (alg1Dest G rr st j) =
            alg1PostReceiveY G st j := by
  classical
  rw [alg1ActiveFinset_step_eq_image hrr hnn, Finset.card_image_iff] at hcard
  refine ⟨hcard, fun j hj ↦ ?_⟩
  let F := Finset.univ.filter (fun i ↦ alg1Dest G rr st i = alg1Dest G rr st j)
  have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  have hzeroZ : ∀ i ∈ F, i ≠ j → alg1PostReceiveZ G st i = 0 := by
    intro i hi hne
    rw [Finset.mem_filter] at hi
    by_contra! hnz
    have hi_act : i ∈ alg1ActiveFinset G st :=
      (mem_alg1ActiveFinset_iff G st i).mpr (lt_of_le_of_ne (hnn i) hnz.symm)
    exact hne (hcard hi_act hj hi.2)
  have hzeroY : ∀ i ∈ F, i ≠ j → alg1PostReceiveY G st i = 0 :=
    fun i hi hne ↦ hy0 i (hzeroZ i hi hne)
  exact ⟨(alg1PostReceiveZ_step_eq_sum_fiber hrr st _).trans
      (Finset.sum_eq_single j hzeroZ (fun h ↦ absurd hjF h)),
    (alg1PostReceiveY_step_eq_sum_fiber hrr st _).trans
      (Finset.sum_eq_single j hzeroY (fun h ↦ absurd hjF h))⟩

end FiberwiseEvolution

section LeadingMassPersistence
variable {V : Type*} {d : ℕ}

private lemma exists_active_leadingMass_alg1WeightedRun_strong [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr))
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : ∃ j, 0 < z₀ j)
    (μ : ℕ) :
    let st := alg1WeightedRun G rr y₀ z₀ μ
    ∃ j ∈ alg1ActiveFinset G st,
      (∀ i : V, eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
        (st.zState i) (st.yState i)) ∧
      (∀ i : V, eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
        (alg1PostReceiveZ G st i) (alg1PostReceiveY G st i)) := by
  induction μ with
  | zero =>
    classical
    dsimp only
    let st₀ := alg1WeightedRun G rr y₀ z₀ 0
    have hvalid := hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀_nn 0
    obtain ⟨_, _, hzMsg_nn, hyMsg_zero⟩ := (hasConsistentMassSupport_iff st₀).mp hvalid
    have hne : Nonempty V := let ⟨j, _⟩ := hz₀_pos; ⟨j⟩
    obtain ⟨i₀, hi₀⟩ :=
      (hasLexLeadingMass_iff _ _).mp (exists_hasLexLeadingMass st₀.zState st₀.yState)
    have hz₀_i₀ : 0 < z₀ i₀ := by
      obtain ⟨jpos, hjpos⟩ := hz₀_pos
      have hdom := hi₀ jpos
      have hzle : st₀.zState jpos ≤ st₀.zState i₀ := eventTriggerPass_z_le hdom
      have hjp : st₀.zState jpos = z₀ jpos := by simp [st₀, hjpos]
      rw [hjp] at hzle
      by_contra! hle
      have h0 : st₀.zState i₀ = 0 := by simp [st₀, not_lt.mpr hle]
      omega
    have hst_i₀ : st₀.zState i₀ = z₀ i₀ ∧ st₀.yState i₀ = y₀ i₀ := by
      simp [st₀, hz₀_i₀]
    let k := rr i₀ 0
    have hk_in : i₀ ∈ (G.inNeighborSet k).toFinset :=
      Set.mem_toFinset.mpr (G.mem_inNeighborSet_iff.mpr (hrr i₀ 0))
    have hk_zmsg : st₀.zMsg k i₀ = z₀ i₀ := by simp [st₀, hz₀_i₀, k]
    have hk_ymsg : st₀.yMsg k i₀ = y₀ i₀ := by simp [st₀, hz₀_i₀, k]
    have hother_nn : 0 ≤ ∑ i ∈ (G.inNeighborSet k).toFinset.erase i₀, st₀.zMsg k i :=
      Finset.sum_nonneg fun i _ ↦ hzMsg_nn k i
    have hsumZ : alg1PostReceiveZ G st₀ k =
        z₀ i₀ + ∑ i ∈ (G.inNeighborSet k).toFinset.erase i₀, st₀.zMsg k i := by
      rw [alg1PostReceiveZ_def]
      have hbuf : st₀.zBuf k = 0 := by simp [st₀]
      rw [hbuf, zero_add, ← Finset.add_sum_erase _ _ hk_in, hk_zmsg]
    have hk_dom_state : ∀ i : V, eventTriggerPass (alg1PostReceiveZ G st₀ k)
        (alg1PostReceiveY G st₀ k) (st₀.zState i) (st₀.yState i) := by
      rcases eq_or_lt_of_le hother_nn with hzero | hpos
      · have hzero_each : ∀ i ∈ (G.inNeighborSet k).toFinset.erase i₀, st₀.zMsg k i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hzMsg_nn k i).mp hzero.symm
        have hz_eq : alg1PostReceiveZ G st₀ k = st₀.zState i₀ := by
          rw [hsumZ, ← hzero, add_zero, hst_i₀.1]
        have hy_eq : alg1PostReceiveY G st₀ k = st₀.yState i₀ := by
          rw [alg1PostReceiveY_def]
          have hbuf : st₀.yBuf k = 0 := by simp [st₀]
          rw [hbuf, zero_add, ← Finset.add_sum_erase _ _ hk_in, hk_ymsg,
            Finset.sum_eq_zero (fun i hi ↦ hyMsg_zero k i (hzero_each i hi)), add_zero,
            hst_i₀.2]
        rw [hz_eq, hy_eq]; exact hi₀
      · have hlt : st₀.zState i₀ < alg1PostReceiveZ G st₀ k := by rw [hsumZ, hst_i₀.1]; omega
        intro i
        exact eventTriggerPass_trans (eventTriggerPass_of_z_lt _ _ hlt) (hi₀ i)
    obtain ⟨j₀, hj₀⟩ := (hasLexLeadingMass_iff _ _).mp
      (exists_hasLexLeadingMass (alg1PostReceiveZ G st₀) (alg1PostReceiveY G st₀))
    have hk_pos : 0 < alg1PostReceiveZ G st₀ k := by rw [hsumZ]; omega
    have hj₀_pos : 0 < alg1PostReceiveZ G st₀ j₀ :=
      lt_of_lt_of_le hk_pos (eventTriggerPass_z_le (hj₀ k))
    refine ⟨j₀, (mem_alg1ActiveFinset_iff G st₀ j₀).mpr hj₀_pos, fun i ↦ ?_, hj₀⟩
    exact eventTriggerPass_trans (hj₀ k) (hk_dom_state i)
  | succ μ ih =>
    dsimp only
    let st := alg1WeightedRun G rr y₀ z₀ μ
    let st' := alg1WeightedRun G rr y₀ z₀ (μ + 1)
    have hst' : st' = alg1Step G rr st := alg1WeightedRun_succ G rr y₀ z₀ μ
    have hvalid := hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀_nn μ
    obtain ⟨j, hj_act, hj_st, hj_pr⟩ := ih
    have hj_pos : 0 < alg1PostReceiveZ G st j := (mem_alg1ActiveFinset_iff G st j).mp hj_act
    let k := alg1Dest G rr st j
    have hk_act : k ∈ alg1ActiveFinset G st' := by
      rw [hst', alg1ActiveFinset_step_eq_image hrr hvalid.alg1PostReceiveZ_nonneg]
      exact Finset.mem_image_of_mem _ hj_act
    have hk_dom_j : eventTriggerPass (alg1PostReceiveZ G st' k) (alg1PostReceiveY G st' k)
        (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j) := by
      let F := Finset.univ.filter (fun l ↦ alg1Dest G rr st l = k)
      have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
      have hsumZ : alg1PostReceiveZ G st' k = alg1PostReceiveZ G st j +
          ∑ l ∈ F.erase j, alg1PostReceiveZ G st l := by
        rw [hst', alg1PostReceiveZ_step_eq_sum_fiber hrr st k, ← Finset.add_sum_erase _ _ hjF]
      have hrem_nn : 0 ≤ ∑ l ∈ F.erase j, alg1PostReceiveZ G st l :=
        Finset.sum_nonneg fun l _ ↦ hvalid.alg1PostReceiveZ_nonneg l
      rcases eq_or_lt_of_le hrem_nn with hzero | hpos
      · have hzero_each : ∀ l ∈ F.erase j, alg1PostReceiveZ G st l = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hvalid.alg1PostReceiveZ_nonneg l).mp
            hzero.symm
        have hz_eq : alg1PostReceiveZ G st' k = alg1PostReceiveZ G st j := by
          rw [hsumZ, ← hzero, add_zero]
        have hy_eq : alg1PostReceiveY G st' k = alg1PostReceiveY G st j := by
          rw [hst', alg1PostReceiveY_step_eq_sum_fiber hrr st k, ← Finset.add_sum_erase _ _ hjF,
            Finset.sum_eq_zero (fun l hl ↦
              hvalid.alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero (hzero_each l hl)),
            add_zero]
        rw [hz_eq, hy_eq]; exact eventTriggerPass_refl _ _
      · have hlt : alg1PostReceiveZ G st j < alg1PostReceiveZ G st' k := by rw [hsumZ]; omega
        exact eventTriggerPass_of_z_lt _ _ hlt
    have hk_dom_st' : ∀ i : V, eventTriggerPass (alg1PostReceiveZ G st' k)
        (alg1PostReceiveY G st' k) (st'.zState i) (st'.yState i) := by
      intro i
      refine eventTriggerPass_trans hk_dom_j ?_
      rw [hst', alg1Step_zState, alg1Step_yState]
      split_ifs
      · exact hj_pr i
      · exact hj_st i
    have hne : Nonempty V := ⟨j⟩
    obtain ⟨j₀, hj₀⟩ := (hasLexLeadingMass_iff _ _).mp
      (exists_hasLexLeadingMass (alg1PostReceiveZ G st') (alg1PostReceiveY G st'))
    have hk_pos : 0 < alg1PostReceiveZ G st' k := (mem_alg1ActiveFinset_iff G st' k).mp hk_act
    have hj₀_pos : 0 < alg1PostReceiveZ G st' j₀ :=
      lt_of_lt_of_le hk_pos (eventTriggerPass_z_le (hj₀ k))
    refine ⟨j₀, (mem_alg1ActiveFinset_iff G st' j₀).mpr hj₀_pos, fun i ↦ ?_, hj₀⟩
    exact eventTriggerPass_trans (hj₀ k) (hk_dom_st' i)

/-- **Inductive persistence of the lexicographic leading mass for weighted runs**: at every step
`μ : ℕ` of `alg1WeightedRun`, there exists an active node `j ∈ alg1ActiveFinset G st` whose
post-reception mass `(z, y)` dominates every node's stored state `(st.zState i, st.yState i)` in
`eventTriggerPass`, and consequently `alg1Fires G st j` holds. -/
theorem exists_active_leadingMass_alg1WeightedRun [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : ∃ j, 0 < z₀ j) (μ : ℕ) :
    let st := alg1WeightedRun G rr y₀ z₀ μ
    ∃ j ∈ alg1ActiveFinset G st,
      (∀ i : V, eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
        (st.zState i) (st.yState i)) ∧
      alg1Fires G st j := by
  obtain ⟨j, hj_act, hj_st, _⟩ :=
    exists_active_leadingMass_alg1WeightedRun_strong G rr hrr y₀ z₀ hz₀_nn hz₀_pos μ
  exact ⟨j, hj_act, hj_st,
    (alg1Fires_iff G _ j).mpr ⟨(mem_alg1ActiveFinset_iff G _ j).mp hj_act, hj_st j⟩⟩

/-- **Inductive persistence of the lexicographic leading mass
(`exists_active_leadingMass_alg1Run`)**:
at every step `μ : ℕ` of Algorithm 1 on a finite nonempty vertex set, there exists an active node
`j ∈ alg1ActiveFinset G (alg1Run G rr y₀ μ)` whose post-reception mass dominates every node's
stored state in `eventTriggerPass`, and consequently `alg1Fires G (alg1Run G rr y₀ μ) j` holds
(the leading mass never stalls). -/
theorem exists_active_leadingMass_alg1Run [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (μ : ℕ) :
    let st := alg1Run G rr y₀ μ
    ∃ j ∈ alg1ActiveFinset G st,
      (∀ i : V, eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
        (st.zState i) (st.yState i)) ∧
      alg1Fires G st j := by
  obtain ⟨j₀⟩ := ‹Nonempty V›
  simpa [alg1Run_def] using exists_active_leadingMass_alg1WeightedRun G rr hrr y₀ (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) ⟨j₀, zero_lt_one⟩ μ

end LeadingMassPersistence

section GeneralConvergence
variable {V : Type*} {d : ℕ}

private lemma exists_stabilized_active_card [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) :
    ∃ μ₁ : ℕ, ∀ μ ≥ μ₁, (alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ μ)).card =
      (alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ μ₁)).card := by
  classical
  let f : ℕ → ℕ := fun μ ↦ (alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ μ)).card
  have hstep : ∀ μ, f (μ + 1) ≤ f μ := fun μ ↦ by
    dsimp [f]; rw [alg1WeightedRun_succ]
    exact card_alg1ActiveFinset_step_le hrr
      (hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀_nn μ).alg1PostReceiveZ_nonneg
  have hanti : ∀ ⦃a b⦄, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hstep m).trans ih
  let hex : ∃ n : ℕ, ∃ μ : ℕ, f μ = n := ⟨f 0, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨μ₁, hμ₁⟩ := Nat.find_spec hex
  refine ⟨μ₁, fun μ hμ ↦ ?_⟩
  change f μ = f μ₁
  have hle : f μ ≤ f μ₁ := hanti hμ
  have hge : f μ₁ ≤ f μ := hμ₁.symm ▸ (Nat.find_min' hex ⟨μ, rfl⟩ : m ≤ f μ)
  exact le_antisymm hle hge

private lemma stabilized_leadingMass_invariants [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (hrr : ∀ j tr, G.Adj j (rr j tr)) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : ∃ j, 0 < z₀ j) {μ₁ : ℕ}
    (hstab : ∀ μ ≥ μ₁, (alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ μ)).card =
      (alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ μ₁)).card) :
    ∃ ZLead : ℤ, ∃ YLead : Fin d → ℤ, 0 < ZLead ∧
      (∀ t : ℕ, ∃ j ∈ alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)),
        alg1PostReceiveZ G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) j = ZLead ∧
        alg1PostReceiveY G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) j = YLead) ∧
      (∀ t : ℕ, ∀ i : V,
        eventTriggerPass ZLead YLead
          ((alg1WeightedRun G rr y₀ z₀ (μ₁ + t)).zState i)
          ((alg1WeightedRun G rr y₀ z₀ (μ₁ + t)).yState i) ∧
        eventTriggerPass ZLead YLead
          (alg1PostReceiveZ G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) i)
          (alg1PostReceiveY G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) i)) := by
  obtain ⟨j₁, hj₁_act, hj₁_st, hj₁_pr⟩ :=
    exists_active_leadingMass_alg1WeightedRun_strong G rr hrr y₀ z₀ hz₀_nn hz₀_pos μ₁
  let st₁ := alg1WeightedRun G rr y₀ z₀ μ₁
  let ZLead := alg1PostReceiveZ G st₁ j₁
  let YLead := alg1PostReceiveY G st₁ j₁
  have hZpos : 0 < ZLead := (mem_alg1ActiveFinset_iff G st₁ j₁).mp hj₁_act
  have hmain : ∀ t : ℕ,
      (∃ j ∈ alg1ActiveFinset G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)),
        alg1PostReceiveZ G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) j = ZLead ∧
        alg1PostReceiveY G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) j = YLead) ∧
      (∀ i : V,
        eventTriggerPass ZLead YLead
          ((alg1WeightedRun G rr y₀ z₀ (μ₁ + t)).zState i)
          ((alg1WeightedRun G rr y₀ z₀ (μ₁ + t)).yState i) ∧
        eventTriggerPass ZLead YLead
          (alg1PostReceiveZ G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) i)
          (alg1PostReceiveY G (alg1WeightedRun G rr y₀ z₀ (μ₁ + t)) i)) := by
    intro t
    induction t with
    | zero => exact ⟨⟨j₁, hj₁_act, rfl, rfl⟩, fun i ↦ ⟨hj₁_st i, hj₁_pr i⟩⟩
    | succ t ih =>
      rcases ih with ⟨⟨jt, hjt_act, hjt_Z, hjt_Y⟩, hdom_t⟩
      let st_t := alg1WeightedRun G rr y₀ z₀ (μ₁ + t)
      let st_n := alg1WeightedRun G rr y₀ z₀ (μ₁ + (t + 1))
      have hst_n : st_n = alg1Step G rr st_t := by
        dsimp only [st_n, st_t]
        rw [← Nat.add_assoc]
        exact alg1WeightedRun_succ G rr y₀ z₀ (μ₁ + t)
      have hvalid_t := hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀_nn (μ₁ + t)
      have hcard : (alg1ActiveFinset G (alg1Step G rr st_t)).card =
          (alg1ActiveFinset G st_t).card := by
        rw [← hst_n]
        exact (hstab (μ₁ + (t + 1)) (by omega)).trans (hstab (μ₁ + t) (by omega)).symm
      obtain ⟨_, hpres⟩ := alg1PostReceive_dest_eq_of_card_eq hrr hvalid_t.alg1PostReceiveZ_nonneg
        (fun a ha ↦ hvalid_t.alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero ha) hcard
      let jn := alg1Dest G rr st_t jt
      have hjn_act : jn ∈ alg1ActiveFinset G st_n := by
        rw [hst_n, alg1ActiveFinset_step_eq_image hrr hvalid_t.alg1PostReceiveZ_nonneg]
        exact Finset.mem_image_of_mem _ hjt_act
      have hjn_mass := hpres jt hjt_act
      rw [← hst_n, hjt_Z, hjt_Y] at hjn_mass
      refine ⟨⟨jn, hjn_act, hjn_mass⟩, fun i ↦ ⟨?_, ?_⟩⟩
      · change eventTriggerPass ZLead YLead (st_n.zState i) (st_n.yState i)
        rw [hst_n, alg1Step_zState, alg1Step_yState]
        split_ifs
        · exact (hdom_t i).2
        · exact (hdom_t i).1
      · change eventTriggerPass ZLead YLead
          (alg1PostReceiveZ G st_n i) (alg1PostReceiveY G st_n i)
        by_cases hi_act : i ∈ alg1ActiveFinset G st_n
        · rw [hst_n, alg1ActiveFinset_step_eq_image hrr hvalid_t.alg1PostReceiveZ_nonneg,
            Finset.mem_image] at hi_act
          obtain ⟨u, hu_act, rfl⟩ := hi_act
          obtain ⟨huZ, huY⟩ := hpres u hu_act
          rw [hst_n, huZ, huY]
          exact (hdom_t u).2
        · rw [mem_alg1ActiveFinset_iff] at hi_act
          have hvalid_n :=
            hasConsistentMassSupport_alg1WeightedRun G rr y₀ z₀ hz₀_nn (μ₁ + (t + 1))
          have hi_zero : alg1PostReceiveZ G st_n i = 0 :=
            le_antisymm (not_lt.mp hi_act) (hvalid_n.alg1PostReceiveZ_nonneg i)
          exact eventTriggerPass_of_z_lt _ _ (hi_zero ▸ hZpos)
  exact ⟨ZLead, YLead, hZpos, fun t ↦ (hmain t).1, fun t ↦ (hmain t).2⟩

/-- **Unconditional finite-time exact weighted quantized consensus on arbitrary strongly connected
digraphs (`alg1WeightedRun_achievesExactWeightedQuantizedConsensus`)**: for every finite strongly
connected digraph `G` on a nontrivial vertex type `V`, every round-robin schedule `P`, and any
nonnegative weights `z₀` with at least one positive weight and `z₀ j = 0 → y₀ j = 0`,
`alg1WeightedRun G P.target y₀ z₀` achieves exact weighted quantized consensus in finite time. -/
theorem alg1WeightedRun_achievesExactWeightedQuantizedConsensus [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (hz₀_nn : ∀ j, 0 ≤ z₀ j) (hz₀_pos : ∃ j, 0 < z₀ j)
    (hy₀_zero : ∀ j, z₀ j = 0 → y₀ j = 0) :
    AchievesExactWeightedQuantizedConsensus
      (fun μ j ↦ (alg1WeightedRun G P.target y₀ z₀ μ).zState j)
      (fun μ j ↦ (alg1WeightedRun G P.target y₀ z₀ μ).qState j) y₀ z₀ := by
  have hrr : ∀ j tr, G.Adj j (P.target j tr) :=
    fun j tr ↦ P.adj_target (outDegree_pos_of_isStronglyConnected hSC j) tr
  obtain ⟨μ₁, hstab⟩ := exists_stabilized_active_card G P.target hrr y₀ z₀ hz₀_nn
  obtain ⟨ZLead, YLead, hZpos, hlead_ex, hlead_dom⟩ :=
    stabilized_leadingMass_invariants G P.target hrr y₀ z₀ hz₀_nn hz₀_pos hstab
  let st : ℕ → QuantizedConsensusState V d := fun t ↦ alg1WeightedRun G P.target y₀ z₀ (μ₁ + t)
  let inS : ℕ → V → Prop := fun t u ↦
    alg1PostReceiveZ G (st t) u = ZLead ∧ alg1PostReceiveY G (st t) u = YLead
  let Uinf : V → Prop := fun u ↦ ∀ T : ℕ, ∃ t ≥ T, inS t u
  have hst_succ : ∀ t, st (t + 1) = alg1Step G P.target (st t) := fun t ↦ by
    dsimp [st]; rw [← Nat.add_assoc]; exact alg1WeightedRun_succ G P.target y₀ z₀ (μ₁ + t)
  have hvalid : ∀ t, HasConsistentMassSupport (st t) :=
    fun t ↦ hasConsistentMassSupport_alg1WeightedRun G P.target y₀ z₀ hz₀_nn (μ₁ + t)
  have hcard : ∀ t, (alg1ActiveFinset G (alg1Step G P.target (st t))).card =
      (alg1ActiveFinset G (st t)).card := fun t ↦ by
    rw [← hst_succ]
    exact (hstab (μ₁ + (t + 1)) (by omega)).trans (hstab (μ₁ + t) (by omega)).symm
  have hUinf_ne : ∃ u₀ : V, Uinf u₀ := by
    by_contra! hno
    dsimp [Uinf] at hno
    push Not at hno
    choose T_of hT_of using hno
    let Tmax := Finset.univ.sup T_of
    obtain ⟨j, _, hj_Z, hj_Y⟩ := hlead_ex Tmax
    exact hT_of j Tmax (Finset.le_sup (Finset.mem_univ j)) ⟨hj_Z, hj_Y⟩
  have hUinf_adj : ∀ {u w : V}, Uinf u → G.Adj u w → Uinf w := by
    intro u w hu hadj T
    obtain ⟨t₀, _, ht₀⟩ := hu 0
    have hu_st₁ : (st (t₀ + 1)).zState u = ZLead ∧ (st (t₀ + 1)).yState u = YLead := by
      have hfire : alg1Fires G (st t₀) u := by
        rw [alg1Fires_iff, ht₀.1, ht₀.2]
        exact ⟨hZpos, (hlead_dom t₀ u).1⟩
      rw [hst_succ t₀, alg1Step_zState, alg1Step_yState]
      split_ifs
      exact ⟨ht₀.1, ht₀.2⟩
    have hu_st : ∀ t ≥ t₀ + 1, (st t).zState u = ZLead ∧ (st t).yState u = YLead := by
      intro t ht
      have hmono : eventTriggerPass ((st t).zState u) ((st t).yState u) ZLead YLead := by
        rw [← hu_st₁.1, ← hu_st₁.2]
        exact alg1WeightedRun_state_mono G P.target y₀ z₀ u (by omega)
      exact eventTriggerPass_antisymm hmono (hlead_dom t u).1
    have hu_fires_iff : ∀ t ≥ t₀ + 1, alg1Fires G (st t) u ↔ inS t u := by
      intro t ht
      obtain ⟨hz, hy⟩ := hu_st t ht
      constructor
      · intro hf
        have hpass : eventTriggerPass (alg1PostReceiveZ G (st t) u)
            (alg1PostReceiveY G (st t) u) ZLead YLead := by
          rw [← hz, ← hy]; exact ((alg1Fires_iff _ _ _).mp hf).2
        exact eventTriggerPass_antisymm hpass (hlead_dom t u).2
      · intro hin
        rw [alg1Fires_iff, hin.1, hin.2, hz, hy]
        exact ⟨hZpos, eventTriggerPass_refl _ _⟩
    have htr_step : ∀ t ≥ t₀ + 1, (st (t + 1)).tr u =
        if inS t u then (st t).tr u + 1 else (st t).tr u := by
      intro t ht
      rw [hst_succ t, alg1Step_tr]
      split_ifs with hf hin hin
      · rfl
      · exact absurd ((hu_fires_iff t ht).mp hf) hin
      · exact absurd ((hu_fires_iff t ht).mpr hin) hf
      · rfl
    have htr_mono : ∀ ⦃a b⦄, t₀ + 1 ≤ a → a ≤ b → (st a).tr u ≤ (st b).tr u := by
      intro a b ha hab
      induction hab with
      | refl => exact le_rfl
      | @step m hm ih =>
        rw [Nat.succ_eq_add_one]
        have hsm := htr_step m (ha.trans hm)
        split_ifs at hsm <;> omega
    have htr_unb : ∀ (k : ℕ) (m : ℕ), t₀ + 1 ≤ m →
        ∃ t ≥ m, (st m).tr u + k ≤ (st t).tr u := by
      intro k
      induction k with
      | zero => intro m _; exact ⟨m, le_rfl, le_rfl⟩
      | @succ k ih =>
        intro m hm
        obtain ⟨t', ht'm, ht'tr⟩ := ih m hm
        obtain ⟨t'', ht''t', ht''S⟩ := hu t'
        have ht''1 : t₀ + 1 ≤ t'' := hm.trans (ht'm.trans ht''t')
        have hstep := htr_step t'' ht''1
        split_ifs at hstep
        have hmono' := htr_mono (hm.trans ht'm) ht''t'
        exact ⟨t'' + 1, by omega, by omega⟩
    let m := max T (t₀ + 1)
    have hm_t1 : t₀ + 1 ≤ m := le_max_right _ _
    obtain ⟨δ, _, hδ⟩ := P.exists_step_target_eq hadj ((st m).tr u)
    let targetTr := (st m).tr u + δ
    obtain ⟨t_hi, ht_hi_ge, ht_hi_gt⟩ := htr_unb (δ + 1) m hm_t1
    have hex_gt : ∃ t, m ≤ t ∧ targetTr < (st t).tr u := ⟨t_hi, ht_hi_ge, by omega⟩
    let t_star := Nat.find hex_gt
    have ht_star_spec : m ≤ t_star ∧ targetTr < (st t_star).tr u := Nat.find_spec hex_gt
    have ht_star_ne : t_star ≠ m := by
      intro heq
      have hlt : targetTr < (st m).tr u := heq ▸ ht_star_spec.2
      omega
    obtain ⟨t', ht'⟩ : ∃ t', t_star = t' + 1 := ⟨t_star - 1, by omega⟩
    rw [ht'] at ht_star_spec
    have ht'_ge : m ≤ t' := by omega
    have ht'_le : (st t').tr u ≤ targetTr := by
      by_contra! hgt
      exact Nat.find_min hex_gt (m := t') (by omega) ⟨ht'_ge, hgt⟩
    have hstep_t' := htr_step t' (hm_t1.trans ht'_ge)
    have ht'_gt : (st t').tr u < (st (t' + 1)).tr u := by omega
    have hin_t' : inS t' u := by
      by_cases h : inS t' u
      · exact h
      · exfalso
        have hfalse : (st (t' + 1)).tr u = (st t').tr u := by
          simpa [h] using hstep_t'
        omega
    have htr_eq : (st t').tr u = targetTr := by
      have htrue : (st (t' + 1)).tr u = (st t').tr u + 1 := by
        simpa [hin_t'] using hstep_t'
      omega
    have hu_act : u ∈ alg1ActiveFinset G (st t') :=
      (mem_alg1ActiveFinset_iff G (st t') u).mpr (hin_t'.1 ▸ hZpos)
    have hu_fire : alg1Fires G (st t') u := (hu_fires_iff t' (hm_t1.trans ht'_ge)).mpr hin_t'
    have hdest : alg1Dest G P.target (st t') u = w := by
      rw [alg1Dest_of_fires G P.target hu_fire, htr_eq, hδ]
    obtain ⟨_, hpres⟩ := alg1PostReceive_dest_eq_of_card_eq hrr
      (hvalid t').alg1PostReceiveZ_nonneg
      (fun a ha ↦ (hvalid t').alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero ha)
      (hcard t')
    have hw_mass := hpres u hu_act
    rw [hdest, ← hst_succ t', hin_t'.1, hin_t'.2] at hw_mass
    exact ⟨t' + 1, by omega, hw_mass⟩
  have hUinf_all : ∀ v : V, Uinf v := by
    obtain ⟨u₀, hu₀⟩ := hUinf_ne
    intro v
    induction hSC u₀ v with
    | refl => exact hu₀
    | tail _ hadj ih => exact hUinf_adj ih hadj
  have hR_all : ∃ TR : ℕ, ∀ v : V, (st TR).zState v = ZLead ∧ (st TR).yState v = YLead := by
    have hv_ex : ∀ v : V, ∃ t_v : ℕ, (st t_v).zState v = ZLead ∧ (st t_v).yState v = YLead := by
      intro v
      obtain ⟨t, _, ht⟩ := hUinf_all v 0
      refine ⟨t + 1, ?_⟩
      have hf : alg1Fires G (st t) v := by
        rw [alg1Fires_iff, ht.1, ht.2]; exact ⟨hZpos, (hlead_dom t v).1⟩
      rw [hst_succ t, alg1Step_zState, alg1Step_yState]
      split_ifs
      exact ht
    choose t_of ht_of using hv_ex
    let TR := Finset.univ.sup t_of
    refine ⟨TR, fun v ↦ ?_⟩
    have hvle : t_of v ≤ TR := Finset.le_sup (Finset.mem_univ v)
    have hmono : eventTriggerPass ((st TR).zState v) ((st TR).yState v) ZLead YLead := by
      rw [← (ht_of v).1, ← (ht_of v).2]
      exact alg1WeightedRun_state_mono G P.target y₀ z₀ v (by omega)
    exact eventTriggerPass_antisymm hmono (hlead_dom TR v).1
  obtain ⟨TR, hTR⟩ := hR_all
  have hactive_mono : ∀ u ∈ alg1ActiveFinset G (st TR), inS TR u := by
    intro u hu
    by_contra hnot
    have h_stuck : ∀ s : ℕ, u ∈ alg1ActiveFinset G (st (TR + s)) ∧
        alg1PostReceiveZ G (st (TR + s)) u = alg1PostReceiveZ G (st TR) u ∧
        alg1PostReceiveY G (st (TR + s)) u = alg1PostReceiveY G (st TR) u := by
      intro s
      induction s with
      | zero => exact ⟨hu, rfl, rfl⟩
      | succ s ih =>
        obtain ⟨ih_act, ih_Z, ih_Y⟩ := ih
        have hnot_pass : ¬ eventTriggerPass (alg1PostReceiveZ G (st (TR + s)) u)
            (alg1PostReceiveY G (st (TR + s)) u) ZLead YLead := by
          intro hp
          have heq := eventTriggerPass_antisymm hp (hlead_dom (TR + s) u).2
          exact hnot ⟨ih_Z ▸ heq.1, ih_Y ▸ heq.2⟩
        have hno_fire : ¬ alg1Fires G (st (TR + s)) u := by
          intro hf
          have hmono : eventTriggerPass ((st (TR + s)).zState u) ((st (TR + s)).yState u)
              ZLead YLead := by
            rw [← (hTR u).1, ← (hTR u).2]
            exact alg1WeightedRun_state_mono G P.target y₀ z₀ u (by omega)
          exact hnot_pass (eventTriggerPass_trans ((alg1Fires_iff _ _ _).mp hf).2 hmono)
        have hdest : alg1Dest G P.target (st (TR + s)) u = u :=
          alg1Dest_of_not_fires G P.target hno_fire
        obtain ⟨_, hpres⟩ := alg1PostReceive_dest_eq_of_card_eq hrr
          (hvalid (TR + s)).alg1PostReceiveZ_nonneg
          (fun a ha ↦
            (hvalid (TR + s)).alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero ha)
          (hcard (TR + s))
        have hnext : st (TR + (s + 1)) = alg1Step G P.target (st (TR + s)) := hst_succ (TR + s)
        have hact' : u ∈ alg1ActiveFinset G (st (TR + (s + 1))) := by
          rw [hnext,
            alg1ActiveFinset_step_eq_image hrr (hvalid (TR + s)).alg1PostReceiveZ_nonneg,
            ← hdest]
          exact Finset.mem_image_of_mem _ ih_act
        have hmass' := hpres u ih_act
        rw [hdest, ← hnext, ih_Z, ih_Y] at hmass'
        exact ⟨hact', hmass'⟩
    obtain ⟨t, ht_ge, ht_S⟩ := hUinf_all u TR
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht_ge
    obtain ⟨_, hZ_eq, hY_eq⟩ := h_stuck s
    exact hnot ⟨hZ_eq ▸ ht_S.1, hY_eq ▸ ht_S.2⟩
  let A := alg1ActiveFinset G (st TR)
  have hA_pos : 0 < A.card := by
    obtain ⟨j, hj, _⟩ := hlead_ex TR
    exact Finset.card_pos.mpr ⟨j, hj⟩
  have htotZ : ∑ j : V, z₀ j = (A.card : ℤ) * ZLead := by
    rw [← alg1WeightedRun_totalZ_eq G P.target hrr y₀ z₀ hz₀_nn (μ₁ + TR), alg1TotalZ_def]
    change ∑ u : V, alg1PostReceiveZ G (st TR) u = (A.card : ℤ) * ZLead
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)]
    have hsum1 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∈ A), alg1PostReceiveZ G (st TR) u =
        (A.card : ℤ) * ZLead := by
      have hfil : Finset.univ.filter (fun u ↦ u ∈ A) = A := by ext u; simp
      rw [hfil]
      calc
        ∑ u ∈ A, alg1PostReceiveZ G (st TR) u = ∑ _u ∈ A, ZLead :=
          Finset.sum_congr rfl fun u hu ↦ (hactive_mono u hu).1
        _ = (A.card : ℤ) * ZLead := by simp
    have hsum2 : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ u ∈ A),
        alg1PostReceiveZ G (st TR) u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_filter, mem_alg1ActiveFinset_iff] at hu
      exact le_antisymm (not_lt.mp hu.2) ((hvalid TR).alg1PostReceiveZ_nonneg u)
    rw [hsum1, hsum2, add_zero]
  have htotY : ∑ j : V, y₀ j = (A.card : ℤ) • YLead := by
    have hy_ite : ∑ j : V, y₀ j = ∑ j : V, if 0 < z₀ j then y₀ j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hpos
      · rfl
      · exact hy₀_zero j (le_antisymm (not_lt.mp hpos) (hz₀_nn j))
    rw [hy_ite, ← alg1WeightedRun_totalY_eq G P.target hrr y₀ z₀ (μ₁ + TR), alg1TotalY_def]
    change ∑ u : V, alg1PostReceiveY G (st TR) u = (A.card : ℤ) • YLead
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)]
    have hsum1 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∈ A), alg1PostReceiveY G (st TR) u =
        (A.card : ℤ) • YLead := by
      have hfil : Finset.univ.filter (fun u ↦ u ∈ A) = A := by ext u; simp
      rw [hfil]
      calc
        ∑ u ∈ A, alg1PostReceiveY G (st TR) u = ∑ _u ∈ A, YLead :=
          Finset.sum_congr rfl fun u hu ↦ (hactive_mono u hu).2
        _ = (A.card : ℤ) • YLead := by simp
    have hsum2 : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ u ∈ A),
        alg1PostReceiveY G (st TR) u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_filter, mem_alg1ActiveFinset_iff] at hu
      have hz0 : alg1PostReceiveZ G (st TR) u = 0 :=
        le_antisymm (not_lt.mp hu.2) ((hvalid TR).alg1PostReceiveZ_nonneg u)
      exact (hvalid TR).alg1PostReceiveY_eq_zero_of_alg1PostReceiveZ_eq_zero hz0
    rw [hsum1, hsum2, add_zero]
  have hsumZ_pos : 0 < ∑ j : V, z₀ j := by
    rw [htotZ]; exact mul_pos (Nat.cast_pos.mpr hA_pos) hZpos
  rw [achievesExactWeightedQuantizedConsensus_iff]
  refine ⟨hsumZ_pos, μ₁ + TR, fun μ hμ j ↦ ?_⟩
  obtain ⟨t, ht_eq⟩ := Nat.exists_eq_add_of_le hμ
  have hst_eq : (alg1WeightedRun G P.target y₀ z₀ μ).zState j = ZLead ∧
      (alg1WeightedRun G P.target y₀ z₀ μ).yState j = YLead := by
    have hμ_eq : μ = μ₁ + (TR + t) := by omega
    rw [hμ_eq]
    have hmono : eventTriggerPass ((st (TR + t)).zState j) ((st (TR + t)).yState j)
        ZLead YLead := by
      rw [← (hTR j).1, ← (hTR j).2]
      exact alg1WeightedRun_state_mono G P.target y₀ z₀ j (by omega)
    exact eventTriggerPass_antisymm hmono (hlead_dom (TR + t) j).1
  refine ⟨hst_eq.1 ▸ hZpos, ?_⟩
  ext a
  rw [QuantizedConsensusState.qState_apply, exactWeightedAverage_apply, hst_eq.1, hst_eq.2]
  have hya : ∑ i : V, (y₀ i a : ℝ) = ((A.card : ℝ) * (YLead a : ℝ)) := by
    have h1 := congrFun htotY a
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact_mod_cast h1
  have hza : ∑ i : V, (z₀ i : ℝ) = ((A.card : ℝ) * (ZLead : ℝ)) := by
    exact_mod_cast htotZ
  have hk_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hA_pos)
  rw [hya, hza, mul_div_mul_left _ _ hk_ne]

/-- **Unconditional finite-time exact quantized average consensus on arbitrary strongly connected
digraphs (`alg1Run_achievesExactQuantizedAverageConsensus`)**: for every finite strongly connected
digraph `G` on a nontrivial vertex type `V`, every round-robin schedule `P`, and every initial
quantized vector assignment `y₀`, `alg1Run G P.target y₀` achieves exact quantized average
consensus in finite time. -/
theorem alg1Run_achievesExactQuantizedAverageConsensus [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G)
    (y₀ : V → Fin d → ℤ) :
    AchievesExactQuantizedAverageConsensus
      (fun μ j ↦ (alg1Run G P.target y₀ μ).qState j) y₀ := by
  have hzpos : ∀ μ (j : V), 0 < (alg1WeightedRun G P.target y₀ (fun _ ↦ 1) μ).zState j :=
    fun μ j ↦ by
      rw [← alg1Run_def]; exact lt_of_lt_of_le zero_lt_one (alg1Run_zState_pos G P.target y₀ j μ)
  rw [← achievesExactWeightedQuantizedConsensus_ones_iff _ hzpos]
  simpa [alg1Run_def] using alg1WeightedRun_achievesExactWeightedQuantizedConsensus hSC P y₀
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) ⟨Classical.arbitrary V, zero_lt_one⟩
    (fun j h ↦ absurd h one_ne_zero)

end GeneralConvergence

end Papers.arxiv_2207_08232
