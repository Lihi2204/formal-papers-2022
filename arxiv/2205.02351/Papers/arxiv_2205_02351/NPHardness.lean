module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_02351.ReductionInstance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness Proofs for Unrelated-Machine Preemptive Scheduling (Section 3)

This module proves the NP-hardness theorems of Section 3 (`main.tex:338-415`) of Nodari Vakhania,
*On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`),
reducing from `Cslib.Complexity.Partition` (`Cslib.Complexity.Partition_npHard`):

* **Theorem 1** (`\label{1}`, `main.tex:348-350`): `theorem_1_noSplit_npHard`.
* **Corollary 1** (`main.tex:398-401`): `corollary_1_boundedPreemptions_npHard` and
  `corollary_1_boundedPreemptions_makespan_npHard`.
* **Corollary 2** (`\label{sch-con}`, `main.tex:407-411`):
  `corollary_2_noSplitRespectingOptDist_npHard`.

## Main results

* `partitionToSched_mem_noSplit_iff`: correctness of the Theorem 1 reduction.
* `partitionToSched_mem_boundedPreemptionOpt_iff`,
  `partitionToSched_mem_boundedPreemptionMakespan_iff`: correctness of the Corollary 1 reductions.
* `partitionToDist_mem_iff`: correctness of the Corollary 2 reduction.
* `theorem_1_noSplit_npHard`, `corollary_1_boundedPreemptions_npHard`,
  `corollary_1_boundedPreemptions_makespan_npHard`,
  `corollary_2_noSplitRespectingOptDist_npHard`: formal `Cslib.Complexity.NPHard` theorems.
* `npHardness_yes_witness`, `npHardness_no_witness`: non-degenerate YES and NO witnesses.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset Cslib.Complexity

/-! ### Fact B: Partition extraction from any no-split / unsplit schedule of makespan `≤ 6 M` -/

private lemma posInst_partition_of_schedule (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a)
    {S : Schedule (Fin 3) (Fin (posJobList pos).length)}
    (hS : S.IsFeasible
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance)
    (hm : S.makespan ≤ 6 * (pos.sum : ℝ))
    (hns_j1 : (S.activeSet 2 (posJ1 pos)).OrdConnected)
    (hns_part : ∀ q : Fin pos.length, (S.activeSet 1 (posJPart pos q)).OrdConnected) :
    pos ∈ Partition := by
  set M : ℝ := (pos.sum : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  obtain ⟨ht00, ht10, ht20, ht01, ht11, ht21, ht02, ht12, ht22, ht03, ht13, ht23, htp⟩ :=
    posInst_forced_timeSpent pos hM hpos hS hm
  -- Step 1: On M0, J³ covers [4M, 6M), hence J¹ covers [0, 4M).
  have hcov_02 : S.activeSet 0 (posJ2 pos) = Set.Ico (4 * M) (6 * M) := by
    apply hS.toIsValid.activeSet_eq_Ico_of_timeSpent_eq (by linarith)
    · intro b hb _ hbj
      have hr := hS.toIsValid.release_le b hb
      rw [hbj, posInst_release_j2] at hr
      exact ⟨hr, (Schedule.stop_le_makespan hb).trans hm⟩
    · linarith
  have hcov_00 : S.activeSet 0 (posJ0 pos) = Set.Ico 0 (4 * M) := by
    apply hS.toIsValid.activeSet_eq_Ico_of_timeSpent_eq (by linarith)
    · intro b hb hbm hbj
      have hr := hS.toIsValid.release_le b hb
      rw [hbj, posInst_release_j0] at hr
      refine ⟨hr, ?_⟩
      by_contra hgt
      push Not at hgt
      have hx_start : max b.start (4 * M) < b.stop := max_lt b.start_lt_stop hgt
      have hx_end : max b.start (4 * M) < 6 * M :=
        hx_start.trans_le ((Schedule.stop_le_makespan hb).trans hm)
      have hx0 : max b.start (4 * M) ∈ S.activeSet 0 (posJ0 pos) :=
        Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_max_left _ _, hx_start⟩
      have hx2 : max b.start (4 * M) ∈ S.activeSet 0 (posJ2 pos) := by
        rw [hcov_02]; exact ⟨le_max_right _ _, hx_end⟩
      have hne : posJ0 pos ≠ posJ2 pos := by
        intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ2_val] at this; omega
      exact Set.disjoint_iff.mp (hS.toIsValid.activeSet_disjoint_of_ne_job 0 hne) ⟨hx0, hx2⟩
    · linarith
  -- Step 2: On M2, total active set is [0, 6M); J¹ is busy on M0 during [0, 4M),
  -- so [0, 4M) ⊆ activeSet 2 (posJ1). OrdConnected forces activeSet 2 (posJ1) = [0, 5M),
  -- hence activeSet 2 (posJ0) = [5M, 6M).
  have hcov_m2 : S.machineActiveSet 2 = Set.Ico 0 (6 * M) := by
    apply hS.toIsValid.machineActiveSet_eq_Ico_of_sum_timeSpent_eq (by linarith)
    · intro b hb _
      have hrel :=
        (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance
          |>.release_nonneg b.job
      exact ⟨hrel.trans (hS.toIsValid.release_le b hb), (Schedule.stop_le_makespan hb).trans hm⟩
    · rw [sum_over_posJobs]
      have hs2 : ∑ q : Fin pos.length, S.timeSpent 2 (posJPart pos q) = 0 :=
        Finset.sum_eq_zero fun q _ => (htp q).2.2
      linarith
  have hsub_21 : Set.Ico 0 (4 * M) ⊆ S.activeSet 2 (posJ1 pos) := by
    intro x hx
    have hxm2 : x ∈ S.machineActiveSet 2 := by rw [hcov_m2]; exact ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨b, hb, hbm, hxp⟩ := Schedule.mem_machineActiveSet_iff.mp hxm2
    have hbj1 : b.job = posJ1 pos := by
      by_contra hne
      have hmem : x ∈ S.activeSet 2 b.job := Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, rfl, hxp⟩
      rcases posJob_cases b.job with h0 | h1 | h2 | h3 | ⟨q, hq⟩
      · rw [h0] at hmem
        have hx00 : x ∈ S.activeSet 0 (posJ0 pos) := by rw [hcov_00]; exact hx
        exact Set.disjoint_iff.mp
          (hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (0 : Fin 3) ≠ 2) (posJ0 pos))
          ⟨hx00, hmem⟩
      · exact hne h1
      · rw [h2, Schedule.activeSet_eq_empty_of_timeSpent_eq_zero ht22] at hmem; exact hmem
      · rw [h3, Schedule.activeSet_eq_empty_of_timeSpent_eq_zero ht23] at hmem; exact hmem
      · rw [hq, Schedule.activeSet_eq_empty_of_timeSpent_eq_zero (htp q).2.2] at hmem; exact hmem
    exact Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj1, hxp⟩
  obtain ⟨a₁, ha₁⟩ := hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet hns_j1 (by linarith)
  have ha₁_eq : S.activeSet 2 (posJ1 pos) = Set.Ico 0 (5 * M) := by
    rw [ht21] at ha₁
    have h0mem : (0 : ℝ) ∈ Set.Ico a₁ (a₁ + 5 * M) := by
      rw [← ha₁]; exact hsub_21 ⟨le_rfl, by linarith⟩
    have ha1_nonneg : 0 ≤ a₁ := by
      have ha1_mem : a₁ ∈ S.activeSet 2 (posJ1 pos) := by rw [ha₁]; exact ⟨le_rfl, by linarith⟩
      obtain ⟨b, hb, _, hbj, hxp⟩ := Schedule.mem_activeSet_iff.mp ha1_mem
      have hr := hS.toIsValid.release_le b hb
      rw [hbj, posInst_release_j1] at hr
      linarith [hxp.1]
    have ha1_zero : a₁ = 0 := le_antisymm h0mem.1 ha1_nonneg
    rw [ha1_zero, zero_add] at ha₁
    exact ha₁
  have hcov_20 : S.activeSet 2 (posJ0 pos) = Set.Ico (5 * M) (6 * M) := by
    apply hS.toIsValid.activeSet_eq_Ico_of_timeSpent_eq (by linarith)
    · intro b hb hbm hbj
      refine ⟨?_, (Schedule.stop_le_makespan hb).trans hm⟩
      by_contra hlt
      push Not at hlt
      have hx1 : b.start ∈ S.activeSet 2 (posJ0 pos) :=
        Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_rfl, b.start_lt_stop⟩
      have hx2 : b.start ∈ S.activeSet 2 (posJ1 pos) := by
        rw [ha₁_eq]
        have hrel :=
          (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance
            |>.release_nonneg b.job
        exact ⟨hrel.trans (hS.toIsValid.release_le b hb), hlt⟩
      have hne : posJ0 pos ≠ posJ1 pos := by
        intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ1_val] at this; omega
      exact Set.disjoint_iff.mp (hS.toIsValid.activeSet_disjoint_of_ne_job 2 hne) ⟨hx1, hx2⟩
    · linarith
  -- Step 3: On M1, J¹ cannot overlap [0, 4M) (on M0) or [5M, 6M) (on M2),
  -- so activeSet 1 (posJ0) = [4M, 5M).
  have hcov_10 : S.activeSet 1 (posJ0 pos) = Set.Ico (4 * M) (5 * M) := by
    apply hS.toIsValid.activeSet_eq_Ico_of_timeSpent_eq (by linarith)
    · intro b hb hbm hbj
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hx1 : b.start ∈ S.activeSet 1 (posJ0 pos) :=
          Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_rfl, b.start_lt_stop⟩
        have hx0 : b.start ∈ S.activeSet 0 (posJ0 pos) := by
          rw [hcov_00]
          have hrel :=
            (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance
              |>.release_nonneg b.job
          exact ⟨hrel.trans (hS.toIsValid.release_le b hb), hlt⟩
        exact Set.disjoint_iff.mp
          (hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (0 : Fin 3) ≠ 1) (posJ0 pos))
          ⟨hx0, hx1⟩
      · by_contra hgt
        push Not at hgt
        have hx_lt : max b.start (5 * M) < b.stop := max_lt b.start_lt_stop hgt
        have hx_end : max b.start (5 * M) < 6 * M :=
          hx_lt.trans_le ((Schedule.stop_le_makespan hb).trans hm)
        have hx1 : max b.start (5 * M) ∈ S.activeSet 1 (posJ0 pos) :=
          Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_max_left _ _, hx_lt⟩
        have hx2 : max b.start (5 * M) ∈ S.activeSet 2 (posJ0 pos) := by
          rw [hcov_20]; exact ⟨le_max_right _ _, hx_end⟩
        exact Set.disjoint_iff.mp
          (hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (1 : Fin 3) ≠ 2) (posJ0 pos))
          ⟨hx1, hx2⟩
    · linarith
  -- Step 4: Each partition job q lies wholly in [3M, 4M] or [5M, 6M].
  have hpart_Ico : ∀ q : Fin pos.length,
      ∃ a : ℝ, S.activeSet 1 (posJPart pos q) = Set.Ico a (a + 2 * (pos[q] : ℝ)) ∧
        ((3 * M ≤ a ∧ a + 2 * (pos[q] : ℝ) ≤ 4 * M) ∨
         (5 * M ≤ a ∧ a + 2 * (pos[q] : ℝ) ≤ 6 * M)) := by
    intro q
    have hzq : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    have hdur : S.timeSpent 1 (posJPart pos q) = 2 * (pos[q] : ℝ) := (htp q).2.1
    obtain ⟨a, ha⟩ :=
      hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet (hns_part q) (by linarith)
    rw [hdur] at ha
    have ha_ge : 3 * M ≤ a := by
      have hmem : a ∈ S.activeSet 1 (posJPart pos q) := by rw [ha]; exact ⟨le_rfl, by linarith⟩
      obtain ⟨b, hb, _, hbj, hxp⟩ := Schedule.mem_activeSet_iff.mp hmem
      have hr := hS.toIsValid.release_le b hb
      rw [hbj, posInst_release_jPart] at hr
      linarith [hxp.1]
    have ha_le : a + 2 * (pos[q] : ℝ) ≤ 6 * M := by
      by_contra hgt
      push Not at hgt
      have hmid_lt : max a (6 * M) < a + 2 * (pos[q] : ℝ) := max_lt (by linarith) hgt
      have hmem : max a (6 * M) ∈ S.activeSet 1 (posJPart pos q) := by
        rw [ha]; exact ⟨le_max_left _ _, hmid_lt⟩
      obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp hmem
      have hstop := (Schedule.stop_le_makespan hb).trans hm
      linarith [hxp.2, le_max_right a (6 * M)]
    have hdisj := hS.toIsValid.activeSet_disjoint_of_ne_job 1 (j₁ := posJPart pos q)
      (j₂ := posJ0 pos) (by
        intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ0_val] at this; omega)
    rw [ha, hcov_10, disjoint_Ico_iff (by linarith) (by linarith)] at hdisj
    refine ⟨a, ha, ?_⟩
    rcases hdisj with hleft | hright
    · exact Or.inl ⟨ha_ge, hleft⟩
    · exact Or.inr ⟨hright, ha_le⟩
  classical
  let P : Finset (Fin pos.length) :=
    Finset.univ.filter fun q => S.activeSet 1 (posJPart pos q) ⊆ Set.Ico (3 * M) (4 * M)
  have hsub_of : ∀ q A B, S.activeSet 1 (posJPart pos q) ⊆ Set.Ico A B →
      ∀ b ∈ S.blocks, b.machine = 1 → b.job = posJPart pos q → A ≤ b.start ∧ b.stop ≤ B := by
    intro q A B hsub b hb hbm hbj
    have h1 : b.start ∈ Set.Ico A B :=
      hsub (Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_rfl, b.start_lt_stop⟩)
    have h2 : b.stop ≤ B := by
      by_contra hgt
      push Not at hgt
      have hmid : (max b.start B + b.stop) / 2 ∈ Set.Ico b.start b.stop :=
        ⟨by linarith [le_max_left b.start B, b.start_lt_stop],
         by linarith [max_lt b.start_lt_stop hgt]⟩
      have hmem : (max b.start B + b.stop) / 2 ∈ Set.Ico A B :=
        hsub (Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, hmid⟩)
      linarith [hmem.2, le_max_right b.start B]
    exact ⟨h1.1, h2⟩
  have hpack_subset : ∀ (Q : Finset (Fin pos.length)) (A B : ℝ), A ≤ B →
      (∀ q ∈ Q, S.activeSet 1 (posJPart pos q) ⊆ Set.Ico A B) →
      ∑ q ∈ Q, 2 * (pos[q] : ℝ) ≤ B - A := by
    intro Q A B hAB hQsub
    let pred : Fin (posJobList pos).length → Prop := fun j => ∃ q ∈ Q, j = posJPart pos q
    have hsum_eq : ∑ q ∈ Q, 2 * (pos[q] : ℝ) = ∑ j ∈ Finset.univ.filter pred, S.timeSpent 1 j := by
      rw [Finset.sum_nbij (posJPart pos)]
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, rfl⟩
      · intro q₁ _ q₂ _ heq
        exact Fin.ext (by have := congrArg Fin.val heq; simp only [posJPart_val] at this; omega)
      · intro j hj
        obtain ⟨q, hqQ, rfl⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨q, hqQ, rfl⟩
      · intro q _; exact (htp q).2.1.symm
    rw [hsum_eq, Schedule.sum_timeSpent_filter_jobs]
    have hdisj := Schedule.filteredIntervals_disjoint (S := S)
      (P := fun b => b.machine = 1 ∧ pred b.job)
      fun a b hab ha hb => hS.toIsValid.machine_disjoint a b hab (ha.1.trans hb.1.symm)
    have hsub : ∀ p ∈ S.filteredIntervals (fun b => b.machine = 1 ∧ pred b.job),
        A ≤ p.1 ∧ p.2 ≤ B := by
      intro p hp
      obtain ⟨b, hb, ⟨hbm, q, hqQ, hbj⟩, rfl⟩ := Schedule.mem_filteredIntervals_iff.mp hp
      exact hsub_of q A B (hQsub q hqQ) b hb hbm hbj
    exact interval_pack_sum_le hAB hdisj hsub
  have hbound_P : ∑ q ∈ P, 2 * (pos[q] : ℝ) ≤ M := by
    have h := hpack_subset P (3 * M) (4 * M) (by linarith) fun q hq => (Finset.mem_filter.mp hq).2
    linarith
  have hbound_Pc : ∑ q ∈ Pᶜ, 2 * (pos[q] : ℝ) ≤ M := by
    have h := hpack_subset Pᶜ (5 * M) (6 * M) (by linarith) fun q hq => by
      obtain ⟨a, ha, hcases⟩ := hpart_Ico q
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        apply Finset.mem_compl.mp hq
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          by rw [ha]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
      · rw [ha]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  have htot : ∑ q ∈ P, 2 * (pos[q] : ℝ) + ∑ q ∈ Pᶜ, 2 * (pos[q] : ℝ) = 2 * M := by
    rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, sum_fin_list]
  have hP_eq : ∑ q ∈ P, 2 * (pos[q] : ℝ) = M := by linarith
  rw [mem_Partition_iff_finset]
  refine ⟨P, ?_⟩
  have hcast : ((2 * ∑ q ∈ P, pos[q] : ℕ) : ℝ) = (pos.sum : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum]
    exact hP_eq
  exact Nat.cast_injective hcast

/-! ### Fact C: Forward no-split schedule construction from `Partition` -/

private noncomputable def posPartL1 (pos : List ℕ) (P : Finset (Fin pos.length)) :
    List (Fin (posJobList pos).length × ℝ) :=
  ((List.finRange pos.length).filter fun q => decide (q ∈ P)).map
    fun q => (posJPart pos q, 2 * (pos[q] : ℝ))

private noncomputable def posPartL2 (pos : List ℕ) (P : Finset (Fin pos.length)) :
    List (Fin (posJobList pos).length × ℝ) :=
  ((List.finRange pos.length).filter fun q => decide (q ∉ P)).map
    fun q => (posJPart pos q, 2 * (pos[q] : ℝ))

private noncomputable def posPartFixed (pos : List ℕ) (hM : 0 < pos.sum) :
    List (Block (Fin 3) (Fin (posJobList pos).length)) :=
  let M : ℝ := (pos.sum : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  [⟨0, posJ0 pos, 0, 4 * M, by linarith⟩,
   ⟨0, posJ2 pos, 4 * M, 6 * M, by linarith⟩,
   ⟨1, posJ3 pos, 0, 3 * M, by linarith⟩,
   ⟨1, posJ0 pos, 4 * M, 5 * M, by linarith⟩,
   ⟨2, posJ1 pos, 0, 5 * M, by linarith⟩,
   ⟨2, posJ0 pos, 5 * M, 6 * M, by linarith⟩]

private noncomputable def posPartSchedule (pos : List ℕ) (hM : 0 < pos.sum)
    (P : Finset (Fin pos.length)) : Schedule (Fin 3) (Fin (posJobList pos).length) :=
  let M : ℝ := (pos.sum : ℝ)
  ⟨posPartFixed pos hM ++
    (Schedule.packBlocks (1 : Fin 3) (3 * M) (posPartL1 pos P) ++
      Schedule.packBlocks (1 : Fin 3) (5 * M) (posPartL2 pos P))⟩

private lemma posPartL1_props (pos : List ℕ) (hpos : ∀ a ∈ pos, 0 < a)
    (P : Finset (Fin pos.length)) (hP : 2 * ∑ q ∈ P, pos[q] = pos.sum) :
    (∀ p ∈ posPartL1 pos P, 0 < p.2) ∧
    (∀ p ∈ posPartL2 pos P, 0 < p.2) ∧
    ((posPartL1 pos P).map Prod.snd).sum = (pos.sum : ℝ) ∧
    ((posPartL2 pos P).map Prod.snd).sum = (pos.sum : ℝ) ∧
    ((posPartL1 pos P).map Prod.fst).Nodup ∧
    ((posPartL2 pos P).map Prod.fst).Nodup := by
  set M : ℝ := (pos.sum : ℝ)
  have hP_real : ∑ q ∈ P, 2 * (pos[q] : ℝ) = M := by
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    have h := congrArg (fun n : ℕ => (n : ℝ)) hP
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hPc_real : ∑ q ∈ Pᶜ, 2 * (pos[q] : ℝ) = M := by
    have htot : ∑ q ∈ P, 2 * (pos[q] : ℝ) + ∑ q ∈ Pᶜ, 2 * (pos[q] : ℝ) = 2 * M := by
      rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, sum_fin_list]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [posPartL1, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨q, _, hpeq⟩ := hp
    rw [← hpeq]
    have hqpos : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    simp only [Fin.getElem_fin] at hqpos ⊢; linarith
  · intro p hp
    simp only [posPartL2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨q, _, hpeq⟩ := hp
    rw [← hpeq]
    have hqpos : (0 : ℝ) < (pos[q] : ℝ) := Nat.cast_pos.mpr (hpos _ (List.getElem_mem q.isLt))
    simp only [Fin.getElem_fin] at hqpos ⊢; linarith
  · have hnodup : ((List.finRange pos.length).filter fun q => decide (q ∈ P)).Nodup :=
      (List.nodup_finRange _).filter _
    have htoFinset : ((List.finRange pos.length).filter fun q => decide (q ∈ P)).toFinset = P := by
      ext q; simp
    have hmap : (posPartL1 pos P).map Prod.snd =
        ((List.finRange pos.length).filter fun q => decide (q ∈ P)).map
          fun (q : Fin pos.length) => 2 * (pos[q] : ℝ) := by simp [posPartL1, List.map_map]
    rw [hmap, ← List.sum_toFinset _ hnodup, htoFinset]; exact hP_real
  · have hnodup : ((List.finRange pos.length).filter fun q => decide (q ∉ P)).Nodup :=
      (List.nodup_finRange _).filter _
    have htoFinset : ((List.finRange pos.length).filter fun q => decide (q ∉ P)).toFinset = Pᶜ := by
      ext q; simp
    have hmap : (posPartL2 pos P).map Prod.snd =
        ((List.finRange pos.length).filter fun q => decide (q ∉ P)).map
          fun (q : Fin pos.length) => 2 * (pos[q] : ℝ) := by simp [posPartL2, List.map_map]
    rw [hmap, ← List.sum_toFinset _ hnodup, htoFinset]; exact hPc_real
  · simp only [posPartL1, List.map_map]
    exact ((List.nodup_finRange _).filter _).map fun q₁ q₂ h =>
      Fin.ext (by
        have := congrArg Fin.val h
        dsimp only [Function.comp_apply] at this
        rw [posJPart_val, posJPart_val] at this; omega)
  · simp only [posPartL2, List.map_map]
    exact ((List.nodup_finRange _).filter _).map fun q₁ q₂ h =>
      Fin.ext (by
        have := congrArg Fin.val h
        dsimp only [Function.comp_apply] at this
        rw [posJPart_val, posJPart_val] at this; omega)

private lemma posPartSchedule_valid_and_makespan (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) (P : Finset (Fin pos.length)) (hP : 2 * ∑ q ∈ P, pos[q] = pos.sum) :
    (posPartSchedule pos hM P).IsValid
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance ∧
    (posPartSchedule pos hM P).makespan ≤ 6 * (pos.sum : ℝ) := by
  set M : ℝ := (pos.sum : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  obtain ⟨hL₁_pos, hL₂_pos, hL₁_sum, hL₂_sum, _, _⟩ := posPartL1_props pos hpos P hP
  let B₁ := Schedule.packBlocks (1 : Fin 3) (3 * M) (posPartL1 pos P)
  let B₂ := Schedule.packBlocks (1 : Fin 3) (5 * M) (posPartL2 pos P)
  have hB₁_range : ∀ b ∈ B₁, b.machine = 1 ∧ 3 * M ≤ b.start ∧ b.stop ≤ 4 * M ∧
      ∃ q ∈ P, b.job = posJPart pos q := by
    intro b hb
    obtain ⟨hm, hs, he, d, hd, _⟩ := Schedule.packBlocks_mem_props hL₁_pos b hb
    simp only [posPartL1, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨q, ⟨_, hqP⟩, hqeq⟩ := hd
    exact ⟨hm, hs, by linarith [hL₁_sum], q, hqP, (congrArg Prod.fst hqeq).symm⟩
  have hB₂_range : ∀ b ∈ B₂, b.machine = 1 ∧ 5 * M ≤ b.start ∧ b.stop ≤ 6 * M ∧
      ∃ q ∈ Pᶜ, b.job = posJPart pos q := by
    intro b hb
    obtain ⟨hm, hs, he, d, hd, _⟩ := Schedule.packBlocks_mem_props hL₂_pos b hb
    simp only [posPartL2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨q, ⟨_, hqPc⟩, hqeq⟩ := hd
    exact ⟨hm, hs, by linarith [hL₂_sum], q, Finset.mem_compl.mpr hqPc,
      (congrArg Prod.fst hqeq).symm⟩
  have hdisj_B : ∀ a b : Fin (B₁ ++ B₂).length, a ≠ b →
      ((B₁ ++ B₂)[a]).machine = ((B₁ ++ B₂)[b]).machine ∨
        ((B₁ ++ B₂)[a]).job = ((B₁ ++ B₂)[b]).job →
      Disjoint ((B₁ ++ B₂)[a]).interval ((B₁ ++ B₂)[b]).interval :=
    Schedule.pairwise_blocks_append (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
      (fun a b hab _ => Schedule.packBlocks_disjoint hL₁_pos a b hab)
      (fun a b hab _ => Schedule.packBlocks_disjoint hL₂_pos a b hab)
      (fun f hf g hg _ => by
        rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff f.start_lt_stop g.start_lt_stop]
        exact Or.inl (by linarith [(hB₁_range f hf).2.2.1, (hB₂_range g hg).2.1]))
  have hdisj_F : ∀ a b : Fin (posPartFixed pos hM).length, a ≠ b →
      ((posPartFixed pos hM)[a]).machine = ((posPartFixed pos hM)[b]).machine ∨
        ((posPartFixed pos hM)[a]).job = ((posPartFixed pos hM)[b]).job →
      Disjoint ((posPartFixed pos hM)[a]).interval ((posPartFixed pos hM)[b]).interval := by
    apply Schedule.pairwise_of_listPairwise
      (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
    simp only [posPartFixed, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro hmj
       simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
         posJ0_val, posJ1_val, posJ2_val, posJ3_val] at hmj
       first
       | (rcases hmj with h | h <;> omega)
       | (rw [Block.interval_eq, Block.interval_eq,
            disjoint_Ico_iff (by linarith) (by linarith)]
          left; linarith))
  have hdisj_FB : ∀ f ∈ posPartFixed pos hM, ∀ g ∈ B₁ ++ B₂,
      (f.machine = g.machine ∨ f.job = g.job) → Disjoint f.interval g.interval := by
    intro f hf g hg hmj
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨hgm, hgs, hge, q, _, hgj⟩ := hB₁_range g hg1
      simp only [posPartFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hgm, hgj, posJ0_val, posJ1_val, posJ2_val, posJ3_val, posJPart_val,
          Fin.ext_iff] at hmj
         rcases hmj with hm' | hj'
         · rw [Block.interval_eq, Block.interval_eq,
             disjoint_Ico_iff (by linarith) g.start_lt_stop]
           first | (left; linarith) | (right; linarith) | omega
         · omega)
    · obtain ⟨hgm, hgs, hge, q, _, hgj⟩ := hB₂_range g hg2
      simp only [posPartFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hgm, hgj, posJ0_val, posJ1_val, posJ2_val, posJ3_val, posJPart_val,
          Fin.ext_iff] at hmj
         rcases hmj with hm' | hj'
         · rw [Block.interval_eq, Block.interval_eq,
             disjoint_Ico_iff (by linarith) g.start_lt_stop]
           first | (left; linarith) | omega
         · omega)
  have hdisj_all := Schedule.pairwise_blocks_append (L₁ := posPartFixed pos hM) (L₂ := B₁ ++ B₂)
    (fun _ _ h => h.imp Eq.symm Eq.symm) hdisj_F hdisj_B hdisj_FB
  refine ⟨⟨fun a b hab hm => hdisj_all a b hab (Or.inl hm),
      fun a b hab hj => hdisj_all a b hab (Or.inr hj), ?_,
      fun b _ => posInst_proc_ne_top pos hM hpos b.machine b.job⟩, ?_⟩
  · intro b hb
    simp only [posPartSchedule, posPartFixed, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl) | hb1 | hb2
    · rw [posInst_release_j0]
    · rw [posInst_release_j2]
    · rw [posInst_release_j3]
    · rw [posInst_release_j0]; linarith
    · rw [posInst_release_j1]
    · rw [posInst_release_j0]; linarith
    · obtain ⟨_, hs, _, q, _, hbj⟩ := hB₁_range b hb1
      rw [hbj, posInst_release_jPart]; exact hs
    · obtain ⟨_, hs, _, q, _, hbj⟩ := hB₂_range b hb2
      rw [hbj, posInst_release_jPart]; linarith
  · rw [Schedule.makespan_le_iff]
    refine ⟨by linarith, fun b hb => ?_⟩
    simp only [posPartSchedule, posPartFixed, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl) | hb1 | hb2
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [(hB₁_range b hb1).2.2.1]
    · exact (hB₂_range b hb2).2.2.1

private lemma posPartSchedule_intervalsOn (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) (P : Finset (Fin pos.length)) (hP : 2 * ∑ q ∈ P, pos[q] = pos.sum)
    (i : Fin 3) (j : Fin (posJobList pos).length) :
    ((posPartSchedule pos hM P).intervalsOn i j).length ≤ 1 ∧
    (posPartSchedule pos hM P).timeSpent i j = (posOptDist pos hM hpos).timeMatrix i j := by
  let M : ℝ := (pos.sum : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  obtain ⟨hL₁_pos, hL₂_pos, _, _, hL₁_nodup, hL₂_nodup⟩ := posPartL1_props pos hpos P hP
  let B₁ := Schedule.packBlocks (1 : Fin 3) (3 * M) (posPartL1 pos P)
  let B₂ := Schedule.packBlocks (1 : Fin 3) (5 * M) (posPartL2 pos P)
  have hB₁_mem : ∀ b ∈ B₁, b.machine = 1 ∧ ∃ q ∈ P, b.job = posJPart pos q := by
    intro b hb
    obtain ⟨hm, _, _, d, hd, _⟩ := Schedule.packBlocks_mem_props hL₁_pos b hb
    simp only [posPartL1, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨q, ⟨_, hqP⟩, hqeq⟩ := hd
    exact ⟨hm, q, hqP, (congrArg Prod.fst hqeq).symm⟩
  have hB₂_mem : ∀ b ∈ B₂, b.machine = 1 ∧ ∃ q ∈ Pᶜ, b.job = posJPart pos q := by
    intro b hb
    obtain ⟨hm, _, _, d, hd, _⟩ := Schedule.packBlocks_mem_props hL₂_pos b hb
    simp only [posPartL2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨q, ⟨_, hqPc⟩, hqeq⟩ := hd
    exact ⟨hm, q, Finset.mem_compl.mpr hqPc, (congrArg Prod.fst hqeq).symm⟩
  have htm := posOptDist_timeMatrix pos hM hpos i j
  have hB1_none : ∀ j', (∀ q, j' ≠ posJPart pos q) →
      B₁.filter (fun b => decide (b.machine = i ∧ b.job = j')) = [] := by
    intro j' hne
    rw [List.filter_eq_nil_iff]
    intro b hb hdec
    obtain ⟨_, q, _, hbj⟩ := hB₁_mem b hb
    exact hne q ((of_decide_eq_true hdec).2.symm.trans hbj)
  have hB2_none : ∀ j', (∀ q, j' ≠ posJPart pos q) →
      B₂.filter (fun b => decide (b.machine = i ∧ b.job = j')) = [] := by
    intro j' hne
    rw [List.filter_eq_nil_iff]
    intro b hb hdec
    obtain ⟨_, q, _, hbj⟩ := hB₂_mem b hb
    exact hne q ((of_decide_eq_true hdec).2.symm.trans hbj)
  have hfin3 : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hfilt_cons : ∀ (p : Block (Fin 3) (Fin (posJobList pos).length) → Prop) [DecidablePred p]
      (a : Block (Fin 3) (Fin (posJobList pos).length))
      (tl : List (Block (Fin 3) (Fin (posJobList pos).length))),
      ((a :: tl).filter fun b => decide (p b)) =
        (if p a then [a] else []) ++ (tl.filter fun b => decide (p b)) := by
    intro p _ a tl
    by_cases h : p a <;> simp [h]
  let b00 : Block (Fin 3) (Fin (posJobList pos).length) := ⟨0, posJ0 pos, 0, 4 * M, by linarith⟩
  let b02 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨0, posJ2 pos, 4 * M, 6 * M, by linarith⟩
  let b13 : Block (Fin 3) (Fin (posJobList pos).length) := ⟨1, posJ3 pos, 0, 3 * M, by linarith⟩
  let b10 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨1, posJ0 pos, 4 * M, 5 * M, by linarith⟩
  let b21 : Block (Fin 3) (Fin (posJobList pos).length) := ⟨2, posJ1 pos, 0, 5 * M, by linarith⟩
  let b20 : Block (Fin 3) (Fin (posJobList pos).length) :=
    ⟨2, posJ0 pos, 5 * M, 6 * M, by linarith⟩
  have hfilter_F : ∀ (i' : Fin 3) (j' : Fin (posJobList pos).length),
      ((posPartFixed pos hM).filter fun b => decide (b.machine = i' ∧ b.job = j')) =
        (if (0 : Fin 3) = i' ∧ posJ0 pos = j' then [b00] else []) ++
        (if (0 : Fin 3) = i' ∧ posJ2 pos = j' then [b02] else []) ++
        (if (1 : Fin 3) = i' ∧ posJ3 pos = j' then [b13] else []) ++
        (if (1 : Fin 3) = i' ∧ posJ0 pos = j' then [b10] else []) ++
        (if (2 : Fin 3) = i' ∧ posJ1 pos = j' then [b21] else []) ++
        (if (2 : Fin 3) = i' ∧ posJ0 pos = j' then [b20] else []) := by
    intro i' j'
    dsimp only [posPartFixed]
    simp only [hfilt_cons, List.filter_nil, List.append_nil, List.append_assoc,
      b00, b02, b13, b10, b21, b20, M]
  have hne01 : posJ0 pos ≠ posJ1 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ1_val] at this; omega
  have hne02 : posJ0 pos ≠ posJ2 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ2_val] at this; omega
  have hne03 : posJ0 pos ≠ posJ3 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ0_val, posJ3_val] at this; omega
  have hne12 : posJ1 pos ≠ posJ2 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ2_val] at this; omega
  have hne13 : posJ1 pos ≠ posJ3 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ3_val] at this; omega
  have hne23 : posJ2 pos ≠ posJ3 pos := by
    intro h; have := congrArg Fin.val h; rw [posJ2_val, posJ3_val] at this; omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map, htm]
  change (((posPartFixed pos hM ++ (B₁ ++ B₂)).filter
      fun b => decide (b.machine = i ∧ b.job = j)).map fun b => (b.start, b.stop)).length ≤ 1 ∧
    intervalListDuration (((posPartFixed pos hM ++ (B₁ ++ B₂)).filter
      fun b => decide (b.machine = i ∧ b.job = j)).map fun b => (b.start, b.stop)) = _
  rcases posJob_cases j with rfl | rfl | rfl | rfl | ⟨q, rfl⟩
  · have hnp : ∀ q, posJ0 pos ≠ posJPart pos q := by
      intro q h; have := congrArg Fin.val h; rw [posJ0_val, posJPart_val] at this; omega
    simp only [List.filter_append, hB1_none _ hnp, hB2_none _ hnp,
      List.append_nil, hfilter_F, hne01.symm, hne02.symm, hne03.symm, and_false, and_true,
      ↓reduceIte]
    rcases hfin3 with rfl | rfl | rfl <;>
      (simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte, List.append_nil, List.nil_append,
         List.map_cons, List.map_nil, List.length_cons, List.length_nil,
         intervalListDuration_cons, intervalListDuration_nil, b00, b10, b20, posJ0_val,
         Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq, List.cons_append,
         List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.getD_some, Nat.cast_mul, Nat.cast_ofNat, M]
       exact ⟨by omega, by linarith⟩)
  · have hnp : ∀ q, posJ1 pos ≠ posJPart pos q := by
      intro q h; have := congrArg Fin.val h; rw [posJ1_val, posJPart_val] at this; omega
    simp only [List.filter_append, hB1_none _ hnp, hB2_none _ hnp,
      List.append_nil, hfilter_F, hne01, hne12.symm, hne13.symm, and_false, and_true, ↓reduceIte]
    rcases hfin3 with rfl | rfl | rfl <;>
      (simp only [h20, h21, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
         List.map_cons, List.map_nil, List.length_cons, List.length_nil,
         intervalListDuration_cons, intervalListDuration_nil, b21, posJ1_val,
         Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
         List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]
       exact ⟨by omega, by first | trivial | linarith⟩)
  · have hnp : ∀ q, posJ2 pos ≠ posJPart pos q := by
      intro q h; have := congrArg Fin.val h; rw [posJ2_val, posJPart_val] at this; omega
    simp only [List.filter_append, hB1_none _ hnp, hB2_none _ hnp,
      List.append_nil, hfilter_F, hne02, hne12, hne23.symm, and_false, and_true, ↓reduceIte]
    rcases hfin3 with rfl | rfl | rfl <;>
      (simp only [h01, h02, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
         List.map_cons, List.map_nil, List.length_cons, List.length_nil,
         intervalListDuration_cons, intervalListDuration_nil, b02, posJ2_val,
         Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
         List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]
       exact ⟨by omega, by first | trivial | linarith⟩)
  · have hnp : ∀ q, posJ3 pos ≠ posJPart pos q := by
      intro q h; have := congrArg Fin.val h; rw [posJ3_val, posJPart_val] at this; omega
    simp only [List.filter_append, hB1_none _ hnp, hB2_none _ hnp,
      List.append_nil, hfilter_F, hne03, hne13, hne23, and_false, and_true, ↓reduceIte]
    rcases hfin3 with rfl | rfl | rfl <;>
      (simp only [h10, h12, ↓reduceIte, List.append_nil, List.nil_append, List.cons_append,
         List.map_cons, List.map_nil, List.length_cons, List.length_nil,
         intervalListDuration_cons, intervalListDuration_nil, b13, posJ3_val,
         Fin.val_zero, Fin.val_one, Fin.val_two, posTimeMatrix_eq,
         List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.getD_some, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, M]
       exact ⟨by omega, by first | trivial | linarith⟩)
  · have hfix_nil :
        ((posPartFixed pos hM).filter fun b => decide (b.machine = i ∧ b.job = posJPart pos q)) =
          [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb hdec
      have hbj := (of_decide_eq_true hdec).2
      simp only [posPartFixed, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have := congrArg Fin.val hbj
         simp only [posJ0_val, posJ1_val, posJ2_val, posJ3_val, posJPart_val] at this; omega)
    have hget := posTimeMatrix_get_part pos q
    rw [posJPart_val, hget]
    simp only [List.filter_append, hfix_nil, List.nil_append]
    by_cases hi1 : i = 1
    · subst hi1
      have hB1_m : B₁.filter (fun b => decide (b.machine = 1 ∧ b.job = posJPart pos q)) =
          B₁.filter (fun b => decide (b.job = posJPart pos q)) :=
        List.filter_congr fun b hb => by simp [(hB₁_mem b hb).1]
      have hB2_m : B₂.filter (fun b => decide (b.machine = 1 ∧ b.job = posJPart pos q)) =
          B₂.filter (fun b => decide (b.job = posJPart pos q)) :=
        List.filter_congr fun b hb => by simp [(hB₂_mem b hb).1]
      rw [hB1_m, hB2_m]
      have hfb1 := Schedule.packBlocks_filter_job (m := (1 : Fin 3)) (t := 3 * M)
        hL₁_pos hL₁_nodup (posJPart pos q)
      have hfb2 := Schedule.packBlocks_filter_job (m := (1 : Fin 3)) (t := 5 * M)
        hL₂_pos hL₂_nodup (posJPart pos q)
      by_cases hqP : q ∈ P
      · have hmem1 : (posJPart pos q, 2 * (pos[q] : ℝ)) ∈ posPartL1 pos P := by
          simp only [posPartL1, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact ⟨q, hqP, rfl⟩
        have hnotin2 : ∀ d, (posJPart pos q, d) ∉ posPartL2 pos P := by
          intro d hd
          simp only [posPartL2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
          obtain ⟨q', ⟨_, hq'⟩, heq⟩ := hd
          have : q' = q := Fin.ext (by
            have := congrArg (fun x => x.1.1) heq
            rw [posJPart_val, posJPart_val] at this; omega)
          exact hq' (this ▸ hqP)
        obtain ⟨s, hs⟩ := hfb1.1 _ hmem1
        rw [hs, hfb2.2 hnotin2]
        simp only [List.append_nil, List.map_singleton, List.length_singleton, le_refl, true_and,
          intervalListDuration_cons, intervalListDuration_nil, add_zero, add_sub_cancel_left,
          Fin.val_one, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
      · have hmem2 : (posJPart pos q, 2 * (pos[q] : ℝ)) ∈ posPartL2 pos P := by
          simp only [posPartL2, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact ⟨q, hqP, rfl⟩
        have hnotin1 : ∀ d, (posJPart pos q, d) ∉ posPartL1 pos P := by
          intro d hd
          simp only [posPartL1, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
          obtain ⟨q', ⟨_, hq'⟩, heq⟩ := hd
          have : q' = q := Fin.ext (by
            have := congrArg (fun x => x.1.1) heq
            rw [posJPart_val, posJPart_val] at this; omega)
          exact hqP (this ▸ hq')
        obtain ⟨s, hs⟩ := hfb2.1 _ hmem2
        rw [hfb1.2 hnotin1, hs]
        simp only [List.nil_append, List.map_singleton, List.length_singleton, le_refl, true_and,
          intervalListDuration_cons, intervalListDuration_nil, add_zero, add_sub_cancel_left,
          Fin.val_one, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Nat.cast_mul, Nat.cast_ofNat]
    · have hB1_0 : B₁.filter (fun b => decide (b.machine = i ∧ b.job = posJPart pos q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hdec
        exact hi1 ((of_decide_eq_true hdec).1.symm.trans (hB₁_mem b hb).1)
      have hB2_0 : B₂.filter (fun b => decide (b.machine = i ∧ b.job = posJPart pos q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hdec
        exact hi1 ((of_decide_eq_true hdec).1.symm.trans (hB₂_mem b hb).1)
      rw [hB1_0, hB2_0]
      rcases hfin3 with rfl | rfl | rfl
      · simp
      · exact absurd rfl hi1
      · simp

private lemma posInst_schedule_of_partition (pos : List ℕ) (hM : 0 < pos.sum)
    (hpos : ∀ a ∈ pos, 0 < a) (hpart : pos ∈ Partition) :
    ∃ S : Schedule (Fin 3) (Fin (posJobList pos).length),
      S.IsFeasible
        (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance ∧
      S.RespectsDistribution (posOptDist pos hM hpos) ∧
      S.IsNoSplit ∧ S.preemptions ≤ 2 ∧ S.makespan ≤ 6 * (pos.sum : ℝ) := by
  obtain ⟨P, hP⟩ := (mem_Partition_iff_finset pos).mp hpart
  let S := posPartSchedule pos hM P
  obtain ⟨hvalid, hm⟩ := posPartSchedule_valid_and_makespan pos hM hpos P hP
  have hinter := posPartSchedule_intervalsOn pos hM hpos P hP
  have hfeas : S.IsFeasible
      (⟨3, posJobList pos, 6 * pos.sum⟩ : SchedDecisionInstance).toUnrelatedInstance := by
    refine ⟨hvalid, fun j => ?_⟩
    have hsum := (posOptDist pos hM hpos).sum_eq_one j
    convert hsum using 2 with i
    rw [(hinter i j).2, ← Distribution.x_eq_timeMatrix_mul_rate]
  have hnosplit : S.IsNoSplit := by
    rw [hvalid.isNoSplit_iff_partsOn_le_one]
    intro i j
    exact (S.partsOn_le_length_intervalsOn i j).trans (hinter i j).1
  have hpreempt : S.preemptions ≤ 2 := by
    rw [Schedule.preemptions_eq_sum, sum_over_posJobs]
    have hparts_le : ∀ i j, S.partsOn i j ≤ 1 := (hvalid.isNoSplit_iff_partsOn_le_one).mp hnosplit
    have hj0_le : S.jobParts (posJ0 pos) ≤ 3 := by
      rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
      linarith [hparts_le 0 (posJ0 pos), hparts_le 1 (posJ0 pos), hparts_le 2 (posJ0 pos)]
    have hj1_le : S.jobParts (posJ1 pos) ≤ 1 := by
      rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
      have h0 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 0) (j := posJ1 pos)
        (by rw [(hinter 0 (posJ1 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ1_val])
      have h1 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 1) (j := posJ1 pos)
        (by rw [(hinter 1 (posJ1 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ1_val])
      linarith [hparts_le 2 (posJ1 pos)]
    have hj2_le : S.jobParts (posJ2 pos) ≤ 1 := by
      rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
      have h1 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 1) (j := posJ2 pos)
        (by rw [(hinter 1 (posJ2 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ2_val])
      have h2 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 2) (j := posJ2 pos)
        (by rw [(hinter 2 (posJ2 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ2_val])
      linarith [hparts_le 0 (posJ2 pos)]
    have hj3_le : S.jobParts (posJ3 pos) ≤ 1 := by
      rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
      have h0 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 0) (j := posJ3 pos)
        (by rw [(hinter 0 (posJ3 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ3_val])
      have h2 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 2) (j := posJ3 pos)
        (by rw [(hinter 2 (posJ3 pos)).2, posOptDist_timeMatrix]
            simp [posTimeMatrix_eq, posJ3_val])
      linarith [hparts_le 1 (posJ3 pos)]
    have hjp_zero : ∀ q : Fin pos.length, S.jobParts (posJPart pos q) - 1 = 0 := by
      intro q
      have hjp : S.jobParts (posJPart pos q) ≤ 1 := by
        rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]
        have h0 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 0)
          (j := posJPart pos q) (by
            rw [(hinter 0 (posJPart pos q)).2, posOptDist_timeMatrix, posJPart_val,
              posTimeMatrix_get_part]; simp)
        have h2 := Schedule.partsOn_eq_zero_of_timeSpent_eq_zero (S := S) (i := 2)
          (j := posJPart pos q) (by
            rw [(hinter 2 (posJPart pos q)).2, posOptDist_timeMatrix, posJPart_val,
              posTimeMatrix_get_part]; simp)
        linarith [hparts_le 1 (posJPart pos q)]
      omega
    have hsum_zero : ∑ q : Fin pos.length, (S.jobParts (posJPart pos q) - 1) = 0 :=
      Finset.sum_eq_zero fun q _ => hjp_zero q
    omega
  exact ⟨S, hfeas, (Schedule.respectsDistribution_iff _ _).mpr fun i j => (hinter i j).2,
    hnosplit, hpreempt, hm⟩

/-! ### Correctness of the reductions and main NP-hardness theorems -/

/-- Correctness of the Theorem 1 reduction: `l ∈ Partition` iff `partitionToSched l` admits a
feasible no-split schedule of makespan at most `bound`. -/
theorem partitionToSched_mem_noSplit_iff (l : List ℕ) :
    partitionToSched l ∈ NoSplitMakespan ↔ l ∈ Partition := by
  rw [← mem_Partition_filterPos_iff l]
  by_cases hM : 0 < (filterPos l).sum
  · rw [partitionToSched_of_pos hM, mem_noSplitMakespan_iff]
    have hpos : ∀ a ∈ filterPos l, 0 < a := fun a ha => filterPos_mem_pos ha
    constructor
    · rintro ⟨S, hfeas, hns, hm⟩
      have hm' : S.makespan ≤ 6 * ((filterPos l).sum : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm
      have hns' := (Schedule.isNoSplit_iff S).mp hns
      exact posInst_partition_of_schedule (filterPos l) hM hpos hfeas hm'
        (hns' 2 (posJ1 (filterPos l))) (fun q => hns' 1 (posJPart (filterPos l) q))
    · intro hpart
      obtain ⟨S, hfeas, _, hns, _, hm⟩ :=
        posInst_schedule_of_partition (filterPos l) hM hpos hpart
      exact ⟨S, hfeas, hns, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm⟩
  · have hM0 : (filterPos l).sum = 0 := by omega
    have hnil : filterPos l = [] := by
      cases h : filterPos l with
      | nil => rfl
      | cons a tl =>
        have ha := filterPos_mem_pos (h ▸ List.mem_cons_self)
        rw [h] at hM0; simp at hM0; omega
    rw [partitionToSched_of_zero hM0, hnil]
    exact ⟨fun _ => by rw [mem_Partition_iff_sublist]; exact ⟨[], List.Sublist.slnil, by simp⟩,
      fun _ => trivial_yes.1⟩

/-- Correctness of the Corollary 1 reduction (pure optimal-schedule formulation):
`l ∈ Partition` iff `partitionToSched l` admits an optimal preemptive schedule with at most
`m - 1` preemptions. -/
theorem partitionToSched_mem_boundedPreemptionOpt_iff (l : List ℕ) :
    partitionToSched l ∈ BoundedPreemptionOpt ↔ l ∈ Partition := by
  rw [← mem_Partition_filterPos_iff l]
  by_cases hM : 0 < (filterPos l).sum
  · rw [partitionToSched_of_pos hM, mem_boundedPreemptionOpt_iff]
    have hpos : ∀ a ∈ filterPos l, 0 < a := fun a ha => filterPos_mem_pos ha
    constructor
    · rintro ⟨S, hoptS, hpre⟩
      obtain ⟨hfeas, hopt⟩ := (Schedule.isOptimal_iff _ _).mp hoptS
      obtain ⟨S₀, hS₀_feas, hS₀_m⟩ := posInst_exists_unrestricted_opt (filterPos l) hM hpos
      have hm : S.makespan ≤ 6 * ((filterPos l).sum : ℝ) := (hopt S₀ hS₀_feas).trans hS₀_m
      obtain ⟨ht00, ht10, ht20, _, _, _, _, _, _, _, _, _, _⟩ :=
        posInst_forced_timeSpent (filterPos l) hM hpos hfeas hm
      have hMpos : (0 : ℝ) < ((filterPos l).sum : ℝ) := Nat.cast_pos.mpr hM
      have hp00 : 1 ≤ S.partsOn 0 (posJ0 (filterPos l)) :=
        hfeas.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
      have hp10 : 1 ≤ S.partsOn 1 (posJ0 (filterPos l)) :=
        hfeas.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
      have hp20 : 1 ≤ S.partsOn 2 (posJ0 (filterPos l)) :=
        hfeas.toIsValid.one_le_partsOn_of_timeSpent_pos (by linarith)
      have hj0_parts : 3 ≤ S.jobParts (posJ0 (filterPos l)) := by
        rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three]; omega
      have hpre2 : S.preemptions ≤ 2 := hpre
      have hother : ∀ j, j ≠ posJ0 (filterPos l) → S.jobParts j ≤ 1 := by
        intro j hne
        have hsum_ge :
            (S.jobParts (posJ0 (filterPos l)) - 1) + (S.jobParts j - 1) ≤ S.preemptions := by
          rw [Schedule.preemptions_eq_sum]
          have hle := Finset.sum_le_sum_of_subset
            (f := fun k => S.jobParts k - 1) (Finset.subset_univ {posJ0 (filterPos l), j})
          rw [Finset.sum_pair hne.symm] at hle
          exact hle
        omega
      have hns_j1 : (S.activeSet 2 (posJ1 (filterPos l))).OrdConnected := by
        rw [hfeas.toIsValid.ordConnected_activeSet_iff_partsOn_le_one]
        have hj1 := hother (posJ1 (filterPos l)) (by
          intro h; have := congrArg Fin.val h; rw [posJ1_val, posJ0_val] at this; omega)
        rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three] at hj1
        omega
      have hns_part : ∀ q : Fin (filterPos l).length,
          (S.activeSet 1 (posJPart (filterPos l) q)).OrdConnected := by
        intro q
        rw [hfeas.toIsValid.ordConnected_activeSet_iff_partsOn_le_one]
        have hjp := hother (posJPart (filterPos l) q) (by
          intro h; have := congrArg Fin.val h; rw [posJPart_val, posJ0_val] at this; omega)
        rw [Schedule.jobParts_eq_sum, Fin.sum_univ_three] at hjp
        omega
      exact posInst_partition_of_schedule (filterPos l) hM hpos hfeas hm hns_j1 hns_part
    · intro hpart
      obtain ⟨S, hfeas, _, _, hpre, hm⟩ :=
        posInst_schedule_of_partition (filterPos l) hM hpos hpart
      exact ⟨S, (Schedule.isOptimal_iff _ _).mpr
        ⟨hfeas, fun S' hS' => hm.trans (posInst_makespan_ge (filterPos l) hM hS')⟩, hpre⟩
  · have hM0 : (filterPos l).sum = 0 := by omega
    have hnil : filterPos l = [] := by
      cases h : filterPos l with
      | nil => rfl
      | cons a tl =>
        have ha := filterPos_mem_pos (h ▸ List.mem_cons_self)
        rw [h] at hM0; simp at hM0; omega
    rw [partitionToSched_of_zero hM0, hnil]
    exact ⟨fun _ => by rw [mem_Partition_iff_sublist]; exact ⟨[], List.Sublist.slnil, by simp⟩,
      fun _ => trivial_yes.2.1⟩

/-- Correctness of the Corollary 1 reduction (bounded-makespan formulation). -/
theorem partitionToSched_mem_boundedPreemptionMakespan_iff (l : List ℕ) :
    partitionToSched l ∈ BoundedPreemptionMakespan ↔ l ∈ Partition := by
  rw [← partitionToSched_mem_boundedPreemptionOpt_iff l]
  by_cases hM : 0 < (filterPos l).sum
  · rw [partitionToSched_of_pos hM, mem_boundedPreemptionMakespan_iff,
      mem_boundedPreemptionOpt_iff]
    have hpos : ∀ a ∈ filterPos l, 0 < a := fun a ha => filterPos_mem_pos ha
    constructor
    · rintro ⟨S, hfeas, hpre, hm⟩
      have hm' : S.makespan ≤ 6 * ((filterPos l).sum : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm
      exact ⟨S, (Schedule.isOptimal_iff _ _).mpr
        ⟨hfeas, fun S' hS' => hm'.trans (posInst_makespan_ge (filterPos l) hM hS')⟩, hpre⟩
    · rintro ⟨S, hoptS, hpre⟩
      obtain ⟨hfeas, hopt⟩ := (Schedule.isOptimal_iff _ _).mp hoptS
      obtain ⟨S₀, hS₀_feas, hS₀_m⟩ := posInst_exists_unrestricted_opt (filterPos l) hM hpos
      exact ⟨S, hfeas, hpre,
        by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hopt S₀ hS₀_feas).trans hS₀_m⟩
  · have hM0 : (filterPos l).sum = 0 := by omega
    rw [partitionToSched_of_zero hM0]
    exact ⟨fun _ => trivial_yes.2.1, fun _ => trivial_yes.2.2.1⟩

/-- Correctness of the Corollary 2 reduction: `l ∈ Partition` iff `partitionToDist l` admits a
feasible no-split schedule of makespan at most `bound` respecting its optimal distribution. -/
theorem partitionToDist_mem_iff (l : List ℕ) :
    partitionToDist l ∈ NoSplitRespectingOptDist ↔ l ∈ Partition := by
  rw [← mem_Partition_filterPos_iff l]
  by_cases hM : 0 < (filterPos l).sum
  · rw [partitionToDist_of_pos hM, mem_noSplitRespectingOptDist_iff]
    have hpos : ∀ a ∈ filterPos l, 0 < a := fun a ha => filterPos_mem_pos ha
    constructor
    · rintro ⟨_, _, _, S, hfeas, _, hns, hm⟩
      have hm' : S.makespan ≤ 6 * ((filterPos l).sum : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm
      have hns' := (Schedule.isNoSplit_iff S).mp hns
      exact posInst_partition_of_schedule (filterPos l) hM hpos hfeas hm'
        (hns' 2 (posJ1 (filterPos l))) (fun q => hns' 1 (posJPart (filterPos l) q))
    · intro hpart
      obtain ⟨S, hfeas, hresp, hns, _, hm⟩ :=
        posInst_schedule_of_partition (filterPos l) hM hpos hpart
      obtain ⟨hlp2, hlp3, hmilp⟩ := posOptDist_optimal (filterPos l) hM hpos
      exact ⟨posOptDist (filterPos l) hM hpos,
        posOptDist_timeMatrix (filterPos l) hM hpos,
        ⟨6 * ((filterPos l).sum : ℝ), hlp2, hlp3, hmilp⟩,
        S, hfeas, hresp, hns, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm⟩
  · have hM0 : (filterPos l).sum = 0 := by omega
    have hnil : filterPos l = [] := by
      cases h : filterPos l with
      | nil => rfl
      | cons a tl =>
        have ha := filterPos_mem_pos (h ▸ List.mem_cons_self)
        rw [h] at hM0; simp at hM0; omega
    rw [partitionToDist_of_zero hM0, hnil]
    exact ⟨fun _ => by rw [mem_Partition_iff_sublist]; exact ⟨[], List.Sublist.slnil, by simp⟩,
      fun _ => trivial_yes.2.2.2⟩

/-- **Theorem 1 (`main.tex:348-350`, `\label{1}`)**: `R | r_j, pmtn - no split | C_max` is
`NP`-hard. -/
theorem theorem_1_noSplit_npHard :
    NPHard encSchedDecision NoSplitMakespan :=
  Partition_npHard.trans
    ⟨partitionToSched, computableInPolyTime_partitionToSched,
      fun l => (partitionToSched_mem_noSplit_iff l).symm⟩

/-- **Corollary 1 (`main.tex:398-401`)**: Given an instance of `R | r_j, pmtn | C_max`, it is
`NP`-hard to find an optimal schedule with at most `m - 1` preemptions. -/
theorem corollary_1_boundedPreemptions_npHard :
    NPHard encSchedDecision BoundedPreemptionOpt :=
  Partition_npHard.trans
    ⟨partitionToSched, computableInPolyTime_partitionToSched,
      fun l => (partitionToSched_mem_boundedPreemptionOpt_iff l).symm⟩

/-- **Corollary 1 (bounded-makespan decision variant, `main.tex:398-401`)**: Deciding whether an
instance of `R | r_j, pmtn | C_max` admits a feasible schedule of makespan `≤ C` with at most
`m - 1` preemptions is `NP`-hard. -/
theorem corollary_1_boundedPreemptions_makespan_npHard :
    NPHard encSchedDecision BoundedPreemptionMakespan :=
  Partition_npHard.trans
    ⟨partitionToSched, computableInPolyTime_partitionToSched,
      fun l => (partitionToSched_mem_boundedPreemptionMakespan_iff l).symm⟩

/-- **Corollary 2 (`main.tex:407-411`, `\label{sch-con}`)**: Given an optimal distribution, it is
`NP`-hard to find a minimum-makespan schedule for `R | r_j, pmtn - no split | C_max` respecting
that distribution. -/
theorem corollary_2_noSplitRespectingOptDist_npHard :
    NPHard encDistDecision NoSplitRespectingOptDist :=
  Partition_npHard.trans
    ⟨partitionToDist, computableInPolyTime_partitionToDist,
      fun l => (partitionToDist_mem_iff l).symm⟩

/-! ### Non-vacuity witnesses (concrete YES and NO instances) -/

/-- Non-degenerate YES witness for Theorem 1, Corollary 1, and Corollary 2 (`[1, 1]`). -/
theorem npHardness_yes_witness :
    partitionToSched [1, 1] ∈ NoSplitMakespan ∧
    partitionToSched [1, 1] ∈ BoundedPreemptionOpt ∧
    partitionToDist [1, 1] ∈ NoSplitRespectingOptDist := by
  have hmem : ([1, 1] : List ℕ) ∈ Partition := by
    rw [mem_Partition_iff_sublist]
    exact ⟨[1], by decide, by norm_num⟩
  exact ⟨(partitionToSched_mem_noSplit_iff [1, 1]).mpr hmem,
    (partitionToSched_mem_boundedPreemptionOpt_iff [1, 1]).mpr hmem,
    (partitionToDist_mem_iff [1, 1]).mpr hmem⟩

/-- Non-degenerate NO witness for Theorem 1, Corollary 1, and Corollary 2 (`[1, 2] ∉ Partition`). -/
theorem npHardness_no_witness :
    partitionToSched [1, 2] ∉ NoSplitMakespan ∧
    partitionToSched [1, 2] ∉ BoundedPreemptionOpt ∧
    partitionToDist [1, 2] ∉ NoSplitRespectingOptDist := by
  have hnot : ([1, 2] : List ℕ) ∉ Partition := by
    rw [mem_Partition_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have hmem := List.mem_sublists.mpr hs
    simp only [List.sublists, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hsum
  exact ⟨fun h => hnot ((partitionToSched_mem_noSplit_iff [1, 2]).mp h),
    fun h => hnot ((partitionToSched_mem_boundedPreemptionOpt_iff [1, 2]).mp h),
    fun h => hnot ((partitionToDist_mem_iff [1, 2]).mp h)⟩

end Papers.arxiv_2205_02351
