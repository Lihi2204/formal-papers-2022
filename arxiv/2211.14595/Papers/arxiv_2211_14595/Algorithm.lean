module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2211_14595.TightenedConstraints

import Mathlib.Data.Finsupp.Defs

/-!
# Online Sample Accumulation (Algorithm 1) and Nonlinear Case Studies

Formalization of Section 4.4 (`Algorithm 1`, lines 677--701), Section 3 / Section 6
ambiguity-radius conservativeness monotonicity (lines 228 and 826), Section 5.1 (Nonlinear Mass
Spring System, lines 711--727), and Section 5.2 (Cyclopentenol CSTR Process, `\eqref{eq:CSTR_ODE}`,
lines 729--820) of Zhong, del Rio-Chanona, and Petsagkourakis (`arXiv:2211.14595v1`), together with
joint intended-domain non-vacuity witnesses for Theorem 1 (`\eqref{eq:seq_lin_MPC}`) and Section 4.3
(`\eqref{eq:new_state_constraints}`).

## Main declarations

- **Online sample accumulation (`Algorithm 1`)**:
  `Papers.arxiv_2211_14595.DrmpcOnlineState`,
  `Papers.arxiv_2211_14595.bufferToHorizonSample`,
  `Papers.arxiv_2211_14595.bufferToHorizonSample_mem_horizonDisturbanceSupport`,
  `Papers.arxiv_2211_14595.drmpcFlushIfReady`,
  `Papers.arxiv_2211_14595.drmpcOnlineStep`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun_step`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun_dataset_length`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun_mem_horizonDisturbanceSupport`.
- **Wasserstein radius monotonicity**:
  `Papers.arxiv_2211_14595.approxTubeDrmpcFeasible_antitone_radius`,
  `Papers.arxiv_2211_14595.conicTubeDrmpcFeasible_antitone_radius`,
  `Papers.arxiv_2211_14595.conicTubeDrmpcOptVal_mono_radius`.
- **Section 5.1 Nonlinear Mass-Spring System and Section 5.2 CSTR Process**:
  `Papers.arxiv_2211_14595.massSpringQ`, `Papers.arxiv_2211_14595.massSpringR`,
  `Papers.arxiv_2211_14595.massSpringK`, `Papers.arxiv_2211_14595.massSpringQ_posDef`,
  `Papers.arxiv_2211_14595.massSpringR_posDef`,
  `Papers.arxiv_2211_14595.massSpring_joint_nonvacuity`,
  `Papers.arxiv_2211_14595.CstrParams`, `Papers.arxiv_2211_14595.cstrStandardParams`,
  `Papers.arxiv_2211_14595.cstrDrift`, `Papers.arxiv_2211_14595.cstrInputMatrix`,
  `Papers.arxiv_2211_14595.cstrDisturbanceMatrix`, `Papers.arxiv_2211_14595.cstrQ_posDef`,
  `Papers.arxiv_2211_14595.cstrR_posDef`,
  `Papers.arxiv_2211_14595.mem_cstrDisturbanceSupport_iff`,
  `Papers.arxiv_2211_14595.cstrStandardParams_operatingPoint_props`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.14595v1`):

- Section 4.4, Algorithm 1 (`\label{alg:1}`, lines 677--701):
  `Papers.arxiv_2211_14595.DrmpcOnlineState`,
  `Papers.arxiv_2211_14595.bufferToHorizonSample`,
  `Papers.arxiv_2211_14595.drmpcFlushIfReady`,
  `Papers.arxiv_2211_14595.drmpcOnlineStep`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun`,
  `Papers.arxiv_2211_14595.drmpcOnlineRun_mem_horizonDisturbanceSupport`.
- Section 3 (line 228) & Section 6 Table 1 / Figs. 1--4 (lines 826, 983):
  `Papers.arxiv_2211_14595.approxTubeDrmpcFeasible_antitone_radius`,
  `Papers.arxiv_2211_14595.conicTubeDrmpcFeasible_antitone_radius`,
  `Papers.arxiv_2211_14595.conicTubeDrmpcOptVal_mono_radius`.
- Section 5.1 Nonlinear Mass-Spring System (lines 711--727):
  `Papers.arxiv_2211_14595.massSpringQ`, `Papers.arxiv_2211_14595.massSpringR`,
  `Papers.arxiv_2211_14595.massSpringQ_posDef`,
  `Papers.arxiv_2211_14595.massSpringR_posDef`,
  `Papers.arxiv_2211_14595.massSpring_joint_nonvacuity`.
- Section 5.2 CSTR Process (`\eqref{eq:CSTR_ODE}`, lines 729--820):
  `Papers.arxiv_2211_14595.CstrParams`, `Papers.arxiv_2211_14595.cstrStandardParams`,
  `Papers.arxiv_2211_14595.cstrDrift`, `Papers.arxiv_2211_14595.cstrInputMatrix`,
  `Papers.arxiv_2211_14595.cstrDisturbanceMatrix`, `Papers.arxiv_2211_14595.cstrQ_posDef`,
  `Papers.arxiv_2211_14595.cstrR_posDef`,
  `Papers.arxiv_2211_14595.mem_cstrDisturbanceSupport_iff`,
  `Papers.arxiv_2211_14595.cstrStandardParams_operatingPoint_props`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open MeasureTheory
open scoped ENNReal Matrix

/-! ### 1. Online Sample Accumulation State Machine (`Algorithm 1`) -/

section OnlineAlgorithm

/-- State of the online sample-accumulating DRMPC controller in Algorithm 1 (`\label{alg:1}`,
lines 684--698): current sampling instant `step` (`k`), count of online-appended horizon
trajectories `collectedCount` (`N_c`), empirical trajectory dataset `dataset` (`\mathcal{D}`), and
current partial horizon disturbance buffer `buffer` (`d_\xi`). -/
@[ext]
structure DrmpcOnlineState (N nw : ℕ) : Type where
  /-- Current discrete sampling instant `k`. -/
  step : ℕ
  /-- Number `N_c` of new horizon trajectories appended to `dataset` so far. -/
  collectedCount : ℕ
  /-- Current empirical dataset `\mathcal{D}` of length-`N` horizon disturbance trajectories. -/
  dataset : List (Fin N × Fin nw → ℝ)
  /-- Current partial sequence `d_\xi` of observed single-step disturbances. -/
  buffer : List (Fin nw → ℝ)

/-- Assemble a buffered sequence of single-step disturbance vectors into a stacked horizon sample
`Fin N × Fin nw → ℝ` (padding out-of-range indices with `0`). -/
def bufferToHorizonSample (N nw : ℕ) (buf : List (Fin nw → ℝ)) : Fin N × Fin nw → ℝ :=
  fun q ↦ buf.getD q.1 0 q.2

/-- Definitional equality for `Papers.arxiv_2211_14595.bufferToHorizonSample`. -/
theorem bufferToHorizonSample_def (N nw : ℕ) (buf : List (Fin nw → ℝ)) :
    bufferToHorizonSample N nw buf = fun q : Fin N × Fin nw ↦ buf.getD q.1 0 q.2 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.bufferToHorizonSample`. -/
@[simp, grind =]
lemma bufferToHorizonSample_apply (N nw : ℕ) (buf : List (Fin nw → ℝ))
    (i : Fin N) (r : Fin nw) :
    bufferToHorizonSample N nw buf (i, r) = buf.getD i.1 0 r := rfl

/-- When `buf.length = N` and every buffered single-step disturbance lies in
`disturbanceSupport Hw hw`, the assembled trajectory `bufferToHorizonSample N nw buf` belongs to
the polyhedral horizon support `horizonDisturbanceSupport N Hw hw`. -/
theorem bufferToHorizonSample_mem_horizonDisturbanceSupport {N nw nh : ℕ}
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    {buf : List (Fin nw → ℝ)} (hlen : buf.length = N)
    (hmem : ∀ w ∈ buf, w ∈ disturbanceSupport Hw hw) :
    bufferToHorizonSample N nw buf ∈ horizonDisturbanceSupport N Hw hw := by
  rw [mem_horizonDisturbanceSupport_iff]
  intro ⟨t, r⟩
  have ht : t.1 < buf.length := by omega
  have hstep : (Hw *ᵥ buf[t.1]) r ≤ hw r :=
    (mem_disturbanceSupport_iff.mp (hmem buf[t.1] (List.getElem_mem ht))) r
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ t' : Fin N, (∑ c : Fin nw,
      horizonPolyMatrix N Hw (t, r) (t', c) * bufferToHorizonSample N nw buf (t', c)) =
      if t' = t then ∑ c : Fin nw, Hw r c * buf[t.1] c else 0 := by
    intro t'
    by_cases ht' : t' = t
    · subst ht'
      simp only [horizonPolyMatrix_apply, ↓reduceIte, bufferToHorizonSample_apply,
        List.getD_eq_getElem?_getD, ht, getElem?_pos, Option.getD_some]
    · simp only [horizonPolyMatrix_apply, Ne.symm ht', ↓reduceIte, zero_mul,
        Finset.sum_const_zero, ht']
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, horizonPolyRhs_apply]
  exact hstep

/-- Pre-solve flush operation in lines 688--691 of Algorithm 1: if `k mod N == 0`,
`k > 0`, and `N_c < N_{cmax}`, append `d_\xi` to `\mathcal{D}`, reset `d_\xi := []`, and
increment `N_c := N_c + 1`. -/
def drmpcFlushIfReady (N nw NcMax : ℕ) (st : DrmpcOnlineState N nw) :
    DrmpcOnlineState N nw :=
  if st.step % N = 0 ∧ 0 < st.step ∧ st.collectedCount < NcMax then
    { step := st.step
      collectedCount := st.collectedCount + 1
      dataset := st.dataset ++ [bufferToHorizonSample N nw st.buffer]
      buffer := [] }
  else st

/-- Definitional equality for `Papers.arxiv_2211_14595.drmpcFlushIfReady`. -/
theorem drmpcFlushIfReady_def (N nw NcMax : ℕ) (st : DrmpcOnlineState N nw) :
    drmpcFlushIfReady N nw NcMax st =
      if st.step % N = 0 ∧ 0 < st.step ∧ st.collectedCount < NcMax then
        { step := st.step
          collectedCount := st.collectedCount + 1
          dataset := st.dataset ++ [bufferToHorizonSample N nw st.buffer]
          buffer := [] }
      else st := rfl

/-- Single online sampling-time iteration of Algorithm 1 (`\label{alg:1}`, lines 688--697):
flush any completed horizon buffer into the empirical dataset `\mathcal{D}`, then record the newly
observed disturbance `w` and advance `k ↦ k + 1`. -/
def drmpcOnlineStep (N nw NcMax : ℕ) (w : Fin nw → ℝ) (st : DrmpcOnlineState N nw) :
    DrmpcOnlineState N nw :=
  let st' := drmpcFlushIfReady N nw NcMax st
  { step := st'.step + 1
    collectedCount := st'.collectedCount
    dataset := st'.dataset
    buffer := st'.buffer ++ [w] }

/-- Definitional equality for `Papers.arxiv_2211_14595.drmpcOnlineStep`. -/
theorem drmpcOnlineStep_def (N nw NcMax : ℕ) (w : Fin nw → ℝ)
    (st : DrmpcOnlineState N nw) :
    drmpcOnlineStep N nw NcMax w st =
      let st' := drmpcFlushIfReady N nw NcMax st
      { step := st'.step + 1
        collectedCount := st'.collectedCount
        dataset := st'.dataset
        buffer := st'.buffer ++ [w] } := rfl

/-- Closed-loop state sequence of Algorithm 1 after `k` sampling steps starting
from initial empirical dataset `initDataset` and disturbance stream `wSeq`. -/
def drmpcOnlineRun (N nw NcMax : ℕ) (wSeq : ℕ → Fin nw → ℝ)
    (initDataset : List (Fin N × Fin nw → ℝ)) : ℕ → DrmpcOnlineState N nw
  | 0 => { step := 0, collectedCount := 0, dataset := initDataset, buffer := [] }
  | k + 1 => drmpcOnlineStep N nw NcMax (wSeq k)
      (drmpcOnlineRun N nw NcMax wSeq initDataset k)

/-- At step `k`, `(drmpcOnlineRun N nw NcMax wSeq initDataset k).step = k`. -/
@[simp]
theorem drmpcOnlineRun_step (N nw NcMax : ℕ) (wSeq : ℕ → Fin nw → ℝ)
    (initDataset : List (Fin N × Fin nw → ℝ)) (k : ℕ) :
    (drmpcOnlineRun N nw NcMax wSeq initDataset k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [drmpcOnlineRun, drmpcOnlineStep, drmpcFlushIfReady]
    split_ifs <;> simp [ih]

private lemma nat_div_succ_of_mod_eq_zero {k N : ℕ} (hN : 0 < N)
    (hmod : (k + 1) % N = 0) : (k + 1) / N = k / N + 1 := by
  obtain ⟨q, hqEq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hqEq
    · exact hq
  have hmul : N * q = N * (q - 1) + N := by
    calc
      N * q = N * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq]
      _ = N * (q - 1) + N * 1 := Nat.mul_add N (q - 1) 1
      _ = N * (q - 1) + N := by rw [Nat.mul_one]
  have hkEq : k = N * (q - 1) + (N - 1) := by omega
  rw [hqEq, Nat.mul_div_right q hN, hkEq, Nat.mul_add_div hN,
    Nat.div_eq_of_lt (Nat.sub_lt hN zero_lt_one), add_zero]
  exact (Nat.sub_add_cancel hq).symm

private lemma nat_div_mod_succ_of_mod_ne_zero {k N : ℕ} (hN : 0 < N)
    (hmod : (k + 1) % N ≠ 0) :
    (k + 1) / N = k / N ∧ (k + 1) % N = k % N + 1 := by
  have h1 : (k % N + 1) % N ≠ 0 := by
    intro h0
    exact hmod ((Nat.mod_add_mod k N 1).symm.trans h0)
  have hlt : k % N + 1 < N := by
    have hltN : k % N < N := Nat.mod_lt k hN
    by_contra hge
    push Not at hge
    have heq : k % N + 1 = N := by omega
    rw [heq, Nat.mod_self] at h1
    exact h1 rfl
  have hkEq : k + 1 = N * (k / N) + (k % N + 1) := by
    have hdm := Nat.div_add_mod k N
    omega
  refine ⟨?_, ?_⟩
  · rw [hkEq, Nat.mul_add_div hN, Nat.div_eq_of_lt hlt, add_zero]
  · rw [hkEq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma drmpcOnlineRun_core_invariant {N nw nh NcMax : ℕ} (hN : 0 < N)
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    {wSeq : ℕ → Fin nw → ℝ} (hwSeq : ∀ t : ℕ, wSeq t ∈ disturbanceSupport Hw hw)
    {initDataset : List (Fin N × Fin nw → ℝ)}
    (hInit : ∀ ξ ∈ initDataset, ξ ∈ horizonDisturbanceSupport N Hw hw) (k : ℕ) :
    let fl := drmpcFlushIfReady N nw NcMax (drmpcOnlineRun N nw NcMax wSeq initDataset k)
    fl.collectedCount ≤ NcMax ∧
      (k ≤ NcMax * N →
        fl.collectedCount = k / N ∧
        fl.buffer.length = k % N ∧
        ∀ w ∈ fl.buffer, w ∈ disturbanceSupport Hw hw) ∧
      (NcMax * N ≤ k → fl.collectedCount = NcMax) ∧
      (∀ ξ ∈ fl.dataset, ξ ∈ horizonDisturbanceSupport N Hw hw) ∧
      fl.dataset.length = initDataset.length + fl.collectedCount := by
  induction k with
  | zero =>
    dsimp only
    have hfl : drmpcFlushIfReady N nw NcMax
        (drmpcOnlineRun N nw NcMax wSeq initDataset 0) =
        { step := 0, collectedCount := 0, dataset := initDataset, buffer := [] } := by
      simp [drmpcOnlineRun, drmpcFlushIfReady]
    rw [hfl]
    refine ⟨Nat.zero_le _, fun _ ↦ ⟨?_, ?_, ?_⟩, fun hMul ↦ ?_, hInit, by simp⟩
    · simp
    · simp
    · intro w hwMem
      simp at hwMem
    · rcases Nat.eq_zero_or_pos NcMax with rfl | hNc
      · rfl
      · exfalso
        exact absurd hMul (Nat.not_le_of_gt (Nat.mul_pos hNc hN))
  | succ k ih =>
    rcases ih with ⟨ihLe, ihWindow, ihSat, ihData, ihLen⟩
    set prev := drmpcOnlineRun N nw NcMax wSeq initDataset k
    set flPrev := drmpcFlushIfReady N nw NcMax prev
    set cur := drmpcOnlineRun N nw NcMax wSeq initDataset (k + 1)
    have hcur_step : cur.step = k + 1 := drmpcOnlineRun_step N nw NcMax wSeq initDataset (k + 1)
    have hcur_col : cur.collectedCount = flPrev.collectedCount := rfl
    have hcur_data : cur.dataset = flPrev.dataset := rfl
    have hcur_buf : cur.buffer = flPrev.buffer ++ [wSeq k] := rfl
    by_cases hTrig : cur.step % N = 0 ∧ 0 < cur.step ∧ cur.collectedCount < NcMax
    · have hfl : drmpcFlushIfReady N nw NcMax cur =
          { step := cur.step
            collectedCount := cur.collectedCount + 1
            dataset := cur.dataset ++ [bufferToHorizonSample N nw cur.buffer]
            buffer := [] } := by
        simp [drmpcFlushIfReady, hTrig]
      have hk1Mod : (k + 1) % N = 0 := by simpa [hcur_step] using hTrig.1
      have hkLePrev : k ≤ NcMax * N := by
        have hlt : flPrev.collectedCount < NcMax := hTrig.2.2
        by_contra hgt
        push Not at hgt
        have hsat := ihSat (Nat.le_of_lt hgt)
        omega
      obtain ⟨ihCol, ihBufLen, ihBufMem⟩ := ihWindow hkLePrev
      have hkModPrev : k % N = N - 1 := by
        have h1 : (k % N + 1) % N = 0 := by simpa [Nat.add_mod] using hk1Mod
        have hltN : k % N < N := Nat.mod_lt k hN
        by_contra hne
        have hlt1 : k % N + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        omega
      have hBufFull : cur.buffer.length = N := by
        rw [hcur_buf, List.length_append, List.length_singleton, ihBufLen, hkModPrev]
        exact Nat.sub_add_cancel hN
      have hBufMemCur : ∀ w ∈ cur.buffer, w ∈ disturbanceSupport Hw hw := by
        intro w hwMem
        rw [hcur_buf, List.mem_append, List.mem_singleton] at hwMem
        rcases hwMem with h1 | rfl
        · exact ihBufMem w h1
        · exact hwSeq k
      have hNewMem : bufferToHorizonSample N nw cur.buffer ∈
          horizonDisturbanceSupport N Hw hw :=
        bufferToHorizonSample_mem_horizonDisturbanceSupport hBufFull hBufMemCur
      have hdiv : (k + 1) / N = k / N + 1 := nat_div_succ_of_mod_eq_zero hN hk1Mod
      rw [hfl]
      refine ⟨by dsimp only; omega, fun _ ↦ ⟨?_, ?_, ?_⟩, fun hk1Ge ↦ ?_, ?_, ?_⟩
      · dsimp only
        rw [hcur_col, ihCol, hdiv]
      · simp [hk1Mod]
      · intro w hwMem
        simp at hwMem
      · rcases eq_or_lt_of_le hkLePrev with rfl | hkLt
        · rw [Nat.mul_div_left NcMax hN] at ihCol
          have hlt : flPrev.collectedCount < NcMax := hTrig.2.2
          omega
        · have hk1Eq : k + 1 = NcMax * N := by omega
          dsimp only
          rw [hcur_col, ihCol, ← hdiv, hk1Eq, Nat.mul_div_left NcMax hN]
      · intro ξ hξMem
        dsimp only at hξMem
        rw [hcur_data, List.mem_append, List.mem_singleton] at hξMem
        rcases hξMem with hOld | rfl
        · exact ihData ξ hOld
        · exact hNewMem
      · dsimp only
        rw [hcur_data, hcur_col, List.length_append, List.length_singleton, ihLen, Nat.add_assoc]
    · have hfl : drmpcFlushIfReady N nw NcMax cur = cur := by
        simp [drmpcFlushIfReady, hTrig]
      rw [hfl]
      refine ⟨by simpa [hcur_col] using ihLe, fun hk1Le ↦ ?_, fun hk1Ge ↦ ?_, ihData, ?_⟩
      · obtain ⟨ihCol, ihBufLen, ihBufMem⟩ := ihWindow (Nat.le_of_succ_le hk1Le)
        have hModNe : (k + 1) % N ≠ 0 := by
          intro hMod0
          have hDivLe : (k + 1) / N ≤ NcMax :=
            Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hk1Le)
          have hdiv := nat_div_succ_of_mod_eq_zero hN hMod0
          exact hTrig ⟨by simpa [hcur_step] using hMod0, by omega, by omega⟩
        obtain ⟨hSameDiv, hSuccMod⟩ := nat_div_mod_succ_of_mod_ne_zero hN hModNe
        refine ⟨?_, ?_, ?_⟩
        · rw [hcur_col, ihCol, hSameDiv]
        · rw [hcur_buf, List.length_append, List.length_singleton, ihBufLen, hSuccMod]
        · intro w hwMem
          rw [hcur_buf, List.mem_append, List.mem_singleton] at hwMem
          rcases hwMem with h1 | rfl
          · exact ihBufMem w h1
          · exact hwSeq k
      · rcases le_or_gt (NcMax * N) k with hkGe | hkLt
        · exact ihSat hkGe
        · have hk1Eq : k + 1 = NcMax * N := by omega
          have hMod0 : (k + 1) % N = 0 := by
            rw [hk1Eq, Nat.mul_mod_left]
          have hltCol : ¬ flPrev.collectedCount < NcMax := fun hlt ↦
            hTrig ⟨by simpa [hcur_step] using hMod0, by omega, hlt⟩
          change flPrev.collectedCount = NcMax
          omega
      · exact ihLen

/-- **Algorithm 1 Dataset Size Invariant**: at every online sampling instant `k`,
the empirical dataset `\mathcal{D}` contains `initDataset.length + N_c` samples. -/
theorem drmpcOnlineRun_dataset_length {N nw NcMax : ℕ} (hN : 0 < N)
    (wSeq : ℕ → Fin nw → ℝ) (initDataset : List (Fin N × Fin nw → ℝ)) (k : ℕ) :
    let fl := drmpcFlushIfReady N nw NcMax (drmpcOnlineRun N nw NcMax wSeq initDataset k)
    fl.dataset.length = initDataset.length + fl.collectedCount := by
  let Hw : Matrix (Fin 0) (Fin nw) ℝ := ![]
  let hw : Fin 0 → ℝ := Fin.elim0
  have hwSeq : ∀ t : ℕ, wSeq t ∈ disturbanceSupport Hw hw := by
    intro t r
    exact Fin.elim0 r
  have hInit : ∀ ξ ∈ initDataset, ξ ∈ horizonDisturbanceSupport N Hw hw := by
    intro ξ _ ⟨_, r⟩
    exact Fin.elim0 r
  exact (drmpcOnlineRun_core_invariant (NcMax := NcMax) hN hwSeq hInit k).2.2.2.2

/-- **Algorithm 1 Polyhedral Support Invariant**: if `0 < N`, all initial
empirical trajectories lie in `horizonDisturbanceSupport N Hw hw`, and all online disturbances
`wSeq t` lie in `disturbanceSupport Hw hw`, then at **every** sampling time `k` every trajectory
in the active empirical dataset `\mathcal{D}` belongs to `horizonDisturbanceSupport N Hw hw`,
keeping Theorem 1 (`\eqref{eq:seq_lin_MPC}`) and Section 4.3 (`\eqref{eq:seq_lin_MPC_new}`)
well-posed throughout closed-loop operation. -/
theorem drmpcOnlineRun_mem_horizonDisturbanceSupport {N nw nh NcMax : ℕ} (hN : 0 < N)
    {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    {wSeq : ℕ → Fin nw → ℝ} (hwSeq : ∀ t : ℕ, wSeq t ∈ disturbanceSupport Hw hw)
    {initDataset : List (Fin N × Fin nw → ℝ)}
    (hInit : ∀ ξ ∈ initDataset, ξ ∈ horizonDisturbanceSupport N Hw hw) (k : ℕ) :
    ∀ ξ ∈ (drmpcFlushIfReady N nw NcMax
        (drmpcOnlineRun N nw NcMax wSeq initDataset k)).dataset,
      ξ ∈ horizonDisturbanceSupport N Hw hw :=
  (drmpcOnlineRun_core_invariant (NcMax := NcMax) hN hwSeq hInit k).2.2.2.1

end OnlineAlgorithm

/-! ### 2. Wasserstein Ball Radius Conservativeness Monotonicity -/

section RadiusMonotonicity

/-- Decreasing the Wasserstein ambiguity radius `ε₁ ≤ ε₂` relaxes the distributionally robust
approximated DRMPC feasibility set `IsApproxTubeDrmpcFeasible` (Section 3, line 228 &
Section 6, Table 1 / Figs. 1--4). -/
theorem approxTubeDrmpcFeasible_antitone_radius {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hFeas : IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε₂ F f FN fN G g z v) :
    IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε₁ F f FN fN G g z v := by
  have hε₂ : 0 ≤ ε₂ := hε₁.trans hε
  rw [exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε₁ F f FN fN G g z v]
  rw [exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε₂ F f FN fN G g z v] at hFeas
  rcases hFeas with ⟨hz0, hdyn, hin, hst, hterm⟩
  refine ⟨hz0, hdyn, hin, fun i j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨lam, s, γ, hlam, hsum, hcon⟩ := hst i j
    have hmul : lam * ε₁ ≤ lam * ε₂ := mul_le_mul_of_nonneg_left hε hlam
    exact ⟨lam, s, γ, hlam, by linarith, hcon⟩
  · obtain ⟨lam, s, γ, hlam, hsum, hcon⟩ := hterm j
    have hmul : lam * ε₁ ≤ lam * ε₂ := mul_le_mul_of_nonneg_left hε hlam
    exact ⟨lam, s, γ, hlam, by linarith, hcon⟩

/-- Decreasing the Wasserstein ambiguity radius `ε₁ ≤ ε₂` relaxes the conic reformulation
`IsConicTubeDrmpcFeasible` (`\eqref{eq:seq_lin_MPC}`). -/
theorem conicTubeDrmpcFeasible_antitone_radius {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hFeas : IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₂ F f FN fN G g z v) :
    IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₁ F f FN fN G g z v := by
  rcases hFeas with ⟨hz0, hdyn, hin, hst, hterm⟩
  refine ⟨hz0, hdyn, hin, fun i j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨lam, s, γ, hlam, hsum, hcon⟩ := hst i j
    have hmul : lam * ε₁ ≤ lam * ε₂ := mul_le_mul_of_nonneg_left hε hlam
    exact ⟨lam, s, γ, hlam, by linarith, hcon⟩
  · obtain ⟨lam, s, γ, hlam, hsum, hcon⟩ := hterm j
    have hmul : lam * ε₁ ≤ lam * ε₂ := mul_le_mul_of_nonneg_left hε hlam
    exact ⟨lam, s, γ, hlam, by linarith, hcon⟩

/-- Increasing the Wasserstein ambiguity radius `ε₁ ≤ ε₂` monotonically increases the infimal
deterministic cost of `\eqref{eq:seq_lin_MPC}` whenever feasible at `ε₂` and bounded below at
`ε₁`. -/
theorem conicTubeDrmpcOptVal_mono_radius {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (hne₂ : ∃ p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ),
      IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₂ F f FN fN G g p.1 p.2)
    (hbdd₁ : BddBelow ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
      tubeConicDetObj N Q R Qf p.1 p.2) ''
      {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₁ F f FN fN G g p.1 p.2})) :
    sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
        tubeConicDetObj N Q R Qf p.1 p.2) ''
        {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₁ F f FN fN G g p.1 p.2}) ≤
      sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
        tubeConicDetObj N Q R Qf p.1 p.2) ''
        {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε₂ F f FN fN G g p.1 p.2}) := by
  obtain ⟨p₀, hp₀⟩ := hne₂
  refine le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact csInf_le hbdd₁
    ⟨p, conicTubeDrmpcFeasible_antitone_radius hN A B D K δ xk Hw hw ξHat hε F f FN fN G g hp, rfl⟩

end RadiusMonotonicity

/-! ### 3. Section 5 Case Studies and Joint Intended-Domain Non-Vacuity -/

section CaseStudiesAndNonVacuity

/-- Stage and terminal state cost matrix `Q = Q_f = diag(100, 1)` for the Section 5.1 nonlinear
mass-spring case study (line 721). -/
def massSpringQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then 100 else 1

/-- Input cost matrix `R = [1]` for the Section 5.1 nonlinear mass-spring case study (line 724). -/
def massSpringR : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal fun _ : Fin 1 ↦ 1

/-- Prestabilizing tube feedback gain `K = [-9.034, -3.850]` for the Section 5.1 nonlinear
mass-spring case study (line 724). -/
def massSpringK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then -9.034 else -3.850

/-- Velocity upper-bound constraint matrix `F = [0, 1]` (`x_2 ≤ 0.5 m/s`, Section 5.1, line 721).
-/
def massSpringF : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.1 = 0 then 0 else 1

/-- Velocity upper-bound vector `f = [0.5]` for Section 5.1 (line 721). -/
def massSpringf : Fin 1 → ℝ := fun _ ↦ 0.5

/-- Initial state `x_init = [-2, 0]^T` for Section 5.1 (line 721). -/
def massSpringInitState : Fin 2 → ℝ := fun i : Fin 2 ↦ if i.1 = 0 then -2 else 0

private lemma posDef_of_diag {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i : Fin n, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal d, fun x hx ↦ ?_⟩
  have hxne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext h)
  obtain ⟨i₀, hi₀⟩ := hxne
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hterm : ∀ i : Fin n, (x.sum fun j xj ↦ star (x i) * Matrix.diagonal d i j * xj) =
      d i * (x i * x i) := by
    intro i
    rw [Finsupp.sum_fintype _ _ (fun j ↦ by by_cases hj : j = i <;> simp [hj]),
      Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, star_trivial]
      ring
    · intro j _ hj
      simp [Matrix.diagonal_apply_ne d hj.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hterm]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hd i)) (mul_self_nonneg (x i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (mul_self_pos.mpr hi₀)⟩

/-- Positive definiteness of the Section 5.1 state penalty matrix `Q = diag(100, 1)`. -/
theorem massSpringQ_posDef : massSpringQ.PosDef := by
  refine posDef_of_diag _ fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Positive definiteness of the Section 5.1 input penalty matrix `R = [1]`. -/
theorem massSpringR_posDef : massSpringR.PosDef := by
  refine posDef_of_diag _ fun i ↦ ?_
  fin_cases i
  norm_num

/-- **Joint Intended-Domain Non-Vacuity Witness (Section 5.1 Mass-Spring Domain)**:
there exist non-degenerate 2-state mass-spring linearized system matrices `(A, B, D)` with feedback
gain `K = massSpringK`, positive-definite quadratic weights `(massSpringQ, massSpringR)`,
nonzero empirical disturbance sample `ξHat ∈ horizonDisturbanceSupport 2 Hw hw`, strictly
positive Wasserstein radius `ε = 1 / 10`, nonzero initial state `xk = massSpringInitState`, and
control trajectory `(z, v)` such that **all four** core feasibility predicates hold simultaneously:
`IsTightenedConicDrmpcFeasible`, `IsTightenedTubeDrmpcFeasible`, `IsConicTubeDrmpcFeasible`,
and `IsApproxTubeDrmpcFeasible`. -/
theorem massSpring_joint_nonvacuity :
    ∃ (hN : (0 : ℕ) < 2)
      (hkne : (Finset.univ : Finset (TightenedStateIdx 2 1 1)).Nonempty)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ)
      (δ : Fin 2 → ℝ) (Hw : Matrix (Fin 2) (Fin 1) ℝ) (hw : Fin 2 → ℝ)
      (ξHat : Fin 1 → Fin 2 × Fin 1 → ℝ)
      (G : Matrix (Fin 2) (Fin 1) ℝ) (g : Fin 2 → ℝ)
      (z : ℕ → Fin 2 → ℝ) (v : ℕ → Fin 1 → ℝ),
      (∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 2 Hw hw) ∧
      massSpringQ.PosDef ∧
      massSpringR.PosDef ∧
      IsTightenedConicDrmpcFeasible A B D massSpringK δ massSpringInitState
        Hw hw ξHat (1 / 10) massSpringF massSpringf massSpringF massSpringf G g z v ∧
      IsTightenedTubeDrmpcFeasible hkne A B D massSpringK δ massSpringInitState
        Hw hw ξHat (1 / 10) massSpringF massSpringf massSpringF massSpringf G g z v ∧
      IsConicTubeDrmpcFeasible hN A B D massSpringK δ massSpringInitState
        Hw hw ξHat (1 / 10) massSpringF massSpringf massSpringF massSpringf G g z v ∧
      IsApproxTubeDrmpcFeasible A B D massSpringK δ massSpringInitState
        Hw hw ξHat (1 / 10) massSpringF massSpringf massSpringF massSpringf G g z v := by
  have hN : (0 : ℕ) < 2 := Nat.zero_lt_two
  have hkne : (Finset.univ : Finset (TightenedStateIdx 2 1 1)).Nonempty :=
    ⟨Sum.inr 0, Finset.mem_univ _⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 1 / 10) else (if j.1 = 0 then -3 / 20 else 17 / 20)
  let B : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 0 else 1 / 20
  let D : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 0 else 1 / 10
  let δ : Fin 2 → ℝ := 0
  let Hw : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 1 else -1
  let hw : Fin 2 → ℝ := fun _ ↦ 1
  let ξHat : Fin 1 → Fin 2 × Fin 1 → ℝ := fun _ p ↦ if p.1.1 = 0 then 1 / 4 else -(1 / 4)
  have hξ : ∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 2 Hw hw := by
    intro l
    rw [mem_horizonDisturbanceSupport_iff]
    rintro ⟨t, r⟩
    fin_cases l
    (fin_cases t <;> fin_cases r) <;>
      (simp only [horizonPolyMatrix_apply, horizonPolyRhs_apply, Hw, hw, ξHat, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
       norm_num)
  let G : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 1 else -1
  let g : Fin 2 → ℝ := fun _ ↦ 20
  let v : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then -4 else 0
  let z : ℕ → Fin 2 → ℝ
    | 0 => massSpringInitState
    | 1 => A *ᵥ massSpringInitState + B *ᵥ v 0 + δ
    | _ + 2 => A *ᵥ (A *ᵥ massSpringInitState + B *ᵥ v 0 + δ) + B *ᵥ v 1 + δ
  have hTightConic :
      IsTightenedConicDrmpcFeasible A B D massSpringK δ massSpringInitState
        Hw hw ξHat (1 / 10) massSpringF massSpringf massSpringF massSpringf G g z v := by
    refine ⟨rfl, fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> rfl
    · let row := inputDualLhsVec (A + B * massSpringK) D massSpringK G i j
      let ξDual : Fin 2 × Fin 2 → ℝ := fun p ↦
        if p.2.1 = 0 then max (row (p.1, 0)) 0 else max (-row (p.1, 0)) 0
      refine ⟨ξDual, fun p ↦ ?_, ?_, ?_⟩
      · change 0 ≤ ξDual p
        fin_cases p <;> simp only [ξDual] <;> positivity
      · ext ⟨t, r⟩
        fin_cases r
        have hsum : ∀ t0 : Fin 2,
            ((horizonPolyMatrix 2 Hw)ᵀ *ᵥ ξDual) (t0, 0) = row (t0, 0) := by
          intro t0
          simp only [Matrix.mulVec, Matrix.transpose_apply, horizonPolyMatrix_apply, dotProduct,
            Fintype.sum_prod_type, Fin.sum_univ_two]
          fin_cases t0
          · rcases le_total (row (0, 0)) 0 with h | h <;>
              simp [ξDual, Hw, h]
          · rcases le_total (row (1, 0)) 0 with h | h <;>
              simp [ξDual, Hw, h]
        exact hsum t
      · have hnorm : ∀ p : Fin 2 × Fin 1, |row p| ≤ 4 := by
          intro ⟨t, r⟩
          fin_cases r
          fin_cases i <;> fin_cases j <;> fin_cases t <;>
            simp [row, G, massSpringK, A, B, D, Matrix.mul_apply] <;>
            norm_num
        have hdot : ξDual ⬝ᵥ horizonPolyRhs 2 hw ≤ 20 - (G *ᵥ v i.1) j := by
          simp only [dotProduct, horizonPolyRhs_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : ξDual (0, 0) * hw 0 + ξDual (0, 1) * hw 1 = |row (0, 0)| := by
            rcases le_total (row (0, 0)) 0 with h | h <;>
              simp [ξDual, hw, abs_of_nonneg, abs_of_nonpos, h]
          have h1 : ξDual (1, 0) * hw 0 + ξDual (1, 1) * hw 1 = |row (1, 0)| := by
            rcases le_total (row (1, 0)) 0 with h | h <;>
              simp [ξDual, hw, abs_of_nonneg, abs_of_nonpos, h]
          have hGv : (G *ᵥ v i.1) j ≤ 4 := by
            fin_cases i <;> fin_cases j <;>
              simp [G, v, Matrix.mulVec, dotProduct]
          have ha0 := hnorm (0, 0)
          have ha1 := hnorm (1, 0)
          linarith
        exact hdot
    · refine ⟨1 / 5, fun _ ↦ -(1 / 20), fun _ _ _ ↦ 0, by norm_num, by norm_num, fun l q ↦ ?_⟩
      fin_cases l
      refine ⟨le_rfl, ?_, ?_⟩
      · rcases q with ⟨i, j⟩ | j
        · fin_cases i; fin_cases j
          simp [stackedHorizonStateMatrix_mulVec_sub_apply hN, z, A, B, δ, v, massSpringInitState,
            massSpringF, massSpringf, D, massSpringK, ξHat, Matrix.mulVec, dotProduct]
          norm_num
        · fin_cases j
          simp [stackedHorizonStateMatrix_mulVec_sub_apply hN, z, A, B, δ, v, massSpringInitState,
            massSpringF, massSpringf, D, massSpringK, ξHat, Matrix.mulVec, dotProduct,
            Matrix.mul_apply, Matrix.add_apply]
          norm_num
      · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
        rintro ⟨t, r⟩
        fin_cases r
        rcases q with ⟨i, j⟩ | j
        · fin_cases i; fin_cases j
          rw [tightenedStateDualVec_inl _ _ _ _ _ _ (by omega)]
          fin_cases t
          · simp [massSpringF, D, A, B, massSpringK, Matrix.mulVec, dotProduct, Matrix.mul_apply]
            norm_num
          · simp [massSpringF, D, A, B, massSpringK, Matrix.mulVec, dotProduct]
        · fin_cases j
          rw [tightenedStateDualVec_inr]
          fin_cases t
          · simp [massSpringF, D, A, B, massSpringK, Matrix.mulVec, dotProduct,
              Matrix.mul_apply, Matrix.add_apply]
            norm_num
          · simp [massSpringF, D, A, B, massSpringK, Matrix.mulVec, dotProduct,
              Matrix.mul_apply]
            norm_num
  have hε : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hTightApprox :=
    (tightened_conic_reformulation_feasible_iff hN hkne A B D massSpringK δ massSpringInitState
      Hw hw hξ hε massSpringF massSpringf massSpringF massSpringf G g z v).mpr hTightConic
  have hConic :=
    tightened_conic_imp_conic_feasible hN hkne A B D massSpringK δ massSpringInitState
      Hw hw hξ hε massSpringF massSpringf massSpringF massSpringf G g hTightConic
  have hApprox :=
    (exact_reformulation_feasible_iff hN A B D massSpringK δ massSpringInitState
      Hw hw hξ hε massSpringF massSpringf massSpringF massSpringf G g z v).mpr hConic
  exact ⟨hN, hkne, A, B, D, δ, Hw, hw, ξHat, G, g, z, v,
    hξ, massSpringQ_posDef, massSpringR_posDef, hTightConic, hTightApprox, hConic, hApprox⟩

/-- Parameter structure for the Section 5.2 cyclopentenol CSTR reactor (`\eqref{eq:CSTR_ODE}`,
lines 729--765). -/
@[ext]
structure CstrParams : Type where
  /-- Collision factor `k_{01}` (`h⁻¹`). -/
  k01 : ℝ
  /-- Collision factor `k_{02}` (`h⁻¹`). -/
  k02 : ℝ
  /-- Collision factor `k_{03}` (`(mol A · h)⁻¹`). -/
  k03 : ℝ
  /-- Activation temperature ratio `E_1 / R` (`K`). -/
  E1 : ℝ
  /-- Activation temperature ratio `E_2 / R` (`K`). -/
  E2 : ℝ
  /-- Activation temperature ratio `E_3 / R` (`K`). -/
  E3 : ℝ
  /-- Enthalpy of reaction 1 (`kJ / mol A`). -/
  dHAB : ℝ
  /-- Enthalpy of reaction 2 (`kJ / mol B`). -/
  dHBC : ℝ
  /-- Enthalpy of reaction 3 (`kJ / mol A`). -/
  dHAD : ℝ
  /-- Fluid density `\rho` (`kg / l`). -/
  rho : ℝ
  /-- Reactor fluid heat capacity `C_p` (`kJ / (kg · K)`). -/
  Cp : ℝ
  /-- Coolant heat capacity `C_{pK}` (`kJ / (kg · K)`). -/
  CpK : ℝ
  /-- Jacket heat transfer coefficient `k_w` (`kJ / (h · m² · K)`). -/
  kw : ℝ
  /-- Jacket heat transfer surface area `A_R` (`m²`). -/
  AR : ℝ
  /-- Reactor volume `V_R` (`l` / `m³` in table). -/
  VR : ℝ
  /-- Coolant mass `m_K` (`kg`). -/
  mK : ℝ
  /-- Feed concentration `c_{A0}` (`mol / l`). -/
  cA0 : ℝ
  /-- Feed temperature `\vartheta_0` (`°C`). -/
  theta0 : ℝ

/-- Standard CSTR parameter values from the Section 5.2 parameter table (lines 746--802). -/
def cstrStandardParams (theta0Val : ℝ) : CstrParams :=
  { k01 := 1.287e12
    k02 := 1.287e12
    k03 := 9.043e9
    E1 := 9758.3
    E2 := 9758.3
    E3 := 8560
    dHAB := 4.2
    dHBC := -11.0
    dHAD := -41.85
    rho := 0.9342
    Cp := 3.01
    CpK := 2.0
    kw := 4032
    AR := 0.215
    VR := 10.01
    mK := 5.0
    cA0 := 5.1
    theta0 := theta0Val }

/-- Arrhenius reaction rate constant `k_i(\vartheta) = k_{0i} \exp(-E_i / (\vartheta + 273.15))`
in `\eqref{eq:CSTR_ODE}` (line 741). -/
def cstrArrheniusRate (k0 E temp : ℝ) : ℝ :=
  k0 * Real.exp (-E / (temp + 273.15))

/-- Unforced nonlinear drift vector field `f_{CSTR}(x)` for the 4-state cyclopentenol CSTR ODE
`\eqref{eq:CSTR_ODE}` (`x = [c_A, c_B, \vartheta, \vartheta_K]^T`, lines 734--740). -/
def cstrDrift (p : CstrParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let k1 := cstrArrheniusRate p.k01 p.E1 (x 2)
  let k2 := cstrArrheniusRate p.k02 p.E2 (x 2)
  let k3 := cstrArrheniusRate p.k03 p.E3 (x 2)
  ![-k1 * x 0 - k3 * x 0 ^ 2,
    k1 * x 0 - k2 * x 1,
    p.kw * p.AR / (p.rho * p.Cp * p.VR) * (x 3 - x 2) -
      (k1 * x 0 * p.dHAB + k2 * x 1 * p.dHBC + k3 * x 0 ^ 2 * p.dHAD) / (p.rho * p.Cp),
    p.kw * p.AR / (p.mK * p.CpK) * (x 2 - x 3)]

/-- Control-affine input matrix `g_{CSTR}(x)` for manipulated variables
`u = [\dot{V}/V_R, \dot{Q}_K]^T` in `\eqref{eq:CSTR_ODE}` (lines 734--743). -/
def cstrInputMatrix (p : CstrParams) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    if j.1 = 0 then
      match i with
      | ⟨0, _⟩ => p.cA0 - x 0
      | ⟨1, _⟩ => -x 1
      | ⟨2, _⟩ => p.theta0 - x 2
      | ⟨3, _⟩ => 0
    else
      if i.1 = 3 then 1 / (p.mK * p.CpK) else 0

/-- Additive disturbance injection matrix `D_{CSTR}` injecting `(w_1, w_2)` into `dc_A/dt` and
`d\vartheta_K/dt` (`\eqref{eq:CSTR_ODE}`, lines 734 and 738). -/
def cstrDisturbanceMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.cstrDisturbanceMatrix`. -/
@[simp, grind =]
lemma cstrDisturbanceMatrix_apply (i : Fin 4) (j : Fin 2) :
    cstrDisturbanceMatrix i j =
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0 := rfl

/-- Nominal target steady state `x_r = [1.2345, 0.9, 134.15, 128.97]^T` for Section 5.2 (line 807).
-/
def cstrTargetState : Fin 4 → ℝ := fun i : Fin 4 ↦
  match i with
  | ⟨0, _⟩ => 12345 / 10000
  | ⟨1, _⟩ => 9 / 10
  | ⟨2, _⟩ => 13415 / 100
  | ⟨3, _⟩ => 12897 / 100

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.cstrTargetState`. -/
@[simp, grind =]
lemma cstrTargetState_apply (i : Fin 4) :
    cstrTargetState i =
      match i with
      | ⟨0, _⟩ => 12345 / 10000
      | ⟨1, _⟩ => 9 / 10
      | ⟨2, _⟩ => 13415 / 100
      | ⟨3, _⟩ => 12897 / 100 := rfl

/-- State penalty matrix `Q = Q_f = I_4` for the Section 5.2 CSTR case study (line 807). -/
def cstrQ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun _ : Fin 4 ↦ 1

/-- Input penalty matrix `R = diag(0.1, 0.1)` for the Section 5.2 CSTR case study (line 812). -/
def cstrR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ : Fin 2 ↦ 1 / 10

/-- Polyhedral disturbance support matrix `H_w` encoding
`w_1 ∈ [-0.001, 0.001]` and `w_2 ∈ [-0.1, 0.1]` (Section 5.2, line 805). -/
def cstrHw : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 0 then -1
    else if i.1 = 2 ∧ j.1 = 1 then 1
    else if i.1 = 3 ∧ j.1 = 1 then -1
    else 0

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.cstrHw`. -/
@[simp, grind =]
lemma cstrHw_apply (i : Fin 4) (j : Fin 2) :
    cstrHw i j =
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i.1 = 1 ∧ j.1 = 0 then -1
      else if i.1 = 2 ∧ j.1 = 1 then 1
      else if i.1 = 3 ∧ j.1 = 1 then -1
      else 0 := rfl

/-- Right-hand-side bound vector for `w_1 ∈ [-0.001, 0.001]`, `w_2 ∈ [-0.1, 0.1]` (line 805). -/
def cstrhw : Fin 4 → ℝ := fun i : Fin 4 ↦ if i.1 ≤ 1 then 1 / 1000 else 1 / 10

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.cstrhw`. -/
@[simp, grind =]
lemma cstrhw_apply (i : Fin 4) :
    cstrhw i = if i.1 ≤ 1 then 1 / 1000 else 1 / 10 := rfl

/-- Positive definiteness of the Section 5.2 CSTR state penalty matrix `Q = I_4`. -/
theorem cstrQ_posDef : cstrQ.PosDef := by
  refine posDef_of_diag _ fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Positive definiteness of the Section 5.2 CSTR input penalty matrix `R = diag(0.1, 0.1)`. -/
theorem cstrR_posDef : cstrR.PosDef := by
  refine posDef_of_diag _ fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Exact box characterization `w ∈ disturbanceSupport cstrHw cstrhw ↔
(-0.001 ≤ w 0 ∧ w 0 ≤ 0.001) ∧ (-0.1 ≤ w 1 ∧ w 1 ≤ 0.1)` for Section 5.2 (line 805). -/
theorem mem_cstrDisturbanceSupport_iff (w : Fin 2 → ℝ) :
    w ∈ disturbanceSupport cstrHw cstrhw ↔
      (-(1 / 1000 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 1000) ∧
        (-(1 / 10 : ℝ) ≤ w 1 ∧ w 1 ≤ 1 / 10) := by
  rw [mem_disturbanceSupport_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Matrix.mulVec, dotProduct] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct] <;> linarith

/-- Physical positivity and operating-point sensitivity properties of the Section 5.2 CSTR reactor
model `cstrStandardParams` at `cstrTargetState`. -/
theorem cstrStandardParams_operatingPoint_props :
    let p := cstrStandardParams 130
    0 < p.k01 ∧ 0 < p.k02 ∧ 0 < p.k03 ∧
      0 < p.rho ∧ 0 < p.Cp ∧ 0 < p.CpK ∧ 0 < p.kw ∧
      0 < p.AR ∧ 0 < p.VR ∧ 0 < p.mK ∧ 0 < p.cA0 ∧
      0 < cstrArrheniusRate p.k01 p.E1 (cstrTargetState 2) ∧
      0 < cstrInputMatrix p cstrTargetState 0 0 ∧
      cstrInputMatrix p cstrTargetState 1 0 < 0 ∧
      0 < cstrDrift p cstrTargetState 3 := by
  dsimp only
  refine ⟨by norm_num [cstrStandardParams], by norm_num [cstrStandardParams],
    by norm_num [cstrStandardParams], by norm_num [cstrStandardParams],
    by norm_num [cstrStandardParams], by norm_num [cstrStandardParams],
    by norm_num [cstrStandardParams], by norm_num [cstrStandardParams],
    by norm_num [cstrStandardParams], by norm_num [cstrStandardParams],
    by norm_num [cstrStandardParams], ?_, ?_, ?_, ?_⟩
  · simp only [cstrArrheniusRate, cstrStandardParams]
    positivity
  · simp [cstrInputMatrix, cstrStandardParams]
    norm_num
  · simp [cstrInputMatrix, cstrStandardParams]
  · simp [cstrDrift, cstrStandardParams]
    norm_num

end CaseStudiesAndNonVacuity

end Papers.arxiv_2211_14595
