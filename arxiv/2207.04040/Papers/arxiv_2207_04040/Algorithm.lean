module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Can Gültekin, Frans M. J. Willems,
   Alex Alvarado, "Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding",
   arXiv:2207.04040 (v1), https://arxiv.org/abs/2207.04040, DOI:
   https://doi.org/10.1109/ISIT50566.2022.9834834. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DistributionMatching.Basic
public import Papers.arxiv_2207_04040.LogTables

import Mathlib.Tactic

/-!
# Section III-A, IV-A & IV-B: Log-CCDM Algorithm, Loop Invariant, and Final Index

This module formalizes Algorithm 2 (Log-CCDM matching), the residual loop invariant (Lemma 2,
eq. (19)), and the universal final exponential index identity (eq. (17)) from Gültekin, Willems,
and Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding*
(`arXiv:2207.04040v1`), under standard Lean axioms:

1. **Algorithm 2 (`LogCCDMState`, `logCCDMStep`, `logCCDMState`, `logCCDMSeq`)**: formalizes
   the multiplication-free LUT-based matcher updating `(remZero, remOne, expIdx, residual, base)`
   via `logCCDMCandZero` (`s_n - Lg⁺(n₀) + Lg⁻(N - n)`) and `logCCDMCandOne`
   (`s_n - Lg⁺(n₁) + Lg⁻(N - n)`), with the natural boundary guard selecting symbol `1` (threshold
   `0`) when `remZero = 0`.
2. **Lemma 2 (`logCCDM_step_invariant`, `logCCDMState_invariant`)**: proves that whenever
   `0 ≤ I₀ < F(s₀)`, Algorithm 2 maintains `0 ≤ I_n < F(s_n)` and `I_n + b_n = I₀` at every step
   `n ≤ N` and produces an output in `constCompWords (n₀ + n₁) ![n₀, n₁]`.
3. **Universal final index (eq. (17))**: proves that for every
   `x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]`, the final exponent index equals `s₀ + γ`
   (`logCCDMGamma`), independent of `x`, and `I₀ ∈ [B(x), B(x) + F(s₀ + γ))`.

## Main declarations

* `Papers.«arxiv-2207.04040».LogCCDMState`, `Papers.«arxiv-2207.04040».logCCDMCandZero`,
  `Papers.«arxiv-2207.04040».logCCDMCandOne`, `Papers.«arxiv-2207.04040».logCCDMStep`,
  `Papers.«arxiv-2207.04040».logCCDMState`, `Papers.«arxiv-2207.04040».logCCDMSeq`,
  `Papers.«arxiv-2207.04040».logCCDMWordStep`, `Papers.«arxiv-2207.04040».logCCDMWordTrajectory`,
  `Papers.«arxiv-2207.04040».logCCDMBase`.
* `Papers.«arxiv-2207.04040».logCCDM_step_invariant`,
  `Papers.«arxiv-2207.04040».logCCDMState_invariant`,
  `Papers.«arxiv-2207.04040».logCCDMSeq_mem_constCompWords`.
* `Papers.«arxiv-2207.04040».logCCDMGamma`,
  `Papers.«arxiv-2207.04040».logCCDMWordTrajectory_invariant`,
  `Papers.«arxiv-2207.04040».logCCDMWordTrajectory_final_expIdx`,
  `Papers.«arxiv-2207.04040».logCCDMState_final_expIdx_and_mem_Ico`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section III-A (`\label{ssec:logccdm}`), eq. `\label{eq:logupdate}` and Algorithm 2
    (`\label{alg:ccdmatchinglogtable}`): `LogCCDMState`, `logCCDMCandZero`, `logCCDMCandOne`,
    `logCCDMStep`, `logCCDMState`, `logCCDMSeq`.
  * Section IV-A (lines 723–729), eq. (17): `logCCDMGamma`, `logCCDMWordTrajectory_final_expIdx`,
    `logCCDMState_final_expIdx_and_mem_Ico`.
  * Section IV-B (`\label{ssec:storagearithmetic}`), Lemma 2 (`\label{lem2}`):
    `logCCDM_step_invariant`, `logCCDMState_invariant`.
-/

public section

namespace Papers.arxiv_2207_04040

open InformationTheory

section Algorithm2

/-- State of Algorithm 2 (Log-CCDM matching) at step `n`: remaining symbol counts
`(remZero, remOne)`, exponential LUT index `expIdx`, residual `residual`, and base `base`. -/
@[ext]
structure LogCCDMState where
  /-- Remaining count `n₀` of symbol `0`. -/
  remZero : ℕ
  /-- Remaining count `n₁` of symbol `1`. -/
  remOne : ℕ
  /-- Current exponential LUT index `s_n`. -/
  expIdx : ℤ
  /-- Current residual `I_n`. -/
  residual : ℝ
  /-- Accumulated lower interval endpoint `b_n`. -/
  base : ℝ

/-- Candidate exponential index `s_{n,0} = s_n - Lg⁺(n₀) + Lg⁻(n₀ + n₁)` for emitting `0`. -/
noncomputable def logCCDMCandZero (S M : ℕ) (st : LogCCDMState) : ℤ :=
  st.expIdx - (lgPlus S M st.remZero : ℤ) + (lgMinus S M (st.remZero + st.remOne) : ℤ)

/-- Definitional unfolding of `logCCDMCandZero`. -/
lemma logCCDMCandZero_def (S M : ℕ) (st : LogCCDMState) :
    logCCDMCandZero S M st =
      st.expIdx - (lgPlus S M st.remZero : ℤ) + (lgMinus S M (st.remZero + st.remOne) : ℤ) := by
  rfl

/-- Candidate exponential index `s_{n,1} = s_n - Lg⁺(n₁) + Lg⁻(n₀ + n₁)` for emitting `1`. -/
noncomputable def logCCDMCandOne (S M : ℕ) (st : LogCCDMState) : ℤ :=
  st.expIdx - (lgPlus S M st.remOne : ℤ) + (lgMinus S M (st.remZero + st.remOne) : ℤ)

/-- Definitional unfolding of `logCCDMCandOne`. -/
lemma logCCDMCandOne_def (S M : ℕ) (st : LogCCDMState) :
    logCCDMCandOne S M st =
      st.expIdx - (lgPlus S M st.remOne : ℤ) + (lgMinus S M (st.remZero + st.remOne) : ℤ) := by
  rfl

/-- Single step of Algorithm 2 (Log-CCDM matching) from `st`. When `st.remZero = 0`, the zero-mass
threshold `0` selects symbol `1` without indexing `Lg⁺(0)`; otherwise it compares
`st.residual` against `logExpLUT S M (logCCDMCandZero S M st)`. -/
noncomputable def logCCDMStep (S M : ℕ) (st : LogCCDMState) : LogCCDMState × Fin 2 :=
  let s0 : ℤ := logCCDMCandZero S M st
  let s1 : ℤ := logCCDMCandOne S M st
  if st.remZero = 0 then
    ({ remZero := 0, remOne := st.remOne - 1, expIdx := s1,
       residual := st.residual, base := st.base }, 1)
  else
    let thr : ℝ := logExpLUT S M s0
    if thr ≤ st.residual then
      ({ remZero := st.remZero, remOne := st.remOne - 1, expIdx := s1,
         residual := st.residual - thr, base := st.base + thr }, 1)
    else
      ({ remZero := st.remZero - 1, remOne := st.remOne, expIdx := s0,
         residual := st.residual, base := st.base }, 0)

/-- Definitional unfolding of `logCCDMStep`. -/
lemma logCCDMStep_def (S M : ℕ) (st : LogCCDMState) :
    logCCDMStep S M st =
      let s0 : ℤ := logCCDMCandZero S M st
      let s1 : ℤ := logCCDMCandOne S M st
      if st.remZero = 0 then
        ({ remZero := 0, remOne := st.remOne - 1, expIdx := s1,
           residual := st.residual, base := st.base }, 1)
      else
        let thr : ℝ := logExpLUT S M s0
        if thr ≤ st.residual then
          ({ remZero := st.remZero, remOne := st.remOne - 1, expIdx := s1,
             residual := st.residual - thr, base := st.base + thr }, 1)
        else
          ({ remZero := st.remZero - 1, remOne := st.remOne, expIdx := s0,
             residual := st.residual, base := st.base }, 0) := by
  rfl

/-- State trajectory of Algorithm 2 initialized at `(n₀, n₁, s₀, I₀, 0)`. -/
noncomputable def logCCDMState (S M n₀ n₁ : ℕ) (s₀ : ℤ) (I₀ : ℝ) : ℕ → LogCCDMState
  | 0 => { remZero := n₀, remOne := n₁, expIdx := s₀, residual := I₀, base := 0 }
  | t + 1 => (logCCDMStep S M (logCCDMState S M n₀ n₁ s₀ I₀ t)).1

/-- Initial state of `logCCDMState` at step `0`. -/
@[simp, grind =] lemma logCCDMState_zero (S M n₀ n₁ : ℕ) (s₀ : ℤ) (I₀ : ℝ) :
    logCCDMState S M n₀ n₁ s₀ I₀ 0 =
      { remZero := n₀, remOne := n₁, expIdx := s₀, residual := I₀, base := 0 } := by
  rfl

/-- Step recursion of `logCCDMState`. -/
lemma logCCDMState_succ (S M n₀ n₁ : ℕ) (s₀ : ℤ) (I₀ : ℝ) (t : ℕ) :
    logCCDMState S M n₀ n₁ s₀ I₀ (t + 1) =
      (logCCDMStep S M (logCCDMState S M n₀ n₁ s₀ I₀ t)).1 := by
  rfl

/-- Sequence emitted by Algorithm 2 from initial exponent index `s₀` and residual `I₀`. -/
noncomputable def logCCDMSeq (S M n₀ n₁ : ℕ) (s₀ : ℤ) (I₀ : ℝ) : Fin (n₀ + n₁) → Fin 2 :=
  fun t ↦ (logCCDMStep S M (logCCDMState S M n₀ n₁ s₀ I₀ t.1)).2

/-- Definitional unfolding of `logCCDMSeq`. -/
lemma logCCDMSeq_def (S M n₀ n₁ : ℕ) (s₀ : ℤ) (I₀ : ℝ) :
    logCCDMSeq S M n₀ n₁ s₀ I₀ =
      fun t ↦ (logCCDMStep S M (logCCDMState S M n₀ n₁ s₀ I₀ t.1)).2 := by
  rfl

/-- Single word-driven state update along an emitted symbol `b : Fin 2` (updating remaining
counts, exponent index, and base identically to `logCCDMStep`). -/
noncomputable def logCCDMWordStep (S M : ℕ) (st : LogCCDMState) (b : Fin 2) : LogCCDMState :=
  let s0 : ℤ := logCCDMCandZero S M st
  let s1 : ℤ := logCCDMCandOne S M st
  if b = 1 then
    let thr : ℝ := if st.remZero = 0 then 0 else logExpLUT S M s0
    { remZero := st.remZero, remOne := st.remOne - 1, expIdx := s1,
      residual := st.residual, base := st.base + thr }
  else
    { remZero := st.remZero - 1, remOne := st.remOne, expIdx := s0,
      residual := st.residual, base := st.base }

/-- Definitional unfolding of `logCCDMWordStep`. -/
lemma logCCDMWordStep_def (S M : ℕ) (st : LogCCDMState) (b : Fin 2) :
    logCCDMWordStep S M st b =
      let s0 : ℤ := logCCDMCandZero S M st
      let s1 : ℤ := logCCDMCandOne S M st
      if b = 1 then
        let thr : ℝ := if st.remZero = 0 then 0 else logExpLUT S M s0
        { remZero := st.remZero, remOne := st.remOne - 1, expIdx := s1,
          residual := st.residual, base := st.base + thr }
      else
        { remZero := st.remZero - 1, remOne := st.remOne, expIdx := s0,
          residual := st.residual, base := st.base } := by
  rfl

/-- Trajectory driven by a word `x : Fin N → Fin 2` from initial `(n₀, n₁, s₀)`. -/
noncomputable def logCCDMWordTrajectory (S M n₀ n₁ : ℕ) (s₀ : ℤ)
    (x : Fin (n₀ + n₁) → Fin 2) : ℕ → LogCCDMState
  | 0 => { remZero := n₀, remOne := n₁, expIdx := s₀, residual := 0, base := 0 }
  | t + 1 =>
      if ht : t < n₀ + n₁ then
        logCCDMWordStep S M (logCCDMWordTrajectory S M n₀ n₁ s₀ x t) (x ⟨t, ht⟩)
      else
        logCCDMWordTrajectory S M n₀ n₁ s₀ x t

/-- Initial state of `logCCDMWordTrajectory`. -/
@[simp, grind =] lemma logCCDMWordTrajectory_zero (S M n₀ n₁ : ℕ) (s₀ : ℤ)
    (x : Fin (n₀ + n₁) → Fin 2) :
    logCCDMWordTrajectory S M n₀ n₁ s₀ x 0 =
      { remZero := n₀, remOne := n₁, expIdx := s₀, residual := 0, base := 0 } := by
  rfl

/-- Recursive step of `logCCDMWordTrajectory` for `t < n₀ + n₁`. -/
lemma logCCDMWordTrajectory_succ (S M n₀ n₁ : ℕ) (s₀ : ℤ) (x : Fin (n₀ + n₁) → Fin 2)
    {t : ℕ} (ht : t < n₀ + n₁) :
    logCCDMWordTrajectory S M n₀ n₁ s₀ x (t + 1) =
      logCCDMWordStep S M (logCCDMWordTrajectory S M n₀ n₁ s₀ x t) (x ⟨t, ht⟩) := by
  change (if ht : t < n₀ + n₁ then _ else _) = _
  split_ifs
  rfl

/-- Accumulated lower endpoint `B(x)` of a sequence `x : Fin (n₀ + n₁) → Fin 2` in Log-CCDM. -/
noncomputable def logCCDMBase (S M n₀ n₁ : ℕ) (s₀ : ℤ) (x : Fin (n₀ + n₁) → Fin 2) : ℝ :=
  (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).base

/-- Definitional unfolding of `logCCDMBase`. -/
lemma logCCDMBase_def (S M n₀ n₁ : ℕ) (s₀ : ℤ) (x : Fin (n₀ + n₁) → Fin 2) :
    logCCDMBase S M n₀ n₁ s₀ x =
      (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).base := by
  rfl

end Algorithm2

section InvariantsAndLemma2

private lemma fin_two_eq (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma logCCDMStep_fst_eq_wordStep (S M : ℕ) (st wt : LogCCDMState)
    (hwz : st.remZero = wt.remZero) (hwo : st.remOne = wt.remOne)
    (hwe : st.expIdx = wt.expIdx) (hwb : st.base = wt.base) :
    let res := logCCDMStep S M st
    let wt' := logCCDMWordStep S M wt res.2
    res.1.remZero = wt'.remZero ∧ res.1.remOne = wt'.remOne ∧
    res.1.expIdx = wt'.expIdx ∧ res.1.base = wt'.base := by
  have hcand0 : logCCDMCandZero S M st = logCCDMCandZero S M wt := by
    rw [logCCDMCandZero_def, logCCDMCandZero_def, hwz, hwo, hwe]
  have hcand1 : logCCDMCandOne S M st = logCCDMCandOne S M wt := by
    rw [logCCDMCandOne_def, logCCDMCandOne_def, hwz, hwo, hwe]
  by_cases hz : st.remZero = 0
  · have hwz0 : wt.remZero = 0 := hwz ▸ hz
    dsimp only
    rw [logCCDMStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h), logCCDMWordStep_def]
    simp only [hwz0, ↓reduceIte, hcand1, hwo, hwb, add_zero, and_self]
  · have hwz0 : wt.remZero ≠ 0 := fun h ↦ hz (hwz.trans h)
    by_cases hbranch : logExpLUT S M (logCCDMCandZero S M st) ≤ st.residual
    · dsimp only
      rw [logCCDMStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
        ite_eq_left_iff.mpr (fun h ↦ absurd hbranch h), logCCDMWordStep_def]
      simp only [hwz0, ↓reduceIte, hcand0, hcand1, hwz, hwo, hwb, and_self]
    · dsimp only
      rw [logCCDMStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbranch), logCCDMWordStep_def]
      simp only [Fin.zero_ne_one, ↓reduceIte, hcand0, hwz, hwo, hwb, and_self]

/-- One-step invariant of Algorithm 2 (Lemma 2, eq. (19)): if `1 ≤ st.remZero + st.remOne`,
`0 ≤ st.residual`, and `st.residual < logExpLUT S M st.expIdx`, then `logCCDMStep S M st`
decrements the active symbol count and preserves `0 ≤ residual < logExpLUT S M expIdx` as well as
`residual + base`. -/
theorem logCCDM_step_invariant (S M : ℕ) (st : LogCCDMState)
    (hrem : 1 ≤ st.remZero + st.remOne) (hI0 : 0 ≤ st.residual)
    (hIF : st.residual < logExpLUT S M st.expIdx) :
    let res := logCCDMStep S M st
    res.1.remZero + res.1.remOne = st.remZero + st.remOne - 1 ∧
    res.1.remZero + (if res.2 = 0 then 1 else 0) = st.remZero ∧
    res.1.remOne + (if res.2 = 1 then 1 else 0) = st.remOne ∧
    0 ≤ res.1.residual ∧ res.1.residual < logExpLUT S M res.1.expIdx ∧
    res.1.residual + res.1.base = st.residual + st.base ∧
    (res.2 = 1 → 1 ≤ st.remOne) ∧ (res.2 = 0 → 1 ≤ st.remZero) := by
  by_cases hz : st.remZero = 0
  · have hrem1 : 1 ≤ st.remOne := by omega
    rw [logCCDMStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    dsimp only
    have hcand : logCCDMCandOne S M st ≤ st.expIdx := by
      rw [logCCDMCandOne_def, hz, zero_add]
      have hle := lgMinus_le_lgPlus S M st.remOne
      omega
    have hF_le : logExpLUT S M st.expIdx ≤ logExpLUT S M (logCCDMCandOne S M st) :=
      logExpLUT_antitone S M hcand
    refine ⟨by omega, by simp [hz], by simp; omega, hI0, hIF.trans_le hF_le, rfl,
      fun _ ↦ hrem1, fun h ↦ absurd h (by decide)⟩
  · have hz_pos : 1 ≤ st.remZero := Nat.pos_of_ne_zero hz
    set s0 := logCCDMCandZero S M st
    set s1 := logCCDMCandOne S M st
    set thr : ℝ := logExpLUT S M s0
    by_cases hbranch : thr ≤ st.residual
    · have hrem1_pos : 1 ≤ st.remOne := by
        by_contra hnone
        have h1 : st.remOne = 0 := by omega
        have hcand : s0 ≤ st.expIdx := by
          dsimp only [s0]
          rw [logCCDMCandZero_def, h1, add_zero]
          have hle := lgMinus_le_lgPlus S M st.remZero
          omega
        have hF_le : logExpLUT S M st.expIdx ≤ thr := logExpLUT_antitone S M hcand
        linarith
      have hrep := logRepresentability_lemma S M hz_pos hrem1_pos st.expIdx
      have hsum_F : logExpLUT S M st.expIdx ≤ logExpLUT S M s1 + thr := by
        simpa only [s0, s1, thr, logCCDMCandZero_def, logCCDMCandOne_def] using hrep.2.2
      rw [logCCDMStep_def]
      simp only [hz, ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbranch h)]
      dsimp only
      refine ⟨by omega, by simp, by simp; omega, by linarith, by linarith, by ring,
        fun _ ↦ hrem1_pos, fun h ↦ absurd h (by decide)⟩
    · push Not at hbranch
      rw [logCCDMStep_def]
      simp only [hz, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hbranch))]
      dsimp only
      refine ⟨by omega, by simp; omega, by simp, hI0, hbranch, rfl,
        fun h ↦ absurd h (by decide), fun _ ↦ hz_pos⟩

/-- Full loop invariant of Algorithm 2 (Lemma 2, eq. (19)): for `0 ≤ I₀ < logExpLUT S M s₀`,
for every `t ≤ n₀ + n₁`, the state preserves remaining counts, `0 ≤ residual < logExpLUT S M
expIdx`, `residual + base = I₀`, and matches `logCCDMWordTrajectory` driven by the emitted word. -/
theorem logCCDMState_invariant (S M n₀ n₁ : ℕ) (s₀ : ℤ) {I₀ : ℝ}
    (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀) :
    let x := logCCDMSeq S M n₀ n₁ s₀ I₀
    ∀ t : ℕ, t ≤ n₀ + n₁ →
      let st := logCCDMState S M n₀ n₁ s₀ I₀ t
      let wt := logCCDMWordTrajectory S M n₀ n₁ s₀ x t
      st.remZero + st.remOne = n₀ + n₁ - t ∧
      (Finset.univ.filter fun j : Fin t ↦
        if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 0 else False).card + st.remZero = n₀ ∧
      (Finset.univ.filter fun j : Fin t ↦
        if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 1 else False).card + st.remOne = n₁ ∧
      0 ≤ st.residual ∧ st.residual < logExpLUT S M st.expIdx ∧
      st.residual + st.base = I₀ ∧
      st.remZero = wt.remZero ∧ st.remOne = wt.remOne ∧
      st.expIdx = wt.expIdx ∧ st.base = wt.base := by
  intro x t ht
  induction t with
  | zero =>
    simp only [logCCDMState_zero, logCCDMWordTrajectory_zero, Nat.sub_zero,
      Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero,
      hI0_nonneg, hI0_lt, and_self]
  | succ t ih =>
    have ht_lt : t < n₀ + n₁ := by omega
    obtain ⟨ih_sum, ih_c0, ih_c1, ih_I0, ih_IF, ih_Ib, ih_wz, ih_wo, ih_we, ih_wb⟩ :=
      ih (by omega)
    set st := logCCDMState S M n₀ n₁ s₀ I₀ t
    have hstep := logCCDM_step_invariant S M st (by omega) ih_I0 ih_IF
    dsimp only at hstep
    obtain ⟨hs_sum, hs_c0, hs_c1, hs_I0, hs_IF, hs_Ib, _, _⟩ := hstep
    have hx_t : x ⟨t, ht_lt⟩ = (logCCDMStep S M st).2 := rfl
    set b_emit : Fin 2 := (logCCDMStep S M st).2
    have hcard_split (b : Fin 2) :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = b else False).card =
        (Finset.univ.filter fun j : Fin t ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = b else False).card +
          (if b_emit = b then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      simp only [Fin.val_castSucc, Fin.val_last, ht_lt, ↓reduceDIte, hx_t]
    have hc0_succ :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 0 else False).card +
          (logCCDMState S M n₀ n₁ s₀ I₀ (t + 1)).remZero = n₀ := by
      rw [hcard_split 0, logCCDMState_succ]
      change _ + (if b_emit = 0 then 1 else 0) + (logCCDMStep S M st).1.remZero = n₀
      omega
    have hc1_succ :
        (Finset.univ.filter fun j : Fin (t + 1) ↦
          if h : j.1 < n₀ + n₁ then x ⟨j.1, h⟩ = 1 else False).card +
          (logCCDMState S M n₀ n₁ s₀ I₀ (t + 1)).remOne = n₁ := by
      rw [hcard_split 1, logCCDMState_succ]
      change _ + (if b_emit = 1 then 1 else 0) + (logCCDMStep S M st).1.remOne = n₁
      omega
    have hsum_succ : (logCCDMState S M n₀ n₁ s₀ I₀ (t + 1)).remZero +
        (logCCDMState S M n₀ n₁ s₀ I₀ (t + 1)).remOne = n₀ + n₁ - (t + 1) := by
      rw [logCCDMState_succ]
      change (logCCDMStep S M st).1.remZero + (logCCDMStep S M st).1.remOne = n₀ + n₁ - (t + 1)
      omega
    set wt := logCCDMWordTrajectory S M n₀ n₁ s₀ x t
    have hw_match := logCCDMStep_fst_eq_wordStep S M st wt ih_wz ih_wo ih_we ih_wb
    dsimp only at hw_match
    have hx_emit : (logCCDMStep S M st).2 = x ⟨t, ht_lt⟩ := rfl
    rw [← logCCDMState_succ S M n₀ n₁ s₀ I₀ t, hx_emit,
      ← logCCDMWordTrajectory_succ S M n₀ n₁ s₀ x ht_lt] at hw_match
    exact ⟨hsum_succ, hc0_succ, hc1_succ, hs_I0, hs_IF, hs_Ib.trans ih_Ib,
      hw_match.1, hw_match.2.1, hw_match.2.2.1, hw_match.2.2.2⟩

/-- For any `0 ≤ I₀ < logExpLUT S M s₀`, `logCCDMSeq S M n₀ n₁ s₀ I₀` belongs to the binary
constant-composition space `constCompWords (n₀ + n₁) ![n₀, n₁]`. -/
theorem logCCDMSeq_mem_constCompWords (S M n₀ n₁ : ℕ) (s₀ : ℤ) {I₀ : ℝ}
    (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀) :
    logCCDMSeq S M n₀ n₁ s₀ I₀ ∈ constCompWords (n₀ + n₁) ![n₀, n₁] := by
  obtain ⟨hsum, hc0, hc1, _, _, _, _, _, _, _⟩ :=
    logCCDMState_invariant S M n₀ n₁ s₀ hI0_nonneg hI0_lt (n₀ + n₁) le_rfl
  rw [mem_constCompWords]
  intro a
  fin_cases a
  · have h0 : (logCCDMState S M n₀ n₁ s₀ I₀ (n₀ + n₁)).remZero = 0 := by omega
    rw [h0, add_zero] at hc0
    change (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ logCCDMSeq S M n₀ n₁ s₀ I₀ i = 0).card =
      n₀
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using hc0
  · have h1 : (logCCDMState S M n₀ n₁ s₀ I₀ (n₀ + n₁)).remOne = 0 := by omega
    rw [h1, add_zero] at hc1
    change (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ logCCDMSeq S M n₀ n₁ s₀ I₀ i = 1).card =
      n₁
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using hc1

end InvariantsAndLemma2

section FinalIndexAndInputLength

/-- Universal Log-CCDM index offset `γ` (eq. (17)):
`∑_{i=1}^{n₀+n₁} Lg⁻(i) - ∑_{j=1}^{n₀} Lg⁺(j) - ∑_{t=1}^{n₁} Lg⁺(t)`. -/
noncomputable def logCCDMGamma (S M n₀ n₁ : ℕ) : ℤ :=
  (∑ i ∈ Finset.Icc 1 (n₀ + n₁), (lgMinus S M i : ℤ)) -
    (∑ j ∈ Finset.Icc 1 n₀, (lgPlus S M j : ℤ)) -
    (∑ t ∈ Finset.Icc 1 n₁, (lgPlus S M t : ℤ))

/-- Definitional unfolding of `logCCDMGamma`. -/
lemma logCCDMGamma_def (S M n₀ n₁ : ℕ) :
    logCCDMGamma S M n₀ n₁ =
      (∑ i ∈ Finset.Icc 1 (n₀ + n₁), (lgMinus S M i : ℤ)) -
        (∑ j ∈ Finset.Icc 1 n₀, (lgPlus S M j : ℤ)) -
        (∑ t ∈ Finset.Icc 1 n₁, (lgPlus S M t : ℤ)) := by
  rfl

private lemma finset_Icc_insert_left {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_insert_left {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc a b, f i = f a + ∑ i ∈ Finset.Icc (a + 1) b, f i := by
  rw [finset_Icc_insert_left hab, Finset.sum_insert (by simp)]

/-- Trajectory invariant for `logCCDMWordTrajectory` along any `x ∈ constCompWords (n₀ + n₁)
![n₀, n₁]`: tracks remaining symbol counts and exact exponential LUT index offsets at step `t`. -/
lemma logCCDMWordTrajectory_invariant (S M n₀ n₁ : ℕ) (s₀ : ℤ)
    {x : Fin (n₀ + n₁) → Fin 2} (hx : x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]) :
    ∀ t : ℕ, t ≤ n₀ + n₁ →
      let wt := logCCDMWordTrajectory S M n₀ n₁ s₀ x t
      wt.remZero = (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 0).card ∧
      wt.remOne = (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 1).card ∧
      wt.expIdx = s₀ +
        (∑ i ∈ Finset.Icc (n₀ + n₁ - t + 1) (n₀ + n₁), (lgMinus S M i : ℤ)) -
        (∑ j ∈ Finset.Icc (wt.remZero + 1) n₀, (lgPlus S M j : ℤ)) -
        (∑ u ∈ Finset.Icc (wt.remOne + 1) n₁, (lgPlus S M u : ℤ)) := by
  intro t ht
  rw [mem_constCompWords] at hx
  have hcard0 : (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ x j = 0).card = n₀ := by
    simpa only [Matrix.cons_val_zero] using hx 0
  have hcard1 : (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ x j = 1).card = n₁ := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using hx 1
  induction t with
  | zero =>
    have hremZ : (logCCDMWordTrajectory S M n₀ n₁ s₀ x 0).remZero = n₀ := rfl
    have hremO : (logCCDMWordTrajectory S M n₀ n₁ s₀ x 0).remOne = n₁ := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [hremZ, Nat.zero_le, true_and]; exact hcard0.symm
    · simp only [hremO, Nat.zero_le, true_and]; exact hcard1.symm
    · simp only [logCCDMWordTrajectory_zero, Nat.sub_zero,
        Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _), Finset.sum_empty, add_zero, sub_zero]
  | succ t ih =>
    have ht_lt : t < n₀ + n₁ := by omega
    obtain ⟨ih_z, ih_o, ih_e⟩ := ih (by omega)
    set wt := logCCDMWordTrajectory S M n₀ n₁ s₀ x t
    have hz_le : wt.remZero ≤ n₀ := by
      rw [ih_z]
      calc (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 0).card
          ≤ (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ x j = 0).card :=
            Finset.card_le_card fun j hj ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        _ = n₀ := hcard0
    have ho_le : wt.remOne ≤ n₁ := by
      rw [ih_o]
      calc (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 1).card
          ≤ (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ x j = 1).card :=
            Finset.card_le_card fun j hj ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        _ = n₁ := hcard1
    have hsplit (b : Fin 2) :
        (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = b).card =
        (if x ⟨t, ht_lt⟩ = b then 1 else 0) +
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = b).card := by
      have hpart : (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = b) =
          (if x ⟨t, ht_lt⟩ = b then {⟨t, ht_lt⟩} else ∅) ∪
            (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = b) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxt
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨htj, hxj⟩
            rcases Nat.eq_or_lt_of_le htj with hjt | hlt
            · exact Or.inl (Fin.ext hjt.symm)
            · exact Or.inr ⟨hlt, hxj⟩
          · rintro (rfl | ⟨htj, hxj⟩)
            · exact ⟨le_rfl, hxt⟩
            · exact ⟨by omega, hxj⟩
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨htj, hxj⟩
            refine ⟨?_, hxj⟩
            by_contra hlt
            have hjt : j.1 = t := by omega
            have heq : j = ⟨t, ht_lt⟩ := Fin.ext hjt
            exact hxt (heq ▸ hxj)
          · rintro ⟨htj, hxj⟩
            exact ⟨by omega, hxj⟩
      have hdisj : Disjoint (if x ⟨t, ht_lt⟩ = b then ({⟨t, ht_lt⟩} : Finset _) else ∅)
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = b) := by
        split_ifs
        · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          rintro ⟨_, h1, _⟩
          change t + 1 ≤ t at h1
          omega
        · exact Finset.disjoint_empty_left _
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hsum_rem : wt.remZero + wt.remOne = n₀ + n₁ - t := by
      rw [ih_z, ih_o]
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 0)
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 1) := by
        rw [Finset.disjoint_left]
        intro j h0 h1
        have heq0 := (Finset.mem_filter.mp h0).2.2
        have heq1 := (Finset.mem_filter.mp h1).2.2
        rw [heq0] at heq1
        exact absurd heq1 (by decide)
      have hunion :
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 0) ∪
            (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 1) =
          Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases fin_two_eq (x j) with h | h <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hbij : (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t ≤ j.1).card =
          (Finset.univ : Finset (Fin (n₀ + n₁ - t))).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.1 - t, by have := j.isLt; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have hj1 := (Finset.mem_filter.mp hj₁).2
          have hj2 := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.1 - t = j₂.1 - t := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro m _
          have hm := m.isLt
          exact ⟨⟨t + m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Fin.ext (by simp)⟩
      rw [hbij, Finset.card_fin]
    have hIcc_step : n₀ + n₁ - (t + 1) + 1 ≤ n₀ + n₁ := by omega
    have hIcc_minus :
        ∑ i ∈ Finset.Icc (n₀ + n₁ - (t + 1) + 1) (n₀ + n₁), (lgMinus S M i : ℤ) =
        (lgMinus S M (n₀ + n₁ - t) : ℤ) +
          ∑ i ∈ Finset.Icc (n₀ + n₁ - t + 1) (n₀ + n₁), (lgMinus S M i : ℤ) := by
      have h1 : n₀ + n₁ - (t + 1) + 1 = n₀ + n₁ - t := by omega
      rw [h1, sum_Icc_insert_left (by omega)]
    rw [logCCDMWordTrajectory_succ S M n₀ n₁ s₀ x ht_lt, logCCDMWordStep_def]
    rcases fin_two_eq (x ⟨t, ht_lt⟩) with hx0 | hx1
    · have hz' : (logCCDMWordTrajectory S M n₀ n₁ s₀ x (t + 1)).remZero = wt.remZero - 1 := by
        rw [logCCDMWordTrajectory_succ S M n₀ n₁ s₀ x ht_lt, logCCDMWordStep_def, hx0]
        rfl
      have h0_pos : 1 ≤ wt.remZero := by
        rw [ih_z, hsplit 0, hx0]; simp
      have hz_succ : wt.remZero - 1 =
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = 0).card := by
        have h := hsplit 0; rw [hx0, ← ih_z] at h; simp only [↓reduceIte] at h; omega
      have ho_succ : wt.remOne =
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = 1).card := by
        have h := hsplit 1; rw [hx0, ← ih_o] at h
        simp only [Fin.zero_ne_one, ↓reduceIte, zero_add] at h; exact h
      have hIcc_plus0 :
          ∑ j ∈ Finset.Icc (wt.remZero - 1 + 1) n₀, (lgPlus S M j : ℤ) =
          (lgPlus S M wt.remZero : ℤ) +
            ∑ j ∈ Finset.Icc (wt.remZero + 1) n₀, (lgPlus S M j : ℤ) := by
        have h1 : wt.remZero - 1 + 1 = wt.remZero := by omega
        rw [h1, sum_Icc_insert_left hz_le]
      simp only [hx0, Fin.zero_ne_one, ↓reduceIte]
      refine ⟨hz_succ, ho_succ, ?_⟩
      change logCCDMCandZero S M wt = _
      rw [logCCDMCandZero_def, hsum_rem, hIcc_minus, hIcc_plus0, ih_e]
      ring
    · have h1_pos : 1 ≤ wt.remOne := by
        rw [ih_o, hsplit 1, hx1]; simp
      have hz_succ : wt.remZero =
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = 0).card := by
        have h := hsplit 0; rw [hx1, ← ih_z] at h
        simp only [Fin.zero_ne_one.symm, ↓reduceIte, zero_add] at h; exact h
      have ho_succ : wt.remOne - 1 =
          (Finset.univ.filter fun j : Fin (n₀ + n₁) ↦ t + 1 ≤ j.1 ∧ x j = 1).card := by
        have h := hsplit 1; rw [hx1, ← ih_o] at h; simp only [↓reduceIte] at h; omega
      have hIcc_plus1 :
          ∑ u ∈ Finset.Icc (wt.remOne - 1 + 1) n₁, (lgPlus S M u : ℤ) =
          (lgPlus S M wt.remOne : ℤ) +
            ∑ u ∈ Finset.Icc (wt.remOne + 1) n₁, (lgPlus S M u : ℤ) := by
        have h1 : wt.remOne - 1 + 1 = wt.remOne := by omega
        rw [h1, sum_Icc_insert_left ho_le]
      simp only [hx1, ↓reduceIte]
      refine ⟨hz_succ, ho_succ, ?_⟩
      change logCCDMCandOne S M wt = _
      rw [logCCDMCandOne_def, hsum_rem, hIcc_minus, hIcc_plus1, ih_e]
      ring

/-- Equation (17): for every constant-composition sequence `x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]`,
the final exponential LUT index of Log-CCDM equals `s₀ + logCCDMGamma S M n₀ n₁`, independently
of `x`. -/
theorem logCCDMWordTrajectory_final_expIdx (S M n₀ n₁ : ℕ) (s₀ : ℤ)
    {x : Fin (n₀ + n₁) → Fin 2} (hx : x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]) :
    (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).expIdx = s₀ + logCCDMGamma S M n₀ n₁ := by
  obtain ⟨hz, ho, he⟩ := logCCDMWordTrajectory_invariant S M n₀ n₁ s₀ hx (n₀ + n₁) le_rfl
  have hz0 : (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).remZero = 0 := by
    rw [hz, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := j.isLt; omega
  have ho0 : (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).remOne = 0 := by
    rw [ho, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := j.isLt; omega
  rw [he, hz0, ho0, Nat.sub_self, zero_add, logCCDMGamma_def]
  ring

/-- For every `0 ≤ I₀ < logExpLUT S M s₀`, the final exponential LUT index of Algorithm 2 equals
`s₀ + logCCDMGamma S M n₀ n₁` and `I₀` lies in `[B(x), B(x) + F(s₀ + γ))`. -/
theorem logCCDMState_final_expIdx_and_mem_Ico (S M n₀ n₁ : ℕ) (s₀ : ℤ) {I₀ : ℝ}
    (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀) :
    let x := logCCDMSeq S M n₀ n₁ s₀ I₀
    (logCCDMState S M n₀ n₁ s₀ I₀ (n₀ + n₁)).expIdx = s₀ + logCCDMGamma S M n₀ n₁ ∧
    I₀ ∈ Set.Ico (logCCDMBase S M n₀ n₁ s₀ x)
      (logCCDMBase S M n₀ n₁ s₀ x + logExpLUT S M (s₀ + logCCDMGamma S M n₀ n₁)) := by
  intro x
  have hx_mem := logCCDMSeq_mem_constCompWords S M n₀ n₁ s₀ hI0_nonneg hI0_lt
  obtain ⟨_, _, _, hres0, hresF, hsum, _, _, he, hb⟩ :=
    logCCDMState_invariant S M n₀ n₁ s₀ hI0_nonneg hI0_lt (n₀ + n₁) le_rfl
  have hexp := logCCDMWordTrajectory_final_expIdx S M n₀ n₁ s₀ hx_mem
  have hfinal : (logCCDMState S M n₀ n₁ s₀ I₀ (n₀ + n₁)).expIdx = s₀ + logCCDMGamma S M n₀ n₁ :=
    he.trans hexp
  refine ⟨hfinal, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · rw [logCCDMBase_def, ← hb]; linarith
  · rw [logCCDMBase_def, ← hb, ← hfinal]; linarith

end FinalIndexAndInputLength

end Papers.arxiv_2207_04040
