module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryCapacity
public import Papers.arxiv_2202_11682.RenewalAoI

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import PaperLib.InformationTheory.Entropy.Typicality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Infinite-Battery Age-Constrained Channel Coding (Theorem 1)

Formalization of the operational coding model, finite-block empirical-hazard converse, and
save-and-transmit direct coding theorem for the infinite-battery ($B_{\max} = \infty$) noiseless
binary energy harvesting channel in Section III-A (Theorem 1, Eq. (9)) of Omur Ozel, Aylin Yener,
and Sennur Ulukus, *"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`).

## Main declarations

- `InfBatteryBlockCode`, `noiselessBinaryChannel`, `codeInputSeq`, `IsInfBatteryCausalCode`,
  `isInfBatteryCausalCode_iff_isInfiniteBatteryCausal`.
- `blockUpdateCount`, `blockPeakAoI`, `blockPrevAge`, `blockAvgAoI`,
  `blockAvgAoI_eq_sum_sq_div_of_last_true`, `codePeakAoI`, `codeAvgAoI`.
- `IsInfBatteryRateAchievable`, `IsInfBatteryAmpAchievable`, `IsInfBatteryMaskAchievable`,
  and diagonalization lemmas `isInfBatteryRateAchievable_of_eps`,
  `isInfBatteryAmpAchievable_of_eps`, `isInfBatteryMaskAchievable_of_eps`.
- `exists_interUpdatePMF_of_infBatteryCausalCode`,
  `rate_le_ageConstrainedCapacity_of_isInfBatteryRateAchievable`.
- `causalClip`, `exists_saveAndTransmit_codebook_of_finiteSupport`,
  `isInfBatteryRateAchievable_iff` (Theorem 1, Eq. (9)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_11682

open InterUpdatePMF

/-! ### 1. Operational Block Codes, Energy Causality, and Block AoI -/

section OperationalDefinitions

/-- Operational causal-state block code for the binary energy harvesting channel
($S = X = Y = \mathrm{Bool}$). -/
abbrev InfBatteryBlockCode (N M K : ℕ) :=
  InformationTheory.CausalStateBlockCode Bool Bool Bool N M K

/-- Noiseless binary channel $Y = X$ independent of the energy arrival state $E$. -/
def noiselessBinaryChannel : Bool → Bool → PMF Bool :=
  fun x _ ↦ PMF.pure x

/-- Definitional unfolding of `noiselessBinaryChannel`. -/
lemma noiselessBinaryChannel_def :
    noiselessBinaryChannel = fun x _ ↦ PMF.pure x := by rfl

/-- Pointwise evaluation of `noiselessBinaryChannel`. -/
@[simp, grind =] lemma noiselessBinaryChannel_apply (x s : Bool) :
    noiselessBinaryChannel x s = PMF.pure x := by rfl

/-- Channel input sequence $X^N$ produced by `C` on message `m`, private randomness `k`, and
energy arrival sequence `e`. -/
def codeInputSeq {N M K : ℕ} (C : InfBatteryBlockCode N M K) (m : Fin M) (k : Fin K)
    (e : Fin N → Bool) (t : Fin N) : Bool :=
  C.encoder t m k (InformationTheory.statePrefix t e)

/-- Definitional unfolding of `codeInputSeq`. -/
lemma codeInputSeq_def {N M K : ℕ} (C : InfBatteryBlockCode N M K) (m : Fin M) (k : Fin K)
    (e : Fin N → Bool) :
    codeInputSeq C m k e = fun t ↦ C.encoder t m k (InformationTheory.statePrefix t e) := by rfl

/-- Pointwise evaluation of `codeInputSeq`. -/
@[simp, grind =] lemma codeInputSeq_apply {N M K : ℕ} (C : InfBatteryBlockCode N M K) (m : Fin M)
    (k : Fin K) (e : Fin N → Bool) (t : Fin N) :
    codeInputSeq C m k e t = C.encoder t m k (InformationTheory.statePrefix t e) := by rfl

/-- Operational infinite-battery energy causality for a block code with initial battery `B₀`:
for every message `m`, private randomness `k`, energy sequence `e`, and slot `t`,
$\sum_{j \le t} X_j \le B_0 + \sum_{j \le t} E_j$. -/
def IsInfBatteryCausalCode (B₀ : ℕ) {N M K : ℕ} (C : InfBatteryBlockCode N M K) : Prop :=
  ∀ (m : Fin M) (k : Fin K) (e : Fin N → Bool) (t : Fin N),
    (∑ j : Fin N with j ≤ t, if codeInputSeq C m k e j then 1 else 0) ≤
      B₀ + ∑ j : Fin N with j ≤ t, if e j then 1 else 0

/-- Definitional unfolding of `IsInfBatteryCausalCode`. -/
lemma isInfBatteryCausalCode_def (B₀ : ℕ) {N M K : ℕ} (C : InfBatteryBlockCode N M K) :
    IsInfBatteryCausalCode B₀ C =
      ∀ (m : Fin M) (k : Fin K) (e : Fin N → Bool) (t : Fin N),
        (∑ j : Fin N with j ≤ t, if codeInputSeq C m k e j then 1 else 0) ≤
          B₀ + ∑ j : Fin N with j ≤ t, if e j then 1 else 0 := by rfl

/-- Equivalence characterization of `IsInfBatteryCausalCode`. -/
@[simp, grind =] theorem isInfBatteryCausalCode_iff {B₀ N M K : ℕ}
    {C : InfBatteryBlockCode N M K} :
    IsInfBatteryCausalCode B₀ C ↔
      ∀ (m : Fin M) (k : Fin K) (e : Fin N → Bool) (t : Fin N),
        (∑ j : Fin N with j ≤ t, if codeInputSeq C m k e j then 1 else 0) ≤
          B₀ + ∑ j : Fin N with j ≤ t, if e j then 1 else 0 := by rfl

/-- Zero-padded extension of a finite Boolean block to an infinite `{0, 1}`-valued sequence. -/
def extBoolBlock {N : ℕ} (x : Fin N → Bool) (t : ℕ) : ℕ :=
  if h : t < N then (if x ⟨t, h⟩ then 1 else 0) else 0

/-- Definitional unfolding of `extBoolBlock`. -/
lemma extBoolBlock_def {N : ℕ} (x : Fin N → Bool) :
    extBoolBlock x = fun t ↦ if h : t < N then (if x ⟨t, h⟩ then 1 else 0) else 0 := by rfl

/-- Pointwise evaluation of `extBoolBlock`. -/
@[simp, grind =] lemma extBoolBlock_apply {N : ℕ} (x : Fin N → Bool) (t : ℕ) :
    extBoolBlock x t = if h : t < N then (if x ⟨t, h⟩ then 1 else 0) else 0 := by rfl

private lemma sum_range_extBoolBlock_eq_filter {N : ℕ} (x : Fin N → Bool) (t : Fin N) :
    ∑ i ∈ Finset.range (t.1 + 1), extBoolBlock x i =
      ∑ j : Fin N with j ≤ t, if x j then 1 else 0 := by
  symm
  refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_) (fun j _ ↦ by simp [extBoolBlock_apply, j.2])
  have hit : i ≤ t.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ⟨⟨i, lt_of_le_of_lt hit t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, rfl⟩

/-- Exact equivalence between block-code causality `IsInfBatteryCausalCode B₀ C` and the
slot-by-slot battery dynamics `IsInfiniteBatteryCausal B₀` from `Model.lean`. -/
theorem isInfBatteryCausalCode_iff_isInfiniteBatteryCausal {B₀ N M K : ℕ}
    {C : InfBatteryBlockCode N M K} :
    IsInfBatteryCausalCode B₀ C ↔
      ∀ (m : Fin M) (k : Fin K) (e : Fin N → Bool),
        IsInfiniteBatteryCausal B₀ (extBoolBlock e) (extBoolBlock (codeInputSeq C m k e)) := by
  constructor
  · intro hC m k e
    have hprefix : ∀ T : ℕ, ∑ i ∈ Finset.range T, extBoolBlock (codeInputSeq C m k e) i ≤
          B₀ + ∑ i ∈ Finset.range T, extBoolBlock e i := fun T ↦ by
      induction T with
      | zero => simp
      | succ T ih =>
        by_cases hTN : T < N
        · have h := hC m k e ⟨T, hTN⟩
          rwa [← sum_range_extBoolBlock_eq_filter, ← sum_range_extBoolBlock_eq_filter] at h
        · rw [Finset.sum_range_succ, Finset.sum_range_succ, extBoolBlock_apply, extBoolBlock_apply,
            dite_eq_right_iff.mpr fun h ↦ absurd h hTN,
            dite_eq_right_iff.mpr fun h ↦ absurd h hTN, add_zero, add_zero]; exact ih
    have hcons : ∀ t : ℕ,
        batteryTrajectory B₀ (extBoolBlock e) (extBoolBlock (codeInputSeq C m k e)) t +
            ∑ i ∈ Finset.range t, extBoolBlock (codeInputSeq C m k e) i =
          B₀ + ∑ i ∈ Finset.range t, extBoolBlock e i ∧
        extBoolBlock (codeInputSeq C m k e) t ≤
          batteryTrajectory B₀ (extBoolBlock e) (extBoolBlock (codeInputSeq C m k e)) t +
            extBoolBlock e t := fun t ↦ by
      induction t with
      | zero =>
        simp only [batteryTrajectory_zero, Finset.range_zero, Finset.sum_empty, add_zero, true_and]
        simpa [Finset.sum_range_one] using hprefix 1
      | succ t ih =>
        have hstep :
            batteryTrajectory B₀ (extBoolBlock e) (extBoolBlock (codeInputSeq C m k e)) (t + 1) +
                ∑ i ∈ Finset.range (t + 1), extBoolBlock (codeInputSeq C m k e) i =
              B₀ + ∑ i ∈ Finset.range (t + 1), extBoolBlock e i := by
          rw [batteryTrajectory_succ, batteryStep_def, Finset.sum_range_succ, Finset.sum_range_succ]
          omega
        have hnext := hprefix (t + 2)
        rw [Finset.sum_range_succ (extBoolBlock (codeInputSeq C m k e)) (t + 1),
          Finset.sum_range_succ (extBoolBlock e) (t + 1)] at hnext
        exact ⟨hstep, by omega⟩
    rw [isInfiniteBatteryCausal_iff]
    exact fun t ↦ ⟨(hcons t).2, by rw [extBoolBlock_apply]; split_ifs <;> omega,
      by rw [extBoolBlock_apply]; split_ifs <;> omega⟩
  · intro h m k e t
    rw [← sum_range_extBoolBlock_eq_filter, ← sum_range_extBoolBlock_eq_filter]
    exact sum_input_le_init_add_sum_energy (h m k e) (t.1 + 1)

/-- Single-slot clipped transmission decision given cumulative past transmissions `used`. -/
def causalClipStep {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (e : Fin N → Bool) (t used : ℕ) : Bool :=
  if h : t < N then
    want ⟨t, h⟩ (InformationTheory.statePrefix ⟨t, h⟩ e) &&
      decide (used < ∑ j ∈ Finset.range (t + 1), extBoolBlock e j)
  else false

/-- Cumulative transmissions strictly before slot `t` under best-effort causal clipping. -/
def causalClipCumSum {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (e : Fin N → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    causalClipCumSum want e t + if causalClipStep want e t (causalClipCumSum want e t) then 1 else 0

/-- Causal best-effort energy clipper starting from zero initial battery ($B_0 = 0$) at slot `t`. -/
def causalClipAux {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (e : Fin N → Bool) (t : ℕ) : Bool :=
  causalClipStep want e t (causalClipCumSum want e t)

/-- Causal clipped bit at slot `t : Fin N` depending only on the energy prefix `e^{t+1}`. -/
def causalClip {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (t : Fin N) (ep : Fin (t.1 + 1) → Bool) : Bool :=
  causalClipAux want (fun j ↦ if h : j.1 < t.1 + 1 then ep ⟨j.1, h⟩ else false) t.1

private lemma causalClipCumSum_eq_sum {N : ℕ}
    (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool) (e : Fin N → Bool) (t : ℕ) :
    causalClipCumSum want e t = ∑ j ∈ Finset.range t, if causalClipAux want e j then 1 else 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [causalClipCumSum, Finset.sum_range_succ, causalClipAux, ih]

private lemma causalClipStep_congr {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    {e₁ e₂ : Fin N → Bool} {n t used : ℕ} (htn : t < n)
    (heq : ∀ j : Fin N, j.1 < n → e₁ j = e₂ j) :
    causalClipStep want e₁ t used = causalClipStep want e₂ t used := by
  rw [causalClipStep, causalClipStep]
  by_cases hlt : t < N
  · simp only [hlt, ↓reduceDIte]
    have hpref : InformationTheory.statePrefix ⟨t, hlt⟩ e₁ =
        InformationTheory.statePrefix ⟨t, hlt⟩ e₂ := funext fun j ↦ by
      simp only [InformationTheory.statePrefix_def]
      exact heq ⟨j.1, Nat.lt_of_lt_of_le j.2 hlt⟩ (lt_of_lt_of_le j.2 htn)
    have hsumE : (∑ j ∈ Finset.range (t + 1), extBoolBlock e₁ j) =
        ∑ j ∈ Finset.range (t + 1), extBoolBlock e₂ j := Finset.sum_congr rfl fun j hj ↦ by
      rw [extBoolBlock_apply, extBoolBlock_apply]
      by_cases h1 : j < N
      · simp only [h1, ↓reduceDIte,
          heq ⟨j, h1⟩ (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) htn)]
      · simp only [h1, ↓reduceDIte]
    rw [hpref, hsumE]
  · simp only [hlt, ↓reduceDIte]

private lemma causalClipCumSum_congr {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    {e₁ e₂ : Fin N → Bool} {n : ℕ} (heq : ∀ j : Fin N, j.1 < n → e₁ j = e₂ j) :
    ∀ t ≤ n, causalClipCumSum want e₁ t = causalClipCumSum want e₂ t := fun t ↦ by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro htn; have ht : t < n := Nat.lt_of_succ_le htn
    rw [causalClipCumSum, causalClipCumSum, ih ht.le, causalClipStep_congr want ht heq]

/-- Evaluating `causalClip` on `statePrefix t e` agrees with `causalClipAux want e t.1`. -/
theorem causalClip_statePrefix {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (e : Fin N → Bool) (t : Fin N) :
    causalClip want t (InformationTheory.statePrefix t e) = causalClipAux want e t.1 := by
  have heq : ∀ j : Fin N, j.1 < t.1 + 1 →
      (if h : j.1 < t.1 + 1 then InformationTheory.statePrefix t e ⟨j.1, h⟩ else false) = e j :=
    fun j hj ↦ by simp [hj, InformationTheory.statePrefix_def]
  rw [causalClip, causalClipAux, causalClipAux,
    causalClipCumSum_congr want heq t.1 (Nat.le_succ t.1)]
  exact causalClipStep_congr want (Nat.lt_succ_self t.1) heq

/-- `causalClipAux` always satisfies prefix energy causality with zero initial battery. -/
theorem sum_causalClipAux_le {N : ℕ} (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool)
    (e : Fin N → Bool) (t : ℕ) :
    (∑ j ∈ Finset.range t, if causalClipAux want e j then 1 else 0) ≤
      ∑ j ∈ Finset.range t, extBoolBlock e j := by
  rw [← causalClipCumSum_eq_sum]
  induction t with
  | zero => simp [causalClipCumSum]
  | succ t ih =>
    rw [causalClipCumSum, Finset.sum_range_succ, causalClipStep]
    by_cases hlt : t < N
    · simp only [hlt, ↓reduceDIte]
      by_cases hb : (want ⟨t, hlt⟩ (InformationTheory.statePrefix ⟨t, hlt⟩ e) &&
          decide (causalClipCumSum want e t < ∑ j ∈ Finset.range (t + 1), extBoolBlock e j)) = true
      · rw [hb]; simp only [↓reduceIte]
        simp only [Bool.and_eq_true,
          decide_eq_true_eq] at hb; rw [Finset.sum_range_succ] at hb; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]; omega
    · simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, add_zero]; omega

/-- If the intended sequence `want` is prefix-energy-feasible on `e`, then `causalClipAux`
reproduces `want` identically at every slot `t : Fin N`. -/
theorem causalClipAux_eq_want_of_feasible {N : ℕ}
    (want : (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool) (e : Fin N → Bool)
    (hfeas : ∀ t : Fin N,
      (∑ j : Fin N with j ≤ t, if want j (InformationTheory.statePrefix j e) then 1 else 0) ≤
        ∑ j : Fin N with j ≤ t, if e j then 1 else 0) :
    ∀ t : Fin N, causalClipAux want e t.1 = want t (InformationTheory.statePrefix t e) := by
  have haux : ∀ k : ℕ, k ≤ N →
      (∀ t : Fin N, t.1 < k →
        causalClipAux want e t.1 = want t (InformationTheory.statePrefix t e)) ∧
      causalClipCumSum want e k = ∑ j ∈ Finset.range k,
        extBoolBlock (fun i ↦ want i (InformationTheory.statePrefix i e)) j := fun k ↦ by
    induction k with
    | zero => intro _; exact ⟨fun _ ht ↦ absurd ht (Nat.not_lt_zero _), rfl⟩
    | succ k ih =>
      intro hkN; have hklt : k < N := Nat.lt_of_succ_le hkN
      obtain ⟨ih_all, ih_sum⟩ := ih hklt.le
      have hstep : causalClipAux want e k =
          want ⟨k, hklt⟩ (InformationTheory.statePrefix ⟨k, hklt⟩ e) := by
        rw [causalClipAux, causalClipStep]; simp only [hklt, ↓reduceDIte, ih_sum]
        cases hw : want ⟨k, hklt⟩ (InformationTheory.statePrefix ⟨k, hklt⟩ e)
        · simp
        · simp only [Bool.true_and, decide_eq_true_eq]
          have hf := hfeas ⟨k, hklt⟩
          rw [← sum_range_extBoolBlock_eq_filter
            (fun i ↦ want i (InformationTheory.statePrefix i e)),
            ← sum_range_extBoolBlock_eq_filter e, Finset.sum_range_succ
            (extBoolBlock (fun i ↦ want i (InformationTheory.statePrefix i e))) k,
            show extBoolBlock (fun i ↦ want i (InformationTheory.statePrefix i e)) k = 1 by
              simp [extBoolBlock_apply, hklt, hw]] at hf
          dsimp only at hf; omega
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · exact ih_all t hlt
        · have ht_eq : t = ⟨k, hklt⟩ := Fin.ext heq; rw [ht_eq]; exact hstep
      · rw [causalClipCumSum, Finset.sum_range_succ,
          show causalClipStep want e k (causalClipCumSum want e k) =
            causalClipAux want e k from rfl,
          ih_sum, hstep]; simp [extBoolBlock_apply, hklt]
  exact fun t ↦ (haux N le_rfl).1 t t.2

/-- Number of update cycles in a finite binary block `x : Fin N → Bool`:
$1 + \sum_{t = 0}^{N - 2} \mathbf{1}_{x_t = 1}$ (closing the final cycle at slot $N - 1$). -/
def blockUpdateCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  1 + ∑ t ∈ Finset.range (N - 1), extBoolBlock x t

/-- Definitional unfolding of `blockUpdateCount`. -/
lemma blockUpdateCount_def {N : ℕ} (x : Fin N → Bool) :
    blockUpdateCount x = 1 + ∑ t ∈ Finset.range (N - 1), extBoolBlock x t := by rfl

/-- `blockUpdateCount x` is always at least `1`. -/
theorem one_le_blockUpdateCount {N : ℕ} (x : Fin N → Bool) : 1 ≤ blockUpdateCount x :=
  Nat.le_add_right 1 _

/-- For `0 < N`, `blockUpdateCount x` never exceeds `N`. -/
theorem blockUpdateCount_le {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    blockUpdateCount x ≤ N := by
  rw [blockUpdateCount_def]
  have hsum : (∑ t ∈ Finset.range (N - 1), extBoolBlock x t) ≤ N - 1 := by
    calc ∑ t ∈ Finset.range (N - 1), extBoolBlock x t
        ≤ ∑ _t ∈ Finset.range (N - 1), (1 : ℕ) :=
          Finset.sum_le_sum fun t _ ↦ by rw [extBoolBlock_apply]; split_ifs <;> omega
      _ = N - 1 := by simp
  omega

/-- When `x ⟨N - 1, _⟩ = true`, `blockUpdateCount x` equals the total number of `true` entries
in `x`. -/
theorem blockUpdateCount_eq_sum_of_last_true {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) :
    blockUpdateCount x = ∑ t : Fin N, if x t then 1 else 0 := by
  have hsum : (∑ t : Fin N, if x t then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.range N, extBoolBlock x i := by
    symm
    rw [← Fin.sum_univ_eq_sum_range (extBoolBlock x)]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [extBoolBlock_apply, t.2]
  have hlast : extBoolBlock x (N - 1) = 1 := by
    simp [extBoolBlock_apply, Nat.sub_lt hN Nat.one_pos, hx]
  rw [hsum, show Finset.range N = Finset.range ((N - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ, hlast, blockUpdateCount_def, add_comm]

/-- Empirical average peak AoI $N / \mathrm{blockUpdateCount}(x)$ of a block `x : Fin N → Bool`. -/
def blockPeakAoI {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (N : ℝ) / (blockUpdateCount x : ℝ)

/-- Definitional unfolding of `blockPeakAoI`. -/
lemma blockPeakAoI_def {N : ℕ} (x : Fin N → Bool) :
    blockPeakAoI x = (N : ℝ) / (blockUpdateCount x : ℝ) := by rfl

/-- `blockPeakAoI x` is nonnegative. -/
theorem blockPeakAoI_nonneg {N : ℕ} (x : Fin N → Bool) : 0 ≤ blockPeakAoI x :=
  div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg _)

/-- `blockPeakAoI x` never exceeds the block length `N`. -/
theorem blockPeakAoI_le_len {N : ℕ} (x : Fin N → Bool) : blockPeakAoI x ≤ (N : ℝ) := by
  rw [blockPeakAoI_def]
  exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast one_le_blockUpdateCount x)

/-- Pre-decision instantaneous Age of Information at slot `t : Fin N`: `0` at slot `0`, and at
slot `t + 1` resets to `0` if `x t = true` and otherwise increments by `1`. -/
def blockPrevAge {N : ℕ} (x : Fin N → Bool) (t : Fin N) : ℕ :=
  Nat.rec 0 (fun s prev ↦ if h : s < N then (if x ⟨s, h⟩ then 0 else prev + 1) else 0) t.1

/-- At slot `0`, `blockPrevAge` equals `0`. -/
@[simp, grind =] lemma blockPrevAge_zero {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    blockPrevAge x ⟨0, hN⟩ = 0 := by rfl

/-- One-step recurrence for `blockPrevAge`. -/
@[simp, grind =] lemma blockPrevAge_succ {N : ℕ} (x : Fin N → Bool) {t : ℕ} (ht : t + 1 < N) :
    blockPrevAge x ⟨t + 1, ht⟩ =
      if x ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else blockPrevAge x ⟨t, Nat.lt_of_succ_lt ht⟩ + 1 := by
  change (if h : t < N then (if x ⟨t, h⟩ then 0 else blockPrevAge x ⟨t, Nat.lt_of_succ_lt ht⟩ + 1)
    else 0) = _
  simp only [Nat.lt_of_succ_lt ht, ↓reduceDIte]

/-- `blockPrevAge x t` never exceeds the slot index `t.1`. -/
theorem blockPrevAge_le {N : ℕ} (x : Fin N → Bool) (t : Fin N) : blockPrevAge x t ≤ t.1 := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockPrevAge_succ x ht]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih (Nat.lt_of_succ_lt ht))

/-- `blockPrevAge x t` is strictly less than the block length `N`. -/
theorem blockPrevAge_lt {N : ℕ} (x : Fin N → Bool) (t : Fin N) : blockPrevAge x t < N :=
  lt_of_le_of_lt (blockPrevAge_le x t) t.2

/-- `blockPrevAge x t` depends only on the strict prefix `x 0, ..., x (t - 1)`. -/
theorem blockPrevAge_congr_prefix {N : ℕ} {x₁ x₂ : Fin N → Bool} (t : Fin N)
    (h : ∀ j : Fin t.1, x₁ ⟨j.1, j.2.trans t.2⟩ = x₂ ⟨j.1, j.2.trans t.2⟩) :
    blockPrevAge x₁ t = blockPrevAge x₂ t := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockPrevAge_succ x₁ ht, blockPrevAge_succ x₂ ht,
      h ⟨t, Nat.lt_succ_self t⟩,
      ih (Nat.lt_of_succ_lt ht) fun j ↦ h ⟨j.1, j.2.trans (Nat.lt_succ_self t)⟩]

/-- Empirical block average AoI $\frac{1}{N} \sum_{t=0}^{N-1} \mathrm{prevAge}(x, t) + \frac{1}{2}$
(matching Eq. (3) and Fig. 2 with the standard $+1/2$ discrete-time offset). -/
def blockAvgAoI {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (∑ t : Fin N, (blockPrevAge x t : ℝ)) / (N : ℝ) + 1 / 2

/-- Definitional unfolding of `blockAvgAoI`. -/
lemma blockAvgAoI_def {N : ℕ} (x : Fin N → Bool) :
    blockAvgAoI x = (∑ t : Fin N, (blockPrevAge x t : ℝ)) / (N : ℝ) + 1 / 2 := by rfl

/-- `blockAvgAoI x` is at least `1 / 2`. -/
theorem half_le_blockAvgAoI {N : ℕ} (x : Fin N → Bool) : 1 / 2 ≤ blockAvgAoI x := by
  rw [blockAvgAoI_def]
  have hdiv : 0 ≤ (∑ t : Fin N, (blockPrevAge x t : ℝ)) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun t _ ↦ Nat.cast_nonneg (blockPrevAge x t))
      (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- For `0 < N`, `blockAvgAoI x` never exceeds `N / 2` (and hence `≤ N`). -/
theorem blockAvgAoI_le_half_len {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    blockAvgAoI x ≤ (N : ℝ) / 2 := by
  rw [blockAvgAoI_def]
  have hsum : (∑ t : Fin N, (blockPrevAge x t : ℝ)) ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hnat : (∑ t : Fin N, blockPrevAge x t) ≤ ∑ t : Fin N, t.1 :=
      Finset.sum_le_sum fun t _ ↦ blockPrevAge_le x t
    have htri : 2 * ∑ t : Fin N, t.1 = N * (N - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), mul_comm, Finset.sum_range_id_mul_two]
    have hle : 2 * (∑ t : Fin N, (blockPrevAge x t : ℝ)) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
      have h2 : (2 * ∑ t : Fin N, blockPrevAge x t : ℕ) ≤ N * (N - 1) := by omega
      have hcast : ((2 * ∑ t : Fin N, blockPrevAge x t : ℕ) : ℝ) ≤ ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub hN] at hcast
      exact hcast
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv : (∑ t : Fin N, (blockPrevAge x t : ℝ)) / (N : ℝ) ≤ ((N : ℝ) - 1) / 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  linarith

/-- Empirical histogram of completed inter-update cycle durations of length `a + 1` in `x`. -/
def blockCycleCount {N : ℕ} (x : Fin N → Bool) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin N ↦ blockPrevAge x t = a ∧ x t = true).card

private def blockAgeCount {N : ℕ} (x : Fin N → Bool) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin N ↦ blockPrevAge x t = a).card

private def blockZeroCount {N : ℕ} (x : Fin N → Bool) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin N ↦ blockPrevAge x t = a ∧ x t = false).card

private lemma blockAgeCount_eq_add {N : ℕ} (x : Fin N → Bool) (a : ℕ) :
    blockAgeCount x a = blockCycleCount x a + blockZeroCount x a := by
  rw [blockAgeCount, blockCycleCount, blockZeroCount,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun t : Fin N ↦
      blockPrevAge x t = a) (p := fun t ↦ x t = true)]
  congr 1 <;> (congr 1; ext t; simp [Finset.mem_filter])

private lemma blockAgeCount_succ_eq_zeroCount {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) (a : ℕ) :
    blockAgeCount x (a + 1) = blockZeroCount x a := by
  rw [blockAgeCount, blockZeroCount]
  refine Finset.card_bij (fun (t : Fin N) _ ↦ ⟨t.1 - 1, by omega⟩) ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_filter] at ht ⊢; rcases t with ⟨t, htN⟩
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [Finset.mem_univ, true_and, Nat.add_sub_cancel]
      have hsucc := blockPrevAge_succ x htN; rw [ht.2] at hsucc
      cases hxt : x ⟨t, Nat.lt_of_succ_lt htN⟩
      · simp [hxt] at hsucc; exact ⟨hsucc.symm, rfl⟩
      · simp [hxt] at hsucc
  · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_filter] at ht₁ ht₂
    have h1 : t₁.1 ≠ 0 := fun h0 ↦ by
      have ht : t₁ = ⟨0, hN⟩ := Fin.ext h0; rw [ht, blockPrevAge_zero] at ht₁; omega
    have h2 : t₂.1 ≠ 0 := fun h0 ↦ by
      have ht : t₂ = ⟨0, hN⟩ := Fin.ext h0; rw [ht, blockPrevAge_zero] at ht₂; omega
    have hval : t₁.1 - 1 = t₂.1 - 1 := congrArg Fin.val h; exact Fin.ext (by omega)
  · intro t ht; rw [Finset.mem_filter] at ht
    have hlt : t.1 + 1 < N := by
      by_contra hge
      have heq : t = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
        Fin.ext (show t.1 = N - 1 by have := t.2; omega)
      rw [heq, hx] at ht; simp at ht
    refine ⟨⟨t.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
    rw [blockPrevAge_succ x hlt, ht.2.2]; simp [ht.2.1]

private lemma blockAgeCount_eq_zero_of_ge {N : ℕ} (x : Fin N → Bool) {a : ℕ} (ha : N ≤ a) :
    blockAgeCount x a = 0 := by
  rw [blockAgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _; have := blockPrevAge_lt x t; omega

private lemma sum_blockAgeCount {N : ℕ} (x : Fin N → Bool) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range N, (blockAgeCount x a : ℝ) * f a =
      ∑ t : Fin N, f (blockPrevAge x t) := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N)
    (g := blockPrevAge x) (fun t _ ↦ Finset.mem_range.mpr (blockPrevAge_lt x t))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
    Finset.sum_const, nsmul_eq_mul, blockAgeCount]

private lemma blockCycleCount_cast_eq_sub {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) (a : ℕ) :
    (blockCycleCount x a : ℝ) = (blockAgeCount x a : ℝ) - (blockAgeCount x (a + 1) : ℝ) := by
  have h1 := blockAgeCount_eq_add x a; have h2 := blockAgeCount_succ_eq_zeroCount hN hx a
  have hcast : (blockAgeCount x a : ℝ) =
      (blockCycleCount x a : ℝ) + (blockAgeCount x (a + 1) : ℝ) := by
    exact_mod_cast (by omega : blockAgeCount x a = blockCycleCount x a + blockAgeCount x (a + 1))
  linarith

private lemma sum_blockCycleCount_mul_succ {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) :
    ∑ a ∈ Finset.range N, (blockCycleCount x a : ℝ) * ((a + 1 : ℕ) : ℝ) = (N : ℝ) := by
  have htel : ∀ n : ℕ,
      ∑ a ∈ Finset.range n,
        ((blockAgeCount x a : ℝ) - (blockAgeCount x (a + 1) : ℝ)) * ((a + 1 : ℕ) : ℝ) =
      (∑ a ∈ Finset.range n, (blockAgeCount x a : ℝ)) - (blockAgeCount x n : ℝ) * (n : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [blockCycleCount_cast_eq_sub hN hx]
  rw [htel N, blockAgeCount_eq_zero_of_ge x le_rfl]
  simpa using sum_blockAgeCount x (fun _ ↦ 1)

private lemma sum_blockCycleCount_mul_sq {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) :
    ∑ a ∈ Finset.range N, (blockCycleCount x a : ℝ) * ((a + 1 : ℕ) : ℝ) ^ 2 =
      2 * (∑ t : Fin N, (blockPrevAge x t : ℝ)) + (N : ℝ) := by
  have htel : ∀ n : ℕ,
      ∑ a ∈ Finset.range n,
        ((blockAgeCount x a : ℝ) - (blockAgeCount x (a + 1) : ℝ)) * ((a + 1 : ℕ) : ℝ) ^ 2 =
      (∑ a ∈ Finset.range n, (blockAgeCount x a : ℝ) * (2 * (a : ℝ) + 1)) -
        (blockAgeCount x n : ℝ) * (n : ℝ) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [blockCycleCount_cast_eq_sub hN hx]
  rw [htel N, blockAgeCount_eq_zero_of_ge x le_rfl]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  rw [sum_blockAgeCount x (fun a ↦ 2 * (a : ℝ) + 1), Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-- Exact Eq. (3) / Fig. 2 identity: whenever `x` ends with an update (`x ⟨N - 1, _⟩ = true`),
`blockAvgAoI x` equals $\frac{1}{2N} \sum_i V_i^2$ expressed via `blockCycleCount x`. -/
theorem blockAvgAoI_eq_sum_sq_div_of_last_true {N : ℕ} (hN : 0 < N) {x : Fin N → Bool}
    (hx : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true) :
    blockAvgAoI x =
      (∑ a ∈ Finset.range N, (blockCycleCount x a : ℝ) * ((a + 1 : ℕ) : ℝ) ^ 2) /
        (2 * (N : ℝ)) := by
  rw [sum_blockCycleCount_mul_sq hN hx, blockAvgAoI_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]

/-- Expected block peak AoI of `C` under i.i.d. $\mathrm{Bernoulli}(q)$ energy arrivals and the
noiseless binary channel. -/
def codePeakAoI (q : ℝ) {N M K : ℕ} (hM : 0 < M) (C : InfBatteryBlockCode N M K) : ℝ :=
  ∑ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
    (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM z).toReal *
      blockPeakAoI z.2.2.2

/-- Definitional unfolding of `codePeakAoI`. -/
lemma codePeakAoI_def (q : ℝ) {N M K : ℕ} (hM : 0 < M) (C : InfBatteryBlockCode N M K) :
    codePeakAoI q hM C = ∑ z,
      (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM z).toReal *
        blockPeakAoI z.2.2.2 := by rfl

/-- Expected block average AoI of `C` under i.i.d. $\mathrm{Bernoulli}(q)$ energy arrivals and the
noiseless binary channel. -/
def codeAvgAoI (q : ℝ) {N M K : ℕ} (hM : 0 < M) (C : InfBatteryBlockCode N M K) : ℝ :=
  ∑ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
    (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM z).toReal *
      blockAvgAoI z.2.2.2

/-- Definitional unfolding of `codeAvgAoI`. -/
lemma codeAvgAoI_def (q : ℝ) {N M K : ℕ} (hM : 0 < M) (C : InfBatteryBlockCode N M K) :
    codeAvgAoI q hM C = ∑ z,
      (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM z).toReal *
        blockAvgAoI z.2.2.2 := by rfl

/-- Operational achievability of message rate `R` under infinite battery ($B_0 = 0$), peak AoI
constraint `c_p`, and average AoI constraint `c_a` (Theorem 1, Eq. (9)). -/
def IsInfBatteryRateAchievable (c_p c_a q R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ

/-- Definitional unfolding of `IsInfBatteryRateAchievable`. -/
lemma isInfBatteryRateAchievable_def (c_p c_a q R : ℝ) :
    IsInfBatteryRateAchievable c_p c_a q R = (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ) := by rfl

/-- Operational achievability of state amplification pair `(R, Δ_a)` under infinite battery
($B_0 = 0$), peak AoI constraint `c_p`, and average AoI constraint `c_a` (Theorem 2, Eq. (11)). -/
def IsInfBatteryAmpAchievable (c_p c_a q R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ∧
      codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ

/-- Definitional unfolding of `IsInfBatteryAmpAchievable`. -/
lemma isInfBatteryAmpAchievable_def (c_p c_a q R Δ_a : ℝ) :
    IsInfBatteryAmpAchievable c_p c_a q R Δ_a = (0 ≤ R ∧ 0 ≤ Δ_a ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ∧
          codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ) := by rfl

/-- Operational achievability of state masking pair `(R, Δ_m)` under infinite battery ($B_0 = 0$),
peak AoI constraint `c_p`, and average AoI constraint `c_a` (Section III-B, l. 176 & III-D,
l. 220). -/
def IsInfBatteryMaskAchievable (c_p c_a q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
      codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ

/-- Definitional unfolding of `IsInfBatteryMaskAchievable`. -/
lemma isInfBatteryMaskAchievable_def (c_p c_a q R Δ_m : ℝ) :
    IsInfBatteryMaskAchievable c_p c_a q R Δ_m = (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
          codePeakAoI q (hM N) (C N) ≤ c_p + δ ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + δ) := by rfl

private lemma diagonalize_codes {P : ℕ → ∀ N M K, 0 < M → InfBatteryBlockCode N M K → Prop}
    (hmono : ∀ {k₁ k₂ N M K hM C}, k₁ ≤ k₂ → P k₂ N M K hM C → P k₁ N M K hM C)
    (hseq : ∀ k : ℕ, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∃ N₀, ∀ N ≥ N₀, P k N (M N) (K N) (hM N) (C N)) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∀ k : ℕ, ∀ᶠ N in atTop, P k N (M N) (K N) (hM N) (C N) := by
  classical
  choose Mf Kf hMf Cf hCf hN0f using hseq; choose T0 hT0 using hN0f
  let T : ℕ → ℕ := Nat.rec (T0 0) fun k prev ↦ max (prev + 1) (T0 (k + 1))
  have hT_ge : ∀ k, T0 k ≤ T k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (T k)) (le_max_left _ _)
  let idx : ℕ → ℕ := Nat.rec 0 fun N prev ↦ if T (prev + 1) ≤ N + 1 then prev + 1 else prev
  have hidx_succ : ∀ N, idx (N + 1) = if T (idx N + 1) ≤ N + 1 then idx N + 1 else idx N :=
    fun _ ↦ rfl
  have hidx_pos_imp : ∀ N, 0 < idx N → T (idx N) ≤ N := fun N ↦ by
    induction N with
    | zero => intro h; exact absurd h (by simp [idx])
    | succ N ih =>
      rw [hidx_succ]; split_ifs with hle
      · exact fun _ ↦ hle
      · exact fun hp ↦ (ih hp).trans (Nat.le_succ N)
  have hidx_lt : ∀ N : ℕ, N < T (idx N + 1) ∧ (T 0 ≤ N → T (idx N) ≤ N) := fun N ↦ by
    induction N with
    | zero => exact ⟨by have := hT_strict Nat.zero_lt_one; simp [idx]; omega, fun h0 ↦ h0⟩
    | succ N ih =>
      rw [hidx_succ]; split_ifs with hle
      · have hstep : T (idx N + 1) < T (idx N + 1 + 1) := hT_strict (Nat.lt_succ_self (idx N + 1))
        exact ⟨by omega, fun _ ↦ hle⟩
      · refine ⟨by omega, fun h0 ↦ ?_⟩
        rcases Nat.eq_zero_or_pos (idx N) with h0i | hp
        · rw [h0i]; exact h0
        · exact (hidx_pos_imp N hp).trans (Nat.le_succ N)
  refine ⟨fun N ↦ Mf (idx N) N, fun N ↦ Kf (idx N) N, fun N ↦ hMf (idx N) N,
    fun N ↦ Cf (idx N) N, fun N ↦ hCf (idx N) N, fun k ↦ eventually_atTop.mpr ⟨T k, fun N hN ↦ ?_⟩⟩
  have hTidx : T (idx N) ≤ N := (hidx_lt N).2 ((hT_strict.monotone (Nat.zero_le k)).trans hN)
  have hk_le : k ≤ idx N :=
    Nat.le_of_lt_succ (hT_strict.lt_iff_lt.mp (lt_of_le_of_lt hN (hidx_lt N).1))
  exact hmono hk_le (hT0 (idx N) N ((hT_ge (idx N)).trans hTidx))

private lemma diag_error_tendsto {q : ℝ} {M K : ℕ → ℕ} {hM : ∀ N, 0 < M N}
    {C : ∀ N, InfBatteryBlockCode N (M N) (K N)}
    (h : ∀ k : ℕ, ∀ᶠ N in atTop,
      (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤
        1 / ((k : ℝ) + 1)) :
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h k)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((C N).blockAvgError_nonneg _ _ _)]
  exact (hN₀ N hN).trans_lt hk

private lemma diagonalize_of_eps {q : ℝ}
    {Q : ℝ → ∀ N M K, 0 < M → InfBatteryBlockCode N M K → Prop}
    (hQmono : ∀ {ε₁ ε₂ N M K hM C}, ε₁ ≤ ε₂ → Q ε₁ N M K hM C → Q ε₂ N M K hM C)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∀ᶠ N in atTop,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤ ε ∧
        Q ε N (M N) (K N) (hM N) (C N)) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
      ∀ δ > 0, ∀ᶠ N in atTop, Q δ N (M N) (K N) (hM N) (C N) := by
  let P : ℕ → ∀ N M K, 0 < M → InfBatteryBlockCode N M K → Prop := fun k N M K hM C ↦
    C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
      1 / ((k : ℝ) + 1) ∧ Q (1 / ((k : ℝ) + 1)) N M K hM C
  obtain ⟨M, K, hM, C, hC, hP⟩ := diagonalize_codes (P := P) (fun {k₁ k₂ _ _ _ _ _} hle H ↦ by
    have hi : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact ⟨H.1.trans hi, hQmono hi H.2⟩) fun k ↦ by
      obtain ⟨Mk, Kk, hMk, Ck, hCk, hev⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
      exact ⟨Mk, Kk, hMk, Ck, hCk, N₀, hN₀⟩
  refine ⟨M, K, hM, C, hC, diag_error_tendsto fun k ↦ (hP k).mono fun _ H ↦ H.1, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hP k] with N H; exact hQmono hk.le H.2

/-- Diagonalization criterion for `IsInfBatteryRateAchievable`. -/
theorem isInfBatteryRateAchievable_of_eps {c_p c_a q R : ℝ} (hR : 0 ≤ R)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∀ᶠ N in atTop,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤ ε ∧
        R - ε ≤ Real.logb 2 (M N) / (N : ℝ) ∧
        codePeakAoI q (hM N) (C N) ≤ c_p + ε ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + ε) :
    IsInfBatteryRateAchievable c_p c_a q R :=
  ⟨hR, diagonalize_of_eps (Q := fun ε N M _ hM C ↦
    R - ε ≤ Real.logb 2 M / (N : ℝ) ∧ codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε)
    (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2.1], by linarith [H.2.2]⟩) h⟩

/-- Diagonalization criterion for `IsInfBatteryAmpAchievable`. -/
theorem isInfBatteryAmpAchievable_of_eps {c_p c_a q R Δ_a : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ_a)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∀ᶠ N in atTop,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤ ε ∧
        R - ε ≤ Real.logb 2 (M N) / (N : ℝ) ∧
        Δ_a - ε ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N) ∧
        codePeakAoI q (hM N) (C N) ≤ c_p + ε ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + ε) :
    IsInfBatteryAmpAchievable c_p c_a q R Δ_a :=
  ⟨hR, hΔ, diagonalize_of_eps (Q := fun ε N M _ hM C ↦
    R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
    Δ_a - ε ≤ C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ∧
    codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε)
    (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2.1], by linarith [H.2.2.1],
      by linarith [H.2.2.2]⟩) h⟩

/-- Diagonalization criterion for `IsInfBatteryMaskAchievable`. -/
theorem isInfBatteryMaskAchievable_of_eps {c_p c_a q R Δ_m : ℝ} (hR : 0 ≤ R)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, IsInfBatteryCausalCode 0 (C N)) ∧
      ∀ᶠ N in atTop,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤ ε ∧
        R - ε ≤ Real.logb 2 (M N) / (N : ℝ) ∧
        (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N) ≤ Δ_m + ε ∧
        codePeakAoI q (hM N) (C N) ≤ c_p + ε ∧ codeAvgAoI q (hM N) (C N) ≤ c_a + ε) :
    IsInfBatteryMaskAchievable c_p c_a q R Δ_m :=
  ⟨hR, diagonalize_of_eps (Q := fun ε N M _ hM C ↦
    R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
    C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ Δ_m + ε ∧
    codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε)
    (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2.1], by linarith [H.2.2.1],
      by linarith [H.2.2.2]⟩) h⟩

end OperationalDefinitions

/-! ### 2. Finite-Block Empirical Hazard Converse (Tutuncuoglu Lemma 1) & Theorem 1 Converse -/

section EmpiricalHazardConverse

/-- Support characterization for the noiseless binary channel: every tuple `(m, k, e, y)` with
positive probability under `C.blockFullPMF` satisfies `y = codeInputSeq C m k e`. -/
theorem eq_codeInputSeq_of_blockFullPMF_ne_zero {q : ℝ} {N M K : ℕ} (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) {m : Fin M} {k : Fin K} {e y : Fin N → Bool}
    (hpos : C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
      (m, k, e, y) ≠ 0) :
    y = codeInputSeq C m k e := by
  rw [InformationTheory.CausalStateBlockCode.blockFullPMF_apply] at hpos
  simp_rw [← codeInputSeq_apply] at hpos
  have hprod : (∏ t : Fin N, noiselessBinaryChannel (codeInputSeq C m k e t) (e t) (y t)) ≠ 0 :=
    fun h0 ↦ hpos (by rw [h0, mul_zero])
  funext t
  have ht : PMF.pure (codeInputSeq C m k e t) (y t) ≠ 0 := fun h0 ↦
    hprod (Finset.prod_eq_zero (Finset.mem_univ t)
      (by simpa [noiselessBinaryChannel_apply] using h0))
  simpa [PMF.pure_apply] using ht

private def forceLastTrue {N : ℕ} (x : Fin N → Bool) : Fin N → Bool :=
  fun t ↦ if t.1 + 1 = N then true else x t

private lemma forceLastTrue_last {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    forceLastTrue x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true := by
  simp [forceLastTrue, show N - 1 + 1 = N by omega]

private lemma blockUpdateCount_forceLastTrue {N : ℕ} (x : Fin N → Bool) :
    blockUpdateCount (forceLastTrue x) = blockUpdateCount x := by
  rw [blockUpdateCount_def, blockUpdateCount_def]; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht; rw [extBoolBlock_apply, extBoolBlock_apply]
  by_cases hlt : t < N
  · simp only [hlt, ↓reduceDIte, forceLastTrue, show t + 1 ≠ N by omega, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]

private lemma blockPrevAge_forceLastTrue {N : ℕ} (x : Fin N → Bool) (t : Fin N) :
    blockPrevAge (forceLastTrue x) t = blockPrevAge x t :=
  blockPrevAge_congr_prefix t fun j ↦ by
    simp [forceLastTrue, show j.1 + 1 ≠ N by have := j.2; have := t.2; omega]

private lemma blockAvgAoI_forceLastTrue {N : ℕ} (x : Fin N → Bool) :
    blockAvgAoI (forceLastTrue x) = blockAvgAoI x := by
  simp [blockAvgAoI_def, blockPrevAge_forceLastTrue]

private lemma entropyRVBits_le_forceLastTrue_add_one {Ω : Type*} {N : ℕ} (hN : 0 < N)
    (P : PMF Ω) (X : Ω → Fin N → Bool) :
    InformationTheory.entropyRVBits P X ≤
      InformationTheory.entropyRVBits P (forceLastTrue ∘ X) + 1 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let recov : (Fin N → Bool) × Bool → (Fin N → Bool) :=
    fun p t ↦ if t.1 + 1 = N then p.2 else p.1 t
  have hrec : X = recov ∘ fun ω ↦ (forceLastTrue (X ω), X ω last) := by
    funext ω t; dsimp only [Function.comp, recov, forceLastTrue]
    split_ifs with ht
    · congr 1; exact Fin.ext (show t.1 = N - 1 by omega)
    · rfl
  have h1 := InformationTheory.entropyRVBits_comp_le P recov
    (fun ω ↦ (forceLastTrue (X ω), X ω last))
  rw [← hrec] at h1
  have h2 := InformationTheory.entropyRVBits_prod_le_add P (forceLastTrue ∘ X) (fun ω ↦ X ω last)
  dsimp only [Function.comp] at h2
  have h3 : InformationTheory.entropyRVBits P (fun ω ↦ X ω last) ≤ 1 := by
    simpa [Fintype.card_bool, Real.logb_self_eq_one one_lt_two] using
      InformationTheory.entropyRVBits_le_logb_card P (fun ω ↦ X ω last)
  linarith

private lemma sum_toReal_pmf_fintype {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : (∑ a : α, P a) = 1 := by simpa [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ P.apply_ne_top a, h1, ENNReal.toReal_one]

private lemma sum_toReal_mul_comp_fintype {Ω β : Type*} [Fintype Ω] [Fintype β]
    (P : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    (∑ ω : Ω, (P ω).toReal * g (f ω)) = ∑ b : β, (P.map f b).toReal * g b := by
  classical
  have hmap : ∀ b : β, (P.map f b).toReal = ∑ ω with f ω = b, (P ω).toReal := fun b ↦ by
    have heq : P.map f b = ∑ ω with f ω = b, P ω := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases h : f ω = b <;> [simp [h]; simp [h, Ne.symm h]]
    rw [heq, ENNReal.toReal_sum fun ω _ ↦ P.apply_ne_top ω]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun ω _ ↦ Finset.mem_univ (f ω))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]

private lemma map_pi_eval_const {α : Type*} {N : ℕ} (p : PMF α) (t : Fin N) :
    (PMF.pi (fun _ : Fin N ↦ p)).map (fun e ↦ e t) = p := by
  classical
  let e : Fin 1 → Fin N := fun _ ↦ t
  have he : Function.Injective e := fun i j _ ↦ Subsingleton.elim i j
  let eq1 : (Fin 1 → α) ≃ α :=
    ⟨fun w ↦ w 0, fun x _ ↦ x, fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim _ _),
      fun _ ↦ rfl⟩
  rw [show (fun w : Fin N → α ↦ w t) = eq1 ∘ (fun w (i : Fin 1) ↦ w (e i)) from rfl,
    ← PMF.map_comp, PMF.map_pi_comp_injective (fun _ : Fin N ↦ p) he]
  ext x
  rw [PMF.map_apply, tsum_eq_single (eq1.symm x) fun w hw ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (eq1.eq_symm_apply.mpr h.symm) hw]
  simp [PMF.pi_apply, eq1]

private lemma binary_cond_term_eq {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    q * Real.log ((q + r) / q) + r * Real.log ((q + r) / r) =
      Real.negMulLog q + Real.negMulLog r - Real.negMulLog (q + r) := by
  rcases hq.eq_or_lt with rfl | hq'
  · rcases hr.eq_or_lt with rfl | hr' <;> [simp; simp [div_self hr'.ne']]
  · rcases hr.eq_or_lt with rfl | hr'
    · simp [div_self hq'.ne']
    · have hp : 0 < q + r := add_pos hq' hr'
      rw [Real.log_div hp.ne' hq'.ne', Real.log_div hp.ne' hr'.ne']
      simp only [Real.negMulLog]; ring

private lemma negMulLog_binary_scale {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Real.negMulLog q + Real.negMulLog r - Real.negMulLog (q + r) =
      (q + r) * (Real.negMulLog (q / (q + r)) + Real.negMulLog (r / (q + r))) := by
  rcases (add_nonneg hq hr).eq_or_lt with hp0 | hp'
  · have hq0 : q = 0 := by linarith
    have hr0 : r = 0 := by linarith
    simp [hq0, hr0]
  · have h1 := Real.negMulLog_mul (q + r) (q / (q + r))
    have h2 := Real.negMulLog_mul (q + r) (r / (q + r))
    rw [mul_div_cancel₀ q hp'.ne'] at h1; rw [mul_div_cancel₀ r hp'.ne'] at h2
    have hsum_div : q / (q + r) + r / (q + r) = 1 := by field_simp [hp'.ne']
    linarith [show (q / (q + r)) * Real.negMulLog (q + r) +
      (r / (q + r)) * Real.negMulLog (q + r) = Real.negMulLog (q + r) by
        rw [← add_mul, hsum_div, one_mul]]

private lemma sum_binary_negMulLog_le {ι : Type*} (s : Finset ι) {q r : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∑ i ∈ s, (Real.negMulLog (q i) + Real.negMulLog (r i) - Real.negMulLog (q i + r i)) ≤
      Real.negMulLog (∑ i ∈ s, q i) + Real.negMulLog (∑ i ∈ s, r i) -
        Real.negMulLog (∑ i ∈ s, (q i + r i)) := by
  let Q : ℝ := ∑ i ∈ s, q i; let R : ℝ := ∑ i ∈ s, r i; let P : ℝ := ∑ i ∈ s, (q i + r i)
  have hP_eq : P = Q + R := Finset.sum_add_distrib
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg hq; have hR_nn : 0 ≤ R := Finset.sum_nonneg hr
  rcases (add_nonneg hQ_nn hR_nn).eq_or_lt with hP0 | hP_pos
  · have hzero : ∀ i ∈ s, q i = 0 ∧ r i = 0 := fun i hi ↦ by
      have hle : q i + r i ≤ P :=
        Finset.single_le_sum (fun j hj ↦ add_nonneg (hq j hj) (hr j hj)) hi
      have := hq i hi; have := hr i hi; exact ⟨by linarith, by linarith⟩
    have hlhs : ∑ i ∈ s, (Real.negMulLog (q i) + Real.negMulLog (r i) -
        Real.negMulLog (q i + r i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(hzero i hi).1, (hzero i hi).2]; simp
    have hQ0 : Q = 0 := by linarith
    have hR0 : R = 0 := by linarith
    change _ ≤ Real.negMulLog Q + Real.negMulLog R - Real.negMulLog P
    rw [hlhs, hP_eq, hQ0, hR0]; simp
  · have hP_pos' : 0 < P := hP_eq ▸ hP_pos
    let w : ι → ℝ := fun i ↦ (q i + r i) / P
    have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦
      div_nonneg (add_nonneg (hq i hi) (hr i hi)) hP_pos'.le
    have hw_sum : ∑ i ∈ s, w i = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hP_pos'.ne'
    have hjq := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum
      (p := fun i ↦ q i / (q i + r i))
      (fun i hi ↦ div_nonneg (hq i hi) (add_nonneg (hq i hi) (hr i hi)))
    have hjr := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum
      (p := fun i ↦ r i / (q i + r i))
      (fun i hi ↦ div_nonneg (hr i hi) (add_nonneg (hq i hi) (hr i hi)))
    simp only [smul_eq_mul] at hjq hjr
    have havg_q : ∑ i ∈ s, w i * (q i / (q i + r i)) = Q / P := by
      calc ∑ i ∈ s, w i * (q i / (q i + r i))
          = ∑ i ∈ s, q i / P := Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [w]
            rcases (add_nonneg (hq i hi) (hr i hi)).eq_or_lt with h0 | hp
            · have hqi : q i = 0 := by linarith [hq i hi, hr i hi]
              rw [← h0, hqi]; simp
            · field_simp [hp.ne', hP_pos'.ne']
        _ = Q / P := (Finset.sum_div _ _ _).symm
    have havg_r : ∑ i ∈ s, w i * (r i / (q i + r i)) = R / P := by
      calc ∑ i ∈ s, w i * (r i / (q i + r i))
          = ∑ i ∈ s, r i / P := Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [w]
            rcases (add_nonneg (hq i hi) (hr i hi)).eq_or_lt with h0 | hp
            · have hri : r i = 0 := by linarith [hq i hi, hr i hi]
              rw [← h0, hri]; simp
            · field_simp [hp.ne', hP_pos'.ne']
        _ = R / P := (Finset.sum_div _ _ _).symm
    rw [havg_q] at hjq; rw [havg_r] at hjr
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hjq hjr) hP_pos'.le
    have hlhs_eq :
        P * ((∑ i ∈ s, w i * Real.negMulLog (q i / (q i + r i))) +
          ∑ i ∈ s, w i * Real.negMulLog (r i / (q i + r i))) =
        ∑ i ∈ s, (Real.negMulLog (q i) + Real.negMulLog (r i) - Real.negMulLog (q i + r i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [negMulLog_binary_scale (hq i hi) (hr i hi)]; dsimp only [w]; field_simp [hP_pos'.ne']
    rw [hlhs_eq, show P * (Real.negMulLog (Q / P) + Real.negMulLog (R / P)) =
      Real.negMulLog Q + Real.negMulLog R - Real.negMulLog P by
        rw [hP_eq, ← negMulLog_binary_scale hQ_nn hR_nn]] at hcomb
    exact hcomb

private lemma condEntropyRVBits_bool_mul_log_two {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq α] (P : PMF Ω) (B : Ω → Bool) (A : Ω → α) :
    InformationTheory.condEntropyRVBits P B A * Real.log 2 =
      ∑ a : α,
        (Real.negMulLog (∑ ω with A ω = a ∧ B ω = true, (P ω).toReal) +
          Real.negMulLog (∑ ω with A ω = a ∧ B ω = false, (P ω).toReal) -
          Real.negMulLog (∑ ω with A ω = a, (P ω).toReal)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [InformationTheory.condEntropyRVBits_def, div_mul_cancel₀ _ hlog2.ne',
    InformationTheory.pmfCondEntropyReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set M := P.map fun ω ↦ (B ω, A ω)
  have hM_bool : ∀ b : Bool, (M (b, a)).toReal = ∑ ω with A ω = a ∧ B ω = b, (P ω).toReal :=
    fun b ↦ by
      have heq : M (b, a) = ∑ ω with A ω = a ∧ B ω = b, P ω := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          by_cases h : A ω = a ∧ B ω = b
          · simp [h]
          · have hne : ¬((b, a) = (B ω, A ω)) := fun h' ↦
              h ⟨(Prod.mk.inj h').2.symm, (Prod.mk.inj h').1.symm⟩
            simp [h, hne]
      rw [heq, ENNReal.toReal_sum fun ω _ ↦ P.apply_ne_top ω]
  have hM_snd : (M.map Prod.snd a).toReal = ∑ ω with A ω = a, (P ω).toReal := by
    have hcomp : M.map Prod.snd = P.map A := by dsimp only [M]; rw [PMF.map_comp]; rfl
    have heq : P.map A a = ∑ ω with A ω = a, P ω := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases h : A ω = a <;> [simp [h]; simp [h, Ne.symm h]]
    rw [hcomp, heq, ENNReal.toReal_sum fun ω _ ↦ P.apply_ne_top ω]
  have hpart : (∑ ω with A ω = a, (P ω).toReal) =
      (∑ ω with A ω = a ∧ B ω = true, (P ω).toReal) +
        (∑ ω with A ω = a ∧ B ω = false, (P ω).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter fun ω ↦ A ω = a)
      (p := fun ω ↦ B ω = true)]
    congr 1 <;> (refine Finset.sum_congr (by ext ω; simp [Finset.mem_filter]) fun _ _ ↦ rfl)
  rw [Fintype.sum_bool, hM_bool true, hM_bool false, hM_snd, hpart]
  exact binary_cond_term_eq
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private lemma cauchy_inv_expectation {α : Type*} [Fintype α] (P : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 < f a) :
    1 / (∑ a : α, (P a).toReal * f a) ≤ ∑ a : α, (P a).toReal * (1 / f a) := by
  have hsum_pos : 0 < ∑ a : α, (P a).toReal * f a := by
    obtain ⟨a₀, ha₀⟩ := P.support_nonempty
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos ((P.mem_support_iff a₀).mp ha₀)
      (P.apply_ne_top a₀)) (hf a₀))
      (Finset.single_le_sum (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf a).le)
        (Finset.mem_univ a₀))
  rw [div_le_iff₀ hsum_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a ↦ Real.sqrt ((P a).toReal * f a)) (fun a ↦ Real.sqrt ((P a).toReal / f a))
  have hlhs : ∑ a : α, Real.sqrt ((P a).toReal * f a) * Real.sqrt ((P a).toReal / f a) = 1 := by
    calc ∑ a : α, Real.sqrt ((P a).toReal * f a) * Real.sqrt ((P a).toReal / f a)
        = ∑ a : α, (P a).toReal := Finset.sum_congr rfl fun a _ ↦ by
          rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (hf a).le),
            show (P a).toReal * f a * ((P a).toReal / f a) = (P a).toReal ^ 2 by
              field_simp [(hf a).ne'], Real.sqrt_sq ENNReal.toReal_nonneg]
      _ = 1 := sum_toReal_pmf_fintype P
  have hrhs1 : ∑ a : α, Real.sqrt ((P a).toReal * f a) ^ 2 = ∑ a : α, (P a).toReal * f a :=
    Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf a).le)
  have hrhs2 : ∑ a : α, Real.sqrt ((P a).toReal / f a) ^ 2 =
      ∑ a : α, (P a).toReal * (1 / f a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (hf a).le), mul_one_div]
  rw [hlhs, one_pow, hrhs1, hrhs2, mul_comm] at hcs; exact hcs

/-- **Finite-block empirical-hazard converse (Tutuncuoglu 2017, Lemma 1)**: for every
infinite-battery causal block code `C` of length `N > 0` with initial battery `B₀`, there exists
an `InterUpdatePMF` `V` satisfying energy causality $\frac{1}{q + (B_0 + 1)/N} \le \mathbb{E}[V]$,
peak AoI bound $\mathbb{E}[V] \le \mathrm{codePeakAoI}$, exact average AoI
$A_a(V) = \mathrm{codeAvgAoI}$, and output entropy rate
$\frac{1}{N} H_2(Y^N) \le R(V) + \frac{1}{N}$. -/
theorem exists_interUpdatePMF_of_infBatteryCausalCode {B₀ N M K : ℕ} (hN : 0 < N) (hM : 0 < M)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (C : InfBatteryBlockCode N M K) (hC : IsInfBatteryCausalCode B₀ C) :
    ∃ V : InterUpdatePMF,
      1 / (q + ((B₀ + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ V.firstMoment ∧
      V.firstMoment ≤ codePeakAoI q hM C ∧
      V.avgAoI = codeAvgAoI q hM C ∧
      InformationTheory.entropyRVBits
          (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM)
          (fun z ↦ z.2.2.2) / (N : ℝ) ≤
        V.timingRate + 1 / (N : ℝ) := by
  classical
  let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  let Q : PMF (Fin N → Bool) := P.map (fun z ↦ forceLastTrue z.2.2.2)
  have hQ_last : ∀ x : Fin N → Bool, Q x ≠ 0 →
      x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ : ∃ z, P z ≠ 0 ∧ forceLastTrue z.2.2.2 = x := by
      by_contra hall; push Not at hall
      exact hx (by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun z _ ↦ by
          by_cases h : x = forceLastTrue z.2.2.2
          · have hPz : P z = 0 := not_ne_iff.mp fun hp ↦ hall z hp h.symm
            simp [h, hPz]
          · simp [h])
    exact forceLastTrue_last hN _
  let n_a : ℕ → ℝ := fun a ↦ ∑ x : Fin N → Bool, (Q x).toReal * (blockAgeCount x a : ℝ)
  let m_a : ℕ → ℝ := fun a ↦ ∑ x : Fin N → Bool, (Q x).toReal * (blockCycleCount x a : ℝ)
  let U : ℝ := ∑ x : Fin N → Bool, (Q x).toReal * (blockUpdateCount x : ℝ)
  have hm_nn : ∀ a : ℕ, 0 ≤ m_a a := fun a ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (by
    calc (1 : ℝ) = ∑ x : Fin N → Bool, (Q x).toReal * 1 := by
          rw [← Finset.sum_mul, sum_toReal_pmf_fintype Q, one_mul]
      _ ≤ U := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast one_le_blockUpdateCount x)
            ENNReal.toReal_nonneg)
  have hn_succ_add : ∀ a : ℕ, n_a a = m_a a + n_a (a + 1) := fun a ↦ by
    dsimp only [n_a, m_a]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Q x = 0
    · simp [hx]
    · have hsub := blockCycleCount_cast_eq_sub hN (hQ_last x hx) a; rw [hsub]; ring
  have hn_N : n_a N = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [blockAgeCount_eq_zero_of_ge x le_rfl]; simp
  have hsum_m : ∑ a ∈ Finset.range N, m_a a = U := by
    dsimp only [m_a, U]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Q x = 0
    · simp [hx]
    · rw [← Finset.mul_sum]; congr 1
      have hnat : ∑ a ∈ Finset.range N, blockCycleCount x a =
          ∑ t : Fin N, if x t then 1 else 0 := by
        have hcard : (∑ t : Fin N, if x t then 1 else 0) =
            (Finset.univ.filter fun t : Fin N ↦ x t = true).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hcard, Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun t : Fin N ↦ x t = true)
            (t := Finset.range N) (g := blockPrevAge x)
            (fun t _ ↦ Finset.mem_range.mpr (blockPrevAge_lt x t))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [blockCycleCount, Finset.card_eq_sum_ones]
        refine Finset.sum_congr (by ext t; simp [Finset.mem_filter, and_comm]) fun _ _ ↦ rfl
      exact_mod_cast hnat.trans (blockUpdateCount_eq_sum_of_last_true hN (hQ_last x hx)).symm
  have hn_zero : n_a 0 = U := by
    have htel : ∀ k : ℕ, ∑ a ∈ Finset.range k, m_a a = n_a 0 - n_a k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; linarith [hn_succ_add k]
    have hN0 := htel N; rw [hsum_m, hn_N, sub_zero] at hN0; exact hN0.symm
  let pV : ℕ → ℝ := fun v ↦ if 1 ≤ v ∧ v ≤ N then m_a (v - 1) / U else 0
  have hpV_nn : ∀ v : ℕ, 0 ≤ pV v := fun v ↦ by
    dsimp only [pV]; split_ifs
    · exact div_nonneg (hm_nn _) hU_pos.le
    · exact le_rfl
  have hpV_out : ∀ v ∉ Finset.range (N + 1), pV v = 0 := fun v hv ↦ by
    rw [Finset.mem_range, not_lt] at hv; dsimp only [pV]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hsum_pV : ∀ f : ℕ → ℝ, (∑ v ∈ Finset.range (N + 1), pV v * f v) =
      (∑ a ∈ Finset.range N, m_a a * f (a + 1)) / U := fun f ↦ by
    rw [Finset.sum_range_succ', Finset.sum_div, show pV 0 * f 0 = 0 by simp [pV], add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haN : a < N := Finset.mem_range.mp ha; dsimp only [pV]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_le_succ (Nat.zero_le a), haN⟩ h,
      Nat.add_sub_cancel, div_mul_eq_mul_div]
  have hhasSum : HasSum (fun v ↦ ENNReal.ofReal (pV v)) 1 := by
    have h1 := hsum_pV (fun _ ↦ 1); simp only [mul_one] at h1
    rw [CompleteLattice.summable.hasSum_iff,
      tsum_eq_sum (s := Finset.range (N + 1)) fun v hv ↦ by simp [hpV_out v hv],
      ← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hpV_nn v, h1, hsum_m, div_self hU_pos.ne',
      ENNReal.ofReal_one]
  let V : InterUpdatePMF :=
    { pmf := ⟨fun v ↦ ENNReal.ofReal (pV v), hhasSum⟩
      apply_zero := by change ENNReal.ofReal (pV 0) = 0; simp [pV]
      summable_firstMoment := summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun v hv ↦ by
        change (ENNReal.ofReal (pV v)).toReal * _ = 0; simp [hpV_out v hv]
      summable_secondMoment := summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun v hv ↦ by
        change (ENNReal.ofReal (pV v)).toReal * _ = 0; simp [hpV_out v hv]
      summable_entropy := summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun v hv ↦ by
        change Real.negMulLog (ENNReal.ofReal (pV v)).toReal = 0; simp [hpV_out v hv] }
  have hV_tr : ∀ v : ℕ, (V.pmf v).toReal = pV v := fun v ↦ ENNReal.toReal_ofReal (hpV_nn v)
  have hV_m1 : V.firstMoment = (N : ℝ) / U := by
    rw [firstMoment_def, tsum_eq_sum (s := Finset.range (N + 1)) fun v hv ↦ by
      rw [hV_tr v, hpV_out v hv, zero_mul]]
    simp_rw [hV_tr]; rw [hsum_pV (fun v ↦ (v : ℝ))]; congr 1
    dsimp only [m_a]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    calc ∑ x : Fin N → Bool, ∑ a ∈ Finset.range N,
            (Q x).toReal * (blockCycleCount x a : ℝ) * ((a + 1 : ℕ) : ℝ)
        = ∑ x : Fin N → Bool, (Q x).toReal * (N : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
            by_cases hx : Q x = 0
            · simp [hx]
            · simp_rw [mul_assoc, ← Finset.mul_sum, sum_blockCycleCount_mul_succ hN (hQ_last x hx)]
      _ = (N : ℝ) := by rw [← Finset.sum_mul, sum_toReal_pmf_fintype Q, one_mul]
  have hV_m2 : V.secondMoment = 2 * (N : ℝ) * codeAvgAoI q hM C / U := by
    rw [secondMoment_def, tsum_eq_sum (s := Finset.range (N + 1)) fun v hv ↦ by
      rw [hV_tr v, hpV_out v hv, zero_mul]]
    simp_rw [hV_tr]; rw [hsum_pV (fun v ↦ (v : ℝ) ^ 2)]; congr 1
    dsimp only [m_a]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have havg : codeAvgAoI q hM C = ∑ x : Fin N → Bool, (Q x).toReal * blockAvgAoI x := by
      rw [codeAvgAoI_def,
        ← sum_toReal_mul_comp_fintype P (fun z ↦ forceLastTrue z.2.2.2) blockAvgAoI]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [blockAvgAoI_forceLastTrue]
    rw [havg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Q x = 0
    · simp [hx]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [blockAvgAoI_eq_sum_sq_div_of_last_true hN (hQ_last x hx)]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]
  have hV_avg : V.avgAoI = codeAvgAoI q hM C := by
    rw [avgAoI_def, hV_m2, hV_m1]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0, hU_pos.ne']
  have hV_peak : V.firstMoment ≤ codePeakAoI q hM C := by
    rw [hV_m1]
    have hpeak : codePeakAoI q hM C = ∑ x : Fin N → Bool, (Q x).toReal * blockPeakAoI x := by
      rw [codePeakAoI_def,
        ← sum_toReal_mul_comp_fintype P (fun z ↦ forceLastTrue z.2.2.2) blockPeakAoI]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [blockPeakAoI_def, blockPeakAoI_def, blockUpdateCount_forceLastTrue]
    rw [hpeak]
    have hmul := mul_le_mul_of_nonneg_left (cauchy_inv_expectation Q
      (f := fun x ↦ (blockUpdateCount x : ℝ)) fun x ↦ Nat.cast_pos.mpr (one_le_blockUpdateCount x))
      (Nat.cast_nonneg (α := ℝ) N)
    rw [mul_one_div, Finset.mul_sum] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun x _ ↦ by rw [blockPeakAoI_def]; ring)
  have hU_causal : U ≤ ((B₀ + 1 : ℕ) : ℝ) + (N : ℝ) * q := by
    have hU_P : U = ∑ z, (P z).toReal * (blockUpdateCount z.2.2.2 : ℝ) := by
      dsimp only [U]
      rw [← sum_toReal_mul_comp_fintype P (fun z ↦ forceLastTrue z.2.2.2)
        (fun x ↦ (blockUpdateCount x : ℝ))]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [blockUpdateCount_forceLastTrue]
    have hE_exp : (∑ z, (P z).toReal * (∑ t : Fin N, if z.2.2.1 t then (1 : ℝ) else 0)) =
        (N : ℝ) * q := by
      rw [sum_toReal_mul_comp_fintype P (fun z ↦ z.2.2.1)
        (fun e ↦ ∑ t : Fin N, if e t then (1 : ℝ) else 0),
        C.map_state_blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hslot : ∀ t : Fin N,
          ∑ e : Fin N → Bool,
            ((PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF q) e).toReal *
              (if e t then (1 : ℝ) else 0) = q := fun t ↦ by
        rw [sum_toReal_mul_comp_fintype (PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)
          (fun e ↦ e t) (fun b ↦ if b then (1 : ℝ) else 0), map_pi_eval_const, Fintype.sum_bool,
          toReal_bernoulliPMF_apply hq0.le hq1 true, toReal_bernoulliPMF_apply hq0.le hq1 false]
        simp
      simp_rw [hslot]; simp
    rw [hU_P]
    calc ∑ z, (P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)
        ≤ ∑ z, (P z).toReal * (((B₀ + 1 : ℕ) : ℝ) + ∑ t : Fin N, if z.2.2.1 t then 1 else 0) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_; rcases z with ⟨m, k, e, y⟩
          by_cases hz : P (m, k, e, y) = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hy : y = codeInputSeq C m k e := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hz
            have hlast : ∀ j : Fin N, j ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := fun j ↦ by
              change j.1 ≤ N - 1; have := j.2; omega
            have hc := hC m k e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
            have hcnt_le : blockUpdateCount y ≤ 1 + ∑ j : Fin N, if y j then 1 else 0 := by
              rw [blockUpdateCount_def]
              have hfull : (∑ j : Fin N, if y j then (1 : ℕ) else 0) =
                  ∑ t ∈ Finset.range N, extBoolBlock y t := by
                symm; rw [← Fin.sum_univ_eq_sum_range (extBoolBlock y)]
                exact Finset.sum_congr rfl fun t _ ↦ by simp [extBoolBlock_apply, t.2]
              have := Finset.sum_le_sum_of_subset (f := extBoolBlock y)
                (Finset.range_mono (Nat.sub_le N 1))
              omega
            have hfilt_eq : ∀ f : Fin N → Bool,
                (∑ j : Fin N with j ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, if f j then 1 else 0) =
                  ∑ j : Fin N, if f j then 1 else 0 := fun f ↦
              Finset.sum_congr (by ext j; simp [hlast j]) fun _ _ ↦ rfl
            rw [hfilt_eq, hfilt_eq, ← hy] at hc
            have hcast : (blockUpdateCount y : ℝ) ≤
                ((B₀ + 1 + ∑ j : Fin N, if e j then (1 : ℕ) else 0 : ℕ) : ℝ) := by
              exact_mod_cast
                (by omega : blockUpdateCount y ≤ B₀ + 1 + ∑ j : Fin N, if e j then 1 else 0)
            push_cast at hcast ⊢
            simpa only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hcast
      _ = ((B₀ + 1 : ℕ) : ℝ) * (∑ z, (P z).toReal) +
            ∑ z, (P z).toReal * (∑ t : Fin N, if z.2.2.1 t then (1 : ℝ) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_comm _ ((B₀ + 1 : ℕ) : ℝ), ← Finset.mul_sum]
      _ = ((B₀ + 1 : ℕ) : ℝ) + (N : ℝ) * q := by rw [sum_toReal_pmf_fintype P, mul_one, hE_exp]
  have hV_causal : 1 / (q + ((B₀ + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ V.firstMoment := by
    rw [hV_m1]; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_div_iff₀ (by positivity) hU_pos, one_mul]
    calc U ≤ ((B₀ + 1 : ℕ) : ℝ) + (N : ℝ) * q := hU_causal
      _ = (N : ℝ) * (q + ((B₀ + 1 : ℕ) : ℝ) / (N : ℝ)) := by field_simp [hNpos.ne']; ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hHQ_le : InformationTheory.entropyRVBits Q id ≤ U * V.entropyBits := by
    have hchain := InformationTheory.entropyRVBits_pi_fin Q (fun (t : Fin N) (x : Fin N →
      Bool) ↦ x t)
    have hstep : ∀ t : Fin N,
        InformationTheory.condEntropyRVBits Q (fun x ↦ x t)
            (fun x (j : Fin t.1) ↦ x ⟨j.1, j.2.trans t.2⟩) ≤
          InformationTheory.condEntropyRVBits Q (fun x ↦ x t)
            (fun x ↦ (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N)) := fun t ↦ by
      let g : (Fin t.1 → Bool) → Fin N := fun pref ↦
        let x' : Fin N → Bool := fun j ↦ if h : j.1 < t.1 then pref ⟨j.1, h⟩ else false
        ⟨blockPrevAge x' t, blockPrevAge_lt x' t⟩
      have hcomp : (fun x : Fin N → Bool ↦ (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N)) =
          g ∘ fun x (j : Fin t.1) ↦ x ⟨j.1, j.2.trans t.2⟩ := funext fun x ↦
        Fin.ext (by
          dsimp only [Function.comp, g]
          exact (blockPrevAge_congr_prefix t fun j ↦ by simp [j.2]).symm)
      rw [hcomp]; exact InformationTheory.condEntropyRVBits_le_comp_right Q _ _ g
    have hsum_le : InformationTheory.entropyRVBits Q id * Real.log 2 ≤
        ∑ a : Fin N,
          (Real.negMulLog (m_a a.1) + Real.negMulLog (n_a (a.1 +
            1)) - Real.negMulLog (n_a a.1)) := by
      have h1 : InformationTheory.entropyRVBits Q id * Real.log 2 ≤
          ∑ t : Fin N, InformationTheory.condEntropyRVBits Q (fun x ↦ x t)
            (fun x ↦ (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N)) * Real.log 2 := by
        change InformationTheory.entropyRVBits Q (fun ω k ↦ ω k) * Real.log 2 ≤ _
        rw [hchain, Finset.sum_mul]
        exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hstep t) hlog2.le
      refine h1.trans ?_; simp_rw [condEntropyRVBits_bool_mul_log_two]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      let qt : Fin N → ℝ := fun t ↦
        ∑ x with (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a ∧ x t = true, (Q x).toReal
      let rt : Fin N → ℝ := fun t ↦
        ∑ x with (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a ∧ x t = false, (Q x).toReal
      have hpt : ∀ t : Fin N,
          (∑ x with (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a, (Q x).toReal) =
            qt t + rt t := fun t ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter fun x : Fin N → Bool ↦
            (⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a) (p := fun x ↦ x t = true)]
        congr 1 <;> (refine Finset.sum_congr (by ext x; simp [Finset.mem_filter]) fun _ _ ↦ rfl)
      have hsum_qt : ∑ t : Fin N, qt t = m_a a.1 := by
        dsimp only [qt, m_a]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [blockCycleCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : blockPrevAge x t = a.1 ∧ x t = true
        · simp [h.1, h.2]
        · have h' : ¬((⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a ∧ x t = true) :=
            fun hc ↦ h ⟨congrArg Fin.val hc.1, hc.2⟩
          simp [h, h']
      have hsum_rt : ∑ t : Fin N, rt t = n_a (a.1 + 1) := by
        dsimp only [rt, n_a]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : Q x = 0
        · simp [hx]
        · rw [blockAgeCount_succ_eq_zeroCount hN (hQ_last x hx) a.1, blockZeroCount,
            Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases h : blockPrevAge x t = a.1 ∧ x t = false
          · simp [h.1, h.2]
          · have h' : ¬((⟨blockPrevAge x t, blockPrevAge_lt x t⟩ : Fin N) = a ∧ x t = false) :=
              fun hc ↦ h ⟨congrArg Fin.val hc.1, hc.2⟩
            simp [h, h']
      have hsum_pt : ∑ t : Fin N, (qt t + rt t) = n_a a.1 := by
        rw [Finset.sum_add_distrib, hsum_qt, hsum_rt, ← hn_succ_add a.1]
      simp_rw [hpt]
      have hbin := sum_binary_negMulLog_le (s := (Finset.univ : Finset (Fin N))) (q := qt) (r := rt)
        (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      simpa only [hsum_qt, hsum_rt, hsum_pt] using hbin
    have htel_ent :
        (∑ a : Fin N, (Real.negMulLog (m_a a.1) + Real.negMulLog (n_a (a.1 + 1)) -
          Real.negMulLog (n_a a.1))) =
        U * V.entropyBits * Real.log 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun a ↦
        Real.negMulLog (m_a a) + Real.negMulLog (n_a (a + 1)) - Real.negMulLog (n_a a))]
      have hsplit : ∀ k : ℕ,
          ∑ a ∈ Finset.range k,
            (Real.negMulLog (m_a a) + Real.negMulLog (n_a (a + 1)) - Real.negMulLog (n_a a)) =
          (∑ a ∈ Finset.range k, Real.negMulLog (m_a a)) + Real.negMulLog (n_a k) -
            Real.negMulLog (n_a 0) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
      rw [hsplit N, hn_N, Real.negMulLog_zero, add_zero, hn_zero]
      have hV_ent : V.entropyBits * Real.log 2 =
        ∑ a ∈ Finset.range N, Real.negMulLog (m_a a / U) := by
        rw [entropyBits_def, div_mul_cancel₀ _ hlog2.ne',
          tsum_eq_sum (s := Finset.range (N + 1)) fun v hv ↦ by
            rw [hV_tr v, hpV_out v hv, Real.negMulLog_zero]]
        simp_rw [hV_tr]; rw [Finset.sum_range_succ', show Real.negMulLog (pV 0) = 0 by simp [pV],
          add_zero]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haN : a < N := Finset.mem_range.mp ha; dsimp only [pV]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.succ_le_succ (Nat.zero_le a), haN⟩ h,
          Nat.add_sub_cancel]
      rw [mul_assoc, hV_ent, Finset.mul_sum]
      have hscale : ∀ a ∈ Finset.range N,
          U * Real.negMulLog (m_a a / U) =
            Real.negMulLog (m_a a) - (m_a a / U) * Real.negMulLog U := fun a _ ↦ by
        have h1 := Real.negMulLog_mul U (m_a a / U)
        rw [mul_div_cancel₀ _ hU_pos.ne'] at h1; linarith
      rw [Finset.sum_congr rfl hscale, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, hsum_m, div_self hU_pos.ne', one_mul]
    rw [htel_ent] at hsum_le; exact le_of_mul_le_mul_right hsum_le hlog2
  have hHY_le : InformationTheory.entropyRVBits P (fun z ↦ z.2.2.2) / (N : ℝ) ≤
      V.timingRate + 1 / (N : ℝ) := by
    have h1 := entropyRVBits_le_forceLastTrue_add_one hN P (fun z ↦ z.2.2.2)
    have h2 : InformationTheory.entropyRVBits P (forceLastTrue ∘ fun z ↦ z.2.2.2) =
        InformationTheory.entropyRVBits Q id := by
      rw [InformationTheory.entropyRVBits_def, InformationTheory.entropyRVBits_def, PMF.map_id]; rfl
    rw [h2] at h1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrate : U * V.entropyBits / (N : ℝ) = V.timingRate := by
      rw [timingRate_def, hV_m1]; field_simp [hNpos.ne', hU_pos.ne']
    rw [← hrate, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  exact ⟨V, hV_causal, hV_peak, hV_avg, hHY_le⟩

/-- **Theorem 1 Converse** (`isit_final.tex:139-147`, Eq. (9)): any operationally achievable rate
`R` under infinite battery and AoI constraints `(c_p, c_a)` satisfies
`R ≤ ageConstrainedCapacity c_p c_a q`. -/
theorem rate_le_ageConstrainedCapacity_of_isInfBatteryRateAchievable
    {c_p c_a q R : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hach : IsInfBatteryRateAchievable c_p c_a q R) :
    R ≤ ageConstrainedCapacity c_p c_a q := by
  rcases hach with ⟨_, M, K, hM, C, hC, herr, hlim⟩
  have hbound : ∀ δ > 0, R ≤ ageConstrainedCapacity (c_p + δ) (c_a + δ) q + δ := by
    intro δ hδ
    let errSeq : ℕ → ℝ := fun N ↦
      (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)
    let rem : ℕ → ℝ := fun N ↦ 2 / (N : ℝ) + errSeq N * ((1 + 1 / (N : ℝ)) / (1 - errSeq N))
    have hinv_t : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hq'_t : Tendsto (fun N : ℕ ↦ q + 1 / (N : ℝ)) atTop (𝓝 q) := by
      simpa using tendsto_const_nhds.add hinv_t
    have hrem_t : Tendsto rem atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [rem] using h1.add (by
        simpa using herr.mul ((tendsto_const_nhds.add hinv_t).div
          (tendsto_const_nhds.sub herr) (by norm_num)))
    have hmain := ageConstrainedCapacity_upperSemicontinuous (c_p := c_p + δ) (c_a := c_a + δ)
      (q := q) hq0 (c_p' := fun _ ↦ c_p + δ) (c_a' := fun _ ↦ c_a + δ)
      (q' := fun N ↦ q + 1 / (N : ℝ)) (δ := rem) tendsto_const_nhds tendsto_const_nhds hq'_t
      hrem_t (R := R - δ) ?_
    · linarith
    · filter_upwards [hlim δ hδ, herr.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop 1] with N ⟨hR_N, hpeak_N, havg_N⟩ herr_lt hN1
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      let PN := (C N).blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)
      obtain ⟨V, hV_q, hV_p, hV_a, hV_H⟩ :=
        exists_interUpdatePMF_of_infBatteryCausalCode hN1 (hM N) hq0 hq1 (C N) (hC N)
      have hV_mem : V ∈ ageFeasibleSet (c_p + δ) (c_a + δ) (q + 1 / (N : ℝ)) := by
        rw [mem_ageFeasibleSet_iff, ← V.avgAoI_le_iff]
        exact ⟨by positivity, hV_a.le.trans havg_N, by simpa using hV_q, hV_p.trans hpeak_N⟩
      have hcap := timingRate_le_ageConstrainedCapacity hV_mem
      have hfano := (C N).one_sub_blockAvgError_mul_logb_le
        (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)
      have hmi_le : InformationTheory.condMutualInfoRVBits PN Prod.fst (fun z ↦ z.2.2.2)
          (fun _ ↦ ()) ≤ InformationTheory.entropyRVBits PN (fun z ↦ z.2.2.2) := by
        rw [InformationTheory.condMutualInfoRVBits_comm,
          InformationTheory.condMutualInfoRVBits_eq_cond_sub,
          InformationTheory.condEntropyRVBits_unit_right]
        linarith [InformationTheory.condEntropyRVBits_nonneg PN (fun z ↦ z.2.2.2)
          (fun z ↦ (z.1, ()))]
      have herr_bd : errSeq N * Real.logb 2 (M N) / (N : ℝ) ≤
          errSeq N * ((1 + 1 / (N : ℝ)) / (1 - errSeq N)) := by
        simpa only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using
          (C N).blockAvgError_mul_logb_div_le hN1 (hM N)
            (InformationTheory.bernoulliPMF q) noiselessBinaryChannel herr_lt
      have hdiv_fano : (1 - errSeq N) * (Real.logb 2 (M N) / (N : ℝ)) ≤
          V.timingRate + 2 / (N : ℝ) := by
        have h1 : (1 - errSeq N) * Real.logb 2 (M N) / (N : ℝ) ≤
            (InformationTheory.entropyRVBits PN (fun z ↦ z.2.2.2) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hNpos.le
        rw [mul_div_assoc, add_div] at h1
        linarith [h1, hV_H, show (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
      have hsplit : Real.logb 2 (M N) / (N : ℝ) =
          (1 - errSeq N) * (Real.logb 2 (M N) / (N : ℝ)) +
            errSeq N * Real.logb 2 (M N) / (N : ℝ) := by ring
      dsimp only [rem]; linarith
  exact ageConstrainedCapacity_upperSemicontinuous (c_p := c_p) (c_a := c_a) (q := q) hq0
    (c_p' := fun n ↦ c_p + 1 / ((n : ℝ) + 1)) (c_a' := fun n ↦ c_a + 1 / ((n : ℝ) + 1))
    (q' := fun _ ↦ q) (δ := fun n ↦ 1 / ((n : ℝ) + 1))
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun n ↦ hbound (1 / ((n : ℝ) + 1)) (by positivity))

end EmpiricalHazardConverse

end Papers.arxiv_2202_11682

end
