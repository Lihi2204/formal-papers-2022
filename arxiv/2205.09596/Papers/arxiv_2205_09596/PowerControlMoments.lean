module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongliang Jing, Yongzhao Li, Andrew W.
   Eckford, "An Extended Kalman Filter for Distance Estimation and Power Control in Mobile
   Molecular Communication", arXiv:2205.09596 (v1), https://arxiv.org/abs/2205.09596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power Control and OOK ISI Moment Derivations

This module formalizes the transmitter power control law and statistical moment derivations
for on-off keying (OOK) molecular communication with inter-symbol interference (ISI) and
signal-dependent counting noise under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2205_09596

/-! ### Power Control Law and Received Molecule Stabilization -/

/-- Expected total number of molecules measured at the receiver after `k` transmission slots
with release counts `N_tx` and discrete channel impulse response probabilities `P`. -/
@[expose] def expectedReceivedMolecules (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, N_tx i * P (k - i)

theorem expectedReceivedMolecules_apply (N_tx P : ℕ → ℝ) (k : ℕ) :
    expectedReceivedMolecules N_tx P k = ∑ i ∈ Finset.range k, N_tx i * P (k - i) := rfl

/-- At slot `0`, no prior transmissions have occurred, so the expected molecule sum is zero. -/
theorem expectedReceivedMolecules_zero (N_tx P : ℕ → ℝ) :
    expectedReceivedMolecules N_tx P 0 = 0 := by
  simp [expectedReceivedMolecules_apply]

/-- Decomposition of expected received molecules at slot `k + 1` into the current-slot signal
`N_tx k * P 1` and the accumulated ISI from earlier slots `0, ..., k - 1`. -/
theorem expectedReceivedMolecules_succ (N_tx P : ℕ → ℝ) (k : ℕ) :
    expectedReceivedMolecules N_tx P (k + 1) =
      N_tx k * P 1 + ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i) := by
  rw [expectedReceivedMolecules_apply, Finset.sum_range_succ, Nat.add_sub_cancel_left, add_comm]

/-- Nonnegativity of expected received molecules for nonnegative releases and probabilities. -/
theorem expectedReceivedMolecules_nonneg {N_tx P : ℕ → ℝ} {k : ℕ}
    (hN : ∀ i < k, 0 ≤ N_tx i) (hP : ∀ i < k, 0 ≤ P (k - i)) :
    0 ≤ expectedReceivedMolecules N_tx P k := by
  rw [expectedReceivedMolecules_apply]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hN i (Finset.mem_range.mp hi))
    (hP i (Finset.mem_range.mp hi))

/-- Transmitter power control release law choosing `N_tx k` so that the expected received
molecule count at slot `k + 1` equals `N_target`. -/
@[expose] def powerControlMolecules (N_target : ℝ) (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / P 1) * (N_target - ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i))

theorem powerControlMolecules_apply (N_target : ℝ) (N_tx P : ℕ → ℝ) (k : ℕ) :
    powerControlMolecules N_target N_tx P k =
      (1 / P 1) * (N_target - ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i)) := rfl

/-- Initial power control release at slot `0` reduces to `N_target / P 1` since no ISI exists. -/
theorem powerControlMolecules_zero (N_target : ℝ) (N_tx P : ℕ → ℝ) :
    powerControlMolecules N_target N_tx P 0 = N_target / P 1 := by
  rw [powerControlMolecules_apply, Finset.range_zero, Finset.sum_empty, sub_zero, one_div,
    inv_mul_eq_div]

/-- Stabilizing property of the power control law: when `P 1 ≠ 0` and
`N_tx k = powerControlMolecules N_target N_tx P k`, the expected received molecules at
slot `k + 1` equal `N_target`. -/
theorem expectedReceivedMolecules_powerControl {N_target : ℝ} {N_tx P : ℕ → ℝ} {k : ℕ}
    (hP : P 1 ≠ 0) (hctrl : N_tx k = powerControlMolecules N_target N_tx P k) :
    expectedReceivedMolecules N_tx P (k + 1) = N_target := by
  rw [expectedReceivedMolecules_succ, hctrl, powerControlMolecules_apply]
  field_simp [hP]
  ring

/-- Nonnegativity of `powerControlMolecules` when `0 < P 1` and residual ISI `≤ N_target`. -/
theorem powerControlMolecules_nonneg {N_target : ℝ} {N_tx P : ℕ → ℝ} {k : ℕ}
    (hP : 0 < P 1) (hisi : ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i) ≤ N_target) :
    0 ≤ powerControlMolecules N_target N_tx P k := by
  rw [powerControlMolecules_apply]
  exact mul_nonneg (one_div_nonneg.mpr hP.le) (sub_nonneg.mpr hisi)

/-! ### Single-Slot OOK Bernoulli(1/2) ISI Moments -/

/-- Conditional mean of single-slot ISI molecules given OOK bit `b`. -/
@[expose] def isiSlotCondMean (n p : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) * (n * p)

theorem isiSlotCondMean_apply (n p : ℝ) (b : Bool) :
    isiSlotCondMean n p b = (if b then 1 else 0) * (n * p) := rfl

/-- Conditional variance of single-slot ISI molecules given OOK bit `b`. -/
@[expose] def isiSlotCondVar (n p : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) * (n * p * (1 - p))

theorem isiSlotCondVar_apply (n p : ℝ) (b : Bool) :
    isiSlotCondVar n p b = (if b then 1 else 0) * (n * p * (1 - p)) := rfl

/-- Conditional second moment of single-slot ISI molecules given OOK bit `b`. -/
@[expose] def isiSlotCondSecondMoment (n p : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) * (n * p * (1 - p) + (n * p) ^ 2)

theorem isiSlotCondSecondMoment_apply (n p : ℝ) (b : Bool) :
    isiSlotCondSecondMoment n p b = (if b then 1 else 0) * (n * p * (1 - p) + (n * p) ^ 2) := rfl

/-- Conditional second moment equals conditional variance plus squared conditional mean. -/
theorem isiSlotCondSecondMoment_eq_condVar_add_sq (n p : ℝ) (b : Bool) :
    isiSlotCondSecondMoment n p b = isiSlotCondVar n p b + (isiSlotCondMean n p b) ^ 2 := by
  cases b <;> simp [isiSlotCondSecondMoment_apply, isiSlotCondVar_apply, isiSlotCondMean_apply]

/-- Unconditional single-slot ISI mean under equiprobable OOK modulation. -/
@[expose] def isiSlotMean (n p : ℝ) : ℝ :=
  (1 / 2) * (n * p)

theorem isiSlotMean_apply (n p : ℝ) : isiSlotMean n p = (1 / 2) * (n * p) := rfl

/-- Unconditional single-slot ISI second moment under equiprobable OOK modulation. -/
@[expose] def isiSlotSecondMoment (n p : ℝ) : ℝ :=
  (1 / 2) * (n * p * (1 - p) + (n * p) ^ 2)

theorem isiSlotSecondMoment_apply (n p : ℝ) :
    isiSlotSecondMoment n p = (1 / 2) * (n * p * (1 - p) + (n * p) ^ 2) := rfl

/-- Unconditional single-slot ISI variance under equiprobable OOK modulation. -/
@[expose] def isiSlotVariance (n p : ℝ) : ℝ :=
  (1 / 2) * (n * p * (1 - p)) + (1 / 4) * (n * p) ^ 2

theorem isiSlotVariance_apply (n p : ℝ) :
    isiSlotVariance n p = (1 / 2) * (n * p * (1 - p)) + (1 / 4) * (n * p) ^ 2 := rfl

/-- Law of Total Expectation for a single OOK ISI slot with equal prior probabilities `1 / 2`. -/
theorem isiSlotMean_eq_uniform_expectation (n p : ℝ) :
    (1 / 2 : ℝ) * isiSlotCondMean n p true + (1 / 2 : ℝ) * isiSlotCondMean n p false =
      isiSlotMean n p := by
  simp [isiSlotCondMean_apply, isiSlotMean_apply]

/-- Law of Total Expectation for the second moment of a single OOK ISI slot. -/
theorem isiSlotSecondMoment_eq_uniform_expectation (n p : ℝ) :
    (1 / 2 : ℝ) * isiSlotCondSecondMoment n p true +
        (1 / 2 : ℝ) * isiSlotCondSecondMoment n p false =
      isiSlotSecondMoment n p := by
  simp [isiSlotCondSecondMoment_apply, isiSlotSecondMoment_apply]

/-- Single-slot ISI variance identity `E[X^2] - (E[X])^2 = Var(X)`. -/
theorem isiSlotSecondMoment_sub_mean_sq (n p : ℝ) :
    isiSlotSecondMoment n p - (isiSlotMean n p) ^ 2 = isiSlotVariance n p := by
  rw [isiSlotSecondMoment_apply, isiSlotMean_apply, isiSlotVariance_apply]
  ring

/-- Law of Total Variance for a single OOK ISI slot: `Var(X) = E[Var(X | B)] + Var(E[X | B])`. -/
theorem isiSlotVariance_eq_total_variance (n p : ℝ) :
    ((1 / 2 : ℝ) * isiSlotCondVar n p true + (1 / 2 : ℝ) * isiSlotCondVar n p false) +
        ((1 / 2 : ℝ) * (isiSlotCondMean n p true - isiSlotMean n p) ^ 2 +
          (1 / 2 : ℝ) * (isiSlotCondMean n p false - isiSlotMean n p) ^ 2) =
      isiSlotVariance n p := by
  simp only [isiSlotCondVar_apply, isiSlotCondMean_apply, isiSlotMean_apply,
    isiSlotVariance_apply, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Single-slot ISI variance is nonnegative when `0 ≤ n` and `0 ≤ p ≤ 1`. -/
theorem isiSlotVariance_nonneg {n p : ℝ} (hn : 0 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ isiSlotVariance n p := by
  rw [isiSlotVariance_apply]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (n * p * (1 - p)) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hn hp0) (sub_nonneg.mpr hp1))
  have h2 : 0 ≤ (1 / 4 : ℝ) * (n * p) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-! ### Multi-Slot Uniform OOK Bit Sequence Expectation and Total Variance -/

/-- Expectation of a functional over equiprobable independent OOK bit sequences
`b : Fin m → Bool` with uniform weight `(1 / 2) ^ m`. -/
@[expose] def uniformBitSeqExpectation (m : ℕ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, f b

theorem uniformBitSeqExpectation_apply (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    uniformBitSeqExpectation m f = (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, f b := rfl

/-- Variance of a functional over equiprobable independent OOK bit sequences `b : Fin m → Bool`. -/
@[expose] def uniformBitSeqVariance (m : ℕ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  uniformBitSeqExpectation m (fun b ↦ (f b - uniformBitSeqExpectation m f) ^ 2)

theorem uniformBitSeqVariance_apply (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    uniformBitSeqVariance m f =
      uniformBitSeqExpectation m (fun b ↦ (f b - uniformBitSeqExpectation m f) ^ 2) := rfl

/-- Conditional mean of total ISI given the `m` prior OOK bits `b : Fin m → Bool`. -/
@[expose] def totalISICondMean (N_tx P : ℕ → ℝ) (m : ℕ) (b : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, (if b i then 1 else 0) * (N_tx i.1 * P (m + 1 - i.1))

theorem totalISICondMean_apply (N_tx P : ℕ → ℝ) (m : ℕ) (b : Fin m → Bool) :
    totalISICondMean N_tx P m b =
      ∑ i : Fin m, (if b i then 1 else 0) * (N_tx i.1 * P (m + 1 - i.1)) := rfl

/-- Conditional variance of total ISI given the `m` prior OOK bits `b : Fin m → Bool`. -/
@[expose] def totalISICondVar (N_tx P : ℕ → ℝ) (m : ℕ) (b : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, (if b i then 1 else 0) * (N_tx i.1 * P (m + 1 - i.1) * (1 - P (m + 1 - i.1)))

theorem totalISICondVar_apply (N_tx P : ℕ → ℝ) (m : ℕ) (b : Fin m → Bool) :
    totalISICondVar N_tx P m b =
      ∑ i : Fin m,
        (if b i then 1 else 0) * (N_tx i.1 * P (m + 1 - i.1) * (1 - P (m + 1 - i.1))) := rfl

private def flipBitAt {m : ℕ} (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun b := Function.update b i (!b i)
  invFun b := Function.update b i (!b i)
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

private lemma two_mul_sum_bitIndicator {m : ℕ} (i : Fin m) :
    2 * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) = (2 : ℝ) ^ m := by
  have hflip :
      ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) =
        ∑ b : Fin m → Bool, (if !b i then (1 : ℝ) else 0) := by
    refine (Equiv.sum_comp (flipBitAt i) (fun b ↦ if b i then (1 : ℝ) else 0)).symm.trans ?_
    exact Finset.sum_congr rfl fun b _ ↦ by simp [flipBitAt]
  calc
    2 * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0)
        = (∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0)) +
            ∑ b : Fin m → Bool, (if !b i then (1 : ℝ) else 0) := by linarith
    _ = ∑ b : Fin m → Bool, ((if b i then (1 : ℝ) else 0) + (if !b i then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ _b : Fin m → Bool, (1 : ℝ) :=
          Finset.sum_congr rfl fun b _ ↦ by cases b i <;> simp
    _ = (2 : ℝ) ^ m := by simp

private lemma uniformBitSeqExpectation_bitIndicator {m : ℕ} (i : Fin m) :
    uniformBitSeqExpectation m (fun b ↦ if b i then (1 : ℝ) else 0) = 1 / 2 := by
  rw [uniformBitSeqExpectation_apply]
  have h2 : 2 * ((1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0)) = 1 := by
    calc
      2 * ((1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0))
          = (1 / 2 : ℝ) ^ m * (2 * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0)) := by ring
      _ = (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul_sum_bitIndicator i]
      _ = ((1 / 2 : ℝ) * 2) ^ m := by rw [← mul_pow]
      _ = 1 := by norm_num
  linarith

private lemma uniformBitSeqExpectation_bitIndicator_mul {m : ℕ} (i j : Fin m) :
    uniformBitSeqExpectation m
        (fun b ↦ (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) =
      if i = j then 1 / 2 else 1 / 4 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsq :
        (fun b : Fin m → Bool ↦ (if b i then (1 : ℝ) else 0) * (if b i then (1 : ℝ) else 0)) =
          fun b ↦ if b i then (1 : ℝ) else 0 := by
      funext b; cases b i <;> simp
    rw [hsq]
    exact uniformBitSeqExpectation_bitIndicator i
  · simp only [hij, ↓reduceIte]
    have hflip :
        ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0) =
          ∑ b : Fin m → Bool, (if !b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0) := by
      refine (Equiv.sum_comp (flipBitAt i)
        (fun b ↦ (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0))).symm.trans ?_
      exact Finset.sum_congr rfl fun b _ ↦ by simp [flipBitAt, Ne.symm hij]
    have hsum :
        2 * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0) =
          ∑ b : Fin m → Bool, (if b j then (1 : ℝ) else 0) := by
      calc
        2 * ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)
            = (∑ b : Fin m → Bool,
                (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) +
              ∑ b : Fin m → Bool,
                (if !b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0) := by linarith
        _ = ∑ b : Fin m → Bool,
              ((if b i then (1 : ℝ) else 0) + (if !b i then (1 : ℝ) else 0)) *
                (if b j then (1 : ℝ) else 0) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ b : Fin m → Bool, (if b j then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun b _ ↦ by cases b i <;> simp
    have h2 :
        2 * uniformBitSeqExpectation m
          (fun b ↦ (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) =
          uniformBitSeqExpectation m (fun b ↦ if b j then (1 : ℝ) else 0) := by
      rw [uniformBitSeqExpectation_apply, uniformBitSeqExpectation_apply]
      calc
        2 * ((1 / 2 : ℝ) ^ m *
              ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0))
            = (1 / 2 : ℝ) ^ m *
                (2 * ∑ b : Fin m → Bool,
                  (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) := by ring
        _ = (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, (if b j then (1 : ℝ) else 0) := by rw [hsum]
    rw [uniformBitSeqExpectation_bitIndicator j] at h2
    linarith

private lemma uniformBitSeqExpectation_const (m : ℕ) (c : ℝ) :
    uniformBitSeqExpectation m (fun _ ↦ c) = c := by
  rw [uniformBitSeqExpectation_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m * c) = ((1 / 2 : ℝ) * 2) ^ m * c := by
      rw [← mul_assoc, ← mul_pow]
    _ = c := by norm_num

private lemma uniformBitSeqVariance_eq_expectation_sq_sub_sq (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    uniformBitSeqVariance m f =
      uniformBitSeqExpectation m (fun b ↦ (f b) ^ 2) - (uniformBitSeqExpectation m f) ^ 2 := by
  set μ := uniformBitSeqExpectation m f
  change (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, (f b - μ) ^ 2 =
    (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, (f b) ^ 2 - μ ^ 2
  have hexp :
      ∑ b : Fin m → Bool, (f b - μ) ^ 2 =
        (∑ b : Fin m → Bool, (f b) ^ 2) - 2 * μ * (∑ b : Fin m → Bool, f b) +
          ∑ _b : Fin m → Bool, μ ^ 2 := by
    have hterm : ∀ b : Fin m → Bool, (f b - μ) ^ 2 = (f b) ^ 2 - 2 * μ * f b + μ ^ 2 := fun b ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : (1 / 2 : ℝ) ^ m * ∑ _b : Fin m → Bool, μ ^ 2 = μ ^ 2 :=
    uniformBitSeqExpectation_const m (μ ^ 2)
  rw [hexp, mul_add, mul_sub, hconst]
  have hmid : (1 / 2 : ℝ) ^ m * (2 * μ * ∑ b : Fin m → Bool, f b) = 2 * μ * μ := by
    have hμ : (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, f b = μ := rfl
    calc
      (1 / 2 : ℝ) ^ m * (2 * μ * ∑ b : Fin m → Bool, f b)
          = 2 * μ * ((1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, f b) := by ring
      _ = 2 * μ * μ := by rw [hμ]
  rw [hmid]
  ring

/-- Law of Total Expectation for total ISI across `m` equiprobable OOK prior slots. -/
theorem uniformBitSeqExpectation_totalISICondMean (N_tx P : ℕ → ℝ) (m : ℕ) :
    uniformBitSeqExpectation m (totalISICondMean N_tx P m) =
      (1 / 2) * ∑ i ∈ Finset.range m, N_tx i * P (m + 1 - i) := by
  rw [uniformBitSeqExpectation_apply]
  simp_rw [totalISICondMean_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm :
      ∀ i : Fin m,
        (1 / 2 : ℝ) ^ m *
            ∑ b : Fin m → Bool, (if b i then (1 : ℝ) else 0) * (N_tx i.1 * P (m + 1 - i.1)) =
          (1 / 2 : ℝ) * (N_tx i.1 * P (m + 1 - i.1)) := by
    intro i
    rw [← Finset.sum_mul, ← mul_assoc, ← uniformBitSeqExpectation_apply,
      uniformBitSeqExpectation_bitIndicator i]
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun i ↦ N_tx i * P (m + 1 - i)]

/-- Unconditional expectation of conditional ISI variance across `m` equiprobable OOK slots. -/
theorem uniformBitSeqExpectation_totalISICondVar (N_tx P : ℕ → ℝ) (m : ℕ) :
    uniformBitSeqExpectation m (totalISICondVar N_tx P m) =
      ∑ i ∈ Finset.range m, (1 / 2) * (N_tx i * P (m + 1 - i) * (1 - P (m + 1 - i))) := by
  rw [uniformBitSeqExpectation_apply]
  simp_rw [totalISICondVar_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm :
      ∀ i : Fin m,
        (1 / 2 : ℝ) ^ m *
            ∑ b : Fin m → Bool,
              (if b i then (1 : ℝ) else 0) *
                (N_tx i.1 * P (m + 1 - i.1) * (1 - P (m + 1 - i.1))) =
          (1 / 2 : ℝ) * (N_tx i.1 * P (m + 1 - i.1) * (1 - P (m + 1 - i.1))) := by
    intro i
    rw [← Finset.sum_mul, ← mul_assoc, ← uniformBitSeqExpectation_apply,
      uniformBitSeqExpectation_bitIndicator i]
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ (1 / 2) * (N_tx i * P (m + 1 - i) * (1 - P (m + 1 - i)))) m

/-- Variance of the conditional ISI mean across `m` equiprobable independent OOK prior slots. -/
theorem uniformBitSeqVariance_totalISICondMean (N_tx P : ℕ → ℝ) (m : ℕ) :
    uniformBitSeqVariance m (totalISICondMean N_tx P m) =
      ∑ i ∈ Finset.range m, (1 / 4) * (N_tx i * P (m + 1 - i)) ^ 2 := by
  let w : Fin m → ℝ := fun i ↦ N_tx i.1 * P (m + 1 - i.1)
  rw [uniformBitSeqVariance_eq_expectation_sq_sub_sq]
  have hsq_exp :
      uniformBitSeqExpectation m (fun b ↦ (totalISICondMean N_tx P m b) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 / 2 : ℝ) else 1 / 4) * (w i * w j) := by
    rw [uniformBitSeqExpectation_apply]
    have hsq :
        ∀ b : Fin m → Bool,
          (totalISICondMean N_tx P m b) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m,
              ((if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) * (w i * w j) := by
      intro b
      rw [totalISICondMean_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, ← uniformBitSeqExpectation_apply,
      uniformBitSeqExpectation_bitIndicator_mul i j]
  have hmean_sq :
      (uniformBitSeqExpectation m (totalISICondMean N_tx P m)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (1 / 4 : ℝ) * (w i * w j) := by
    rw [uniformBitSeqExpectation_totalISICondMean, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, sq,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
  rw [hsq_exp, hmean_sq, ← Finset.sum_sub_distrib]
  have hrow :
      ∀ i : Fin m,
        (∑ j : Fin m, (if i = j then (1 / 2 : ℝ) else 1 / 4) * (w i * w j)) -
            (∑ j : Fin m, (1 / 4 : ℝ) * (w i * w j)) =
          (1 / 4 : ℝ) * (w i) ^ 2 := by
    intro i
    rw [← Finset.sum_sub_distrib]
    have hdiff :
        ∀ j : Fin m,
          (if i = j then (1 / 2 : ℝ) else 1 / 4) * (w i * w j) - (1 / 4 : ℝ) * (w i * w j) =
            if j = i then (1 / 4 : ℝ) * (w i) ^ 2 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp [hij, Ne.symm hij]
    simp_rw [hdiff]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine (Finset.sum_congr rfl fun i _ ↦ hrow i).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]

/-- Law of Total Variance for cumulative OOK ISI across `m` equiprobable prior slots. -/
theorem totalISIVariance_eq_lawOfTotalVariance (N_tx P : ℕ → ℝ) (m : ℕ) :
    uniformBitSeqExpectation m (totalISICondVar N_tx P m) +
        uniformBitSeqVariance m (totalISICondMean N_tx P m) =
      ∑ i ∈ Finset.range m, isiSlotVariance (N_tx i) (P (m + 1 - i)) := by
  rw [uniformBitSeqExpectation_totalISICondVar, uniformBitSeqVariance_totalISICondMean,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (isiSlotVariance_apply _ _).symm

/-! ### Binary Hypothesis Mean and Variance Formulas -/

/-- Mean `μ_{0,k}` of received molecules at slot `k` under hypothesis `H_0` (bit 0). -/
@[expose] def mu0 (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i)

theorem mu0_apply (N_tx P : ℕ → ℝ) (k : ℕ) :
    mu0 N_tx P k = (1 / 2) * ∑ i ∈ Finset.range k, N_tx i * P (k + 1 - i) := rfl

/-- Variance `σ_{0,k}^2` of received molecules at slot `k` under hypothesis `H_0`. -/
@[expose] def sigma0Sq (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, isiSlotVariance (N_tx i) (P (k + 1 - i))) + mu0 N_tx P k

theorem sigma0Sq_apply (N_tx P : ℕ → ℝ) (k : ℕ) :
    sigma0Sq N_tx P k =
      (∑ i ∈ Finset.range k, isiSlotVariance (N_tx i) (P (k + 1 - i))) + mu0 N_tx P k := rfl

/-- Mean `μ_{1,k}` of received molecules at slot `k` under hypothesis `H_1` (bit 1). -/
@[expose] def mu1 (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  N_tx k * P 1 + mu0 N_tx P k

theorem mu1_apply (N_tx P : ℕ → ℝ) (k : ℕ) : mu1 N_tx P k = N_tx k * P 1 + mu0 N_tx P k := rfl

/-- Variance `σ_{1,k}^2` of received molecules at slot `k` under hypothesis `H_1`. -/
@[expose] def sigma1Sq (N_tx P : ℕ → ℝ) (k : ℕ) : ℝ :=
  N_tx k * P 1 * (1 - P 1) +
    (∑ i ∈ Finset.range k, isiSlotVariance (N_tx i) (P (k + 1 - i))) + mu1 N_tx P k

theorem sigma1Sq_apply (N_tx P : ℕ → ℝ) (k : ℕ) :
    sigma1Sq N_tx P k =
      N_tx k * P 1 * (1 - P 1) +
        (∑ i ∈ Finset.range k, isiSlotVariance (N_tx i) (P (k + 1 - i))) + mu1 N_tx P k := rfl

/-- `mu0 N_tx P k` equals the uniform bit-sequence expectation of `totalISICondMean`. -/
theorem mu0_eq_uniformBitSeqExpectation (N_tx P : ℕ → ℝ) (k : ℕ) :
    mu0 N_tx P k = uniformBitSeqExpectation k (totalISICondMean N_tx P k) := by
  rw [mu0_apply, uniformBitSeqExpectation_totalISICondMean]

/-- `sigma0Sq N_tx P k` equals the Law-of-Total-Variance ISI variance plus `mu0 N_tx P k`. -/
theorem sigma0Sq_eq_totalISIVariance_add_mu0 (N_tx P : ℕ → ℝ) (k : ℕ) :
    sigma0Sq N_tx P k =
      (uniformBitSeqExpectation k (totalISICondVar N_tx P k) +
          uniformBitSeqVariance k (totalISICondMean N_tx P k)) +
        mu0 N_tx P k := by
  rw [sigma0Sq_apply, totalISIVariance_eq_lawOfTotalVariance]

/-- Relation between the deterministic all-1s received sum at slot `k + 1` and `mu1 + mu0`. -/
theorem expectedReceivedMolecules_succ_eq_mu1_add_mu0 (N_tx P : ℕ → ℝ) (k : ℕ) :
    expectedReceivedMolecules N_tx P (k + 1) = mu1 N_tx P k + mu0 N_tx P k := by
  rw [expectedReceivedMolecules_succ, mu1_apply, mu0_apply]
  ring

/-- Boundary value `mu0 N_tx P 0 = 0`. -/
theorem mu0_zero (N_tx P : ℕ → ℝ) : mu0 N_tx P 0 = 0 := by
  simp [mu0_apply]

/-- Boundary value `sigma0Sq N_tx P 0 = 0`. -/
theorem sigma0Sq_zero (N_tx P : ℕ → ℝ) : sigma0Sq N_tx P 0 = 0 := by
  simp [sigma0Sq_apply, mu0_zero]

/-- Boundary value `mu1 N_tx P 0 = N_tx 0 * P 1`. -/
theorem mu1_zero (N_tx P : ℕ → ℝ) : mu1 N_tx P 0 = N_tx 0 * P 1 := by
  rw [mu1_apply, mu0_zero, add_zero]

/-- Boundary value `sigma1Sq N_tx P 0 = N_tx 0 * P 1 * (2 - P 1)`. -/
theorem sigma1Sq_zero (N_tx P : ℕ → ℝ) : sigma1Sq N_tx P 0 = N_tx 0 * P 1 * (2 - P 1) := by
  rw [sigma1Sq_apply, mu1_zero, Finset.range_zero, Finset.sum_empty]
  ring

/-- Exact difference between the two hypothesis means: `μ_{1,k} - μ_{0,k} = N_tx k * P 1`. -/
theorem mu1_sub_mu0 (N_tx P : ℕ → ℝ) (k : ℕ) :
    mu1 N_tx P k - mu0 N_tx P k = N_tx k * P 1 := by
  rw [mu1_apply]
  ring

/-- Exact difference between the two hypothesis variances:
`σ_{1,k}^2 - σ_{0,k}^2 = N_tx k * P 1 * (2 - P 1)`. -/
theorem sigma1Sq_sub_sigma0Sq (N_tx P : ℕ → ℝ) (k : ℕ) :
    sigma1Sq N_tx P k - sigma0Sq N_tx P k = N_tx k * P 1 * (2 - P 1) := by
  rw [sigma1Sq_apply, sigma0Sq_apply, mu1_apply]
  ring

/-- Strict ordering `μ_{0,k} < μ_{1,k}` whenever `0 < N_tx k` and `0 < P 1`. -/
theorem mu0_lt_mu1 {N_tx P : ℕ → ℝ} {k : ℕ} (hN : 0 < N_tx k) (hP : 0 < P 1) :
    mu0 N_tx P k < mu1 N_tx P k := by
  have hdiff : 0 < mu1 N_tx P k - mu0 N_tx P k := by
    rw [mu1_sub_mu0]
    exact mul_pos hN hP
  linarith

/-- Strict positivity of `σ_{0,k}^2` when each prior slot satisfies `0 ≤ N_tx i` and
`0 ≤ P (k + 1 - i) ≤ 1` and the residual ISI mean `μ_{0,k}` is strictly positive. -/
theorem sigma0Sq_pos {N_tx P : ℕ → ℝ} {k : ℕ}
    (hslot : ∀ i < k, 0 ≤ N_tx i ∧ 0 ≤ P (k + 1 - i) ∧ P (k + 1 - i) ≤ 1)
    (hmu : 0 < mu0 N_tx P k) :
    0 < sigma0Sq N_tx P k := by
  rw [sigma0Sq_apply]
  have hvar : 0 ≤ ∑ i ∈ Finset.range k, isiSlotVariance (N_tx i) (P (k + 1 - i)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨hN, hP0, hP1⟩ := hslot i (Finset.mem_range.mp hi)
    exact isiSlotVariance_nonneg hN hP0 hP1
  linarith

/-- Strict ordering `σ_{0,k}^2 < σ_{1,k}^2` whenever `0 < N_tx k`, `0 < P 1`, and `P 1 < 1`. -/
theorem sigma0Sq_lt_sigma1Sq {N_tx P : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N_tx k) (hP0 : 0 < P 1) (hP1 : P 1 < 1) :
    sigma0Sq N_tx P k < sigma1Sq N_tx P k := by
  have h2 : 0 < 2 - P 1 := by linarith
  have hdiff : 0 < sigma1Sq N_tx P k - sigma0Sq N_tx P k := by
    rw [sigma1Sq_sub_sigma0Sq]
    exact mul_pos (mul_pos hN hP0) h2
  linarith

end Papers.arxiv_2205_09596
