module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.CompressionLemmas
public import Papers.arxiv_2208_11152.CorrelatedSampling
public import Papers.arxiv_2208_11152.StatefulProtocol
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression Protocol Part I and Part II Analysis (`compression.tex:328-529`)

This module provides the probability-theoretic building blocks for Lemma `lem_compression`:

* Conditional next-message `PMF`s `msg0PMF`, `condMsgAlicePMF`, and `condMsgBobPMF`.
* Part I recursive correlated-sampling simulation `part1Rounds` and Claim `cl_part1_tau`
  (`compression.tex:446-456`): upper bound, lower bound outside `B₁`, and disagreement bound.
* Part II dyadic rejection-sampling parameters (`compL1`, `compL2`, `compR`, `compGamma`,
  `compDom`, `compGA`, `compGB`, `compEA`, `compEB`), Part II acceptance probability
  `part2AcceptProb`, and Claim `cl_part2_tau` (`compression.tex:523-529`).
* Communication bit-length bounds (`corSampleMsgBits_le`, `nat_clog_two_le`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Elementary logarithmic and bit-length bounds -/

section LogHelpers

/-- For every `R ≥ 1`, `(Nat.clog 2 R : ℝ) ≤ Real.logb 2 R + 1`. -/
theorem nat_clog_two_le {R : ℕ} (hR : 1 ≤ R) :
    (Nat.clog 2 R : ℝ) ≤ Real.logb 2 (R : ℝ) + 1 := by
  by_cases h1 : R = 1
  · subst h1; simp
  · have h2 : 1 < R := by omega
    have hpos : 0 < Nat.clog 2 R := Nat.clog_pos (by norm_num) h2
    have hlt : 2 ^ (Nat.clog 2 R - 1) < R := by
      by_contra hle
      push Not at hle
      have hc : Nat.clog 2 R ≤ Nat.clog 2 R - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hltR : (2 : ℝ) ^ (Nat.clog 2 R - 1 : ℕ) < (R : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hpos,
      Nat.cast_one] at hlog
    linarith

/-- Bernoulli inequality `(1 - p) ^ n ≥ 1 - n * p` for `p ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg p]

end LogHelpers

/-! ### Conditional Next-Message `PMF`s -/

section CondMsgPMFs

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Marginal distribution of the public-randomness message `M_0` under `ρ`. -/
noncomputable def msg0PMF (ρ : GenProtocol X Y r Msg) : PMF (Msg 0) :=
  ρ.map fun q => q.2.2 0

theorem msg0PMF_apply_toReal (ρ : GenProtocol X Y r Msg) (m₀ : Msg 0) :
    (msg0PMF ρ m₀).toReal = probEq ρ (fun q => q.2.2 0) m₀ := by
  classical
  unfold msg0PMF
  rw [Cslib.Probability.PMF.map_apply_toReal, probEq_eq_sum]
  exact Finset.sum_congr rfl fun q _ => by
    by_cases h : q.2.2 0 = m₀
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Conditional distribution `ρ(M_i | X = x, M_{<i} = pre)`, defaulting to a point mass when the
conditioning event has probability `0`. -/
noncomputable def condMsgAlicePMF [∀ i, Nonempty (Msg i)] (ρ : GenProtocol X Y r Msg)
    (i : Fin (r + 1)) (x : X) (pre : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1) : PMF (Msg i) :=
  let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, pre))
  if h : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, pre) then
    PMF.ofFintype
      (fun a => ENNReal.ofReal
        (condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) a (x, pre)))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => condProbEq_nonneg ..),
          sum_condProbEq ρ _ _ h, ENNReal.ofReal_one])
  else
    PMF.pure (Classical.arbitrary (Msg i))

theorem condMsgAlicePMF_apply_toReal [∀ i, Nonempty (Msg i)] (ρ : GenProtocol X Y r Msg)
    (i : Fin (r + 1)) (x : X) (pre : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1)
    (h : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, pre)) (a : Msg i) :
    (condMsgAlicePMF ρ i x pre a).toReal =
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) a (x, pre) := by
  unfold condMsgAlicePMF
  rw [dite_eq_left h, PMF.ofFintype_apply, ENNReal.toReal_ofReal (condProbEq_nonneg ..)]

/-- Conditional distribution `ρ(M_i | Y = y, M_{<i} = pre)`, defaulting to a point mass when the
conditioning event has probability `0`. -/
noncomputable def condMsgBobPMF [∀ i, Nonempty (Msg i)] (ρ : GenProtocol X Y r Msg)
    (i : Fin (r + 1)) (y : Y) (pre : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1) : PMF (Msg i) :=
  let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, pre))
  if h : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, pre) then
    PMF.ofFintype
      (fun a => ENNReal.ofReal
        (condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) a (y, pre)))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => condProbEq_nonneg ..),
          sum_condProbEq ρ _ _ h, ENNReal.ofReal_one])
  else
    PMF.pure (Classical.arbitrary (Msg i))

theorem condMsgBobPMF_apply_toReal [∀ i, Nonempty (Msg i)] (ρ : GenProtocol X Y r Msg)
    (i : Fin (r + 1)) (y : Y) (pre : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1)
    (h : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, pre)) (a : Msg i) :
    (condMsgBobPMF ρ i y pre a).toReal =
      condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) a (y, pre) := by
  unfold condMsgBobPMF
  rw [dite_eq_left h, PMF.ofFintype_apply, ENNReal.toReal_ofReal (condProbEq_nonneg ..)]

/-- Ideal transcript-generation probability for the first `k` interactive rounds (`k ≤ r`),
given `(x, y)` (without multiplying by `μ(x, y)`). -/
noncomputable def idealGenPrefix (ρ : GenProtocol X Y r Msg) (x : X) (y : Y)
    (m : Transcript r Msg) (k : ℕ) : ℝ :=
  probEq ρ (fun q => q.2.2 0) (m 0) *
    ∏ i : Fin (r + 1),
      if i.val ≤ k then
        if isOddRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
        else if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1
      else 1

theorem idealGenPrefix_nonneg (ρ : GenProtocol X Y r Msg) (x : X) (y : Y)
    (m : Transcript r Msg) (k : ℕ) : 0 ≤ idealGenPrefix ρ x y m k := by
  unfold idealGenPrefix
  refine mul_nonneg (probEq_nonneg ..) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact condProbEq_nonneg ..
  · exact condProbEq_nonneg ..
  · exact zero_le_one
  · exact zero_le_one

theorem idealGenPrefix_zero (ρ : GenProtocol X Y r Msg) (x : X) (y : Y) (m : Transcript r Msg) :
    idealGenPrefix ρ x y m 0 = probEq ρ (fun q => q.2.2 0) (m 0) := by
  unfold idealGenPrefix
  have h1 : ∀ i : Fin (r + 1),
      (if i.val ≤ 0 then
        if isOddRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
        else if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1
      else 1) = 1 := fun i => by
    by_cases h0 : i.val ≤ 0
    · have hi0 : i.val = 0 := by omega
      simp [isOddRound_eq_decide, isEvenRound_eq_decide, hi0]
    · simp [h0]
  rw [Finset.prod_eq_one fun i _ => h1 i, mul_one]

theorem idealGenPrefix_succ (ρ : GenProtocol X Y r Msg) (x : X) (y : Y)
    (m : Transcript r Msg) {k : ℕ} (hk : k < r) :
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    idealGenPrefix ρ x y m (k + 1) =
      idealGenPrefix ρ x y m k *
        (if k % 2 = 0 then
          condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.1, msgLt q.2.2 idx))
            (m idx) (x, msgLt m idx)
        else
          condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.2.1, msgLt q.2.2 idx))
            (m idx) (y, msgLt m idx)) := by
  intro idx
  unfold idealGenPrefix
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ idx),
    ← Finset.prod_erase_mul (a := idx) _ _ (Finset.mem_univ idx)]
  have herase : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase idx,
      (if i.val ≤ k + 1 then
        if isOddRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
        else if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1
      else 1) =
      (if i.val ≤ k then
        if isOddRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
        else if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1
      else 1) := by
    intro i hi
    have hne : i.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hiff : i.val ≤ k + 1 ↔ i.val ≤ k := by omega
    simp only [hiff]
  rw [Finset.prod_congr rfl herase]
  have hnotle : ¬ idx.val ≤ k := by dsimp [idx]; omega
  rw [ite_eq_right hnotle, mul_one, ite_eq_left (le_refl (k + 1) : idx.val ≤ k + 1)]
  congr 1
  by_cases hpar : k % 2 = 0
  · have hodd : isOddRound idx = true := by simp [isOddRound_eq_decide, idx]; omega
    simp [hpar, hodd]
  · have hodd : isOddRound idx = false := by simp [isOddRound_eq_decide, idx]; omega
    have heven : isEvenRound idx = true := by simp [isEvenRound_eq_decide, idx]; omega
    simp [hpar, hodd, heven]

theorem mul_idealGenPrefix_full (ρ : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (x : X) (y : Y) (m : Transcript r Msg) :
    (μ (x, y)).toReal * idealGenPrefix ρ x y m r = standardizeWeight ρ μ x y m := by
  rw [standardizeWeight_eq, idealGenPrefix]
  have hall : ∀ i : Fin (r + 1), i.val ≤ r := fun i => Nat.lt_succ_iff.mp i.isLt
  simp only [hall, ↓reduceIte]
  ring

end CondMsgPMFs

/-! ### Part I Recursive Correlated Sampling (`cl_part1_tau`) -/

section Part1Analysis

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)] [∀ i, Nonempty (Msg i)]

/-- Transcript prefix agreement on coordinates `0, ..., k`. -/
@[expose] def agreesUpTo (m₁ m₂ : Transcript r Msg) (k : ℕ) : Prop :=
  ∀ j : Fin (r + 1), j.val ≤ k → m₁ j = m₂ j

/-- Event probability of a `PMF.map` equals the preimage event probability. -/
theorem evProb_map_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (S : Set β) :
    evProb (p.map f) S = evProb p (f ⁻¹' S) := by
  rw [evProb_eq_toOuterMeasure, evProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]

/-- Event probability of a `PMF.bind` expands as the weighted sum of kernel event probabilities. -/
theorem evProb_bind_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (S : Set β) :
    evProb (p.bind f) S = ∑ a : α, (p a).toReal * evProb (f a) S := by
  classical
  rw [evProb_eq_sum]
  simp_rw [Cslib.Probability.PMF.bind_apply_toReal]
  trans ∑ b, ∑ a, if b ∈ S then (p a).toReal * (f a b).toReal else 0
  · refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ S <;> simp [hb]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evProb_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ S <;> simp [hb]

/-- Single round `k` (`k < r`) transition kernel for Part I correlated sampling. -/
@[expose] noncomputable def part1Step (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ)
    (x : X) (y : Y) {k : ℕ} (hk : k < r)
    (st : (Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :
    PMF ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
  let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  if k % 2 = 0 then
    let pA := condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)
    let qB := condMsgBobPMF ρ idx y (msgLt st.2.1 idx)
    let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
    let hposA : Bool :=
      decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
    let okA' := st.1.2 && hposA
    (corSampleRun pA qB C₀ δ₂).map fun z =>
      let trA' := Function.update st.1.1 idx z.1
      match z.2.1 with
      | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
      | none => ((trA', okA'), (st.2.1, false))
  else
    let pB := condMsgBobPMF ρ idx y (msgLt st.2.1 idx)
    let qA := condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)
    let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
    let hposB : Bool :=
      decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
    let okB' := st.2.2 && hposB
    (corSampleRun pB qA C₁ δ₂).map fun z =>
      let trB' := Function.update st.2.1 idx z.1
      match z.2.1 with
      | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
      | none => ((st.1.1, false), (trB', okB'))

/-- Unfolding characterization of `part1Step` on even-index (`k % 2 = 0`) Alice rounds. -/
theorem part1Step_even (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ)
    (x : X) (y : Y) {k : ℕ} (hk : k < r) (hpar : k % 2 = 0)
    (st : (Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    let pA := condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)
    let qB := condMsgBobPMF ρ idx y (msgLt st.2.1 idx)
    let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
    let okA' := st.1.2 &&
      decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt st.1.1 idx))
    part1Step ρ C₀ C₁ δ₂ x y hk st =
      (corSampleRun pA qB C₀ δ₂).map fun z =>
        let trA' := Function.update st.1.1 idx z.1
        match z.2.1 with
        | some mB => ((trA', okA'), (Function.update st.2.1 idx mB, st.2.2 && okA'))
        | none => ((trA', okA'), (st.2.1, false)) := by
  unfold part1Step; simp only [hpar, ↓reduceIte]

/-- Unfolding characterization of `part1Step` on odd-index (`k % 2 ≠ 0`) Bob rounds. -/
theorem part1Step_odd (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ)
    (x : X) (y : Y) {k : ℕ} (hk : k < r) (hpar : k % 2 ≠ 0)
    (st : (Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    let pB := condMsgBobPMF ρ idx y (msgLt st.2.1 idx)
    let qA := condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)
    let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
    let okB' := st.2.2 &&
      decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt st.2.1 idx))
    part1Step ρ C₀ C₁ δ₂ x y hk st =
      (corSampleRun pB qA C₁ δ₂).map fun z =>
        let trB' := Function.update st.2.1 idx z.1
        match z.2.1 with
        | some mA => ((Function.update st.1.1 idx mA, st.1.2 && okB'), (trB', okB'))
        | none => ((st.1.1, false), (trB', okB')) := by
  unfold part1Step; simp only [hpar, ↓reduceIte]

/-- Joint distribution of `(Alice's transcript & okA, Bob's transcript & okB)` after `k` rounds
(`k ≤ r - 1`) of Part I correlated sampling, averaged over `m₀` and the independent round seeds. -/
@[expose] noncomputable def part1Dist (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ)
    (x : X) (y : Y) :
    ℕ → PMF ((Transcript r Msg × Bool) × (Transcript r Msg × Bool))
  | 0 =>
    let dflt : Transcript r Msg := fun j => Classical.arbitrary (Msg j)
    (msg0PMF ρ).map fun m₀ => ((Function.update dflt 0 m₀, true), (Function.update dflt 0 m₀, true))
  | k + 1 =>
    if hk : k < r then
      (part1Dist ρ C₀ C₁ δ₂ x y k).bind (part1Step ρ C₀ C₁ δ₂ x y hk)
    else
      part1Dist ρ C₀ C₁ δ₂ x y k

/-- In `part1Dist`, whenever both `okA = true` and `okB = true`, the probability of agreeing on
`m` up to round `k` is at most `idealGenPrefix ρ x y m k`. -/
theorem part1Dist_agree_le (ρ : GenProtocol X Y r Msg) {C₀ C₁ δ₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2)
    (x : X) (y : Y) (m : Transcript r Msg) :
    ∀ k : ℕ, k ≤ r →
      evProb (part1Dist ρ C₀ C₁ δ₂ x y k)
        {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m k ∧ agreesUpTo s.2.1 m k} ≤
        idealGenPrefix ρ x y m k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [idealGenPrefix_zero, part1Dist, evProb_map_apply]
    have hsub : (fun m₀ => ((Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true),
        (Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true))) ⁻¹'
        {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m 0 ∧ agreesUpTo s.2.1 m 0} ⊆
        {m₀ : Msg 0 | m₀ = m 0} := by
      intro m₀ hm₀
      have h0 := hm₀.2.2.1 0 (le_refl 0)
      simpa using h0
    calc
      evProb (msg0PMF ρ) _ ≤ evProb (msg0PMF ρ) {m₀ | m₀ = m 0} := evProb_mono _ hsub
      _ = (msg0PMF ρ (m 0)).toReal := evProb_singleton _ _
      _ = probEq ρ (fun q => q.2.2 0) (m 0) := msg0PMF_apply_toReal ρ (m 0)
  | succ k ih =>
    intro hk_le
    classical
    have hk : k < r := hk_le
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    rw [idealGenPrefix_succ ρ x y m hk]
    rw [part1Dist, dite_eq_left hk, evProb_bind_eq_sum]
    set S_prev : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m k ∧ agreesUpTo s.2.1 m k}
    set S_next : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (k + 1) ∧ agreesUpTo s.2.1 m (k + 1)}
    by_cases hpar : k % 2 = 0
    · rw [ite_eq_left hpar]
      let fac := condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.1, msgLt q.2.2 idx))
        (m idx) (x, msgLt m idx)
      have hfac_nn : 0 ≤ fac := condProbEq_nonneg ..
      have hkern : ∀ st, evProb (part1Step ρ C₀ C₁ δ₂ x y hk st) S_next ≤
          if st ∈ S_prev then fac else 0 := by
        intro st
        unfold part1Step
        rw [ite_eq_left hpar, evProb_map_apply]
        by_cases hst : st ∈ S_prev
        · rw [ite_eq_left hst]
          have hltA : msgLt st.1.1 idx = msgLt m idx := by
            funext ⟨j, hj⟩; exact hst.2.2.1 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
          by_cases hpos : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt m idx)
          · have hcs := lem_cor_sample_pq (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx))
              (condMsgBobPMF ρ idx y (msgLt st.2.1 idx)) hC₀ hδ₂0 hδ₂1
            calc
              evProb (corSampleRun _ _ C₀ δ₂) _
                ≤ evProb (corSampleRun _ _ C₀ δ₂) {z | z.1 = m idx} := by
                  refine evProb_mono _ ?_
                  rintro ⟨mA, omB, w⟩ hz
                  cases omB with
                  | none => exact absurd hz.2.1 Bool.false_ne_true
                  | some mB => simpa [idx] using hz.2.2.1 idx (le_refl _)
              _ = ((corSampleRun _ _ C₀ δ₂).map Prod.fst (m idx)).toReal := by
                  rw [evProb_eq_toOuterMeasure, ← PMF.toOuterMeasure_apply_singleton,
                    PMF.toOuterMeasure_map_apply]
                  rfl
              _ = (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx) (m idx)).toReal := by rw [hcs.2.1]
              _ = fac := by rw [hltA, condMsgAlicePMF_apply_toReal ρ idx x (msgLt m idx) hpos]
          · refine (le_of_eq ?_).trans hfac_nn
            trans evProb (corSampleRun (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx))
              (condMsgBobPMF ρ idx y (msgLt st.2.1 idx)) C₀ δ₂) ∅
            · congr 1
              ext ⟨mA, omB, w⟩
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              intro hz
              have h1 := hz.1
              cases omB <;> (
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                exact hpos (hltA ▸ h1.2))
            · exact evProb_empty _
        · rw [ite_eq_right hst]
          refine le_of_eq ?_
          trans evProb (corSampleRun (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx))
            (condMsgBobPMF ρ idx y (msgLt st.2.1 idx)) C₀ δ₂) ∅
          · congr 1
            ext ⟨mA, omB, w⟩
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hz
            cases omB with
            | none => exact Bool.false_ne_true hz.2.1
            | some mB =>
              refine hst ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
              · have := hz.1; simp only [Bool.and_eq_true] at this; exact this.1
              · have := hz.2.1; simp only [Bool.and_eq_true] at this; exact this.1
              · have hne : j ≠ idx := fun h => by subst h; dsimp [idx] at hj; omega
                simpa [idx, Function.update_of_ne hne] using hz.2.2.1 j (Nat.le_succ_of_le hj)
              · have hne : j ≠ idx := fun h => by subst h; dsimp [idx] at hj; omega
                simpa [idx, Function.update_of_ne hne] using hz.2.2.2 j (Nat.le_succ_of_le hj)
          · exact evProb_empty _
      calc
        _ ≤ ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y k st).toReal * (if st ∈ S_prev then fac else 0) :=
            Finset.sum_le_sum fun st _ =>
              mul_le_mul_of_nonneg_left (hkern st) ENNReal.toReal_nonneg
        _ = evProb (part1Dist ρ C₀ C₁ δ₂ x y k) S_prev * fac := by
            rw [evProb_eq_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun st _ => by by_cases h : st ∈ S_prev <;> simp [h]
        _ ≤ idealGenPrefix ρ x y m k * fac :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hk)) hfac_nn
    · rw [ite_eq_right hpar]
      let fac := condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.2.1, msgLt q.2.2 idx))
        (m idx) (y, msgLt m idx)
      have hfac_nn : 0 ≤ fac := condProbEq_nonneg ..
      have hkern : ∀ st, evProb (part1Step ρ C₀ C₁ δ₂ x y hk st) S_next ≤
          if st ∈ S_prev then fac else 0 := by
        intro st
        unfold part1Step
        rw [ite_eq_right hpar, evProb_map_apply]
        by_cases hst : st ∈ S_prev
        · rw [ite_eq_left hst]
          have hltB : msgLt st.2.1 idx = msgLt m idx := by
            funext ⟨j, hj⟩; exact hst.2.2.2 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
          by_cases hpos : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt m idx)
          · have hcs := lem_cor_sample_pq (condMsgBobPMF ρ idx y (msgLt st.2.1 idx))
              (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)) hC₁ hδ₂0 hδ₂1
            calc
              evProb (corSampleRun _ _ C₁ δ₂) _
                ≤ evProb (corSampleRun _ _ C₁ δ₂) {z | z.1 = m idx} := by
                  refine evProb_mono _ ?_
                  rintro ⟨mB, omA, w⟩ hz
                  cases omA with
                  | none => exact absurd hz.1 Bool.false_ne_true
                  | some mA => simpa [idx] using hz.2.2.2 idx (le_refl _)
              _ = ((corSampleRun _ _ C₁ δ₂).map Prod.fst (m idx)).toReal := by
                  rw [evProb_eq_toOuterMeasure, ← PMF.toOuterMeasure_apply_singleton,
                    PMF.toOuterMeasure_map_apply]
                  rfl
              _ = (condMsgBobPMF ρ idx y (msgLt st.2.1 idx) (m idx)).toReal := by rw [hcs.2.1]
              _ = fac := by rw [hltB, condMsgBobPMF_apply_toReal ρ idx y (msgLt m idx) hpos]
          · refine (le_of_eq ?_).trans hfac_nn
            trans evProb (corSampleRun (condMsgBobPMF ρ idx y (msgLt st.2.1 idx))
              (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)) C₁ δ₂) ∅
            · congr 1
              ext ⟨mB, omA, w⟩
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              intro hz
              have h2 := hz.2.1
              cases omA <;> (
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                exact hpos (hltB ▸ h2.2))
            · exact evProb_empty _
        · rw [ite_eq_right hst]
          refine le_of_eq ?_
          trans evProb (corSampleRun (condMsgBobPMF ρ idx y (msgLt st.2.1 idx))
            (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)) C₁ δ₂) ∅
          · congr 1
            ext ⟨mB, omA, w⟩
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hz
            cases omA with
            | none => exact Bool.false_ne_true hz.1
            | some mA =>
              refine hst ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
              · have := hz.1; simp only [Bool.and_eq_true] at this; exact this.1
              · have := hz.2.1; simp only [Bool.and_eq_true] at this; exact this.1
              · have hne : j ≠ idx := fun h => by subst h; dsimp [idx] at hj; omega
                simpa [idx, Function.update_of_ne hne] using hz.2.2.1 j (Nat.le_succ_of_le hj)
              · have hne : j ≠ idx := fun h => by subst h; dsimp [idx] at hj; omega
                simpa [idx, Function.update_of_ne hne] using hz.2.2.2 j (Nat.le_succ_of_le hj)
          · exact evProb_empty _
      calc
        _ ≤ ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y k st).toReal * (if st ∈ S_prev then fac else 0) :=
            Finset.sum_le_sum fun st _ =>
              mul_le_mul_of_nonneg_left (hkern st) ENNReal.toReal_nonneg
        _ = evProb (part1Dist ρ C₀ C₁ δ₂ x y k) S_prev * fac := by
            rw [evProb_eq_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun st _ => by by_cases h : st ∈ S_prev <;> simp [h]
        _ ≤ idealGenPrefix ρ x y m k * fac :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hk)) hfac_nn

/-- Step-`k + 1` recurrence for `part1Dist` when `k < r`. -/
theorem part1Dist_succ_lt (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ)
    (x : X) (y : Y) {k : ℕ} (hk : k < r) :
    part1Dist ρ C₀ C₁ δ₂ x y (k + 1) =
      (part1Dist ρ C₀ C₁ δ₂ x y k).bind (part1Step ρ C₀ C₁ δ₂ x y hk) := by
  simp only [part1Dist, hk, ↓reduceDIte]

/-- Base step `k = 0` of `part1Dist`. -/
theorem part1Dist_zero (ρ : GenProtocol X Y r Msg) (C₀ C₁ δ₂ : ℝ) (x : X) (y : Y) :
    part1Dist ρ C₀ C₁ δ₂ x y 0 =
      let dflt : Transcript r Msg := fun j => Classical.arbitrary (Msg j)
      (msg0PMF ρ).map fun m₀ =>
        ((Function.update dflt 0 m₀, true), (Function.update dflt 0 m₀, true)) := by rfl

/-- Good-ratio predicate for Part I (`(x, y, m) ∉ B₁`): every round ratio up to `k` is bounded by
`2 ^ C₀` (odd) or `2 ^ C₁` (even), with strictly positive receiver probability. -/
@[expose] def Part1GoodRatio (ρ : GenProtocol X Y r Msg) (C₀ C₁ : ℝ)
    (x : X) (y : Y) (m : Transcript r Msg) (k : ℕ) : Prop :=
  (∀ i : Fin (r + 1), i.val ≤ k → isOddRound i = true →
    0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, msgLt m i) ∧
    condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) ≤
      (2 : ℝ) ^ C₀ *
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)) ∧
  (∀ i : Fin (r + 1), i.val ≤ k → isEvenRound i = true →
    0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, msgLt m i) ∧
    condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i) ≤
      (2 : ℝ) ^ C₁ *
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i))

omit [∀ i, Nonempty (Msg i)] in
/-- Characterization of `Part1GoodRatio` into Alice's odd-round and Bob's even-round bounds. -/
theorem part1GoodRatio_iff (ρ : GenProtocol X Y r Msg) (C₀ C₁ : ℝ)
    (x : X) (y : Y) (m : Transcript r Msg) (k : ℕ) :
    Part1GoodRatio ρ C₀ C₁ x y m k ↔
      (∀ i : Fin (r + 1), i.val ≤ k → isOddRound i = true →
        0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (y, msgLt m i) ∧
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) ≤
          (2 : ℝ) ^ C₀ *
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
              (m i) (y, msgLt m i)) ∧
      (∀ i : Fin (r + 1), i.val ≤ k → isEvenRound i = true →
        0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i)) (x, msgLt m i) ∧
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i) ≤
          (2 : ℝ) ^ C₁ *
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
              (m i) (x, msgLt m i)) := by rfl

/-- Part I lower bound outside `B₁` (`compression.tex:417-434`): if `Part1GoodRatio` holds up to
round `k`, `part1Dist` agrees on `m` with probability at least `(1 - δ₂) ^ k * idealGenPrefix`. -/
theorem part1Dist_agree_ge (ρ : GenProtocol X Y r Msg) {C₀ C₁ δ₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2)
    (x : X) (y : Y) (m : Transcript r Msg) :
    ∀ k : ℕ, k ≤ r → Part1GoodRatio ρ C₀ C₁ x y m k →
      (1 - δ₂) ^ k * idealGenPrefix ρ x y m k ≤
        evProb (part1Dist ρ C₀ C₁ δ₂ x y k)
          {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m k ∧ agreesUpTo s.2.1 m k} := by
  intro k
  induction k with
  | zero =>
    intro _ _
    rw [pow_zero, one_mul, idealGenPrefix_zero, part1Dist, evProb_map_apply]
    have hsup : {m₀ : Msg 0 | m₀ = m 0} ⊆
        (fun m₀ => ((Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true),
          (Function.update (fun j => Classical.arbitrary (Msg j)) 0 m₀, true))) ⁻¹'
        {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m 0 ∧ agreesUpTo s.2.1 m 0} := by
      intro m₀ hm₀
      refine ⟨rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
      · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0; simpa using hm₀
      · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0; simpa using hm₀
    calc
      probEq ρ (fun q => q.2.2 0) (m 0) = (msg0PMF ρ (m 0)).toReal :=
        (msg0PMF_apply_toReal ρ (m 0)).symm
      _ = evProb (msg0PMF ρ) {m₀ | m₀ = m 0} := (evProb_singleton _ _).symm
      _ ≤ evProb (msg0PMF ρ) _ := evProb_mono _ hsup
  | succ k ih =>
    intro hk_le hgood
    classical
    have hk : k < r := hk_le
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hgood_prev : Part1GoodRatio ρ C₀ C₁ x y m k :=
      ⟨fun i hi ho => hgood.1 i (Nat.le_succ_of_le hi) ho,
       fun i hi he => hgood.2 i (Nat.le_succ_of_le hi) he⟩
    rw [idealGenPrefix_succ ρ x y m hk]
    rw [part1Dist, dite_eq_left hk, evProb_bind_eq_sum]
    set S_prev : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m k ∧ agreesUpTo s.2.1 m k}
    set S_next : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (k + 1) ∧ agreesUpTo s.2.1 m (k + 1)}
    by_cases hpar : k % 2 = 0
    · rw [ite_eq_left hpar]
      let fac := condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.1, msgLt q.2.2 idx))
        (m idx) (x, msgLt m idx)
      by_cases hfac0 : fac = 0
      · change (1 - δ₂) ^ (k + 1) * (idealGenPrefix ρ x y m k * fac) ≤ _
        rw [hfac0, mul_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (evProb_nonneg ..)
      · have hfac_pos : 0 < fac := lt_of_le_of_ne (condProbEq_nonneg ..) (Ne.symm hfac0)
        have hposA : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt m idx) := by
          by_contra hle
          have h0 : probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt m idx) = 0 :=
            le_antisymm (not_lt.mp hle) (probEq_nonneg ..)
          have : fac = 0 := by dsimp only [fac]; rw [condProbEq_eq_div, h0, div_zero]
          exact hfac0 this
        have hodd : isOddRound idx = true := by simp [isOddRound_eq_decide, idx]; omega
        obtain ⟨hposB, hrat⟩ := hgood.1 idx (le_refl _) hodd
        have hkern : ∀ st, (if st ∈ S_prev then (1 - δ₂) * fac else 0) ≤
            evProb (part1Step ρ C₀ C₁ δ₂ x y hk st) S_next := by
          intro st
          unfold part1Step
          rw [ite_eq_left hpar, evProb_map_apply]
          by_cases hst : st ∈ S_prev
          · rw [ite_eq_left hst]
            have hltA : msgLt st.1.1 idx = msgLt m idx := by
              funext ⟨j, hj⟩; exact hst.2.2.1 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
            have hltB : msgLt st.2.1 idx = msgLt m idx := by
              funext ⟨j, hj⟩; exact hst.2.2.2 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
            have hcs := (lem_cor_sample_pq (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx))
              (condMsgBobPMF ρ idx y (msgLt st.2.1 idx)) hC₀ hδ₂0 hδ₂1).2.2.1 (m idx)
            have hp_eq : (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx) (m idx)).toReal = fac := by
              rw [hltA, condMsgAlicePMF_apply_toReal ρ idx x (msgLt m idx) hposA]
            have hq_eq : (condMsgBobPMF ρ idx y (msgLt st.2.1 idx) (m idx)).toReal =
                condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.2.1, msgLt q.2.2 idx))
                  (m idx) (y, msgLt m idx) := by
              rw [hltB, condMsgBobPMF_apply_toReal ρ idx y (msgLt m idx) hposB]
            have hmin1 : min 1 ((2 : ℝ) ^ C₀ *
                (condMsgBobPMF ρ idx y (msgLt st.2.1 idx) (m idx)).toReal /
                (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx) (m idx)).toReal) = 1 := by
              rw [hp_eq, hq_eq, min_eq_left ((one_le_div hfac_pos).mpr hrat)]
            rw [hmin1, hp_eq] at hcs
            calc
              (1 - δ₂) * fac
                ≤ evProb (corSampleRun _ _ C₀ δ₂) {z | z.1 = m idx ∧ z.2.1 = some (m idx)} := by
                    rw [evProb_eq_toOuterMeasure]; exact hcs
              _ ≤ evProb (corSampleRun _ _ C₀ δ₂) _ := by
                    refine evProb_mono _ ?_
                    rintro ⟨mA, omB, w⟩ ⟨rfl, rfl⟩
                    dsimp only [Set.mem_preimage, Set.mem_ofPred_eq]
                    refine ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
                    · simp [hst.1, idx, hltA, hposA]
                    · simp [hst.1, hst.2.1, idx, hltA, hposA]
                    · by_cases hji : j = idx
                      · subst hji; simp [idx]
                      · change Function.update st.1.1 idx (m idx) j = m j
                        rw [Function.update_of_ne hji]
                        exact hst.2.2.1 j
                          (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
                    · by_cases hji : j = idx
                      · subst hji; simp [idx]
                      · change Function.update st.2.1 idx (m idx) j = m j
                        rw [Function.update_of_ne hji]
                        exact hst.2.2.2 j
                          (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
          · rw [ite_eq_right hst]; exact evProb_nonneg ..
        calc
          (1 - δ₂) ^ (k + 1) * (idealGenPrefix ρ x y m k * fac)
            = ((1 - δ₂) ^ k * idealGenPrefix ρ x y m k) * ((1 - δ₂) * fac) := by
                rw [pow_succ]; ring
          _ ≤ evProb (part1Dist ρ C₀ C₁ δ₂ x y k) S_prev * ((1 - δ₂) * fac) :=
              mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hk) hgood_prev)
                (mul_nonneg (by linarith) hfac_pos.le)
          _ = ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y k st).toReal *
                (if st ∈ S_prev then (1 - δ₂) * fac else 0) := by
              rw [evProb_eq_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun st _ => by by_cases h : st ∈ S_prev <;> simp [h]
          _ ≤ _ := Finset.sum_le_sum fun st _ =>
              mul_le_mul_of_nonneg_left (hkern st) ENNReal.toReal_nonneg
    · rw [ite_eq_right hpar]
      let fac := condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.2.1, msgLt q.2.2 idx))
        (m idx) (y, msgLt m idx)
      by_cases hfac0 : fac = 0
      · change (1 - δ₂) ^ (k + 1) * (idealGenPrefix ρ x y m k * fac) ≤ _
        rw [hfac0, mul_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (evProb_nonneg ..)
      · have hfac_pos : 0 < fac := lt_of_le_of_ne (condProbEq_nonneg ..) (Ne.symm hfac0)
        have hposB : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt m idx) := by
          by_contra hle
          have h0 : probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt m idx) = 0 :=
            le_antisymm (not_lt.mp hle) (probEq_nonneg ..)
          have : fac = 0 := by dsimp only [fac]; rw [condProbEq_eq_div, h0, div_zero]
          exact hfac0 this
        have heven : isEvenRound idx = true := by simp [isEvenRound_eq_decide, idx]; omega
        obtain ⟨hposA, hrat⟩ := hgood.2 idx (le_refl _) heven
        have hkern : ∀ st, (if st ∈ S_prev then (1 - δ₂) * fac else 0) ≤
            evProb (part1Step ρ C₀ C₁ δ₂ x y hk st) S_next := by
          intro st
          unfold part1Step
          rw [ite_eq_right hpar, evProb_map_apply]
          by_cases hst : st ∈ S_prev
          · rw [ite_eq_left hst]
            have hltA : msgLt st.1.1 idx = msgLt m idx := by
              funext ⟨j, hj⟩; exact hst.2.2.1 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
            have hltB : msgLt st.2.1 idx = msgLt m idx := by
              funext ⟨j, hj⟩; exact hst.2.2.2 j (by dsimp [idx] at hj; exact Nat.lt_succ_iff.mp hj)
            have hcs := (lem_cor_sample_pq (condMsgBobPMF ρ idx y (msgLt st.2.1 idx))
              (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx)) hC₁ hδ₂0 hδ₂1).2.2.1 (m idx)
            have hp_eq : (condMsgBobPMF ρ idx y (msgLt st.2.1 idx) (m idx)).toReal = fac := by
              rw [hltB, condMsgBobPMF_apply_toReal ρ idx y (msgLt m idx) hposB]
            have hq_eq : (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx) (m idx)).toReal =
                condProbEq ρ (fun q => q.2.2 idx) (fun q => (q.1, msgLt q.2.2 idx))
                  (m idx) (x, msgLt m idx) := by
              rw [hltA, condMsgAlicePMF_apply_toReal ρ idx x (msgLt m idx) hposA]
            have hmin1 : min 1 ((2 : ℝ) ^ C₁ *
                (condMsgAlicePMF ρ idx x (msgLt st.1.1 idx) (m idx)).toReal /
                (condMsgBobPMF ρ idx y (msgLt st.2.1 idx) (m idx)).toReal) = 1 := by
              rw [hp_eq, hq_eq, min_eq_left ((one_le_div hfac_pos).mpr hrat)]
            rw [hmin1, hp_eq] at hcs
            calc
              (1 - δ₂) * fac
                ≤ evProb (corSampleRun _ _ C₁ δ₂) {z | z.1 = m idx ∧ z.2.1 = some (m idx)} := by
                    rw [evProb_eq_toOuterMeasure]; exact hcs
              _ ≤ evProb (corSampleRun _ _ C₁ δ₂) _ := by
                    refine evProb_mono _ ?_
                    rintro ⟨mB, omA, w⟩ ⟨rfl, rfl⟩
                    dsimp only [Set.mem_preimage, Set.mem_ofPred_eq]
                    refine ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
                    · simp [hst.1, hst.2.1, idx, hltB, hposB]
                    · simp [hst.2.1, idx, hltB, hposB]
                    · by_cases hji : j = idx
                      · subst hji; simp [idx]
                      · change Function.update st.1.1 idx (m idx) j = m j
                        rw [Function.update_of_ne hji]
                        exact hst.2.2.1 j
                          (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
                    · by_cases hji : j = idx
                      · subst hji; simp [idx]
                      · change Function.update st.2.1 idx (m idx) j = m j
                        rw [Function.update_of_ne hji]
                        exact hst.2.2.2 j
                          (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
          · rw [ite_eq_right hst]; exact evProb_nonneg ..
        calc
          (1 - δ₂) ^ (k + 1) * (idealGenPrefix ρ x y m k * fac)
            = ((1 - δ₂) ^ k * idealGenPrefix ρ x y m k) * ((1 - δ₂) * fac) := by
                rw [pow_succ]; ring
          _ ≤ evProb (part1Dist ρ C₀ C₁ δ₂ x y k) S_prev * ((1 - δ₂) * fac) :=
              mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hk) hgood_prev)
                (mul_nonneg (by linarith) hfac_pos.le)
          _ = ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y k st).toReal *
                (if st ∈ S_prev then (1 - δ₂) * fac else 0) := by
              rw [evProb_eq_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun st _ => by by_cases h : st ∈ S_prev <;> simp [h]
          _ ≤ _ := Finset.sum_le_sum fun st _ =>
              mul_le_mul_of_nonneg_left (hkern st) ENNReal.toReal_nonneg

private theorem corSampleRun_disagree_le {U : Type*} [Fintype U] [Nonempty U]
    (P Q : PMF U) {C δ₂ : ℝ} (hC : 0 ≤ C) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) :
    evProb (corSampleRun P Q C δ₂) {z | ∃ u', z.2.1 = some u' ∧ u' ≠ z.1} ≤ δ₂ := by
  classical
  have hcs := (lem_cor_sample_pq P Q hC hδ₂0 hδ₂1).2.2
  rw [evProb_eq_sum]
  simp only [Set.mem_ofPred_eq]
  have hpart : (∑ z, if ∃ u', z.2.1 = some u' ∧ u' ≠ z.1 then
        (corSampleRun P Q C δ₂ z).toReal else 0) =
      ∑ u : U, evProb (corSampleRun P Q C δ₂)
        {z | z.1 = u ∧ ∃ u', z.2.1 = some u' ∧ u' ≠ u} := by
    simp_rw [evProb_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z.1]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  rw [hpart]
  calc
    ∑ u : U, evProb (corSampleRun P Q C δ₂) {z | z.1 = u ∧ ∃ u', z.2.1 = some u' ∧ u' ≠ u}
      ≤ ∑ u : U, δ₂ * (P u).toReal := Finset.sum_le_sum fun u _ => by
          rw [evProb_eq_toOuterMeasure]; exact hcs.2 u
    _ = δ₂ := by rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal P, mul_one]

/-- Disagreement bound in `part1Dist` (`compression.tex:443-455`): the probability that both
players keep `ok = true` yet disagree on some message up to round `k` is at most `k * δ₂`. -/
theorem part1Dist_disagree_le (ρ : GenProtocol X Y r Msg) {C₀ C₁ δ₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2)
    (x : X) (y : Y) :
    ∀ k : ℕ, k ≤ r →
      evProb (part1Dist ρ C₀ C₁ δ₂ x y k)
        {s | s.1.2 = true ∧ s.2.2 = true ∧ ¬ agreesUpTo s.1.1 s.2.1 k} ≤ (k : ℝ) * δ₂ := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [part1Dist, evProb_map_apply, Nat.cast_zero, zero_mul]
    refine le_of_eq ?_
    trans evProb (msg0PMF ρ) ∅
    · congr 1
      ext m₀; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, hne⟩
      exact hne fun j _ => rfl
    · exact evProb_empty _
  | succ k ih =>
    intro hk_le
    classical
    have hk : k < r := hk_le
    let idx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    rw [part1Dist, dite_eq_left hk, evProb_bind_eq_sum]
    set D_prev : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ ¬ agreesUpTo s.1.1 s.2.1 k}
    set D_next : Set ((Transcript r Msg × Bool) × (Transcript r Msg × Bool)) :=
      {s | s.1.2 = true ∧ s.2.2 = true ∧ ¬ agreesUpTo s.1.1 s.2.1 (k + 1)}
    have hkern : ∀ st, evProb (part1Step ρ C₀ C₁ δ₂ x y hk st) D_next ≤
        (if st ∈ D_prev then 1 else 0) + δ₂ := by
      intro st
      by_cases hst : st ∈ D_prev
      · rw [ite_eq_left hst]
        exact (evProb_le_one ..).trans (by linarith)
      · rw [ite_eq_right hst, zero_add]
        unfold part1Step
        by_cases hpar : k % 2 = 0
        · rw [ite_eq_left hpar, evProb_map_apply]
          refine (evProb_mono _ (W₂ := {z | ∃ u', z.2.1 = some u' ∧ u' ≠ z.1}) ?_).trans
            (corSampleRun_disagree_le _ _ hC₀ hδ₂0 hδ₂1)
          rintro ⟨mA, omB, w⟩ hz
          cases omB with
          | none => exact absurd hz.2.1 Bool.false_ne_true
          | some mB =>
            refine ⟨mB, rfl, fun heq => ?_⟩
            have hokA : st.1.2 = true := by
              have := hz.1; simp only [Bool.and_eq_true] at this; exact this.1
            have hokB : st.2.2 = true := by
              have := hz.2.1; simp only [Bool.and_eq_true] at this; exact this.1
            have hag : agreesUpTo st.1.1 st.2.1 k := by
              by_contra hna; exact hst ⟨hokA, hokB, hna⟩
            refine hz.2.2 fun j hj => ?_
            by_cases hji : j = idx
            · subst hji; simpa [idx] using heq.symm
            · change Function.update st.1.1 idx mA j = Function.update st.2.1 idx mB j
              rw [Function.update_of_ne hji, Function.update_of_ne hji]
              exact hag j (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
        · rw [ite_eq_right hpar, evProb_map_apply]
          refine (evProb_mono _ (W₂ := {z | ∃ u', z.2.1 = some u' ∧ u' ≠ z.1}) ?_).trans
            (corSampleRun_disagree_le _ _ hC₁ hδ₂0 hδ₂1)
          rintro ⟨mB, omA, w⟩ hz
          cases omA with
          | none => exact absurd hz.1 Bool.false_ne_true
          | some mA =>
            refine ⟨mA, rfl, fun heq => ?_⟩
            have hokA : st.1.2 = true := by
              have := hz.1; simp only [Bool.and_eq_true] at this; exact this.1
            have hokB : st.2.2 = true := by
              have := hz.2.1; simp only [Bool.and_eq_true] at this; exact this.1
            have hag : agreesUpTo st.1.1 st.2.1 k := by
              by_contra hna; exact hst ⟨hokA, hokB, hna⟩
            refine hz.2.2 fun j hj => ?_
            by_cases hji : j = idx
            · subst hji; simpa [idx] using heq
            · change Function.update st.1.1 idx mA j = Function.update st.2.1 idx mB j
              rw [Function.update_of_ne hji, Function.update_of_ne hji]
              exact hag j (by have : j.val ≠ k + 1 := fun h => hji (Fin.ext h); omega)
    calc
      _ ≤ ∑ st, (part1Dist ρ C₀ C₁ δ₂ x y k st).toReal * ((if st ∈ D_prev then 1 else 0) + δ₂) :=
          Finset.sum_le_sum fun st _ => mul_le_mul_of_nonneg_left (hkern st) ENNReal.toReal_nonneg
      _ = evProb (part1Dist ρ C₀ C₁ δ₂ x y k) D_prev + δ₂ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
          congr 1
          rw [evProb_eq_sum]
          exact Finset.sum_congr rfl fun st _ => by by_cases h : st ∈ D_prev <;> simp [h]
      _ ≤ (k : ℝ) * δ₂ + δ₂ := by linarith [ih (Nat.le_of_lt hk)]
      _ = ((k + 1 : ℕ) : ℝ) * δ₂ := by push_cast; ring

end Part1Analysis

/-! ### Part II Parameters, Dyadic Rejection Factors, and Claim `cl_part2_tau` -/

section Part2Analysis

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]

/-- Window lower depth `L₁ = ⌈log₂(4 / δ₁)⌉` (`compression.tex:368`). -/
@[expose] noncomputable def compL1 (δ₁ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (4 / δ₁))

/-- Window upper depth `L₂ = ⌈log₂(θ / δ₁)⌉` (`compression.tex:368`). -/
@[expose] noncomputable def compL2 (θ δ₁ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (θ / δ₁))

/-- Hash codomain size `R = max 1 ⌈log₂(32 θ / δ₁²) / δ₂⌉` (`compression.tex:362`). -/
@[expose] noncomputable def compR (θ δ₁ δ₂ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (32 * θ / δ₁ ^ 2) / δ₂))

/-- Formula for `compR`. -/
theorem compR_eq (θ δ₁ δ₂ : ℝ) :
    compR θ δ₁ δ₂ = max 1 (Nat.ceil (Real.logb 2 (32 * θ / δ₁ ^ 2) / δ₂)) := by rfl

instance instNeZeroCompR (θ δ₁ δ₂ : ℝ) : NeZero (compR θ δ₁ δ₂) :=
  ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))⟩

/-- Effective scaling parameter `γ = (1 - 1 / R) ^ (L₁ + L₂) * 2 ^ (-(L₂ + 2))`
(`compression.tex:540`). -/
@[expose] noncomputable def compGamma (θ δ₁ δ₂ : ℝ) : ℝ :=
  (1 - 1 / (compR θ δ₁ δ₂ : ℝ)) ^ (compL1 δ₁ + compL2 θ δ₁) *
    (2 : ℝ) ^ (-((compL2 θ δ₁ : ℤ) + 2))

/-- Window ratio bound `(L₁ + L₂ + 1) / R ≤ δ₂` (`compression.tex:488-491`) when `6 * δ₁ < θ`
and `δ₁, δ₂ ∈ (0, 1/2)`. -/
theorem comp_window_div_R_le {θ δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hθ : 6 * δ₁ < θ) :
    ((compL1 δ₁ + compL2 θ δ₁ + 1 : ℕ) : ℝ) / (compR θ δ₁ δ₂ : ℝ) ≤ δ₂ := by
  have hL1_arg : 1 < 4 / δ₁ := by rw [one_lt_div hδ₁0]; linarith
  have hL2_arg : 1 < θ / δ₁ := by rw [one_lt_div hδ₁0]; linarith
  have hL1_nn : 0 ≤ Real.logb 2 (4 / δ₁) := Real.logb_nonneg (by norm_num) hL1_arg.le
  have hL2_nn : 0 ≤ Real.logb 2 (θ / δ₁) := Real.logb_nonneg (by norm_num) hL2_arg.le
  have hL1_le : (compL1 δ₁ : ℝ) ≤ Real.logb 2 (4 / δ₁) + 1 :=
    (Nat.ceil_lt_add_one hL1_nn).le
  have hL2_le : (compL2 θ δ₁ : ℝ) ≤ Real.logb 2 (θ / δ₁) + 1 :=
    (Nat.ceil_lt_add_one hL2_nn).le
  have hsum_log : Real.logb 2 (4 / δ₁) + Real.logb 2 (θ / δ₁) + 3 =
      Real.logb 2 (32 * θ / δ₁ ^ 2) := by
    rw [← Real.logb_mul (by positivity) (by positivity),
      show (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num,
      ← Real.logb_mul (by positivity) (by positivity)]
    congr 1; ring
  have hnum_le : ((compL1 δ₁ + compL2 θ δ₁ + 1 : ℕ) : ℝ) ≤ Real.logb 2 (32 * θ / δ₁ ^ 2) := by
    push_cast; linarith
  have hR_pos : (0 : ℝ) < compR θ δ₁ δ₂ := Nat.cast_pos.mpr (NeZero.pos _)
  have hR_ge : Real.logb 2 (32 * θ / δ₁ ^ 2) / δ₂ ≤ (compR θ δ₁ δ₂ : ℝ) := by
    unfold compR
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  rw [div_le_iff₀ hR_pos]
  calc
    ((compL1 δ₁ + compL2 θ δ₁ + 1 : ℕ) : ℝ)
      ≤ Real.logb 2 (32 * θ / δ₁ ^ 2) := hnum_le
    _ = δ₂ * (Real.logb 2 (32 * θ / δ₁ ^ 2) / δ₂) := by field_simp [hδ₂0.ne']
    _ ≤ δ₂ * (compR θ δ₁ δ₂ : ℝ) := mul_le_mul_of_nonneg_left hR_ge hδ₂0.le

/-- Lower bound `compGamma θ δ₁ δ₂ ≥ δ₁ / (16 * θ)` (`compression.tex:582-587`) when `6 * δ₁ < θ`
and `δ₁, δ₂ ∈ (0, 1/2)`. -/
theorem compGamma_ge {θ δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) (hθ : 6 * δ₁ < θ) :
    δ₁ / (16 * θ) ≤ compGamma θ δ₁ δ₂ := by
  have hθ_pos : 0 < θ := by linarith
  have hR_pos : (0 : ℝ) < compR θ δ₁ δ₂ := Nat.cast_pos.mpr (NeZero.pos _)
  have hinv_le1 : 1 / (compR θ δ₁ δ₂ : ℝ) ≤ 1 := by
    rw [div_le_one hR_pos]; exact_mod_cast le_max_left 1 _
  have hbern := one_sub_mul_le_one_sub_pow (p := 1 / (compR θ δ₁ δ₂ : ℝ))
    hinv_le1 (compL1 δ₁ + compL2 θ δ₁)
  have hwin := comp_window_div_R_le hδ₁0 hδ₁1 hδ₂0 hθ
  have hfrac_le : ((compL1 δ₁ + compL2 θ δ₁ : ℕ) : ℝ) * (1 / (compR θ δ₁ δ₂ : ℝ)) ≤ δ₂ := by
    calc
      ((compL1 δ₁ + compL2 θ δ₁ : ℕ) : ℝ) * (1 / (compR θ δ₁ δ₂ : ℝ))
        = ((compL1 δ₁ + compL2 θ δ₁ : ℕ) : ℝ) / (compR θ δ₁ δ₂ : ℝ) := by ring
      _ ≤ ((compL1 δ₁ + compL2 θ δ₁ + 1 : ℕ) : ℝ) / (compR θ δ₁ δ₂ : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          exact_mod_cast Nat.le_succ _
      _ ≤ δ₂ := hwin
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (compR θ δ₁ δ₂ : ℝ)) ^ (compL1 δ₁ + compL2 θ δ₁) := by
    linarith
  have hL2_arg : 1 < θ / δ₁ := by rw [one_lt_div hδ₁0]; linarith
  have hL2_le : (compL2 θ δ₁ : ℝ) ≤ Real.logb 2 (θ / δ₁) + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hL2_arg.le)).le
  have h2L2_le : (2 : ℝ) ^ ((compL2 θ δ₁ : ℤ) + 2) ≤ 8 * (θ / δ₁) := by
    rw [← Real.rpow_intCast]
    have hexp : (((compL2 θ δ₁ : ℤ) + 2 : ℤ) : ℝ) ≤ Real.logb 2 (θ / δ₁) + 3 := by
      push_cast; linarith
    calc
      (2 : ℝ) ^ (((compL2 θ δ₁ : ℤ) + 2 : ℤ) : ℝ)
        ≤ (2 : ℝ) ^ (Real.logb 2 (θ / δ₁) + 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ Real.logb 2 (θ / δ₁) * (2 : ℝ) ^ (3 : ℝ) := Real.rpow_add two_pos _ _
      _ = (θ / δ₁) * 8 := by rw [Real.rpow_logb two_pos (by norm_num) (by positivity)]; norm_num
      _ = 8 * (θ / δ₁) := mul_comm _ _
  have h2neg : δ₁ / (8 * θ) ≤ (2 : ℝ) ^ (-((compL2 θ δ₁ : ℤ) + 2)) := by
    rw [zpow_neg, show δ₁ / (8 * θ) = (8 * (θ / δ₁))⁻¹ by field_simp [hδ₁0.ne', hθ_pos.ne']]
    exact inv_anti₀ (by positivity) h2L2_le
  unfold compGamma
  calc
    δ₁ / (16 * θ) = (1 / 2 : ℝ) * (δ₁ / (8 * θ)) := by ring
    _ ≤ (1 - 1 / (compR θ δ₁ δ₂ : ℝ)) ^ (compL1 δ₁ + compL2 θ δ₁) *
          (2 : ℝ) ^ (-((compL2 θ δ₁ : ℤ) + 2)) :=
        mul_le_mul hpow_ge h2neg (by positivity) (by positivity)

theorem compGamma_le_one (θ δ₁ δ₂ : ℝ) : compGamma θ δ₁ δ₂ ≤ 1 := by
  unfold compGamma
  have hR_pos : (0 : ℝ) < compR θ δ₁ δ₂ := Nat.cast_pos.mpr (NeZero.pos _)
  have h1 : (1 - 1 / (compR θ δ₁ δ₂ : ℝ)) ^ (compL1 δ₁ + compL2 θ δ₁) ≤ 1 :=
    pow_le_one₀ (by
      have : (1 : ℝ) ≤ compR θ δ₁ δ₂ := by exact_mod_cast le_max_left 1 _
      have : 1 / (compR θ δ₁ δ₂ : ℝ) ≤ 1 := (div_le_one hR_pos).mpr this
      linarith) (by linarith [show (0 : ℝ) < 1 / (compR θ δ₁ δ₂ : ℝ) by positivity])
  have h2 : (2 : ℝ) ^ (-((compL2 θ δ₁ : ℤ) + 2)) ≤ 1 := by
    rw [zpow_neg]
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_nn : 0 ≤ (2 : ℝ) ^ (-((compL2 θ δ₁ : ℤ) + 2)) := by positivity
  calc
    _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
    _ = 1 := one_mul 1

/-- Alice's dyadic factor `g_A(x, m)` (`compression.tex:352`). -/
@[expose] noncomputable def compGA (ρ : GenProtocol X Y r Msg) (wProb : ℝ)
    (g₁ : X → Transcript r Msg → ℝ) (x : X) (m : Transcript r Msg) : ℝ :=
  (wProb * g₁ x m) /
    (∏ i : Fin (r + 1),
      if isOddRound i then
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
      else 1)

/-- Bob's dyadic factor `g_B(y, m)` (`compression.tex:352`). -/
@[expose] noncomputable def compGB (ρ : GenProtocol X Y r Msg)
    (g₂ : Y → Transcript r Msg → ℝ) (y : Y) (m : Transcript r Msg) : ℝ :=
  g₂ y m /
    (probEq ρ (fun q => q.2.2 0) (m 0) *
      ∏ i : Fin (r + 1),
        if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1)

/-- Formula for `compGA`. -/
theorem compGA_eq (ρ : GenProtocol X Y r Msg) (wProb : ℝ)
    (g₁ : X → Transcript r Msg → ℝ) (x : X) (m : Transcript r Msg) :
    compGA ρ wProb g₁ x m =
      (wProb * g₁ x m) /
        (∏ i : Fin (r + 1),
          if isOddRound i then
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
          else 1) := by rfl

/-- Formula for `compGB`. -/
theorem compGB_eq (ρ : GenProtocol X Y r Msg)
    (g₂ : Y → Transcript r Msg → ℝ) (y : Y) (m : Transcript r Msg) :
    compGB ρ g₂ y m =
      g₂ y m /
        (probEq ρ (fun q => q.2.2 0) (m 0) *
          ∏ i : Fin (r + 1),
            if isEvenRound i then
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                (m i) (y, msgLt m i)
            else 1) := by rfl

theorem compGA_nonneg {ρ : GenProtocol X Y r Msg} {wProb : ℝ} (hw : 0 ≤ wProb)
    {g₁ : X → Transcript r Msg → ℝ} (hg₁ : ∀ x m, 0 ≤ g₁ x m) (x : X) (m : Transcript r Msg) :
    0 ≤ compGA ρ wProb g₁ x m :=
  div_nonneg (mul_nonneg hw (hg₁ x m))
    (Finset.prod_nonneg fun _ _ => by split_ifs; exacts [condProbEq_nonneg .., zero_le_one])

theorem compGB_nonneg {ρ : GenProtocol X Y r Msg}
    {g₂ : Y → Transcript r Msg → ℝ} (hg₂ : ∀ y m, 0 ≤ g₂ y m) (y : Y) (m : Transcript r Msg) :
    0 ≤ compGB ρ g₂ y m :=
  div_nonneg (hg₂ y m) (mul_nonneg (probEq_nonneg ..)
    (Finset.prod_nonneg fun _ _ => by split_ifs; exacts [condProbEq_nonneg .., zero_le_one]))

/-- Product of `idealGenPrefix ρ x y m r` and `compGA * compGB` recovers `wProb * g₁ * g₂`
whenever `idealGenPrefix > 0` (`compression.tex:350`). -/
theorem idealGenPrefix_mul_compGA_mul_compGB (ρ : GenProtocol X Y r Msg) (wProb : ℝ)
    (g₁ : X → Transcript r Msg → ℝ) (g₂ : Y → Transcript r Msg → ℝ)
    (x : X) (y : Y) (m : Transcript r Msg) (hpos : 0 < idealGenPrefix ρ x y m r) :
    idealGenPrefix ρ x y m r * (compGA ρ wProb g₁ x m * compGB ρ g₂ y m) =
      (wProb * g₁ x m) * g₂ y m := by
  have hall : ∀ i : Fin (r + 1), i.val ≤ r := fun i => Nat.lt_succ_iff.mp i.isLt
  have hsplit : idealGenPrefix ρ x y m r =
      (∏ i : Fin (r + 1),
        if isOddRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
        else 1) *
      (probEq ρ (fun q => q.2.2 0) (m 0) *
        ∏ i : Fin (r + 1),
          if isEvenRound i then
            condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
          else 1) := by
    unfold idealGenPrefix
    simp only [hall, ↓reduceIte]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases ho : isOddRound i = true
    · have he : isEvenRound i = false := by
        simp [isOddRound_eq_decide] at ho; simp [isEvenRound_eq_decide]; omega
      simp [ho, he]
    · by_cases he : isEvenRound i = true <;> simp [ho, he]
  rw [hsplit] at hpos ⊢
  have h1_ne : (∏ i : Fin (r + 1),
      if isOddRound i then
        condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i)
      else 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have h2_ne : (probEq ρ (fun q => q.2.2 0) (m 0) *
      ∏ i : Fin (r + 1),
        if isEvenRound i then
          condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i)) (m i) (y, msgLt m i)
        else 1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  unfold compGA compGB
  rw [div_mul_div_comm, mul_div_cancel₀ _ (mul_ne_zero h1_ne h2_ne)]

/-- Dyadic exponent `⌊log₂ g⌋` for `g > 0` (and `0` for `g ≤ 0`). -/
noncomputable def dyadicExp (g : ℝ) : ℤ :=
  if 0 < g then Int.floor (Real.logb 2 g) else 0

theorem two_zpow_dyadicExp_le {g : ℝ} (hg : 0 < g) : (2 : ℝ) ^ dyadicExp g ≤ g := by
  unfold dyadicExp
  rw [ite_eq_left hg, ← Real.rpow_intCast]
  calc
    (2 : ℝ) ^ ((Int.floor (Real.logb 2 g) : ℤ) : ℝ)
      ≤ (2 : ℝ) ^ Real.logb 2 g :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
    _ = g := Real.rpow_logb two_pos (by norm_num) hg

theorem lt_two_zpow_dyadicExp_add_one {g : ℝ} (hg : 0 < g) :
    g < (2 : ℝ) ^ (dyadicExp g + 1) := by
  unfold dyadicExp
  rw [ite_eq_left hg, ← Real.rpow_intCast]
  calc
    g = (2 : ℝ) ^ Real.logb 2 g := (Real.rpow_logb two_pos (by norm_num) hg).symm
    _ < (2 : ℝ) ^ (((Int.floor (Real.logb 2 g) + 1 : ℤ) : ℝ)) := by
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
        push_cast; exact Int.lt_floor_add_one _

/-- Sender's Part II Bernoulli probability `g * 2 ^ (-(e + 1))` (or `0` when `g ≤ 0`). -/
noncomputable def senderPart2Prob (g : ℝ) : ℝ :=
  if 0 < g then g * (2 : ℝ) ^ (-(dyadicExp g + 1)) else 0

theorem senderPart2Prob_nonneg (g : ℝ) : 0 ≤ senderPart2Prob g := by
  unfold senderPart2Prob
  split_ifs with hg
  · exact mul_nonneg hg.le (by positivity)
  · exact le_rfl

theorem senderPart2Prob_le_one (g : ℝ) : senderPart2Prob g ≤ 1 := by
  unfold senderPart2Prob
  split_ifs with hg
  · rw [zpow_neg, mul_inv_le_iff₀ (by positivity), one_mul]
    exact (lt_two_zpow_dyadicExp_add_one hg).le
  · exact zero_le_one

/-- Receiver's Part II Bernoulli probability `g * 2 ^ (e' - L₂ - 1)` when `e' ≤ -dyadicExp g + L₂`
and `g > 0` (else `0`). -/
noncomputable def recvPart2Prob (L₂ : ℕ) (g : ℝ) (e' : ℤ) : ℝ :=
  if 0 < g ∧ e' ≤ -dyadicExp g + (L₂ : ℤ) then g * (2 : ℝ) ^ (e' - (L₂ : ℤ) - 1) else 0

theorem recvPart2Prob_nonneg (L₂ : ℕ) (g : ℝ) (e' : ℤ) : 0 ≤ recvPart2Prob L₂ g e' := by
  unfold recvPart2Prob
  split_ifs with h
  · exact mul_nonneg h.1.le (by positivity)
  · exact le_rfl

theorem recvPart2Prob_le_one (L₂ : ℕ) (g : ℝ) (e' : ℤ) : recvPart2Prob L₂ g e' ≤ 1 := by
  unfold recvPart2Prob
  split_ifs with h
  · have hexp : e' - (L₂ : ℤ) - 1 ≤ -(dyadicExp g + 1) := by omega
    calc
      g * (2 : ℝ) ^ (e' - (L₂ : ℤ) - 1)
        ≤ g * (2 : ℝ) ^ (-(dyadicExp g + 1)) :=
          mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp) h.1.le
      _ ≤ 1 := by
          rw [zpow_neg, mul_inv_le_iff₀ (by positivity), one_mul]
          exact (lt_two_zpow_dyadicExp_add_one h.1).le
  · exact zero_le_one

/-- Finite symmetric integer domain `Finset.Icc (-E) E` covering all exponents and hash windows. -/
@[expose] def compDom (E : ℕ) : Finset ℤ := Finset.Icc (-(E : ℤ)) (E : ℤ)

/-- Membership characterization of `compDom E`. -/
theorem mem_compDom_iff {E : ℕ} {z : ℤ} : z ∈ compDom E ↔ -(E : ℤ) ≤ z ∧ z ≤ (E : ℤ) := by
  simp [compDom]

/-- Unique hash match in the window `[-eRecv - L₁, -eRecv + L₂]` inside `compDom E`, returning
`some e'` if there is a unique `e'` in the window whose hash equals `v`, and `none` otherwise. -/
noncomputable def uniqueHashMatch {E R : ℕ} (L₁ L₂ : ℕ) (h : compDom E → Fin R)
    (eRecv : ℤ) (v : Fin R) : Option ℤ :=
  let win : Finset (compDom E) :=
    Finset.univ.filter fun z =>
      (-eRecv - (L₁ : ℤ) ≤ z.1 ∧ z.1 ≤ -eRecv + (L₂ : ℤ)) ∧ h z = v
  if hw : win.card = 1 then some (Classical.choose (Finset.card_eq_one.mp hw)).1 else none

/-- Part II acceptance probability given fixed sender/receiver dyadic factors `(gSend, gRecv)` and
exponent bound `E` covering all window points. -/
@[expose] noncomputable def part2AcceptProb {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    (gSend gRecv : ℝ) (hSend : dyadicExp gSend ∈ compDom E) : ℝ :=
  ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
    match uniqueHashMatch L₁ L₂ h (dyadicExp gRecv) (h ⟨dyadicExp gSend, hSend⟩) with
    | some e' => senderPart2Prob gSend * recvPart2Prob L₂ gRecv e'
    | none => 0

/-- Expectation sum characterization of `part2AcceptProb`. -/
theorem part2AcceptProb_eq {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    (gSend gRecv : ℝ) (hSend : dyadicExp gSend ∈ compDom E) :
    part2AcceptProb (R := R) L₁ L₂ gSend gRecv hSend =
      ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
        match uniqueHashMatch L₁ L₂ h (dyadicExp gRecv) (h ⟨dyadicExp gSend, hSend⟩) with
        | some e' => senderPart2Prob gSend * recvPart2Prob L₂ gRecv e'
        | none => 0 := by rfl

theorem part2AcceptProb_nonneg {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    (gSend gRecv : ℝ) (hSend : dyadicExp gSend ∈ compDom E) :
    0 ≤ part2AcceptProb (R := R) L₁ L₂ gSend gRecv hSend := by
  refine Finset.sum_nonneg fun h _ => mul_nonneg ENNReal.toReal_nonneg ?_
  cases uniqueHashMatch L₁ L₂ h (dyadicExp gRecv) (h ⟨dyadicExp gSend, hSend⟩)
  · exact le_rfl
  · exact mul_nonneg (senderPart2Prob_nonneg _) (recvPart2Prob_nonneg ..)

/-- If either dyadic factor is `≤ 0`, `part2AcceptProb = 0`. -/
theorem part2AcceptProb_eq_zero_of_nonpos {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    {gSend gRecv : ℝ} (hSend : dyadicExp gSend ∈ compDom E) (h0 : gSend ≤ 0 ∨ gRecv ≤ 0) :
    part2AcceptProb (R := R) L₁ L₂ gSend gRecv hSend = 0 := by
  refine Finset.sum_eq_zero fun h _ => ?_
  cases uniqueHashMatch L₁ L₂ h (dyadicExp gRecv) (h ⟨dyadicExp gSend, hSend⟩) with
  | none => simp
  | some e' =>
    rcases h0 with hS | hR
    · have : senderPart2Prob gSend = 0 := by
        unfold senderPart2Prob; rw [ite_eq_right (not_lt.mpr hS)]
      simp [this]
    · have : recvPart2Prob L₂ gRecv e' = 0 := by
        unfold recvPart2Prob; rw [ite_eq_right fun h => not_lt.mpr hR h.1]
      simp [this]

/-- Claim `cl_part2_tau` inside the window (`compression.tex:467-485`): if `0 < gSend`, `0 < gRecv`,
`-L₁ ≤ eSend + eRecv ≤ L₂`, and `E` covers the window `[-eRecv - L₁, -eRecv + L₂]`, then
`part2AcceptProb = (1 - 1 / R) ^ (L₁ + L₂) * 2 ^ (-(L₂ + 2)) * (gSend * gRecv)`. -/
theorem part2AcceptProb_in_window {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    {gSend gRecv : ℝ} (hS : 0 < gSend) (hR : 0 < gRecv)
    (hSend : dyadicExp gSend ∈ compDom E)
    (hwin_sub : ∀ z : ℤ, -dyadicExp gRecv - (L₁ : ℤ) ≤ z → z ≤ -dyadicExp gRecv + (L₂ : ℤ) →
      z ∈ compDom E)
    (hlo : -(L₁ : ℤ) ≤ dyadicExp gSend + dyadicExp gRecv)
    (hhi : dyadicExp gSend + dyadicExp gRecv ≤ (L₂ : ℤ)) :
    part2AcceptProb (R := R) L₁ L₂ gSend gRecv hSend =
      (1 - 1 / (R : ℝ)) ^ (L₁ + L₂) * (2 : ℝ) ^ (-((L₂ : ℤ) + 2)) * (gSend * gRecv) := by
  classical
  let eS : ℤ := dyadicExp gSend
  let eR : ℤ := dyadicExp gRecv
  let a : compDom E := ⟨eS, hSend⟩
  let W : Finset (compDom E) :=
    Finset.univ.filter fun z => -eR - (L₁ : ℤ) ≤ z.1 ∧ z.1 ≤ -eR + (L₂ : ℤ)
  have haW : a ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, a]
    omega
  have hWcard : W.card = L₁ + L₂ + 1 := by
    let I := Finset.Icc (-eR - (L₁ : ℤ)) (-eR + (L₂ : ℤ))
    have hbij : W.card = I.card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_Icc.mpr hz
      · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
      · intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
        refine ⟨⟨z, hwin_sub z h1 h2⟩, ?_, rfl⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, h2⟩
    rw [hbij]
    have hI : I.card = ((-eR + (L₂ : ℤ)) + 1 - (-eR - (L₁ : ℤ))).toNat := Int.card_Icc _ _
    rw [hI]
    have : (-eR + (L₂ : ℤ)) + 1 - (-eR - (L₁ : ℤ)) = ((L₁ + L₂ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hmatch : ∀ h : compDom E → Fin R,
      uniqueHashMatch L₁ L₂ h eR (h a) =
        if ∀ x ∈ W, x ≠ a → h x ≠ h a then some eS else none := by
    intro h
    unfold uniqueHashMatch
    set win := Finset.univ.filter fun z : compDom E =>
      (-eR - (L₁ : ℤ) ≤ z.1 ∧ z.1 ≤ -eR + (L₂ : ℤ)) ∧ h z = h a
    have ha_win : a ∈ win := by
      simp only [win, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp haW).2, trivial⟩
    by_cases huniq : ∀ x ∈ W, x ≠ a → h x ≠ h a
    · have hwin_eq : win = {a} := by
        ext z
        simp only [win, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hzW, hhz⟩
          by_contra hne
          exact huniq z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzW⟩) hne hhz
        · rintro rfl; exact ⟨(Finset.mem_filter.mp haW).2, rfl⟩
      have hcard1 : win.card = 1 := by rw [hwin_eq, Finset.card_singleton]
      rw [ite_eq_left huniq, dite_eq_left hcard1]
      set x0 := Classical.choose (Finset.card_eq_one.mp hcard1)
      have hspec : win = {x0} := Classical.choose_spec (Finset.card_eq_one.mp hcard1)
      have hmem : x0 ∈ ({a} : Finset _) := by
        rw [← hwin_eq, hspec]; exact Finset.mem_singleton_self x0
      rw [Finset.mem_singleton] at hmem
      simp [hmem, a]
    · rw [ite_eq_right huniq]
      push Not at huniq
      obtain ⟨x, hxW, hxa, hhx⟩ := huniq
      have hx_win : x ∈ win :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxW).2, hhx⟩
      have hne1 : win.card ≠ 1 := by
        intro hc1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
        have h1 : a = z := Finset.mem_singleton.mp (hz ▸ ha_win)
        have h2 : x = z := Finset.mem_singleton.mp (hz ▸ hx_win)
        exact hxa (h2.trans h1.symm)
      rw [dite_eq_right hne1]
  have hprod_val : senderPart2Prob gSend * recvPart2Prob L₂ gRecv eS =
      (2 : ℝ) ^ (-((L₂ : ℤ) + 2)) * (gSend * gRecv) := by
    unfold senderPart2Prob recvPart2Prob
    have hle : eS ≤ -eR + (L₂ : ℤ) := by omega
    rw [ite_eq_left hS, ite_eq_left ⟨hR, hle⟩]
    have hpow : (2 : ℝ) ^ (-(eS + 1)) * (2 : ℝ) ^ (eS - (L₂ : ℤ) - 1) =
        (2 : ℝ) ^ (-((L₂ : ℤ) + 2)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    calc
      gSend * (2 : ℝ) ^ (-(eS + 1)) * (gRecv * (2 : ℝ) ^ (eS - (L₂ : ℤ) - 1))
        = ((2 : ℝ) ^ (-(eS + 1)) * (2 : ℝ) ^ (eS - (L₂ : ℤ) - 1)) * (gSend * gRecv) := by ring
      _ = (2 : ℝ) ^ (-((L₂ : ℤ) + 2)) * (gSend * gRecv) := by rw [hpow]
  unfold part2AcceptProb
  have hsum : (∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
      match uniqueHashMatch L₁ L₂ h eR (h a) with
      | some e' => senderPart2Prob gSend * recvPart2Prob L₂ gRecv e'
      | none => 0) =
      evProb (PMF.uniformOfFintype (compDom E → Fin R)) {h | ∀ x ∈ W, x ≠ a → h x ≠ h a} *
        (senderPart2Prob gSend * recvPart2Prob L₂ gRecv eS) := by
    rw [evProb_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hmatch h]
    simp only [Set.mem_ofPred_eq]
    by_cases hu : ∀ x ∈ W, x ≠ a → h x ≠ h a
    · rw [ite_eq_left hu, ite_eq_left hu]
    · rw [ite_eq_right hu, ite_eq_right hu]; ring
  rw [hsum, part2_hash_unique_prob W haW, hWcard, Nat.add_sub_cancel, hprod_val, mul_assoc]

/-- Claim `cl_part2_tau` outside the window (`compression.tex:486-491`): if
`eSend + eRecv ∉ [-L₁, L₂]`, then `part2AcceptProb ≤ (L₁ + L₂ + 1) / R`. -/
theorem part2AcceptProb_outside_window {E R : ℕ} [NeZero R] (L₁ L₂ : ℕ)
    {gSend gRecv : ℝ} (hSend : dyadicExp gSend ∈ compDom E)
    (hwin_sub : ∀ z : ℤ, -dyadicExp gRecv - (L₁ : ℤ) ≤ z → z ≤ -dyadicExp gRecv + (L₂ : ℤ) →
      z ∈ compDom E)
    (hout : dyadicExp gSend + dyadicExp gRecv < -(L₁ : ℤ) ∨
      (L₂ : ℤ) < dyadicExp gSend + dyadicExp gRecv) :
    part2AcceptProb (R := R) L₁ L₂ gSend gRecv hSend ≤ ((L₁ + L₂ + 1 : ℕ) : ℝ) / (R : ℝ) := by
  classical
  let eS : ℤ := dyadicExp gSend
  let eR : ℤ := dyadicExp gRecv
  let a : compDom E := ⟨eS, hSend⟩
  let W : Finset (compDom E) :=
    Finset.univ.filter fun z => -eR - (L₁ : ℤ) ≤ z.1 ∧ z.1 ≤ -eR + (L₂ : ℤ)
  have haW : a ∉ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, a]
    omega
  have hWcard : W.card = L₁ + L₂ + 1 := by
    let I := Finset.Icc (-eR - (L₁ : ℤ)) (-eR + (L₂ : ℤ))
    have hbij : W.card = I.card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_Icc.mpr hz
      · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
      · intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
        refine ⟨⟨z, hwin_sub z h1 h2⟩, ?_, rfl⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, h2⟩
    rw [hbij]
    have hI : I.card = ((-eR + (L₂ : ℤ)) + 1 - (-eR - (L₁ : ℤ))).toNat := Int.card_Icc _ _
    rw [hI]
    have : (-eR + (L₂ : ℤ)) + 1 - (-eR - (L₁ : ℤ)) = ((L₁ + L₂ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  unfold part2AcceptProb
  calc
    _ ≤ ∑ h : compDom E → Fin R, (PMF.uniformOfFintype (compDom E → Fin R) h).toReal *
          if ∃ x ∈ W, h x = h a then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        cases hm : uniqueHashMatch L₁ L₂ h eR (h a) with
        | none => split_ifs <;> norm_num
        | some e' =>
          have hex : ∃ x ∈ W, h x = h a := by
            unfold uniqueHashMatch at hm
            dsimp only at hm
            split_ifs at hm with hc
            let x := Classical.choose (Finset.card_eq_one.mp hc)
            have hx_spec := Classical.choose_spec (Finset.card_eq_one.mp hc)
            have hx_mem := Finset.mem_filter.mp (hx_spec ▸ Finset.mem_singleton_self x)
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_mem.2.1⟩, hx_mem.2.2⟩
          rw [ite_eq_left hex]
          calc
            senderPart2Prob gSend * recvPart2Prob L₂ gRecv e'
              ≤ 1 * 1 := mul_le_mul (senderPart2Prob_le_one _) (recvPart2Prob_le_one ..)
                  (recvPart2Prob_nonneg ..) zero_le_one
            _ = 1 := one_mul 1
    _ = evProb (PMF.uniformOfFintype (compDom E → Fin R)) {h | ∃ x ∈ W, h x = h a} := by
        rw [evProb_eq_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Set.mem_ofPred_eq]
        by_cases hx : ∃ x ∈ W, h x = h a
        · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
        · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
    _ ≤ (W.card : ℝ) / (R : ℝ) := part2_hash_outside_prob W haW
    _ = ((L₁ + L₂ + 1 : ℕ) : ℝ) / (R : ℝ) := by rw [hWcard]

end Part2Analysis

end Papers.arxiv_2208_11152
