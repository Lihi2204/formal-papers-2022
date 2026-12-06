module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04637.ConstantWeightCodes
public import Papers.arxiv_2211_04637.QuboFormulation
public import Papers.arxiv_2211_04637.QuantumCircuit
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Uniform Downstream Asymptotics Relying on Eq. (39)

Formalizes the counterexample family `(n, w, M, d) = (w + 1, w, w, 2)` for `w ≥ 3`, showing that
substituting the false uniform bound `l = O(log M)` of eq. `(39)` makes the uniform paper $O(\cdot)$
claims in eqs. `(40)`, `(41)`, `(48)`, and `(56)`–`(59)` (Table II) fail simultaneously over
valid feasible binary constant-weight codes.

## Main Results
- `exists_code_succ_wt_pred`: explicit $(w + 1, w, w, 2)$ constant-weight code for `w ≥ 3`.
- `reducedCombNumVars_succ_wt_two`: $q_1(w + 1, w, 2) = w$ for `w ≥ 1`.
- `not_uniform_asymptotics_of_eq39_downstream_atTop`: sequence-restricted `Filter.atTop`
  refutation of the uniform $O(\cdot)$ claims in eqs. `(40)`, `(41)`, `(48)`, and `(56)`–`(59)`
  along `(w + 1, w, w, 2)` as `w → ∞`.
- `not_uniform_asymptotics_of_eq39_downstream`: simultaneous refutation of the uniform $O(\cdot)$
  claims in eqs. `(40)`, `(41)`, `(48)`, and `(56)`–`(59)` (Table II) over
  `uniformAsymptoticsRefutationSet` (`2 ≤ d`, `Even d`, `d < 2 * w`, `w ≠ 2 * d`).
-/

public section

namespace Papers.arxiv_2211_04637

open Asymptotics Filter Finset

private lemma isConstantWeightCode_of_weight_inj {n w M : ℕ} (f : Fin M → Fin n → ZMod 2)
    (hinj : Function.Injective f) (hwt : ∀ k, hammingNorm (f k) = w) :
    IsConstantWeightCode n w M 2 (Finset.univ.image f) := by
  rw [isConstantWeightCode_iff]
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    exact hwt k
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨kx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨ky, _, rfl⟩
    have hsub := hammingDist_eq_two_mul_sub_binaryDot (hwt kx) (hwt ky)
    by_cases hdot : binaryDot (f kx) (f ky) < w
    · omega
    · exfalso
      have h0 : hammingDist (f kx) (f ky) = 0 := by omega
      exact hne (hammingDist_eq_zero.mp h0)

private lemma quboMaxUpperBoundFast_pos_local {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hdw : d ≤ 2 * w) :
    0 < quboMaxUpperBoundFast n w M d := by
  rw [quboMaxUpperBoundFast_def]
  dsimp only
  have h1 : 0 ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) *
      ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := by positivity
  have hρ : 1 ≤ quboPenaltyCoeffFast w M d := by
    rw [quboPenaltyCoeffFast_def, objMinUpperBound_def]
    have hsub : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
      have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
      linarith
    have : 0 ≤ (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by
      positivity
    linarith
  split_ifs with hlt
  · have hdiff : (1 : ℝ) ≤ ((reducedCombNumVars n w d - (M - 1) : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (reducedCombNumVars n w d - (M - 1) : ℕ) := by
        exact_mod_cast (by omega : 1 ≤ reducedCombNumVars n w d - (M - 1))
      nlinarith
    nlinarith
  · by_cases hM : 2 ≤ M
    · have hm : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
        nlinarith
      nlinarith
    · exfalso; exact hlt (by omega)

/-- For every `w ≥ 3`, `(n, w, M, d) = (w + 1, w, w, 2)` admits a binary constant-weight code. -/
theorem exists_code_succ_wt_pred {w : ℕ} (hw : 3 ≤ w) :
    ∃ C : Finset (Fin (w + 1) → ZMod 2), IsConstantWeightCode (w + 1) w w 2 C := by
  let f : Fin w → Fin (w + 1) → ZMod 2 := fun i j ↦ if j.val = i.val then 0 else 1
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 := congrFun hab ⟨a.val, by omega⟩
    by_cases heq : a = b
    · exact heq
    · exfalso
      have hne : a.val ≠ b.val := fun h ↦ heq (Fin.ext h)
      have hfa : f a ⟨a.val, by omega⟩ = 0 := by simp [f]
      have hfb : f b ⟨a.val, by omega⟩ = 1 := by simp [f, hne]
      rw [hfa, hfb] at h0
      exact zero_ne_one h0
  have hwt : ∀ i : Fin w, hammingNorm (f i) = w := by
    intro i
    have hfilt : (Finset.univ.filter fun j : Fin (w + 1) ↦ f i j ≠ 0) =
        Finset.univ.erase ⟨i.val, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, f, ne_eq,
        Fin.ext_iff]
      by_cases hj : j.val = i.val <;> simp [hj]
    rw [hammingNorm, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  exact ⟨Finset.univ.image f, isConstantWeightCode_of_weight_inj f hinj hwt⟩

/-- Reduced QUBO variable count $q_1(w + 1, w, 2) = w$ for `1 ≤ w`. -/
theorem reducedCombNumVars_succ_wt_two {w : ℕ} (hw : 1 ≤ w) :
    reducedCombNumVars (w + 1) w 2 = w := by
  rw [reducedCombNumVars_eq_sum_choose (by omega : w ≤ w + 1) (by omega : 2 ≤ 2 * w)]
  rw [show w - (2 + 1) / 2 + 1 = w by omega, show w + 1 - w = 1 by omega]
  rw [Finset.sum_eq_single (w - 1)]
  · rw [show w - (w - 1) = 1 by omega, Nat.choose_one_right, mul_one,
      ← Nat.choose_symm (by omega : w - 1 ≤ w), show w - (w - 1) = 1 by omega,
      Nat.choose_one_right]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hgt : 1 < w - i := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega : w - 1 < w)) hnot

private lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have h0 : 0 ≤ Real.log (Real.sqrt x) := Real.log_nonneg (Real.one_le_sqrt.mpr hx)
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x), Real.log_pow]
    norm_num
  rw [hlog_eq]
  have hsq : Real.log (Real.sqrt x) ^ 2 ≤ Real.sqrt x ^ 2 := by nlinarith
  rw [Real.sq_sqrt (by linarith : 0 ≤ x)] at hsq
  linarith

private lemma quboBitsFast_succ_wt_two_lb {w : ℕ} (hw : 3 ≤ w) :
    ((w : ℝ) / 2) * Real.log ((w : ℝ) - 1) ^ 2 ≤ (quboBitsFast (w + 1) w w 2 : ℝ) := by
  have hq1 : reducedCombNumVars (w + 1) w 2 = w := reducedCombNumVars_succ_wt_two (by omega)
  have hw_r : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hw1_r : (2 : ℝ) ≤ (w : ℝ) - 1 := by linarith
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by linarith
  have hw2_pos : (0 : ℝ) < 2 * (w : ℝ) - 2 := by linarith
  have hlogw1_pos : 0 < Real.log ((w : ℝ) - 1) := Real.log_pos (by linarith)
  have hl_lb : ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) ≤ (quboExp w w 2 : ℝ) := by
    have hch : w ≤ Nat.choose w 2 := by
      rw [Nat.choose_two_right]
      rcases w with _ | w'
      · omega
      · simp only [Nat.add_sub_cancel]; have : 2 * (w' + 1) ≤ (w' + 1) * w' := by nlinarith
        omega
    have hw1_le_ch : (w : ℝ) - 1 ≤ (Nat.choose w 2 : ℝ) := by
      have : (w : ℝ) ≤ (Nat.choose w 2 : ℝ) := by exact_mod_cast hch
      linarith
    have hlog_ch : Real.log ((w : ℝ) - 1) ≤ Real.log (Nat.choose w 2 : ℝ) :=
      Real.log_le_log (by linarith) hw1_le_ch
    have hlog_ub : Real.log (1 + 2 / (2 * (w : ℝ) - 2)) ≤ 1 / ((w : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (2 * (w : ℝ) - 2))
      have heq : 1 + 2 / (2 * (w : ℝ) - 2) - 1 = 1 / ((w : ℝ) - 1) := by
        field_simp [hw1_pos.ne']; ring
      linarith
    have hlog_pos : 0 < Real.log (1 + 2 / (2 * (w : ℝ) - 2)) :=
      Real.log_pos (by linarith [show 0 < 2 / (2 * (w : ℝ) - 2) from by positivity])
    have hlog_ch_nn : 0 ≤ Real.log (Nat.choose w 2 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ w))
    have hdiv : ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) ≤
        Real.log (Nat.choose w 2 : ℝ) / Real.log (1 + 2 / (2 * (w : ℝ) - 2)) := by
      have h1 := div_le_div_of_nonneg_left hlog_ch_nn hlog_pos hlog_ub
      have heq : Real.log (Nat.choose w 2 : ℝ) / (1 / ((w : ℝ) - 1)) =
          ((w : ℝ) - 1) * Real.log (Nat.choose w 2 : ℝ) := by
        field_simp [hw1_pos.ne']
      have hmul : ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) ≤
          ((w : ℝ) - 1) * Real.log (Nat.choose w 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_ch hw1_pos.le
      linarith
    rw [quboExp_def]
    have hlt := Nat.lt_floor_add_one (Real.log (Nat.choose w 2 : ℝ) /
      Real.log (1 + 2 / (2 * (w : ℝ) - 2)) + 1)
    push_cast at hlt ⊢
    linarith
  have hU_lb : ((w - 1 : ℕ) : ℝ) ^ quboExp w w 2 ≤ quboMaxUpperBoundFast (w + 1) w w 2 := by
    rw [quboMaxUpperBoundFast_def, hq1]
    dsimp only
    have hch_ge : (1 : ℝ) ≤ (Nat.choose w 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ w)
    have hwl_nn : 0 ≤ ((w - 1 : ℕ) : ℝ) ^ quboExp w w 2 := by positivity
    have hf : ((w - 1 : ℕ) : ℝ) ^ quboExp w w 2 ≤
        (Nat.choose w 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w w 2 :=
      le_mul_of_one_le_left hwl_nn hch_ge
    have hρ_nn : 0 ≤ quboPenaltyCoeffFast w w 2 := by
      rw [quboPenaltyCoeffFast_def, objMinUpperBound_def]
      have hsub_nn : 0 ≤ (w : ℝ) - ((2 : ℕ) : ℝ) / 2 := by norm_num; linarith
      positivity
    linarith [show 0 ≤ quboPenaltyCoeffFast w w 2 *
      (if 2 * (w - 1) < w then ((w - (w - 1) : ℕ) : ℝ) ^ 2 else ((w - 1 : ℕ) : ℝ) ^ 2) by
      split_ifs <;> positivity]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr he
  have hpow_pos : 0 < ((w - 1 : ℕ) : ℝ) ^ quboExp w w 2 := by
    have : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 1)
    exact pow_pos this _
  have hlogb_lb : (quboExp w w 2 : ℝ) * Real.log ((w : ℝ) - 1) ≤
      Real.logb 2 (quboMaxUpperBoundFast (w + 1) w w 2) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpow_pos hU_lb
    have h2 : Real.logb 2 (((w - 1 : ℕ) : ℝ) ^ quboExp w w 2) =
        ((quboExp w w 2 : ℝ) * Real.log ((w : ℝ) - 1)) / Real.log 2 := by
      rw [Real.logb, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ w)]; simp [mul_div_assoc]
    have h3 : (quboExp w w 2 : ℝ) * Real.log ((w : ℝ) - 1) ≤
        ((quboExp w w 2 : ℝ) * Real.log ((w : ℝ) - 1)) / Real.log 2 :=
      le_div_self (mul_nonneg (by positivity) hlogw1_pos.le)
        (Real.log_pos (by norm_num)) hlog2_lt1
    linarith
  have hbits_ge : Real.logb 2 (quboMaxUpperBoundFast (w + 1) w w 2) ≤
      (quboBitsFast (w + 1) w w 2 : ℝ) := by
    rw [quboBitsFast_def]
    have hc := Nat.le_ceil (Real.logb 2 (quboMaxUpperBoundFast (w + 1) w w 2))
    push_cast; linarith
  have hw_half : (w : ℝ) / 2 ≤ (w : ℝ) - 1 := by linarith
  have hprod : ((w : ℝ) / 2) * Real.log ((w : ℝ) - 1) ^ 2 ≤
      ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hw_half (by positivity)
  have hmul : ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) * Real.log ((w : ℝ) - 1) ≤
      (quboExp w w 2 : ℝ) * Real.log ((w : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hl_lb hlogw1_pos.le
  nlinarith

/-- Parameter domain for refuting downstream uniform $O(\cdot)$ claims relying on eq. `(39)`,
including the standing feasibility/QUBO qualifiers `2 ≤ d`, `Even d`, `d < 2 * w`, and eq. `(39)`'s
explicit condition `w ≠ 2 * d`. -/
abbrev uniformAsymptoticsRefutationSet : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧ 2 ≤ p.2.2.1 ∧
    2 ≤ p.2.1 ∧ 2 ≤ p.2.2.2 ∧ Even p.2.2.2 ∧ p.2.2.2 < 2 * p.2.1 ∧
    p.2.1 ≠ 2 * p.2.2.2 ∧ p.2.1 ≤ p.1 ∧
    p.2.2.1 - 1 ≤ reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧
    ∃ C : Finset (Fin p.1 → ZMod 2), IsConstantWeightCode p.1 p.2.1 p.2.2.1 p.2.2.2 C}

private lemma quboBitsFast_le_quboBitsRed_succ_wt_two {w : ℕ} (hw : 3 ≤ w) :
    quboBitsFast (w + 1) w w 2 ≤ quboBitsRed (w + 1) w w 2 := by
  rw [quboBitsFast_def, quboBitsRed_def]
  refine Nat.add_le_add_right (Nat.ceil_mono ?_) 1
  have hq1_w : reducedCombNumVars (w + 1) w 2 = w := reducedCombNumVars_succ_wt_two (by omega)
  have hpos_fast : 0 < quboMaxUpperBoundFast (w + 1) w w 2 :=
    quboMaxUpperBoundFast_pos_local (by rw [hq1_w]; omega) (by omega)
  refine Real.logb_le_logb_of_le (by norm_num) hpos_fast ?_
  rw [quboMaxUpperBoundFast_def, quboMaxUpperBoundRed_def, hq1_w]
  dsimp only
  have hρ : quboPenaltyCoeffFast w w 2 ≤ quboPenaltyCoeffRed (w + 1) w w 2 := by
    rw [quboPenaltyCoeffFast_def, quboPenaltyCoeffRed_def, objMinUpperBound_def, hq1_w]
    have htwo : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hsub : ((w : ℝ) - 1) = ((w - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    rw [htwo, hsub]
    have hch : (Nat.choose (w - 1) 2 : ℝ) ≤ (Nat.choose w 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le w 1)
    gcongr
  gcongr

private lemma exists_succ_wt_pred_bits_gt (N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ w : ℕ, max N 5 ≤ w ∧
      K * ((w : ℝ) + Real.log (w : ℝ) ^ 2) < (quboBitsFast (w + 1) w w 2 : ℝ) ∧
      K * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) < (quboBitsFast (w + 1) w w 2 : ℝ) := by
  obtain ⟨w, hw⟩ := exists_nat_gt (Real.exp (10 * max K 1 + 10) + (N : ℝ) + 5)
  have he : (1 : ℝ) ≤ Real.exp (10 * max K 1 + 10) := Real.one_le_exp (by positivity)
  have hN_le : N ≤ w := by
    have : (N : ℝ) ≤ (w : ℝ) := by linarith
    exact_mod_cast this
  have hw5 : 5 ≤ w := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (w : ℝ))
  have hw3 : 3 ≤ w := by omega
  have hw_exp : Real.exp (10 * max K 1 + 10) < (w : ℝ) - 1 := by linarith
  have hw1_gt0 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (1 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 1 < w)
    linarith
  have hlog_lb : 10 * max K 1 + 10 ≤ Real.log ((w : ℝ) - 1) :=
    (Real.le_log_iff_exp_le hw1_gt0).mpr hw_exp.le
  have hlog_sq : 12 * max K 1 ≤ Real.log ((w : ℝ) - 1) ^ 2 := by
    have h1 : 10 * max K 1 + 10 ≤ Real.log ((w : ℝ) - 1) := hlog_lb
    have h2 : 1 ≤ max K 1 := le_max_right K 1
    nlinarith
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hlog1 : Real.log (w : ℝ) ≤ (w : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog2 : Real.log (w : ℝ) ^ 2 ≤ 4 * (w : ℝ) := log_sq_le_four_mul hw1
  have hlb := quboBitsFast_succ_wt_two_lb hw3
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hprod_lb : 6 * max K 1 * (w : ℝ) ≤ ((w : ℝ) / 2) * Real.log ((w : ℝ) - 1) ^ 2 := by
    nlinarith
  have hlt1 : K * ((w : ℝ) + Real.log (w : ℝ) ^ 2) < (quboBitsFast (w + 1) w w 2 : ℝ) := by
    have hKmax : K ≤ max K 1 := le_max_left K 1
    have h1 : K * ((w : ℝ) + Real.log (w : ℝ) ^ 2) ≤ max K 1 * (5 * (w : ℝ)) :=
      mul_le_mul hKmax (by linarith) (by positivity) (by positivity)
    have h2 : max K 1 * (5 * (w : ℝ)) < 6 * max K 1 * (w : ℝ) := by
      have hK1 : 1 ≤ max K 1 := le_max_right K 1
      nlinarith
    linarith
  have hlt2 : K * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) <
      (quboBitsFast (w + 1) w w 2 : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hK) hlt1
  exact ⟨w, max_le hN_le hw5, hlt1, hlt2⟩

/-- **Sequence-restricted refutation of downstream uniform $O(\cdot)$ claims**: along the valid
constant-weight code family `(n, w, M, d) = (w + 1, w, w, 2)` (`5 ≤ w`, where `2 ≤ d`, `Even d`,
`d < 2 * w`, `w ≠ 2 * d`, and $q_1 = w$), substituting `l = O(log M)` into eqs. `(40)`, `(41)`,
`(48)`, and `(56)`–`(59)` (Table II) fails simultaneously as $w \to \infty$. -/
theorem not_uniform_asymptotics_of_eq39_downstream_atTop :
    (¬ ((fun w : ℕ ↦ (quboBitsRed (w + 1) w w 2 : ℝ)) =O[Filter.atTop]
        fun w ↦ Real.log (reducedCombNumVars (w + 1) w 2 : ℝ) +
          Real.log (w : ℝ) * Real.log (w : ℝ))) ∧
    (¬ ((fun w : ℕ ↦
        (reducedCombNumVars (w + 1) w 2 : ℝ) + (quboBitsRed (w + 1) w w 2 : ℝ)) =O[Filter.atTop]
        fun w ↦ (reducedCombNumVars (w + 1) w 2 : ℝ) +
          Real.log (w : ℝ) * Real.log (w : ℝ))) ∧
    (¬ ((fun w : ℕ ↦ (quboBitsFast (w + 1) w w 2 : ℝ)) =O[Filter.atTop]
        fun w ↦ Real.log (reducedCombNumVars (w + 1) w 2 : ℝ) +
          Real.log (w : ℝ) * Real.log (w : ℝ))) ∧
    (¬ ((fun w : ℕ ↦
        (gateCountH (reducedCombNumVars (w + 1) w 2) (quboBitsFast (w + 1) w w 2) : ℝ)) =O[
          Filter.atTop]
        fun w ↦ (reducedCombNumVars (w + 1) w 2 : ℝ) +
          Real.log (w : ℝ) * Real.log (w : ℝ))) ∧
    (¬ ((fun w : ℕ ↦ (gateCountR (quboBitsFast (w + 1) w w 2) : ℝ)) =O[Filter.atTop]
        fun w ↦ Real.log (reducedCombNumVars (w + 1) w 2 : ℝ) +
          Real.log (w : ℝ) * Real.log (w : ℝ))) ∧
    (¬ ((fun w : ℕ ↦
        (gateCount1CR (reducedCombNumVars (w + 1) w 2) (quboBitsFast (w + 1) w w 2) : ℝ)) =O[
          Filter.atTop]
        fun w ↦ (reducedCombNumVars (w + 1) w 2 : ℝ) *
          (Real.log (reducedCombNumVars (w + 1) w 2 : ℝ) +
            Real.log (w : ℝ) * Real.log (w : ℝ)))) ∧
    (¬ ((fun w : ℕ ↦
        (gateCount2CR (reducedCombNumVars (w + 1) w 2) (quboBitsFast (w + 1) w w 2) : ℝ)) =O[
          Filter.atTop]
        fun w ↦ (reducedCombNumVars (w + 1) w 2 : ℝ) ^ 2 *
          (Real.log (reducedCombNumVars (w + 1) w 2 : ℝ) +
            Real.log (w : ℝ) * Real.log (w : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, _, hlt⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw3 : 3 ≤ w := le_trans (by decide : 3 ≤ 5) (le_trans (le_max_right _ _) hw)
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    have hrg : (quboBitsFast (w + 1) w w 2 : ℝ) ≤ (quboBitsRed (w + 1) w w 2 : ℝ) := by
      exact_mod_cast quboBitsFast_le_quboBitsRed_succ_wt_two hw3
    have hnn : 0 ≤ Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) ≤
        max C 0 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq : Real.log (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ) =
        Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, hlt, _⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw3 : 3 ≤ w := le_trans (by decide : 3 ≤ 5) (le_trans (le_max_right _ _) hw)
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    have hrg : (quboBitsFast (w + 1) w w 2 : ℝ) ≤ (quboBitsRed (w + 1) w w 2 : ℝ) := by
      exact_mod_cast quboBitsFast_le_quboBitsRed_succ_wt_two hw3
    have hnn : 0 ≤ (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * ((w : ℝ) + Real.log (w : ℝ) ^ 2) ≤
        max C 0 * ((w : ℝ) + Real.log (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq : (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ) =
        (w : ℝ) + Real.log (w : ℝ) ^ 2 := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, _, hlt⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw5 : 5 ≤ w := le_trans (le_max_right _ _) hw
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    have hnn : 0 ≤ Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) ≤
        max C 0 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq : Real.log (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ) =
        Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, hlt, _⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw5 : 5 ≤ w := le_trans (le_max_right _ _) hw
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega), gateCountH_def,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    push_cast at hmem
    have hnn : 0 ≤ (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * ((w : ℝ) + Real.log (w : ℝ) ^ 2) ≤
        max C 0 * ((w : ℝ) + Real.log (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq : (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ) =
        (w : ℝ) + Real.log (w : ℝ) ^ 2 := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, _, hlt⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw5 : 5 ≤ w := le_trans (le_max_right _ _) hw
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega), gateCountR_def,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    have hnn : 0 ≤ Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) ≤
        max C 0 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq : Real.log (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ) =
        Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, _, hlt⟩ := exists_succ_wt_pred_bits_gt N (le_max_right C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw5 : 5 ≤ w := le_trans (le_max_right _ _) hw
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega), gateCount1CR_def,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    push_cast at hmem
    have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
    have hmul : (w : ℝ) * (max C 0 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) <
        (w : ℝ) * (quboBitsFast (w + 1) w w 2 : ℝ) :=
      mul_lt_mul_of_pos_left hlt hw_pos
    have hnn : 0 ≤ (w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) := by positivity
    have hCmax : C * ((w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) ≤
        max C 0 * ((w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hnn
    have heq1 : (w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ)) =
        (w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) := by ring
    have heq2 : max C 0 * ((w : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) =
        (w : ℝ) * (max C 0 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) := by ring
    linarith
  · intro hO
    rcases hO.bound with ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N, hN⟩
    obtain ⟨w, hw, _, hlt⟩ := exists_succ_wt_pred_bits_gt N (by positivity : 0 ≤ 4 * max C 0)
    have hN_le : N ≤ w := le_trans (le_max_left _ _) hw
    have hw5 : 5 ≤ w := le_trans (le_max_right _ _) hw
    have hmem := hN w hN_le
    rw [reducedCombNumVars_succ_wt_two (by omega), gateCount2CR_def,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmem
    push_cast at hmem
    have hch_pos : (0 : ℝ) < (Nat.choose w 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ w)
    have hch4 : (w : ℝ) ^ 2 ≤ 4 * (Nat.choose w 2 : ℝ) := by
      have h1 : w * w + 2 ≤ 2 * (w * (w - 1)) := by
        rcases w with _ | w'
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      have h2 : w * (w - 1) ≤ 2 * (w * (w - 1) / 2) + 1 := by omega
      have h3 : w * w ≤ 4 * (w * (w - 1) / 2) := by omega
      rw [Nat.choose_two_right]
      exact_mod_cast (by simpa [sq] using h3)
    have hmul : (Nat.choose w 2 : ℝ) *
          ((4 * max C 0) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) <
        (Nat.choose w 2 : ℝ) * (quboBitsFast (w + 1) w w 2 : ℝ) :=
      mul_lt_mul_of_pos_left hlt hch_pos
    have hnn : 0 ≤ Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2 := by positivity
    have hCmax : C * ((w : ℝ) ^ 2 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) ≤
        max C 0 * ((w : ℝ) ^ 2 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have hch_mul : max C 0 * ((w : ℝ) ^ 2 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) ≤
        max C 0 * (4 * (Nat.choose w 2 : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch4 hnn) (le_max_right _ _)
    have heq1 : (w : ℝ) ^ 2 * (Real.log (w : ℝ) + Real.log (w : ℝ) * Real.log (w : ℝ)) =
        (w : ℝ) ^ 2 * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2) := by ring
    have heq2 : max C 0 * (4 * (Nat.choose w 2 : ℝ) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) =
        (Nat.choose w 2 : ℝ) * ((4 * max C 0) * (Real.log (w : ℝ) + Real.log (w : ℝ) ^ 2)) := by
      ring
    linarith

/-- **Refutation of downstream uniform $O(\cdot)$ claims**: substituting the false uniform bound
`l = O(log M)` of eq. `(39)` makes the uniform paper $O(\cdot)$ claims in eqs. `(40)`, `(41)`,
`(48)`, and `(56)`–`(59)` (Table II) fail simultaneously over `uniformAsymptoticsRefutationSet`
(valid feasible constant-weight codes with `2 ≤ d`, `Even d`, `d < 2 * w`, `w ≠ 2 * d`),
witnessed by the family `(n, w, M, d) = (w + 1, w, w, 2)` (`5 ≤ w`, $q_1 = w$). -/
theorem not_uniform_asymptotics_of_eq39_downstream :
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCountH (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCountR (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCount1CR (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) *
          (Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ)))) ∧
    (¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCount2CR (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal uniformAsymptoticsRefutationSet]
        fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
          (Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ)))) := by
  have ht : Filter.Tendsto (fun w : ℕ ↦ (w + 1, w, w, 2)) Filter.atTop
      (Filter.principal uniformAsymptoticsRefutationSet) := by
    rw [Filter.tendsto_principal, Filter.eventually_atTop]
    refine ⟨5, fun w hw5 ↦ ?_⟩
    have hq1 := reducedCombNumVars_succ_wt_two (by omega : 1 ≤ w)
    refine ⟨?_, ?_, ?_, ?_, ⟨1, rfl⟩, ?_, ?_, ?_, ?_, exists_code_succ_wt_pred (by omega)⟩ <;>
      dsimp only <;> omega
  rcases not_uniform_asymptotics_of_eq39_downstream_atTop with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨fun hO ↦ h1 (hO.comp_tendsto ht), fun hO ↦ h2 (hO.comp_tendsto ht),
    fun hO ↦ h3 (hO.comp_tendsto ht), fun hO ↦ h4 (hO.comp_tendsto ht),
    fun hO ↦ h5 (hO.comp_tendsto ht), fun hO ↦ h6 (hO.comp_tendsto ht),
    fun hO ↦ h7 (hO.comp_tendsto ht)⟩

end Papers.arxiv_2211_04637
