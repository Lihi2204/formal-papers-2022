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
public import Papers.arxiv_2211_04637.GroverUpperBound
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Complexity Bounds and Eq. (39) Downstream Analysis

Formalizes the asymptotic $O(\cdot)$ bounds (`Asymptotics.IsBigO`) from Sections III-B, III-C-1,
and III-D (eqs. `(37)`–`(42)`, `(47)`–`(48)`, `(56)`–`(59)`, and Table II) of Kein Yukiyoshi and
Naoki Ishikawa, *Quantum Search Algorithm for Binary Constant Weight Codes*
(`arXiv:2211.04637v1`):

1. **Reduced and fast QUBO objective bounds (eqs. `(37)`, `(38)`, `(47)`)**:
   - `quboMaxUpperBoundRed_isBigO_branch1`, `quboMaxUpperBoundRed_isBigO_branch2`: eq. `(37)`.
   - `quboBitsRed_isBigO_branch1`, `quboBitsRed_isBigO_branch2`: eq. `(38)`.
   - `quboMaxUpperBoundFast_isBigO_branch1`, `quboMaxUpperBoundFast_isBigO_branch2`: eq. `(47)`.
2. **Exponent $l$ and downstream simplifications (eqs. `(39)`–`(41)`, `(48)`)**:
   - `quboExp_isBigO_log_of_fixed`: valid fixed-`(w, d)` bound $l = O_w(\log M)$.
   - `quboExp_isBigO_uniform`: valid uniform bound $l = O((2w - d + 2) \log M)$.
   - `not_quboExp_isBigO_log_atTop`: sequence-restricted refutation of uniform $l = O(\log M)$
     along $(w + 2, w, 3, 2)$ as $w \to \infty$.
   - `not_quboExp_isBigO_log_uniform`: refutation of uniform $l = O(\log M)$ on valid feasible
     codes (`2 ≤ d`, `Even d`, `d < 2 * w`, `w ≠ 2 * d`).
   - `quboBitsRed_isBigO_fixed`, `totalBitsRed_isBigO_fixed`, `quboBitsFast_isBigO_fixed`:
     fixed-`(w, d)` forms of eqs. `(40)`, `(41)`, `(48)`.
   - `quboBitsRed_isBigO_uniform`, `totalBitsRed_isBigO_uniform`, `quboBitsFast_isBigO_uniform`:
     repaired uniform forms with the `(2 * w - d + 2)` factor.
   - `not_uniform_asymptotics_of_eq39_downstream` (in `UniformAsymptoticsRefutation.lean`):
     refutation of the uniform paper $O(\cdot)$ claims in eqs. `(40)`, `(41)`, `(48)`, and
     `(56)`–`(59)` (Table II) on the feasible family `(n, w, M, d) = (w + 1, w, w, 2)`.
3. **BBHT query complexity (eq. `(42)`)**:
   - `bbhtUpperBoundCeil_isBigO`, `isMinOn_bbhtExpectedCost_norm_le`.
4. **Quantum gate-count asymptotics (eqs. `(56)`–`(59)`, Table II)**:
   - `gateCountH_isBigO`, `gateCountR_isBigO`, `gateCount1CR_isBigO`, `gateCount2CR_isBigO`,
     `gateCountIQFT_isBigO`, `gateCountTotal_isBigO`: `IsBigO` in `(q₁, q₂)`.
   - Fixed-`(w, d)` and repaired uniform `IsBigO` bounds for `gateCountH/R/1CR/2CR` at
     `q₂ = quboBitsFast n w M d`.
-/

public section

namespace Papers.arxiv_2211_04637

open Asymptotics Filter Finset

/-! ### Helper Bounds -/

section Helpers

private lemma choose_two_le_sq_real (m : ℕ) : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : m * (m - 1) / 2 ≤ m * m :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  exact_mod_cast (by simpa [sq] using h1)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

private lemma log_five_le_two : Real.log 5 ≤ 2 := by
  have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have h1 : (9 / 4 : ℝ) < Real.exp (1 / 2 : ℝ) ^ 2 := by nlinarith
  have h2 : (81 / 16 : ℝ) < Real.exp (1 / 2 : ℝ) ^ 4 := by nlinarith
  have h4 : Real.exp 2 = Real.exp (1 / 2 : ℝ) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

private lemma logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  calc Real.log x / Real.log 2
      ≤ Real.log x / (1 / 2) := div_le_div_of_nonneg_left hlogx (by norm_num) log_two_gt_half.le
    _ = 2 * Real.log x := by ring

private lemma nat_ceil_logb_two_add_one_le {U A : ℝ} (hU_pos : 0 < U) (hUA : U ≤ A)
    (hA1 : 1 ≤ A) :
    ((Nat.ceil (Real.logb 2 U) + 1 : ℕ) : ℝ) ≤ 2 * Real.log A + 2 := by
  have hceil_le : (Nat.ceil (Real.logb 2 U) : ℝ) ≤ Real.logb 2 A + 1 := by
    by_cases hlog : 0 ≤ Real.logb 2 U
    · have hlt : (Nat.ceil (Real.logb 2 U) : ℝ) < Real.logb 2 U + 1 := Nat.ceil_lt_add_one hlog
      have hmono : Real.logb 2 U ≤ Real.logb 2 A := Real.logb_le_logb_of_le (by norm_num) hU_pos hUA
      linarith
    · push Not at hlog
      have hceil0 : Nat.ceil (Real.logb 2 U) = 0 := Nat.ceil_eq_zero.mpr hlog.le
      have hA_nn : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA1
      rw [hceil0]; simp; linarith
  have h2log := logb_two_le_two_mul_log hA1
  push_cast
  linarith

private lemma log_mul_log_nonneg {M w : ℕ} (hM : 1 ≤ M) (hw : 1 ≤ w) :
    0 ≤ Real.log (M : ℝ) * Real.log (w : ℝ) :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast hM)) (Real.log_nonneg (by exact_mod_cast hw))

private lemma log_red_nonneg {n w d : ℕ} (hq₁ : 1 ≤ reducedCombNumVars n w d) :
    0 ≤ Real.log (reducedCombNumVars n w d : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hq₁)

private lemma two_mul_sub_nonneg {w d : ℕ} (hdw : d ≤ 2 * w) :
    (0 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
  have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
  linarith

private lemma one_le_two_mul_sub {w d : ℕ} (hdw : d < 2 * w) :
    (1 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
  have : (d : ℝ) + 1 ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
  linarith

private lemma log_const_mul_pow3 {c q w M : ℝ} {k l m : ℕ}
    (hc : 0 < c) (hq : 0 < q) (hw : 0 < w) (hM : 0 < M) :
    Real.log (c * (q ^ k * w ^ l * M ^ m)) =
      Real.log c + (k : ℝ) * Real.log q + (l : ℝ) * Real.log w + (m : ℝ) * Real.log M := by
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  ring

private lemma quboMaxUpperBoundRed_pos {n w M d : ℕ} (hq₁ : 1 ≤ reducedCombNumVars n w d) :
    0 < quboMaxUpperBoundRed n w M d := by
  rw [quboMaxUpperBoundRed_def]
  dsimp only
  have h1 : 0 ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) *
      ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := by positivity
  have hρ : 1 ≤ quboPenaltyCoeffRed n w M d := by
    rw [quboPenaltyCoeffRed_def]
    have : 0 ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) *
        ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := by positivity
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

private lemma quboMaxUpperBoundFast_pos {n w M d : ℕ} (hq₁ : 1 ≤ reducedCombNumVars n w d)
    (hdw : d ≤ 2 * w) : 0 < quboMaxUpperBoundFast n w M d := by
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

private lemma quboPenaltyCoeffRed_le {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hw : 1 ≤ w) :
    quboPenaltyCoeffRed n w M d ≤
      2 * ((reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d) := by
  rw [quboPenaltyCoeffRed_def]
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ quboExp w M d ≤ (w : ℝ) ^ quboExp w M d := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hf : (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d ≤
      (reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d :=
    mul_le_mul (choose_two_le_sq_real _) hw1_le (by positivity) (by positivity)
  have hq₁_r : (1 : ℝ) ≤ (reducedCombNumVars n w d : ℝ) := by exact_mod_cast hq₁
  have hw_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwl : (1 : ℝ) ≤ (w : ℝ) ^ quboExp w M d := one_le_pow₀ hw_r
  have h1 : 1 ≤ (reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d := by nlinarith
  linarith

private lemma quboPenaltyCoeffFast_le {w M d : ℕ} (hM : 2 ≤ M) (hdw : d + 2 ≤ 2 * w) :
    quboPenaltyCoeffFast w M d ≤
      2 * ((M : ℝ) ^ 2 * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d) := by
  rw [quboPenaltyCoeffFast_def, objMinUpperBound_def]
  have hsub1 : (1 : ℝ) ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have : (d : ℝ) + 2 ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hsubl : 1 ≤ ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := one_le_pow₀ hsub1
  have hch : (Nat.choose (M - 1) 2 : ℝ) ≤ (M : ℝ) ^ 2 :=
    (choose_two_le_sq_real (M - 1)).trans (by
      have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      nlinarith)
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 : (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d ≤
      (M : ℝ) ^ 2 * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d :=
    mul_le_mul_of_nonneg_right hch (by positivity)
  have h2 : 1 ≤ (M : ℝ) ^ 2 * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by nlinarith
  linarith

private lemma quboMaxUpperBoundRed_le_branch1 {n w M d : ℕ}
    (hbr : 2 * (M - 1) < reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 1 ≤ w) :
    quboMaxUpperBoundRed n w M d ≤
      9 * ((reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d *
        ((reducedCombNumVars n w d : ℝ) - (M : ℝ)) ^ 2) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hqm_real : (1 : ℝ) ≤ (q₁ : ℝ) - (M : ℝ) := by
    have : (M : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ q₁)
    linarith
  have hρ_le := quboPenaltyCoeffRed_le (n := n) (w := w) (M := M) (d := d) (by omega) hw
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hf_base : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤
      (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * ((q₁ : ℝ) - (M : ℝ)) ^ 2 := by
    have hsq : 1 ≤ ((q₁ : ℝ) - (M : ℝ)) ^ 2 := by nlinarith
    exact (le_mul_of_one_le_right (by positivity) hsq).trans' hf_base
  have hdiff_le : ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((q₁ : ℝ) - (M : ℝ)) ^ 2 := by
    have heq : ((q₁ - (M - 1) : ℕ) : ℝ) = (q₁ : ℝ) - (M : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : M - 1 ≤ q₁), Nat.cast_sub (by omega : 1 ≤ M)]; ring
    rw [heq]; nlinarith
  have hg_le : quboPenaltyCoeffRed n w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
      8 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * ((q₁ : ℝ) - (M : ℝ)) ^ 2) := by
    have h1 := mul_le_mul hρ_le hdiff_le (by positivity) (by positivity)
    exact h1.trans_eq (by ring)
  rw [quboMaxUpperBoundRed_def]
  dsimp only
  split_ifs with hlt
  · dsimp only [q₁, l] at *
    linarith
  · exact absurd hbr hlt

private lemma quboMaxUpperBoundRed_le_branch2 {n w M d : ℕ}
    (hbr : reducedCombNumVars n w d ≤ 2 * (M - 1))
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 1 ≤ w) :
    quboMaxUpperBoundRed n w M d ≤
      3 * ((reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d * (M : ℝ) ^ 2) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hnot : ¬ (2 * (M - 1) < q₁) := not_lt.mpr hbr
  have hρ_le := quboPenaltyCoeffRed_le (n := n) (w := w) (M := M) (d := d) hq₁ hw
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hf_base : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤
      (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2 := by
    have hM_sq : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
    exact (le_mul_of_one_le_right (by positivity) hM_sq).trans' hf_base
  have hm_sq : ((M - 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    nlinarith
  have hg_le : quboPenaltyCoeffRed n w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
      2 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2) :=
    (mul_le_mul hρ_le hm_sq (by positivity) (by positivity)).trans_eq (by ring)
  rw [quboMaxUpperBoundRed_def]
  dsimp only
  split_ifs with hlt
  · exact absurd hlt hnot
  · dsimp only [q₁, l] at *
    linarith

private lemma quboMaxUpperBoundRed_le_poly {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 1 ≤ w) :
    quboMaxUpperBoundRed n w M d ≤
      4 * ((reducedCombNumVars n w d : ℝ) ^ 4 * (w : ℝ) ^ quboExp w M d * (M : ℝ) ^ 2) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hρ_le := quboPenaltyCoeffRed_le (n := n) (w := w) (M := M) (d := d) hq₁ hw
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hf_base : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hq_sq : (1 : ℝ) ≤ (q₁ : ℝ) ^ 2 := by nlinarith
  have hM_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤
      (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hM_sq
    have h2 : (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2 ≤
        (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2 := by
      have h1' : (q₁ : ℝ) ^ 2 ≤ (q₁ : ℝ) ^ 4 := by nlinarith
      gcongr
    exact hf_base.trans (h1.trans h2)
  have hX_nn : 0 ≤ (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2 := by positivity
  rw [quboMaxUpperBoundRed_def]
  dsimp only
  split_ifs
  · have hdiff : ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤ (q₁ : ℝ) ^ 2 := by
      have : ((q₁ - (M - 1) : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.sub_le q₁ (M - 1)
      nlinarith
    have hg1 : quboPenaltyCoeffRed n w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l) :=
      (mul_le_mul hρ_le hdiff (by positivity) (by positivity)).trans_eq (by ring)
    have hg : quboPenaltyCoeffRed n w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2) :=
      hg1.trans (by
        have : (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l ≤ (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hM_sq
        linarith)
    dsimp only [q₁, l] at *
    linarith
  · have hm : ((M - 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      nlinarith
    have hg1 : quboPenaltyCoeffRed n w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2) :=
      (mul_le_mul hρ_le hm (by positivity) (by positivity)).trans_eq (by ring)
    have hg : quboPenaltyCoeffRed n w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2) :=
      hg1.trans (by
        have : (q₁ : ℝ) ^ 2 ≤ (q₁ : ℝ) ^ 4 := by nlinarith
        have hwl : 0 ≤ (w : ℝ) ^ l * (M : ℝ) ^ 2 := by positivity
        nlinarith)
    dsimp only [q₁, l] at *
    linarith

private lemma quboMaxUpperBoundFast_le_poly {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 1 ≤ w) (hdw : d ≤ 2 * w) :
    quboMaxUpperBoundFast n w M d ≤
      3 * ((reducedCombNumVars n w d : ℝ) ^ 2 * (w : ℝ) ^ quboExp w M d * (M : ℝ) ^ 4) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hw_ge : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwl_ge : (1 : ℝ) ≤ (w : ℝ) ^ l := one_le_pow₀ hw_ge
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hsub_nonneg : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hsub_le_w : ((w : ℝ) - (d : ℝ) / 2) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; linarith
  have hρ_le : quboPenaltyCoeffFast w M d ≤ 2 * ((M : ℝ) ^ 2 * (w : ℝ) ^ l) := by
    rw [quboPenaltyCoeffFast_def, objMinUpperBound_def]
    have hch_M : (Nat.choose (M - 1) 2 : ℝ) ≤ (M : ℝ) ^ 2 :=
      (choose_two_le_sq_real (M - 1)).trans (by
        have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        nlinarith)
    have h1 := mul_le_mul hch_M hsub_le_w (by positivity) (by positivity)
    have h2 : 1 ≤ (M : ℝ) ^ 2 * (w : ℝ) ^ l := by nlinarith
    linarith
  have hM_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM4 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := by nlinarith
  have hf_base : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤
      (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4 :=
    hf_base.trans (le_mul_of_one_le_right (by positivity) hM4)
  rw [quboMaxUpperBoundFast_def]
  dsimp only
  split_ifs
  · have hdiff : ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤ (q₁ : ℝ) ^ 2 := by
      have : ((q₁ - (M - 1) : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.sub_le q₁ (M - 1)
      nlinarith
    have hg1 : quboPenaltyCoeffFast w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2) :=
      (mul_le_mul hρ_le hdiff (by positivity) (by positivity)).trans_eq (by ring)
    have hg : quboPenaltyCoeffFast w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4) :=
      hg1.trans (by
        have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by nlinarith
        have hpos : 0 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l := by positivity
        nlinarith)
    linarith
  · have hm : ((M - 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      nlinarith
    have hg1 : quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
        2 * ((w : ℝ) ^ l * (M : ℝ) ^ 4) :=
      (mul_le_mul hρ_le hm (by positivity) (by positivity)).trans_eq (by ring)
    have hq_sq : (1 : ℝ) ≤ (q₁ : ℝ) ^ 2 := by nlinarith
    have hg : quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
        2 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4) :=
      hg1.trans (by
        have : (w : ℝ) ^ l * (M : ℝ) ^ 4 ≤ (q₁ : ℝ) ^ 2 * ((w : ℝ) ^ l * (M : ℝ) ^ 4) :=
          le_mul_of_one_le_left (by positivity) hq_sq
        linarith)
    linarith

private lemma quboExp_le_mul_log {w M d : ℕ} (hdw : d < 2 * w) (hM : 2 ≤ M) :
    (quboExp w M d : ℝ) ≤ (2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) := by
  have hlexp : (quboExp w M d : ℝ) ≤
      ((2 * (w : ℝ) - (d : ℝ) + 2) / 2) * Real.log (Nat.choose M 2 : ℝ) + 1 := by
    have hnat := quboExp_le_linear_log hdw hM
    have hcast : (quboExp w M d : ℝ) ≤
        (Nat.floor (((2 * (w : ℝ) - (d : ℝ) + 2) / 2) *
          Real.log (Nat.choose M 2 : ℝ) + 1) : ℝ) := Nat.cast_le.mpr hnat
    have hnonneg : 0 ≤ ((2 * (w : ℝ) - (d : ℝ) + 2) / 2) * Real.log (Nat.choose M 2 : ℝ) + 1 := by
      have h2wd : (0 : ℝ) < 2 * (w : ℝ) - (d : ℝ) := by
        have : (d : ℝ) < 2 * (w : ℝ) := by exact_mod_cast hdw
        linarith
      have hch : (1 : ℝ) ≤ (Nat.choose M 2 : ℝ) := by exact_mod_cast Nat.choose_pos hM
      have := Real.log_nonneg hch
      positivity
    exact hcast.trans (Nat.floor_le hnonneg)
  have hlog_choose : Real.log (Nat.choose M 2 : ℝ) ≤ 2 * Real.log (M : ℝ) := by
    have hch_pos : (0 : ℝ) < (Nat.choose M 2 : ℝ) := by exact_mod_cast Nat.choose_pos hM
    calc Real.log (Nat.choose M 2 : ℝ)
        ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log hch_pos (choose_two_le_sq_real M)
      _ = 2 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_gt : (1 : ℝ) < 2 * Real.log (M : ℝ) := by
    have := lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hM2)
    linarith
  have h2wd_nn : (0 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw.le
    linarith
  nlinarith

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

end Helpers

/-! ### Section III-B & III-C-1: QUBO Objective and Qubit Asymptotics (Eqs. (37)–(41), (47)–(48)) -/

section QuboAsymptotics

/-- Branch-1 domain `2 * (M - 1) < q₁`, `2 ≤ M`, `1 ≤ w` for eqs. `(37)`–`(38)`. -/
abbrev asympRedBranch1Set : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 2 * (p.2.2.1 - 1) < reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧
    2 ≤ p.2.2.1 ∧ 1 ≤ p.2.1}

/-- Branch-2 domain `q₁ ≤ 2 * (M - 1)`, `1 ≤ q₁`, `2 ≤ M`, `1 ≤ w` for eqs. `(37)`–`(38)`. -/
abbrev asympRedBranch2Set : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | reducedCombNumVars p.1 p.2.1 p.2.2.2 ≤ 2 * (p.2.2.1 - 1) ∧
    1 ≤ reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧ 2 ≤ p.2.2.1 ∧ 1 ≤ p.2.1}

/-- Uniform `(w, M, d)` domain `2 ≤ M`, `d < 2 * w` for eq. `(39)`. -/
abbrev asympExpUniformSet : Set (ℕ × ℕ × ℕ) :=
  {p | 2 ≤ p.2.1 ∧ p.2.2 < 2 * p.1}

/-- **Eq. (37), branch 1**: for `2 * (M - 1) < q₁`, `2 ≤ M`, and `1 ≤ w`,
$\overline{E}'_{\mathrm{max}} = O(q_1^2 w^l (q_1 - M)^2)$. -/
theorem quboMaxUpperBoundRed_isBigO_branch1 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ quboMaxUpperBoundRed p.1 p.2.1 p.2.2.1 p.2.2.2) =O[
        Filter.principal asympRedBranch1Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
          (p.2.1 : ℝ) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 *
          ((reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) - (p.2.2.1 : ℝ)) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hM, hw⟩
  dsimp only at *
  have hpos : 0 < quboMaxUpperBoundRed n w M d := quboMaxUpperBoundRed_pos (by omega)
  have hle := quboMaxUpperBoundRed_le_branch1 hbr hM hw
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
  exact hle

/-- **Eq. (37), branch 2**: for `q₁ ≤ 2 * (M - 1)`, `1 ≤ q₁`, `2 ≤ M`, and `1 ≤ w`,
$\overline{E}'_{\mathrm{max}} = O(q_1^2 w^l M^2)$. -/
theorem quboMaxUpperBoundRed_isBigO_branch2 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ quboMaxUpperBoundRed p.1 p.2.1 p.2.2.1 p.2.2.2) =O[
        Filter.principal asympRedBranch2Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
          (p.2.1 : ℝ) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 * (p.2.2.1 : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hq₁, hM, hw⟩
  dsimp only at *
  have hpos : 0 < quboMaxUpperBoundRed n w M d := quboMaxUpperBoundRed_pos hq₁
  have hle := quboMaxUpperBoundRed_le_branch2 hbr hq₁ hM hw
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
  exact hle

/-- **Eq. (38), branch 1**: for `2 * (M - 1) < q₁`, `2 ≤ M`, and `1 ≤ w`,
$q_2' = O(\log q_1 + l \log w)$. -/
theorem quboBitsRed_isBigO_branch1 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
        Filter.principal asympRedBranch1Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (quboExp p.2.1 p.2.2.1 p.2.2.2 : ℝ) * Real.log (p.2.1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 28 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hM, hw⟩
  dsimp only at *
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge3 : 3 ≤ q₁ := by omega
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ q₁)
  have hlog_q1_pos : (1 : ℝ) < Real.log (q₁ : ℝ) * 2 := by
    have hlog3 : (1 / 2 : ℝ) < Real.log (q₁ : ℝ) :=
      lt_of_lt_of_le log_two_gt_half
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ q₁)))
    linarith
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
  have hpos : 0 < quboMaxUpperBoundRed n w M d := quboMaxUpperBoundRed_pos (by omega)
  have hdiff_nn : 0 ≤ (q₁ : ℝ) - (M : ℝ) := by
    have : (M : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (by omega : M ≤ q₁)
    linarith
  have hdiff_le : (q₁ : ℝ) - (M : ℝ) ≤ (q₁ : ℝ) := by
    linarith [show (0 : ℝ) ≤ (M : ℝ) from by positivity]
  have hU_le : quboMaxUpperBoundRed n w M d ≤ 9 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l) := by
    have h1 := quboMaxUpperBoundRed_le_branch1 hbr hM hw
    have h2 : ((q₁ : ℝ) - (M : ℝ)) ^ 2 ≤ (q₁ : ℝ) ^ 2 := by nlinarith
    have hwl : 0 ≤ (w : ℝ) ^ l := by positivity
    have h3 : (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * ((q₁ : ℝ) - (M : ℝ)) ^ 2 ≤
        (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l := by
      calc (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * ((q₁ : ℝ) - (M : ℝ)) ^ 2
          ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (q₁ : ℝ) ^ 2 := by gcongr
        _ = (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l := by ring
    dsimp only [q₁, l] at *
    linarith
  have hA1 : 1 ≤ 9 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l) := by
    have hwl : 1 ≤ (w : ℝ) ^ l := one_le_pow₀ hw_ge1
    have hq4 : 1 ≤ (q₁ : ℝ) ^ 4 := one_le_pow₀ hq₁_ge1
    nlinarith
  have hbits := nat_ceil_logb_two_add_one_le hpos hU_le hA1
  have hlogA : Real.log (9 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l)) =
      Real.log 9 + 4 * Real.log (q₁ : ℝ) + (l : ℝ) * Real.log (w : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog9 : Real.log 9 ≤ 4 := by
    have he : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log 3 ≤ 2 :=
      (Real.log_le_log (by norm_num) (by norm_num)).trans log_five_le_two
    linarith
  have hZ_nn : 0 ≤ (l : ℝ) * Real.log (w : ℝ) := by positivity
  rw [quboBitsRed_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  rw [hlogA] at hbits
  dsimp only [q₁, l] at *
  linarith

/-- **Eq. (38), branch 2**: for `q₁ ≤ 2 * (M - 1)`, `1 ≤ q₁`, `2 ≤ M`, and `1 ≤ w`,
$q_2' = O(\log q_1 + l \log w + \log M)$. -/
theorem quboBitsRed_isBigO_branch2 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
        Filter.principal asympRedBranch2Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (quboExp p.2.1 p.2.2.1 p.2.2.2 : ℝ) * Real.log (p.2.1 : ℝ) + Real.log (p.2.2.1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hq₁, hM, hw⟩
  dsimp only at *
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_gt : (1 : ℝ) < Real.log (M : ℝ) * 2 := by
    have hlogM := lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hM_ge2)
    linarith
  have hpos : 0 < quboMaxUpperBoundRed n w M d := quboMaxUpperBoundRed_pos hq₁
  have hU_le := quboMaxUpperBoundRed_le_branch2 hbr hq₁ hM hw
  have hA1 : 1 ≤ 3 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2) := by
    have h1 : 1 ≤ (w : ℝ) ^ l := one_le_pow₀ hw_ge1
    have h2 : 1 ≤ (q₁ : ℝ) ^ 2 := one_le_pow₀ hq₁_ge1
    have h3 : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
    have h12 : 1 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l := by nlinarith
    nlinarith
  have hbits := nat_ceil_logb_two_add_one_le hpos hU_le hA1
  have hlogA : Real.log (3 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 2)) =
      Real.log 3 + 2 * Real.log (q₁ : ℝ) + (l : ℝ) * Real.log (w : ℝ) + 2 * Real.log (M : ℝ) := by
    simpa using log_const_mul_pow3 (k := 2) (l := l) (m := 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans log_five_le_two
  have hq1_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg hq₁_ge1
  have hw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
  have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hZ_nn : 0 ≤ (l : ℝ) * Real.log (w : ℝ) := by positivity
  rw [quboBitsRed_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  rw [hlogA] at hbits
  dsimp only [q₁, l] at *
  linarith

/-- **Eq. (39), fixed `(w, d)`**: for any fixed `(w, d)` with `d < 2 * w`,
$l(w, M, d) = O(\log M)$ as $M \to \infty$. -/
theorem quboExp_isBigO_log_of_fixed {w d : ℕ} (hdw : d < 2 * w) :
    (fun M : ℕ ↦ (quboExp w M d : ℝ)) =O[Filter.atTop] fun M : ℕ ↦ Real.log (M : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (2 * (w : ℝ) - (d : ℝ) + 4) ?_
  rw [Filter.eventually_atTop]
  refine ⟨2, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_nonneg hM1)]
  exact quboExp_le_mul_log hdw hM

/-- **Eq. (39), repaired uniform bound**: for all `(w, M, d)` with `2 ≤ M` and `d < 2 * w`,
$l(w, M, d) = O((2w - d + 2) \log M)$. -/
theorem quboExp_isBigO_uniform :
    (fun p : ℕ × ℕ × ℕ ↦ (quboExp p.1 p.2.1 p.2.2 : ℝ)) =O[Filter.principal asympExpUniformSet]
      fun p : ℕ × ℕ × ℕ ↦ (2 * (p.1 : ℝ) - (p.2.2 : ℝ) + 2) * Real.log (p.2.1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_principal]
  rintro ⟨w, M, d⟩ ⟨hM, hdw⟩
  dsimp only at *
  have hle := quboExp_le_mul_log hdw hM
  have h2wd_ge : (1 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) + 1 ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Sequence-restricted refutation of uniform `l = O(log M)` in eq. (39)**: along the valid
constant-weight code family `(n, w, M, d) = (w + 2, w, 3, 2)` (`5 ≤ w`, where `2 ≤ d`, `Even d`,
`d < 2 * w`, and `w ≠ 2 * d`), there is no constant `C : ℝ` bounding `quboExp w 3 2 ≤ C * log 3`
as `w → ∞`. -/
theorem not_quboExp_isBigO_log_atTop :
    ¬ ((fun w : ℕ ↦ (quboExp w 3 2 : ℝ)) =O[Filter.atTop] fun _ : ℕ ↦ Real.log 3) := by
  intro hO
  rcases hO.bound with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N, hN⟩
  obtain ⟨w, hw⟩ := exists_nat_gt (max (C + 2) (max (N : ℝ) 4))
  have hN_le : N ≤ w := by
    have : (N : ℝ) < (w : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hw
    exact_mod_cast this.le
  have hw2 : 2 < w := by
    have : (4 : ℝ) < (w : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hw
    exact_mod_cast (by linarith : (2 : ℝ) < (w : ℝ))
  have hCw : C + 2 < (w : ℝ) := lt_of_le_of_lt (le_max_left _ _) hw
  have hmem := hN w hN_le
  have h3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hqubo_lb : ((w : ℝ) - 1) * Real.log 3 ≤ (quboExp w 3 2 : ℝ) := by
    have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
      have : (2 : ℝ) < (w : ℝ) := by exact_mod_cast hw2
      linarith
    have hw2_pos : (0 : ℝ) < 2 * (w : ℝ) - 2 := by linarith
    have hu_pos : (0 : ℝ) < 1 + 2 / (2 * (w : ℝ) - 2) := by positivity
    have hlog_ub : Real.log (1 + 2 / (2 * (w : ℝ) - 2)) ≤ 1 / ((w : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have heq : 1 + 2 / (2 * (w : ℝ) - 2) - 1 = 1 / ((w : ℝ) - 1) := by
        field_simp [hw1_pos.ne']; ring
      linarith
    have hlog_pos : 0 < Real.log (1 + 2 / (2 * (w : ℝ) - 2)) :=
      Real.log_pos (by linarith [show 0 < 2 / (2 * (w : ℝ) - 2) from by positivity])
    have hdiv : ((w : ℝ) - 1) * Real.log 3 ≤
        Real.log (Nat.choose 3 2 : ℝ) / Real.log (1 + 2 / (2 * (w : ℝ) - 2)) := by
      have hc : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
      rw [hc]
      have h1 := div_le_div_of_nonneg_left h3pos.le hlog_pos hlog_ub
      have heq : Real.log 3 / (1 / ((w : ℝ) - 1)) = ((w : ℝ) - 1) * Real.log 3 := by
        field_simp [hw1_pos.ne']
      linarith
    rw [quboExp_def]
    have hlt := Nat.lt_floor_add_one (Real.log (Nat.choose 3 2 : ℝ) /
      Real.log (1 + 2 / (2 * (w : ℝ) - 2)) + 1)
    push_cast at hlt ⊢
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h3pos.le] at hmem
  nlinarith

/-- **Refutation of uniform `l = O(log M)` in eq. (39)**: over valid constant-weight code
parameters `(n, w, M, d)` satisfying `2 ≤ M`, `2 ≤ d`, `Even d`, `d < 2 * w`, `w ≠ 2 * d`, and
`w ≤ n`, there is no uniform constant `C : ℝ` bounding `quboExp w M d ≤ C * Real.log M`
(witnessed by `(w + 2, w, 3, 2)` for `5 ≤ w`). -/
theorem not_quboExp_isBigO_log_uniform :
    ¬ ((fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboExp p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[Filter.principal
        {p : ℕ × ℕ × ℕ × ℕ |
          2 ≤ p.2.2.1 ∧ 2 ≤ p.2.2.2 ∧ Even p.2.2.2 ∧ p.2.2.2 < 2 * p.2.1 ∧
            p.2.1 ≠ 2 * p.2.2.2 ∧ p.2.1 ≤ p.1 ∧
            ∃ C : Finset (Fin p.1 → ZMod 2), IsConstantWeightCode p.1 p.2.1 p.2.2.1 p.2.2.2 C}]
        fun p : ℕ × ℕ × ℕ × ℕ ↦ Real.log (p.2.2.1 : ℝ)) := by
  intro hO
  have ht : Filter.Tendsto (fun w : ℕ ↦ (w + 2, w, 3, 2)) Filter.atTop
      (Filter.principal {p : ℕ × ℕ × ℕ × ℕ |
        2 ≤ p.2.2.1 ∧ 2 ≤ p.2.2.2 ∧ Even p.2.2.2 ∧ p.2.2.2 < 2 * p.2.1 ∧
          p.2.1 ≠ 2 * p.2.2.2 ∧ p.2.1 ≤ p.1 ∧
          ∃ C : Finset (Fin p.1 → ZMod 2), IsConstantWeightCode p.1 p.2.1 p.2.2.1 p.2.2.2 C}) := by
    rw [Filter.tendsto_principal, Filter.eventually_atTop]
    refine ⟨5, fun w hw5 ↦ ?_⟩
    let f : Fin 3 → Fin (w + 2) → ZMod 2 :=
      fun k j ↦ if j.val = k.val ∨ j.val = w + 1 then 0 else 1
    have hinj : Function.Injective f := by
      intro a b hab
      have h0 := congrFun hab ⟨a.val, by omega⟩
      have ha : a.val < 3 := a.isLt
      by_cases heq : a = b
      · exact heq
      · exfalso
        have hne : a.val ≠ b.val := fun h ↦ heq (Fin.ext h)
        have hfa : f a ⟨a.val, by omega⟩ = 0 := by simp [f]
        have hfb : f b ⟨a.val, by omega⟩ = 1 := by
          simp [f, hne, show a.val ≠ w + 1 by omega]
        rw [hfa, hfb] at h0
        exact zero_ne_one h0
    have hwt : ∀ k : Fin 3, hammingNorm (f k) = w := by
      intro k
      have hk_lt : k.val < 3 := k.isLt
      have hfilt : (Finset.univ.filter fun j : Fin (w + 2) ↦ f k j ≠ 0) =
          (Finset.univ.erase ⟨w + 1, by omega⟩).erase ⟨k.val, by omega⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, f, ne_eq,
          Fin.ext_iff]
        by_cases hj : j.val = k.val ∨ j.val = w + 1 <;> simp [hj] <;> tauto
      rw [hammingNorm, hfilt, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · omega
      · simp [Fin.ext_iff]; omega
    have hex : ∃ C₀ : Finset (Fin (w + 2) → ZMod 2), IsConstantWeightCode (w + 2) w 3 2 C₀ :=
      ⟨Finset.univ.image f, isConstantWeightCode_of_weight_inj f hinj hwt⟩
    change 2 ≤ 3 ∧ 2 ≤ 2 ∧ Even 2 ∧ 2 < 2 * w ∧ w ≠ 2 * 2 ∧ w ≤ w + 2 ∧ _
    exact ⟨by omega, by omega, ⟨1, rfl⟩, by omega, by omega, by omega, hex⟩
  exact not_quboExp_isBigO_log_atTop (by simpa [Function.comp_def] using hO.comp_tendsto ht)

/-- Fast-QUBO branch-1 domain for eq. `(47)`. -/
abbrev asympFastBranch1Set : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 2 * (p.2.2.1 - 1) < reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧
    2 ≤ p.2.2.1 ∧ 1 ≤ p.2.1 ∧ p.2.2.2 + 2 ≤ 2 * p.2.1}

/-- Fast-QUBO branch-2 domain for eq. `(47)`. -/
abbrev asympFastBranch2Set : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | reducedCombNumVars p.1 p.2.1 p.2.2.2 ≤ 2 * (p.2.2.1 - 1) ∧
    1 ≤ reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧ 2 ≤ p.2.2.1 ∧
    1 ≤ p.2.1 ∧ p.2.2.2 + 2 ≤ 2 * p.2.1}

/-- Fixed-`(w, d)` domain `1 ≤ q₁`, `2 ≤ M` for eqs. `(40)`–`(41)`, `(48)`, and `(56)`–`(59)`. -/
abbrev asympFixedSet (w d : ℕ) : Set (ℕ × ℕ) :=
  {p | 1 ≤ reducedCombNumVars p.1 w d ∧ 2 ≤ p.2}

/-- Repaired uniform domain `1 ≤ q₁`, `2 ≤ M`, `2 ≤ w`, `d < 2 * w` for eqs. `(40)`–`(41)`,
`(48)`, and Table II. -/
abbrev asympUniformSet : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 1 ≤ reducedCombNumVars p.1 p.2.1 p.2.2.2 ∧ 2 ≤ p.2.2.1 ∧
    2 ≤ p.2.1 ∧ p.2.2.2 < 2 * p.2.1}

/-- **Eq. (47), branch 1**: for `2 * (M - 1) < q₁`, `2 ≤ M`, `1 ≤ w`, and `d + 2 ≤ 2 * w`,
$\overline{E}''_{\mathrm{max}} = O(q_1^2 w^l + M^2 (w - d / 2)^l (q_1 - M)^2)$. -/
theorem quboMaxUpperBoundFast_isBigO_branch1 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ quboMaxUpperBoundFast p.1 p.2.1 p.2.2.1 p.2.2.2) =O[
        Filter.principal asympFastBranch1Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
          (p.2.1 : ℝ) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 +
          (p.2.2.1 : ℝ) ^ 2 * ((p.2.1 : ℝ) - (p.2.2.2 : ℝ) / 2) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 *
            ((reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) - (p.2.2.1 : ℝ)) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hM, hw, hdw⟩
  dsimp only at *
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hpos : 0 < quboMaxUpperBoundFast n w M d :=
    quboMaxUpperBoundFast_pos (by omega) (by omega)
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hsub_nn : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have : (d : ℝ) + 2 ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hρ_le := quboPenaltyCoeffFast_le hM hdw
  have hdiff_le : ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((q₁ : ℝ) - (M : ℝ)) ^ 2 := by
    have heq : ((q₁ - (M - 1) : ℕ) : ℝ) = (q₁ : ℝ) - (M : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : M - 1 ≤ q₁), Nat.cast_sub (by omega : 1 ≤ M)]; ring
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) - (M : ℝ) := by
      have : (M : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ q₁)
      linarith
    rw [heq]; nlinarith
  have hg_le : quboPenaltyCoeffFast w M d * ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 ≤
      8 * ((M : ℝ) ^ 2 * ((w : ℝ) - (d : ℝ) / 2) ^ l * ((q₁ : ℝ) - (M : ℝ)) ^ 2) :=
    (mul_le_mul hρ_le hdiff_le (by positivity) (by positivity)).trans_eq (by ring)
  have hA_nn : 0 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l := by positivity
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
  rw [quboMaxUpperBoundFast_def]
  dsimp only
  split_ifs with hlt
  · dsimp only [q₁, l] at *
    linarith
  · exact absurd hbr hlt

/-- **Eq. (47), branch 2**: for `q₁ ≤ 2 * (M - 1)`, `1 ≤ q₁`, `2 ≤ M`, `1 ≤ w`, and `d + 2 ≤ 2 * w`,
$\overline{E}''_{\mathrm{max}} = O(q_1^2 w^l + M^4 (w - d / 2)^l)$. -/
theorem quboMaxUpperBoundFast_isBigO_branch2 :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ quboMaxUpperBoundFast p.1 p.2.1 p.2.2.1 p.2.2.2) =O[
        Filter.principal asympFastBranch2Set]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
          (p.2.1 : ℝ) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 +
          (p.2.2.1 : ℝ) ^ 4 *
            ((p.2.1 : ℝ) - (p.2.2.2 : ℝ) / 2) ^ quboExp p.2.1 p.2.2.1 p.2.2.2 := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hbr, hq₁, hM, hw, hdw⟩
  dsimp only at *
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hnot : ¬ (2 * (M - 1) < q₁) := not_lt.mpr hbr
  have hpos : 0 < quboMaxUpperBoundFast n w M d := quboMaxUpperBoundFast_pos hq₁ (by omega)
  have hw1_le : ((w - 1 : ℕ) : ℝ) ^ l ≤ (w : ℝ) ^ l := by
    gcongr; exact_mod_cast Nat.sub_le w 1
  have hsub_nn : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have : (d : ℝ) + 2 ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hf_le : (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ l ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l :=
    mul_le_mul (choose_two_le_sq_real q₁) hw1_le (by positivity) (by positivity)
  have hρ_le := quboPenaltyCoeffFast_le hM hdw
  have hm_sq : ((M - 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    nlinarith
  have hg_le : quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ) ^ 2 ≤
      2 * ((M : ℝ) ^ 4 * ((w : ℝ) - (d : ℝ) / 2) ^ l) :=
    (mul_le_mul hρ_le hm_sq (by positivity) (by positivity)).trans_eq (by ring)
  have hA_nn : 0 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l := by positivity
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
  rw [quboMaxUpperBoundFast_def]
  dsimp only
  split_ifs with hlt
  · exact absurd hlt hnot
  · dsimp only [q₁, l] at *
    linarith

private lemma quboBitsRed_le_linear_log {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (quboBitsRed n w M d : ℝ) ≤
      8 * Real.log (reducedCombNumVars n w d : ℝ) +
        (16 * (2 * (w : ℝ) - (d : ℝ) + 4)) * Real.log (M : ℝ) * Real.log (w : ℝ) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hw_ge2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpos : 0 < quboMaxUpperBoundRed n w M d := quboMaxUpperBoundRed_pos hq₁
  have hU_le := quboMaxUpperBoundRed_le_poly hq₁ hM (by omega)
  have hA1 : 1 ≤ 4 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2) := by
    have h1 : 1 ≤ (w : ℝ) ^ l := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (q₁ : ℝ) ^ 4 := one_le_pow₀ hq₁_ge1
    have h3 : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
    have h12 : 1 ≤ (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l := by nlinarith
    have h123 : 1 ≤ (q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2 := by nlinarith
    linarith
  have hbits := nat_ceil_logb_two_add_one_le hpos hU_le hA1
  have hlogA : Real.log (4 * ((q₁ : ℝ) ^ 4 * (w : ℝ) ^ l * (M : ℝ) ^ 2)) =
      Real.log 4 + 4 * Real.log (q₁ : ℝ) + (l : ℝ) * Real.log (w : ℝ) + 2 * Real.log (M : ℝ) := by
    simpa using log_const_mul_pow3 (k := 4) (l := l) (m := 2)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans log_five_le_two
  have hlogw_gt : (1 / 2 : ℝ) < Real.log (w : ℝ) :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hw_ge2)
  have hlogM_gt : (1 / 2 : ℝ) < Real.log (M : ℝ) :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hM_ge2)
  have h2wd_nn : (0 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw.le
    linarith
  have hl_mul : (l : ℝ) * Real.log (w : ℝ) ≤
      (2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ) :=
    mul_le_mul_of_nonneg_right (quboExp_le_mul_log hdw hM) (by linarith)
  have h2l : 2 * ((l : ℝ) * Real.log (w : ℝ)) ≤
      2 * ((2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ)) := by linarith
  have hM_abs : 2 * Real.log (M : ℝ) ≤ 4 * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
  have h4M : 4 * Real.log (M : ℝ) ≤ 8 * Real.log (M : ℝ) * Real.log (w : ℝ) := by linarith
  have hconst_abs : (6 : ℝ) ≤ 24 * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
  have hsum_eq : 2 * ((2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ)) +
      8 * Real.log (M : ℝ) * Real.log (w : ℝ) + 24 * Real.log (M : ℝ) * Real.log (w : ℝ) =
      (2 * (2 * (w : ℝ) - (d : ℝ)) + 40) * Real.log (M : ℝ) * Real.log (w : ℝ) := by ring
  have hprod_le : (2 * (2 * (w : ℝ) - (d : ℝ)) + 40) * Real.log (M : ℝ) * Real.log (w : ℝ) ≤
      (16 * (2 * (w : ℝ) - (d : ℝ) + 4)) * Real.log (M : ℝ) * Real.log (w : ℝ) := by
    have hnn : 0 ≤ Real.log (M : ℝ) * Real.log (w : ℝ) := by positivity
    nlinarith
  rw [quboBitsRed_def]
  rw [hlogA] at hbits
  dsimp only [q₁, l] at *
  linarith

private lemma quboBitsFast_le_linear_log {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (quboBitsFast n w M d : ℝ) ≤
      4 * Real.log (reducedCombNumVars n w d : ℝ) +
        (16 * (2 * (w : ℝ) - (d : ℝ) + 4)) * Real.log (M : ℝ) * Real.log (w : ℝ) := by
  set q₁ : ℕ := reducedCombNumVars n w d
  set l : ℕ := quboExp w M d
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hw_ge2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpos : 0 < quboMaxUpperBoundFast n w M d := quboMaxUpperBoundFast_pos hq₁ hdw.le
  have hU_le := quboMaxUpperBoundFast_le_poly hq₁ hM (by omega) hdw.le
  have hA1 : 1 ≤ 3 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4) := by
    have h1 : 1 ≤ (w : ℝ) ^ l := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (q₁ : ℝ) ^ 2 := one_le_pow₀ hq₁_ge1
    have h3 : 1 ≤ (M : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h12 : 1 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l := by nlinarith
    have h123 : 1 ≤ (q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4 :=
      one_le_mul_of_one_le_of_one_le h12 h3
    linarith
  have hbits := nat_ceil_logb_two_add_one_le hpos hU_le hA1
  have hlogA : Real.log (3 * ((q₁ : ℝ) ^ 2 * (w : ℝ) ^ l * (M : ℝ) ^ 4)) =
      Real.log 3 + 2 * Real.log (q₁ : ℝ) + (l : ℝ) * Real.log (w : ℝ) + 4 * Real.log (M : ℝ) := by
    simpa using log_const_mul_pow3 (k := 2) (l := l) (m := 4)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans log_five_le_two
  have hlogw_gt : (1 / 2 : ℝ) < Real.log (w : ℝ) :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hw_ge2)
  have hlogM_gt : (1 / 2 : ℝ) < Real.log (M : ℝ) :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hM_ge2)
  have h2wd_nn : (0 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw.le
    linarith
  have hl_mul : (l : ℝ) * Real.log (w : ℝ) ≤
      (2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ) :=
    mul_le_mul_of_nonneg_right (quboExp_le_mul_log hdw hM) (by linarith)
  have h2l : 2 * ((l : ℝ) * Real.log (w : ℝ)) ≤
      2 * ((2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ)) := by linarith
  have hM_abs : 8 * Real.log (M : ℝ) ≤ 16 * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
  have hconst_abs : (6 : ℝ) ≤ 24 * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
  have hsum_eq : 2 * ((2 * (w : ℝ) - (d : ℝ) + 4) * Real.log (M : ℝ) * Real.log (w : ℝ)) +
      16 * Real.log (M : ℝ) * Real.log (w : ℝ) + 24 * Real.log (M : ℝ) * Real.log (w : ℝ) =
      (2 * (2 * (w : ℝ) - (d : ℝ)) + 48) * Real.log (M : ℝ) * Real.log (w : ℝ) := by ring
  have hprod_le : (2 * (2 * (w : ℝ) - (d : ℝ)) + 48) * Real.log (M : ℝ) * Real.log (w : ℝ) ≤
      (16 * (2 * (w : ℝ) - (d : ℝ) + 4)) * Real.log (M : ℝ) * Real.log (w : ℝ) := by
    have hnn : 0 ≤ Real.log (M : ℝ) * Real.log (w : ℝ) := by positivity
    nlinarith
  rw [quboBitsFast_def]
  rw [hlogA] at hbits
  dsimp only [q₁, l] at *
  linarith

/-- **Eq. (40), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$q_2' = O(\log q_1 + \log M \log w)$. -/
theorem quboBitsRed_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦ (quboBitsRed p.1 w p.2 d : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ Real.log (reducedCombNumVars p.1 w d : ℝ) +
        Real.log (p.2 : ℝ) * Real.log (w : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 8) ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, M⟩ ⟨hq₁, hM⟩
  dsimp only at *
  have hle := quboBitsRed_le_linear_log hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  have h2wd := two_mul_sub_nonneg hdw.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  nlinarith

private lemma isBigO_uniform_of_bound {f g : ℕ × ℕ × ℕ × ℕ → ℝ} {C : ℝ}
    (hf : ∀ n w M d : ℕ, 1 ≤ reducedCombNumVars n w d → 2 ≤ M → 2 ≤ w → d < 2 * w →
      0 ≤ f (n, w, M, d) ∧ 0 ≤ g (n, w, M, d) ∧ f (n, w, M, d) ≤ C * g (n, w, M, d)) :
    f =O[Filter.principal asympUniformSet] g := by
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, w, M, d⟩ ⟨hq₁, hM, hw, hdw⟩
  rcases hf n w M d hq₁ hM hw hdw with ⟨hfn, hgn, hle⟩
  rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
  exact hle

/-- **Eq. (40), repaired uniform bound**: uniformly over `2 ≤ w`, `2 ≤ M`, `d < 2 * w`, `1 ≤ q₁`,
$q_2' = O(\log q_1 + (2w - d + 2) \log M \log w)$. -/
theorem quboBitsRed_isBigO_uniform :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
        Filter.principal asympUniformSet]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) *
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ) := by
  refine isBigO_uniform_of_bound (C := 32) fun n w M d hq₁ hM hw hdw ↦ ?_
  have hle := quboBitsRed_le_linear_log hq₁ hM hw hdw
  have h2wd := one_le_two_mul_sub hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  refine ⟨by positivity, by positivity, by nlinarith⟩

/-- **Eq. (41), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$q_1 + q_2' = O(q_1 + \log M \log w)$. -/
theorem totalBitsRed_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦ (reducedCombNumVars p.1 w d : ℝ) + (quboBitsRed p.1 w p.2 d : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ (reducedCombNumVars p.1 w d : ℝ) + Real.log (p.2 : ℝ) * Real.log (w : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 9) ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, M⟩ ⟨hq₁, hM⟩
  dsimp only at *
  have hle := quboBitsRed_le_linear_log hq₁ hM hw hdw
  have hq₁_1 : (1 : ℝ) ≤ (reducedCombNumVars n w d : ℝ) := by exact_mod_cast hq₁
  have hlog_le : Real.log (reducedCombNumVars n w d : ℝ) ≤ (reducedCombNumVars n w d : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  have h2wd := two_mul_sub_nonneg hdw.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- **Eq. (41), repaired uniform bound**: uniformly over `2 ≤ w`, `2 ≤ M`, `d < 2 * w`, `1 ≤ q₁`,
$q_1 + q_2' = O(q_1 + (2w - d + 2) \log M \log w)$. -/
theorem totalBitsRed_isBigO_uniform :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (quboBitsRed p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[Filter.principal asympUniformSet]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) *
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ) := by
  refine isBigO_uniform_of_bound (C := 32) fun n w M d hq₁ hM hw hdw ↦ ?_
  have hle := quboBitsRed_le_linear_log hq₁ hM hw hdw
  have h2wd := one_le_two_mul_sub hdw
  have hq₁_1 : (1 : ℝ) ≤ (reducedCombNumVars n w d : ℝ) := by exact_mod_cast hq₁
  have hlog_le : Real.log (reducedCombNumVars n w d : ℝ) ≤ (reducedCombNumVars n w d : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  refine ⟨by positivity, by positivity, by nlinarith⟩

private lemma isBigO_fixed_of_bound {w d : ℕ} {f g : ℕ × ℕ → ℝ} {C : ℝ}
    (hf : ∀ n M : ℕ, 1 ≤ reducedCombNumVars n w d → 2 ≤ M →
      0 ≤ f (n, M) ∧ 0 ≤ g (n, M) ∧ f (n, M) ≤ C * g (n, M)) :
    f =O[Filter.principal (asympFixedSet w d)] g := by
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, M⟩ ⟨hq₁, hM⟩
  rcases hf n M hq₁ hM with ⟨hfn, hgn, hle⟩
  rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
  exact hle

private lemma quboBitsFast_le_fixed_rhs {n w M d : ℕ} (hq₁ : 1 ≤ reducedCombNumVars n w d)
    (hM : 2 ≤ M) (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (quboBitsFast n w M d : ℝ) ≤ (16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 4) *
      (Real.log (reducedCombNumVars n w d : ℝ) + Real.log (M : ℝ) * Real.log (w : ℝ)) := by
  have hle := quboBitsFast_le_linear_log hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  have h2wd := two_mul_sub_nonneg hdw.le
  nlinarith

/-- **Eq. (48), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$q_2'' = O(\log q_1 + \log M \log w)$. -/
theorem quboBitsFast_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦ (quboBitsFast p.1 w p.2 d : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ Real.log (reducedCombNumVars p.1 w d : ℝ) +
        Real.log (p.2 : ℝ) * Real.log (w : ℝ) := by
  refine isBigO_fixed_of_bound (C := 16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 4) fun n M hq₁ hM ↦ ?_
  have hle := quboBitsFast_le_fixed_rhs hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  exact ⟨by positivity, by linarith, hle⟩

private lemma quboBitsFast_le_uniform_rhs {n w M d : ℕ}
    (hq₁ : 1 ≤ reducedCombNumVars n w d) (hM : 2 ≤ M) (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (quboBitsFast n w M d : ℝ) ≤
      32 * (Real.log (reducedCombNumVars n w d : ℝ) +
        (2 * (w : ℝ) - (d : ℝ) + 2) * Real.log (M : ℝ) * Real.log (w : ℝ)) := by
  have hle := quboBitsFast_le_linear_log hq₁ hM hw hdw
  have h2wd := one_le_two_mul_sub hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  nlinarith

/-- **Eq. (48), repaired uniform bound**: uniformly over `2 ≤ w`, `2 ≤ M`, `d < 2 * w`, `1 ≤ q₁`,
$q_2'' = O(\log q_1 + (2w - d + 2) \log M \log w)$. -/
theorem quboBitsFast_isBigO_uniform :
    (fun p : ℕ × ℕ × ℕ × ℕ ↦ (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[
        Filter.principal asympUniformSet]
      fun p : ℕ × ℕ × ℕ × ℕ ↦
        Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) *
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ) := by
  refine isBigO_uniform_of_bound (C := 32) fun n w M d hq₁ hM hw hdw ↦ ?_
  have hle := quboBitsFast_le_uniform_rhs hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  have h2wd := two_mul_sub_nonneg hdw.le
  refine ⟨by positivity, by positivity, hle⟩

end QuboAsymptotics

/-! ### Section III-B: BBHT Query Complexity Asymptotic Bound (Eq. (42)) -/

section BbhtQueryAsymptotics

/-- BBHT domain `0 < t` and `2 * t ≤ 2 ^ q₁` for eq. `(42)`. -/
abbrev asympBbhtSet : Set (ℕ × ℝ) :=
  {p | 0 < p.2 ∧ 2 * p.2 ≤ (2 : ℝ) ^ p.1}

/-- **Eq. (42)**: over `0 < t` and `2 * t ≤ 2 ^ q₁`, the BBHT rotation ceiling satisfies
$\lceil \frac{1 + \sqrt{2}}{2} \sqrt{2^{q_1} / t} \rceil = O(\sqrt{2^{q_1} / t})$. -/
theorem bbhtUpperBoundCeil_isBigO :
    (fun p : ℕ × ℝ ↦ (bbhtUpperBoundCeil p.2 ((2 : ℝ) ^ p.1) : ℝ)) =O[
        Filter.principal asympBbhtSet]
      fun p : ℕ × ℝ ↦ Real.sqrt ((2 : ℝ) ^ p.1 / p.2) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  rw [Filter.eventually_principal]
  rintro ⟨q₁, t⟩ ⟨ht, h2t⟩
  dsimp only at *
  have hrad_ge : (2 : ℝ) ≤ (2 : ℝ) ^ q₁ / t := (le_div_iff₀ ht).mpr h2t
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ q₁ / t) := by
    rw [Real.one_le_sqrt]; linarith
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hle : ((Nat.ceil (((1 + Real.sqrt 2) / 2) * Real.sqrt ((2 : ℝ) ^ q₁ / t)) : ℕ) : ℝ) <
      ((1 + Real.sqrt 2) / 2) * Real.sqrt ((2 : ℝ) ^ q₁ / t) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [bbhtUpperBoundCeil_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **Eq. (42) for optimal rotation parameters**: every minimizer $k_{\mathrm{opt}} \ge 1$ of
`bbhtExpectedCost t (2^q₁)` under `0 < t` and `2 * t ≤ 2 ^ q₁` satisfies
$\|k_{\mathrm{opt}}\| \le 3 \|\sqrt{2^{q_1} / t}\|$. -/
theorem isMinOn_bbhtExpectedCost_norm_le {q₁ : ℕ} {t k_opt : ℝ} (ht : 0 < t)
    (h2t : 2 * t ≤ (2 : ℝ) ^ q₁) (hk₁ : 1 ≤ k_opt)
    (hk_min : IsMinOn (bbhtExpectedCost t ((2 : ℝ) ^ q₁)) (Set.Ici 1) k_opt) :
    ‖k_opt‖ ≤ 3 * ‖Real.sqrt ((2 : ℝ) ^ q₁ / t)‖ := by
  have hmem := isMinOn_bbhtExpectedCost_le_ceil ht h2t hk₁ hk_min
  have hceil_lt : (bbhtUpperBoundCeil t ((2 : ℝ) ^ q₁) : ℝ) <
      ((1 + Real.sqrt 2) / 2) * Real.sqrt ((2 : ℝ) ^ q₁ / t) + 1 := by
    rw [bbhtUpperBoundCeil_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ q₁ / t) := by
    rw [Real.one_le_sqrt]; exact (le_div_iff₀ ht).mpr h2t |>.trans' (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Real.norm_of_nonneg (by linarith [hmem.1]), Real.norm_of_nonneg (by positivity)]
  nlinarith [hmem.2]

end BbhtQueryAsymptotics

/-! ### Section III-D: Quantum Gate-Count Asymptotics (Eqs. (56)–(59), Table II) -/

section GateCountAsymptotics

/-- **Table II (`H` in `(q₁, q₂)`)**: $G_{\mathrm{H}}(q_1, q_2) = O(q_1 + q_2)$. -/
theorem gateCountH_isBigO :
    (fun p : ℕ × ℕ ↦ (gateCountH p.1 p.2 : ℝ)) =O[⊤] fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with ⟨q₁, q₂⟩
  rw [gateCountH_def, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast; linarith

/-- **Table II (`R` in `q₂`)**: $G_{\mathrm{R}}(q_2) = O(q_2)$. -/
theorem gateCountR_isBigO :
    (fun q₂ : ℕ ↦ (gateCountR q₂ : ℝ)) =O[⊤] fun q₂ : ℕ ↦ (q₂ : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with q₂
  rw [gateCountR_def, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Table II (`1-CR` in `(q₁, q₂)`)**: $G_{\mathrm{1\text{-}CR}}(q_1, q_2) = O(q_1 q_2)$. -/
theorem gateCount1CR_isBigO :
    (fun p : ℕ × ℕ ↦ (gateCount1CR p.1 p.2 : ℝ)) =O[⊤] fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with ⟨q₁, q₂⟩
  rw [gateCount1CR_def, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast; linarith

/-- **Table II (`2-CR` in `(q₁, q₂)`)**: $G_{\mathrm{2\text{-}CR}}(q_1, q_2) = O(q_1^2 q_2)$. -/
theorem gateCount2CR_isBigO :
    (fun p : ℕ × ℕ ↦ (gateCount2CR p.1 p.2 : ℝ)) =O[⊤]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with ⟨q₁, q₂⟩
  rw [gateCount2CR_def, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  have h1 := choose_two_le_sq_real q₁
  nlinarith [show (0 : ℝ) ≤ (q₂ : ℝ) by positivity]

/-- **Table II (`IQFT`)**: $G_{\mathrm{IQFT}} = O(1)$. -/
theorem gateCountIQFT_isBigO :
    (fun _ : ℕ ↦ (gateCountIQFT : ℝ)) =O[⊤] fun _ : ℕ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with _
  simp [gateCountIQFT_eq]

/-- Positive-pair domain `1 ≤ q₁`, `1 ≤ q₂` for Table II total gate count. -/
abbrev asympPosPairSet : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2}

/-- **Total gate count in `(q₁, q₂)`**: for `1 ≤ q₁` and `1 ≤ q₂`,
$G_{\mathrm{total}}(q_1, q_2) = O(q_1^2 q_2)$. -/
theorem gateCountTotal_isBigO :
    (fun p : ℕ × ℕ ↦ (gateCountTotal p.1 p.2 : ℝ)) =O[Filter.principal asympPosPairSet]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  rw [Filter.eventually_principal]
  rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
  dsimp only at *
  have hq₁_1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂_1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂
  rw [gateCountTotal_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  have hch := choose_two_le_sq_real q₁
  have hq_sq : (1 : ℝ) ≤ (q₁ : ℝ) ^ 2 := by nlinarith
  have h1 : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 2 * (q₂ : ℝ) := by nlinarith
  have h2 : (2 : ℝ) * (q₂ : ℝ) ≤ 2 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ)) := by nlinarith
  have h3 : (q₁ : ℝ) * (q₂ : ℝ) ≤ (q₁ : ℝ) ^ 2 * (q₂ : ℝ) := by nlinarith
  have h4 : (Nat.choose q₁ 2 : ℝ) * (q₂ : ℝ) ≤ (q₁ : ℝ) ^ 2 * (q₂ : ℝ) :=
    mul_le_mul_of_nonneg_right hch (by positivity)
  have hexp : (2 + (q₁ : ℝ) + (Nat.choose q₁ 2 : ℝ)) * (q₂ : ℝ) =
      2 * (q₂ : ℝ) + (q₁ : ℝ) * (q₂ : ℝ) + (Nat.choose q₁ 2 : ℝ) * (q₂ : ℝ) := by ring
  linarith

/-- **Eq. (56), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$G_{\mathrm{H}}(q_1, q_2'') = O(q_1 + \log M \log w)$. -/
theorem gateCountH_fast_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦ (gateCountH (reducedCombNumVars p.1 w d) (quboBitsFast p.1 w p.2 d) : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ (reducedCombNumVars p.1 w d : ℝ) + Real.log (p.2 : ℝ) * Real.log (w : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 5) ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, M⟩ ⟨hq₁, hM⟩
  dsimp only at *
  have hle := quboBitsFast_le_linear_log hq₁ hM hw hdw
  have hq₁_1 : (1 : ℝ) ≤ (reducedCombNumVars n w d : ℝ) := by exact_mod_cast hq₁
  have hlog_le : Real.log (reducedCombNumVars n w d : ℝ) ≤ (reducedCombNumVars n w d : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  have h2wd : (0 : ℝ) ≤ 2 * (w : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw.le
    linarith
  rw [gateCountH_def, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  push_cast
  nlinarith

/-- **Eq. (57), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$G_{\mathrm{R}}(q_2'') = O(\log q_1 + \log M \log w)$. -/
theorem gateCountR_fast_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦ (gateCountR (quboBitsFast p.1 w p.2 d) : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦
        Real.log (reducedCombNumVars p.1 w d : ℝ) + Real.log (p.2 : ℝ) * Real.log (w : ℝ) := by
  simpa [gateCountR_def] using quboBitsFast_isBigO_fixed hw hdw

/-- **Eq. (58), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$G_{\mathrm{1\text{-}CR}}(q_1, q_2'') = O(q_1 (\log q_1 + \log M \log w))$. -/
theorem gateCount1CR_fast_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦
        (gateCount1CR (reducedCombNumVars p.1 w d) (quboBitsFast p.1 w p.2 d) : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ (reducedCombNumVars p.1 w d : ℝ) *
        (Real.log (reducedCombNumVars p.1 w d : ℝ) + Real.log (p.2 : ℝ) * Real.log (w : ℝ)) := by
  refine isBigO_fixed_of_bound (C := 16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 4) fun n M hq₁ hM ↦ ?_
  have hq2 := quboBitsFast_le_fixed_rhs hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  refine ⟨by positivity, by positivity, ?_⟩
  rw [gateCount1CR_def]
  push_cast
  exact (mul_le_mul_of_nonneg_left hq2 (by positivity)).trans_eq (by ring)

/-- **Eq. (59), fixed `(w, d)`**: for fixed `w ≥ 2` and `d < 2 * w`,
$G_{\mathrm{2\text{-}CR}}(q_1, q_2'') = O(q_1^2 (\log q_1 + \log M \log w))$. -/
theorem gateCount2CR_fast_isBigO_fixed {w d : ℕ} (hw : 2 ≤ w) (hdw : d < 2 * w) :
    (fun p : ℕ × ℕ ↦
        (gateCount2CR (reducedCombNumVars p.1 w d) (quboBitsFast p.1 w p.2 d) : ℝ)) =O[
        Filter.principal (asympFixedSet w d)]
      fun p : ℕ × ℕ ↦ (reducedCombNumVars p.1 w d : ℝ) ^ 2 *
        (Real.log (reducedCombNumVars p.1 w d : ℝ) + Real.log (p.2 : ℝ) * Real.log (w : ℝ)) := by
  refine isBigO_fixed_of_bound (C := 16 * (2 * (w : ℝ) - (d : ℝ) + 4) + 4) fun n M hq₁ hM ↦ ?_
  have hq2 := quboBitsFast_le_fixed_rhs hq₁ hM hw hdw
  have hlog1 := log_red_nonneg hq₁
  have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
  refine ⟨by positivity, by positivity, ?_⟩
  rw [gateCount2CR_def]
  push_cast
  exact (mul_le_mul (choose_two_le_sq_real _) hq2 (by positivity) (by positivity)).trans_eq
    (by ring)

/-- **Repaired uniform Table II gate-count bounds**: uniformly over `1 ≤ q₁`, `2 ≤ M`, `2 ≤ w`,
and `d < 2 * w`, every gate count with `q₂ = quboBitsFast n w M d` satisfies the $O(\cdot)$ bound
with the `(2 * w - d + 2)` factor from the repaired eq. `(39)`. -/
theorem gateCount_fast_isBigO_uniform :
    ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCountH (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal asympUniformSet]
      fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
        (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) * Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ)) ∧
    ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCountR (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal asympUniformSet]
      fun p ↦ Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
        (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) * Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ)) ∧
    ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCount1CR (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal asympUniformSet]
      fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) *
        (Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) * Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) ∧
    ((fun p : ℕ × ℕ × ℕ × ℕ ↦
        (gateCount2CR (reducedCombNumVars p.1 p.2.1 p.2.2.2)
          (quboBitsFast p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ)) =O[
          Filter.principal asympUniformSet]
      fun p ↦ (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) ^ 2 *
        (Real.log (reducedCombNumVars p.1 p.2.1 p.2.2.2 : ℝ) +
          (2 * (p.2.1 : ℝ) - (p.2.2.2 : ℝ) + 2) *
            Real.log (p.2.2.1 : ℝ) * Real.log (p.2.1 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 33 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, w, M, d⟩ ⟨hq₁, hM, hw, hdw⟩
    dsimp only at *
    have hle := quboBitsFast_le_uniform_rhs hq₁ hM hw hdw
    have hq₁_1 : (1 : ℝ) ≤ (reducedCombNumVars n w d : ℝ) := by exact_mod_cast hq₁
    have hlog_le : Real.log (reducedCombNumVars n w d : ℝ) ≤ (reducedCombNumVars n w d : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2wd := two_mul_sub_nonneg hdw.le
    have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
    have hterm_nn : 0 ≤ (2 * (w : ℝ) - (d : ℝ) + 2) * Real.log (M : ℝ) * Real.log (w : ℝ) := by
      nlinarith
    have hpos_rhs : 0 ≤ (reducedCombNumVars n w d : ℝ) +
        (2 * (w : ℝ) - (d : ℝ) + 2) * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
    rw [gateCountH_def, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos_rhs]
    push_cast
    linarith
  · simpa [gateCountR_def] using quboBitsFast_isBigO_uniform
  · refine Asymptotics.IsBigO.of_bound 32 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, w, M, d⟩ ⟨hq₁, hM, hw, hdw⟩
    dsimp only at *
    have hle := quboBitsFast_le_uniform_rhs hq₁ hM hw hdw
    have hlog1 := log_red_nonneg hq₁
    have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
    have h2wd := two_mul_sub_nonneg hdw.le
    have hnn : 0 ≤ Real.log (reducedCombNumVars n w d : ℝ) +
        (2 * (w : ℝ) - (d : ℝ) + 2) * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
    rw [gateCount1CR_def, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
    push_cast
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  · refine Asymptotics.IsBigO.of_bound 32 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, w, M, d⟩ ⟨hq₁, hM, hw, hdw⟩
    dsimp only at *
    have hle := quboBitsFast_le_uniform_rhs hq₁ hM hw hdw
    have hlog1 := log_red_nonneg hq₁
    have hlog2 := log_mul_log_nonneg (by omega : 1 ≤ M) (by omega : 1 ≤ w)
    have h2wd := two_mul_sub_nonneg hdw.le
    have hnn : 0 ≤ Real.log (reducedCombNumVars n w d : ℝ) +
        (2 * (w : ℝ) - (d : ℝ) + 2) * Real.log (M : ℝ) * Real.log (w : ℝ) := by nlinarith
    rw [gateCount2CR_def, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
    push_cast
    exact (mul_le_mul (choose_two_le_sq_real _) hle (by positivity) (by positivity)).trans_eq
      (by ring)

end GateCountAsymptotics

end Papers.arxiv_2211_04637
