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

public import Papers.arxiv_2207_04040.Algorithm

import Mathlib.Tactic

/-!
# Section IV-A: Log-CCDM Input Length, Fixed-Length Matching, Invertibility, and Errata

This module formalizes the input-length analysis of Section IV-A (eq. (18)), the scaled fixed-length
Log-CCDM matcher and constructive dematcher, concrete `(16, 32), C = [3, 2]` witnesses, and
compiling errata counterexamples from Gültekin, Willems, and Alvarado, *Log-CCDM: Distribution
Matching via Multiplication-free Arithmetic Coding* (`arXiv:2207.04040v1`), under standard Lean
axioms:

1. **Interval-width bounds & input length (`logExpLUT_inv_card_le_final`, `logCCDMMaxK`,
   `two_pow_logCCDMMaxK_mul_le`)**: proves the sharp comparisons
   `F(s₀) / |C_cc| ≤ F(s₀ + γ)` and `2 ^ ⌊γ / S⌋ * F(s₀ + γ) ≤ F(s₀)` (for `γ ≥ 0`).
2. **Scaled fixed-length matching & constructive dematching (`logCCDMMatch`, `logCCDMDematch`)**:
   proves membership in `constCompWords (n₀ + n₁) ![n₀, n₁]`, injectivity
   (`logCCDMMatch_injective_of_le`, `logCCDMMatch_injective`), and left inversion
   (`logCCDMDematch_logCCDMMatch_of_le`, `logCCDMDematch_logCCDMMatch`) whenever
   `2 ^ k ≤ F(1) / F(1 + γ)` (in particular for `k ≤ logCCDMMaxK S M n₀ n₁` when `γ ≥ 0`).
3. **Concrete witness & errata counterexamples**: verifies `(S, M) = (16, 32)`, `C = [3, 2]`,
   `k = 3` (`logCCDM_three_two_witness`), and commits compiling counterexamples for the unscaled
   `I₀ = d(v)` collapse in Algorithm 2 (`erratum_alg2_unscaled_dyadicVal_collapse`), the exact
   equalities in eq. (18) (`erratum_eq18_exact_equality_false`), and negative `γ` for positive
   `n₀, n₁` (`erratum_gamma_negative`).

## Main declarations

* `Papers.«arxiv-2207.04040».logExpLUT_inv_card_le_final`,
  `Papers.«arxiv-2207.04040».logCCDMMaxK`, `Papers.«arxiv-2207.04040».logCCDMMaxK_def`,
  `Papers.«arxiv-2207.04040».two_pow_logCCDMMaxK_mul_le`.
* `Papers.«arxiv-2207.04040».logCCDMMatch`, `Papers.«arxiv-2207.04040».logCCDMMatch_def`,
  `Papers.«arxiv-2207.04040».logCCDMMatch_mem_constCompWords`,
  `Papers.«arxiv-2207.04040».mul_dyadicVal_mem_logCCDMInterval`,
  `Papers.«arxiv-2207.04040».logCCDMMatch_injective_of_le`,
  `Papers.«arxiv-2207.04040».logCCDMMatch_injective`,
  `Papers.«arxiv-2207.04040».logCCDMDematch`,
  `Papers.«arxiv-2207.04040».logCCDMDematch_logCCDMMatch_of_le`,
  `Papers.«arxiv-2207.04040».logCCDMDematch_logCCDMMatch`.
* `Papers.«arxiv-2207.04040».logCCDM_three_two_witness`,
  `Papers.«arxiv-2207.04040».erratum_alg2_unscaled_dyadicVal_collapse`,
  `Papers.«arxiv-2207.04040».erratum_alg2_remZero_unguarded`,
  `Papers.«arxiv-2207.04040».erratum_eq18_exact_equality_false`,
  `Papers.«arxiv-2207.04040».erratum_gamma_negative`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section III-A and Algorithm 2 (lines 650–671):
    `logCCDMMatch`, `logCCDMDematch`, `erratum_alg2_unscaled_dyadicVal_collapse`.
  * Section IV-A (lines 723–739), eq. (18): `logExpLUT_inv_card_le_final`, `logCCDMMaxK`,
    `two_pow_logCCDMMaxK_mul_le`, `logCCDMMatch_injective`, `logCCDMDematch_logCCDMMatch`,
    `erratum_eq18_exact_equality_false`, `erratum_gamma_negative`.
-/

public section

namespace Papers.arxiv_2207_04040

open InformationTheory

section MatchingAndDematching

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private noncomputable def invBinomWeight (c₀ c₁ : ℕ) : ℝ :=
  ((c₀.factorial * c₁.factorial : ℕ) : ℝ) / ((c₀ + c₁).factorial : ℝ)

/-- Repaired cardinality comparison for eq. (18):
`logExpLUT S M s₀ / ((n₀ + n₁).choose n₁ : ℝ) ≤ logExpLUT S M (s₀ + logCCDMGamma S M n₀ n₁)`. -/
theorem logExpLUT_inv_card_le_final (S M n₀ n₁ : ℕ) (s₀ : ℤ) :
    logExpLUT S M s₀ / (((n₀ + n₁).choose n₁ : ℕ) : ℝ) ≤
      logExpLUT S M (s₀ + logCCDMGamma S M n₀ n₁) := by
  have hx_ex : ∃ x : Fin (n₀ + n₁) → Fin 2, x ∈ constCompWords (n₀ + n₁) ![n₀, n₁] := by
    have hcard : (constCompWords (n₀ + n₁) ![n₀, n₁]).card = (n₀ + n₁).choose n₁ :=
      card_constCompWords_finTwo n₀ n₁
    have hpos : 0 < (constCompWords (n₀ + n₁) ![n₀, n₁]).card := by
      rw [hcard]; exact Nat.choose_pos (Nat.le_add_left n₁ n₀)
    exact Finset.card_pos.mp hpos
  obtain ⟨x, hx⟩ := hx_ex
  have hinv_step : ∀ t : ℕ, t ≤ n₀ + n₁ →
      invBinomWeight n₀ n₁ * logExpLUT S M s₀ ≤
        invBinomWeight (logCCDMWordTrajectory S M n₀ n₁ s₀ x t).remZero
          (logCCDMWordTrajectory S M n₀ n₁ s₀ x t).remOne *
          logExpLUT S M (logCCDMWordTrajectory S M n₀ n₁ s₀ x t).expIdx := by
    intro t ht
    induction t with
    | zero => simp only [logCCDMWordTrajectory_zero, le_refl]
    | succ t ih =>
      have ht_lt : t < n₀ + n₁ := by omega
      have ih' := ih (by omega)
      set wt := logCCDMWordTrajectory S M n₀ n₁ s₀ x t
      obtain ⟨hz_t, ho_t, _⟩ := logCCDMWordTrajectory_invariant S M n₀ n₁ s₀ hx t (by omega)
      obtain ⟨hz_s, ho_s, _⟩ := logCCDMWordTrajectory_invariant S M n₀ n₁ s₀ hx (t + 1) ht
      rw [logCCDMWordTrajectory_succ S M n₀ n₁ s₀ x ht_lt, logCCDMWordStep_def]
      refine ih'.trans ?_
      rcases fin_two_cases (x ⟨t, ht_lt⟩) with hbit | hbit
      · simp only [hbit, Fin.zero_ne_one, ↓reduceIte]
        have hz_pos : 1 ≤ wt.remZero := by
          have hmem : ⟨t, ht_lt⟩ ∈ Finset.univ.filter
              fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hbit⟩
          rw [hz_t]; exact Finset.card_pos.mpr ⟨_, hmem⟩
        have hbranch : ((wt.remZero : ℝ) / ((wt.remZero : ℝ) + (wt.remOne : ℝ))) *
            logExpLUT S M wt.expIdx ≤ logExpLUT S M (logCCDMCandZero S M wt) := by
          rcases Nat.eq_zero_or_pos wt.remOne with ho0 | ho_pos
          · rw [ho0, Nat.cast_zero, add_zero,
              div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]
            refine logExpLUT_antitone S M ?_
            rw [logCCDMCandZero_def, ho0, add_zero]
            have hle := lgMinus_le_lgPlus S M wt.remZero
            omega
          · have hrep := logRepresentability_lemma S M hz_pos ho_pos wt.expIdx
            simpa only [logCCDMCandZero_def] using hrep.2.1
        have hwt_eq : invBinomWeight wt.remZero wt.remOne =
            invBinomWeight (wt.remZero - 1) wt.remOne *
              ((wt.remZero : ℝ) / ((wt.remZero : ℝ) + (wt.remOne : ℝ))) := by
          dsimp only [invBinomWeight]
          have hfac0 : wt.remZero.factorial = wt.remZero * (wt.remZero - 1).factorial := by
            rw [show wt.remZero = (wt.remZero - 1) + 1 by omega, Nat.factorial_succ,
              Nat.add_sub_cancel]
          have hfacsum : (wt.remZero + wt.remOne).factorial =
              (wt.remZero + wt.remOne) * (wt.remZero - 1 + wt.remOne).factorial := by
            rw [show wt.remZero + wt.remOne = (wt.remZero - 1 + wt.remOne) + 1 by omega,
              Nat.factorial_succ]
          have hden1 : ((wt.remZero + wt.remOne : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : wt.remZero + wt.remOne ≠ 0)
          have hden2 : (((wt.remZero - 1 + wt.remOne).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
          push_cast [hfac0, hfacsum]
          field_simp [hden1, hden2]
        rw [hwt_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hbranch (by dsimp only [invBinomWeight]; positivity)
      · simp only [hbit, ↓reduceIte]
        have ho_pos : 1 ≤ wt.remOne := by
          have hmem : ⟨t, ht_lt⟩ ∈ Finset.univ.filter
              fun j : Fin (n₀ + n₁) ↦ t ≤ j.1 ∧ x j = 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hbit⟩
          rw [ho_t]; exact Finset.card_pos.mpr ⟨_, hmem⟩
        have hbranch : ((wt.remOne : ℝ) / ((wt.remZero : ℝ) + (wt.remOne : ℝ))) *
            logExpLUT S M wt.expIdx ≤ logExpLUT S M (logCCDMCandOne S M wt) := by
          rcases Nat.eq_zero_or_pos wt.remZero with hz0 | hz_pos
          · rw [hz0, Nat.cast_zero, zero_add,
              div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]
            refine logExpLUT_antitone S M ?_
            rw [logCCDMCandOne_def, hz0, zero_add]
            have hle := lgMinus_le_lgPlus S M wt.remOne
            omega
          · have hrep := logRepresentability_lemma S M hz_pos ho_pos wt.expIdx
            simpa only [logCCDMCandOne_def] using hrep.1
        have hwt_eq : invBinomWeight wt.remZero wt.remOne =
            invBinomWeight wt.remZero (wt.remOne - 1) *
              ((wt.remOne : ℝ) / ((wt.remZero : ℝ) + (wt.remOne : ℝ))) := by
          dsimp only [invBinomWeight]
          have hfac1 : wt.remOne.factorial = wt.remOne * (wt.remOne - 1).factorial := by
            rw [show wt.remOne = (wt.remOne - 1) + 1 by omega, Nat.factorial_succ,
              Nat.add_sub_cancel]
          have hfacsum : (wt.remZero + wt.remOne).factorial =
              (wt.remZero + wt.remOne) * (wt.remZero + (wt.remOne - 1)).factorial := by
            rw [show wt.remZero + wt.remOne = (wt.remZero + (wt.remOne - 1)) + 1 by omega,
              Nat.factorial_succ]
          have hden1 : ((wt.remZero + wt.remOne : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : wt.remZero + wt.remOne ≠ 0)
          have hden2 : (((wt.remZero + (wt.remOne - 1)).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
          push_cast [hfac1, hfacsum]
          field_simp [hden1, hden2]
        rw [hwt_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hbranch (by dsimp only [invBinomWeight]; positivity)
  have hfinal := hinv_step (n₀ + n₁) le_rfl
  obtain ⟨hzN, hoN, _⟩ := logCCDMWordTrajectory_invariant S M n₀ n₁ s₀ hx (n₀ + n₁) le_rfl
  have hz0 : (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).remZero = 0 := by
    rw [hzN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := j.isLt; omega
  have ho0 : (logCCDMWordTrajectory S M n₀ n₁ s₀ x (n₀ + n₁)).remOne = 0 := by
    rw [hoN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := j.isLt; omega
  rw [hz0, ho0, logCCDMWordTrajectory_final_expIdx S M n₀ n₁ s₀ hx] at hfinal
  have hinv00 : invBinomWeight 0 0 = 1 := by
    simp only [invBinomWeight, Nat.factorial_zero, mul_one, add_zero, Nat.cast_one, div_self,
      ne_eq, one_ne_zero, not_false_eq_true]
  rw [hinv00, one_mul] at hfinal
  have hbinom : invBinomWeight n₀ n₁ = (((n₀ + n₁).choose n₁ : ℕ) : ℝ)⁻¹ := by
    dsimp only [invBinomWeight]
    have hch : n₀.factorial * n₁.factorial * (n₀ + n₁).choose n₁ = (n₀ + n₁).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n₁ n₀)
      rw [Nat.add_sub_cancel] at h
      calc
        n₀.factorial * n₁.factorial * (n₀ + n₁).choose n₁
          = (n₀ + n₁).choose n₁ * n₁.factorial * n₀.factorial := by ring
        _ = (n₀ + n₁).factorial := h
    have hchR : ((n₀.factorial * n₁.factorial : ℕ) : ℝ) * (((n₀ + n₁).choose n₁ : ℕ) : ℝ) =
        ((n₀ + n₁).factorial : ℝ) := by exact_mod_cast hch
    have hden1 : (((n₀ + n₁).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hden2 : (((n₀ + n₁).choose n₁ : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n₁ n₀)).ne'
    rw [div_eq_iff hden1]
    symm
    rw [inv_mul_eq_iff_eq_mul₀ hden2, mul_comm]
    exact hchR.symm
  rwa [hbinom, inv_mul_eq_div] at hfinal

/-- Nonnegative fixed-length input size `k = max 0 ⌊γ / S⌋` of Log-CCDM (eq. (18)). -/
noncomputable def logCCDMMaxK (S M n₀ n₁ : ℕ) : ℕ :=
  (logCCDMGamma S M n₀ n₁ / (S : ℤ)).toNat

/-- Definitional unfolding of `logCCDMMaxK`. -/
lemma logCCDMMaxK_def (S M n₀ n₁ : ℕ) :
    logCCDMMaxK S M n₀ n₁ = (logCCDMGamma S M n₀ n₁ / (S : ℤ)).toNat := by
  rfl

/-- Repaired inequality for eq. (18): when `0 < S` and `0 ≤ logCCDMGamma S M n₀ n₁`,
`2 ^ logCCDMMaxK S M n₀ n₁ * logExpLUT S M (s₀ + logCCDMGamma S M n₀ n₁) ≤ logExpLUT S M s₀`. -/
theorem two_pow_logCCDMMaxK_mul_le (S M n₀ n₁ : ℕ) (s₀ : ℤ)
    (hS : 0 < S) (hgam : 0 ≤ logCCDMGamma S M n₀ n₁) :
    (2 : ℝ) ^ logCCDMMaxK S M n₀ n₁ * logExpLUT S M (s₀ + logCCDMGamma S M n₀ n₁) ≤
      logExpLUT S M s₀ := by
  set γ := logCCDMGamma S M n₀ n₁
  set k := logCCDMMaxK S M n₀ n₁
  have hS_pos : (0 : ℤ) < S := Int.natCast_pos.mpr hS
  have hk_eq : (k : ℤ) = γ / (S : ℤ) := by
    dsimp only [k]
    rw [logCCDMMaxK_def, Int.toNat_of_nonneg (Int.ediv_nonneg hgam hS_pos.le)]
  have hmod : 0 ≤ γ % (S : ℤ) := Int.emod_nonneg γ hS_pos.ne'
  have hdecomp : s₀ + γ = (s₀ + γ % (S : ℤ)) + (k : ℤ) * (S : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod γ (S : ℤ)
    rw [← hk_eq] at hdiv
    calc
      s₀ + γ = s₀ + ((S : ℤ) * (k : ℤ) + γ % (S : ℤ)) := by rw [hdiv]
      _ = (s₀ + γ % (S : ℤ)) + (k : ℤ) * (S : ℤ) := by ring
  rw [hdecomp, logExpLUT_add_mul]
  have hpow : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℤ)) * logExpLUT S M (s₀ + γ % (S : ℤ))) =
      logExpLUT S M (s₀ + γ % (S : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) k, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, one_mul]
  rw [hpow]
  exact logExpLUT_antitone S M (by linarith)

/-- Scaled fixed-length Log-CCDM matcher mapping `v : Fin k → Fin 2` via `I₀ = F(1) * d(v)`
and Algorithm 2 (`s₀ = 1`). -/
noncomputable def logCCDMMatch (S M n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    Fin (n₀ + n₁) → Fin 2 :=
  logCCDMSeq S M n₀ n₁ 1 (logExpLUT S M 1 * dyadicVal v)

/-- Definitional unfolding of `logCCDMMatch`. -/
lemma logCCDMMatch_def (S M n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    logCCDMMatch S M n₀ n₁ v = logCCDMSeq S M n₀ n₁ 1 (logExpLUT S M 1 * dyadicVal v) := by
  rfl

/-- Every sequence produced by `logCCDMMatch` belongs to `constCompWords (n₀ + n₁) ![n₀, n₁]`
when `0 < S` and `0 < M`. -/
theorem logCCDMMatch_mem_constCompWords {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    logCCDMMatch S M n₀ n₁ v ∈ constCompWords (n₀ + n₁) ![n₀, n₁] := by
  rw [logCCDMMatch_def]
  have hF1 : 0 < logExpLUT S M 1 := logExpLUT_pos hS hM 1
  have hI0_nonneg : 0 ≤ logExpLUT S M 1 * dyadicVal v := mul_nonneg hF1.le (dyadicVal_nonneg v)
  have hI0_lt : logExpLUT S M 1 * dyadicVal v < logExpLUT S M 1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (dyadicVal_lt_one v) hF1
  exact logCCDMSeq_mem_constCompWords S M n₀ n₁ 1 hI0_nonneg hI0_lt

/-- Scaled dyadic point `F(1) * d(v)` lies in `[B(match(v)), B(match(v)) + F(1 + γ))`. -/
theorem mul_dyadicVal_mem_logCCDMInterval {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (n₀ n₁ : ℕ) {k : ℕ} (v : Fin k → Fin 2) :
    logExpLUT S M 1 * dyadicVal v ∈
      Set.Ico (logCCDMBase S M n₀ n₁ 1 (logCCDMMatch S M n₀ n₁ v))
        (logCCDMBase S M n₀ n₁ 1 (logCCDMMatch S M n₀ n₁ v) +
          logExpLUT S M (1 + logCCDMGamma S M n₀ n₁)) := by
  have hF1 : 0 < logExpLUT S M 1 := logExpLUT_pos hS hM 1
  have hI0_nonneg : 0 ≤ logExpLUT S M 1 * dyadicVal v := mul_nonneg hF1.le (dyadicVal_nonneg v)
  have hI0_lt : logExpLUT S M 1 * dyadicVal v < logExpLUT S M 1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (dyadicVal_lt_one v) hF1
  exact (logCCDMState_final_expIdx_and_mem_Ico S M n₀ n₁ 1 hI0_nonneg hI0_lt).2

/-- Injectivity of `logCCDMMatch` whenever `(2 : ℝ) ^ k * F(1 + γ) ≤ F(1)`. -/
theorem logCCDMMatch_injective_of_le {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (n₀ n₁ k : ℕ)
    (hk : (2 : ℝ) ^ k * logExpLUT S M (1 + logCCDMGamma S M n₀ n₁) ≤ logExpLUT S M 1) :
    Function.Injective (logCCDMMatch S M n₀ n₁ (k := k)) := by
  intro v₁ v₂ heq
  by_contra hne
  have hv1 := mul_dyadicVal_mem_logCCDMInterval hS hM n₀ n₁ v₁
  have hv2 := mul_dyadicVal_mem_logCCDMInterval hS hM n₀ n₁ v₂
  rw [heq] at hv1
  rw [Set.mem_Ico] at hv1 hv2
  have hdiff_lt : |logExpLUT S M 1 * dyadicVal v₁ - logExpLUT S M 1 * dyadicVal v₂| <
      logExpLUT S M (1 + logCCDMGamma S M n₀ n₁) :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hF1 : 0 < logExpLUT S M 1 := logExpLUT_pos hS hM 1
  have hsep : logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k ≤
      |logExpLUT S M 1 * dyadicVal v₁ - logExpLUT S M 1 * dyadicVal v₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos hF1]
    exact mul_le_mul_of_nonneg_left (abs_sub_dyadicVal_ge_of_ne hne) hF1.le
  have hwid : logExpLUT S M (1 + logCCDMGamma S M n₀ n₁) ≤ logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k := by
    rw [inv_pow]
    exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Injectivity of `logCCDMMatch` at any `k ≤ logCCDMMaxK S M n₀ n₁` whenever `0 ≤ γ`. -/
theorem logCCDMMatch_injective {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (n₀ n₁ k : ℕ)
    (hgam : 0 ≤ logCCDMGamma S M n₀ n₁) (hk : k ≤ logCCDMMaxK S M n₀ n₁) :
    Function.Injective (logCCDMMatch S M n₀ n₁ (k := k)) := by
  refine logCCDMMatch_injective_of_le hS hM n₀ n₁ k ?_
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ logCCDMMaxK S M n₀ n₁ :=
    pow_le_pow_right₀ (by norm_num) hk
  exact (mul_le_mul_of_nonneg_right hpow (logExpLUT_nonneg S M _)).trans
    (two_pow_logCCDMMaxK_mul_le S M n₀ n₁ 1 hS hgam)

/-- Constructive fixed-length Log-CCDM dematcher mapping `x : Fin (n₀ + n₁) → Fin 2` back to
`Fin k → Fin 2` by computing `B(x)` and converting `⌈2 ^ k * B(x) / F(1)⌉₊` to `k`-bit big-endian
radix representation. -/
noncomputable def logCCDMDematch (S M n₀ n₁ k : ℕ) (x : Fin (n₀ + n₁) → Fin 2) :
    Fin k → Fin 2 :=
  let m : ℕ := Nat.ceil ((2 : ℝ) ^ k * logCCDMBase S M n₀ n₁ 1 x / logExpLUT S M 1)
  let bs : List (Fin 2) := natToBits k m
  fun i ↦ bs.get ⟨i.1, (length_natToBits k m).symm ▸ i.2⟩

/-- Left inversion: whenever `(2 : ℝ) ^ k * F(1 + γ) ≤ F(1)`, `logCCDMDematch` recovers `v` from
`logCCDMMatch S M n₀ n₁ v`. -/
theorem logCCDMDematch_logCCDMMatch_of_le {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (n₀ n₁ k : ℕ)
    (hk : (2 : ℝ) ^ k * logExpLUT S M (1 + logCCDMGamma S M n₀ n₁) ≤ logExpLUT S M 1)
    (v : Fin k → Fin 2) :
    logCCDMDematch S M n₀ n₁ k (logCCDMMatch S M n₀ n₁ v) = v := by
  have hF1 : 0 < logExpLUT S M 1 := logExpLUT_pos hS hM 1
  have hmem := mul_dyadicVal_mem_logCCDMInterval hS hM n₀ n₁ v
  rw [Set.mem_Ico] at hmem
  set B := logCCDMBase S M n₀ n₁ 1 (logCCDMMatch S M n₀ n₁ v)
  set m := bitsToNat (List.ofFn v)
  have hdv : dyadicVal v = (m : ℝ) * (2 : ℝ)⁻¹ ^ k := dyadicVal_eq_bitsToNat_mul v
  have hwid : logExpLUT S M (1 + logCCDMGamma S M n₀ n₁) ≤ logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k := by
    rw [inv_pow]
    exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hB_le : (2 : ℝ) ^ k * B / logExpLUT S M 1 ≤ (m : ℝ) := by
    rw [div_le_iff₀ hF1]
    have hmul : (2 : ℝ) ^ k * B ≤ (2 : ℝ) ^ k * (logExpLUT S M 1 * dyadicVal v) :=
      mul_le_mul_of_nonneg_left hmem.1 hpow_pos.le
    rw [hdv] at hmul
    have hid1 : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    have hrhs : (2 : ℝ) ^ k * (logExpLUT S M 1 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ k)) =
        (m : ℝ) * logExpLUT S M 1 := by
      calc
        (2 : ℝ) ^ k * (logExpLUT S M 1 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ k))
          = (m : ℝ) * logExpLUT S M 1 * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
        _ = (m : ℝ) * logExpLUT S M 1 := by rw [hid1, mul_one]
    linarith
  have hm_ceil : Nat.ceil ((2 : ℝ) ^ k * B / logExpLUT S M 1) = m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, Nat.cast_zero] at hB_le
      rw [hm0]
      exact Nat.ceil_eq_zero.mpr hB_le
    · have hm_lt : ((m - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k * B / logExpLUT S M 1 := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one, lt_div_iff₀ hF1]
        have hlt1 : logExpLUT S M 1 * dyadicVal v - logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k < B := by
          linarith
        have hmul : (2 : ℝ) ^ k *
            (logExpLUT S M 1 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) - logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k) <
            (2 : ℝ) ^ k * B := mul_lt_mul_of_pos_left (by rwa [← hdv]) hpow_pos
        have hlhs : (2 : ℝ) ^ k *
            (logExpLUT S M 1 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) - logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k) =
            ((m : ℝ) - 1) * logExpLUT S M 1 := by
          have hid1 : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
          calc
            (2 : ℝ) ^ k *
                (logExpLUT S M 1 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) -
                  logExpLUT S M 1 * (2 : ℝ)⁻¹ ^ k)
              = ((m : ℝ) - 1) * logExpLUT S M 1 * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
            _ = ((m : ℝ) - 1) * logExpLUT S M 1 := by rw [hid1, mul_one]
        linarith
      exact (Nat.ceil_eq_iff hm_pos.ne').mpr ⟨hm_lt, hB_le⟩
  have hm_lt : m < 2 ^ k := by
    simpa only [List.length_ofFn] using bitsToNat_lt_two_pow (List.ofFn v)
  have hlist : natToBits k m = List.ofFn v := by
    have hlen : (List.ofFn v).length = k := List.length_ofFn
    simpa only [hlen] using natToBits_bitsToNat (List.ofFn v)
  ext i
  change ((natToBits k (Nat.ceil ((2 : ℝ) ^ k * B / logExpLUT S M 1))).get _).1 = (v i).1
  simp only [hm_ceil, hlist, List.get_eq_getElem, List.getElem_ofFn]

/-- Left inversion of `logCCDMMatch` at any `k ≤ logCCDMMaxK S M n₀ n₁` whenever `0 ≤ γ`. -/
theorem logCCDMDematch_logCCDMMatch {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (n₀ n₁ k : ℕ) (hgam : 0 ≤ logCCDMGamma S M n₀ n₁) (hk : k ≤ logCCDMMaxK S M n₀ n₁)
    (v : Fin k → Fin 2) :
    logCCDMDematch S M n₀ n₁ k (logCCDMMatch S M n₀ n₁ v) = v := by
  refine logCCDMDematch_logCCDMMatch_of_le hS hM n₀ n₁ k ?_ v
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ logCCDMMaxK S M n₀ n₁ :=
    pow_le_pow_right₀ (by norm_num) hk
  exact (mul_le_mul_of_nonneg_right hpow (logExpLUT_nonneg S M _)).trans
    (two_pow_logCCDMMaxK_mul_le S M n₀ n₁ 1 hS hgam)

end MatchingAndDematching

section WitnessesAndErrata

/-- Concrete Log-CCDM witness for `(S, M) = (16, 32)`, `C = [3, 2]`:
`γ = 50`, `logCCDMMaxK 16 32 3 2 = 3`, `logCCDMMatch 16 32 3 2` maps all `3`-bit inputs
injectively into `constCompWords 5 ![3, 2]`, and `logCCDMDematch` left-inverts it. -/
theorem logCCDM_three_two_witness :
    logCCDMGamma 16 32 3 2 = 50 ∧
    logCCDMMaxK 16 32 3 2 = 3 ∧
    Function.Injective (logCCDMMatch 16 32 3 2 (k := 3)) ∧
    (∀ v : Fin 3 → Fin 2,
      logCCDMMatch 16 32 3 2 v ∈ constCompWords 5 ![3, 2] ∧
      logCCDMDematch 16 32 3 2 3 (logCCDMMatch 16 32 3 2 v) = v) := by
  have htab := figure3_lut16_32_table
  have hp1 := htab.2.2.2.1
  have hp2 := htab.2.2.2.2.1
  have hp3 := htab.2.2.2.2.2.1
  have hm1 := htab.2.2.2.2.2.2.1
  have hm2 := htab.2.2.2.2.2.2.2.1
  have hm3 := htab.2.2.2.2.2.2.2.2.1
  have hm4 := htab.2.2.2.2.2.2.2.2.2.1
  have hm5 := htab.2.2.2.2.2.2.2.2.2.2
  have hIcc5 : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  have hIcc3 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have hIcc2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hgam : logCCDMGamma 16 32 3 2 = 50 := by
    rw [logCCDMGamma_def, hIcc5, hIcc3, hIcc2]
    norm_num [hm1, hm2, hm3, hm4, hm5, hp1, hp2, hp3]
  have hk : logCCDMMaxK 16 32 3 2 = 3 := by
    rw [logCCDMMaxK_def, hgam]; decide
  refine ⟨hgam, hk,
    logCCDMMatch_injective (by decide) (by decide) 3 2 3 (by omega) (by omega),
    fun v ↦ ⟨logCCDMMatch_mem_constCompWords (by decide) (by decide) 3 2 v,
      logCCDMDematch_logCCDMMatch (by decide) (by decide) 3 2 3 (by omega) (by omega) v⟩⟩

/-- Erratum counterexample (Algorithm 2 line 1, line 653; Lemma 2 line 782): initializing
`I₀ = dyadicVal v ∈ [0, 1)` against unscaled `F(s)` for `(S, M) = (16, 32)` and `C = [3, 2]`
violates `F(s_{0,0}) ≤ I₀` at step `0`, collapsing distinct `3`-bit inputs `![0, 0, 0]` and
`![1, 1, 1]` to the identical output `![0, 0, 0, 1, 1]`. -/
theorem erratum_alg2_unscaled_dyadicVal_collapse :
    logExpLUT 16 32 (1 - (lgPlus 16 32 3 : ℤ) + (lgMinus 16 32 5 : ℤ)) = 20 ∧
    (∀ v : Fin 3 → Fin 2, logCCDMSeq 16 32 3 2 1 (dyadicVal v) = ![0, 0, 0, 1, 1]) ∧
    ¬ Function.Injective (fun v : Fin 3 → Fin 2 ↦ logCCDMSeq 16 32 3 2 1 (dyadicVal v)) := by
  have htab := figure3_lut16_32_table
  have hp1 := htab.2.2.2.1
  have hp2 := htab.2.2.2.2.1
  have hp3 := htab.2.2.2.2.2.1
  have hm2 := htab.2.2.2.2.2.2.2.1
  have hm3 := htab.2.2.2.2.2.2.2.2.1
  have hm4 := htab.2.2.2.2.2.2.2.2.2.1
  have hm5 := htab.2.2.2.2.2.2.2.2.2.2
  have h11 : logExpLUT 16 32 11 = 20 := by
    simpa only [Nat.cast_ofNat, lut1632Table_def] using
      logExpLUT_16_32_eq_table (r := 11) (by decide)
  have hF11 : logExpLUT 16 32 (1 - (lgPlus 16 32 3 : ℤ) + (lgMinus 16 32 5 : ℤ)) = 20 := by
    rw [hp3, hm5]
    norm_num
    exact h11
  have hF27 : logExpLUT 16 32 27 = 10 := by
    have := logExpLUT_16_32_shift 11 16 (by decide)
    norm_num [lut1632Table_def] at this
    exact this
  have hF51 : logExpLUT 16 32 51 = 29 / 8 := by
    have := logExpLUT_16_32_shift 3 48 (by decide)
    norm_num [lut1632Table_def, zpow_neg] at this
    exact this
  have hconst : ∀ v : Fin 3 → Fin 2,
      logCCDMSeq 16 32 3 2 1 (dyadicVal v) = ![0, 0, 0, 1, 1] := by
    intro v
    set I₀ := dyadicVal v
    have hI0_lt : I₀ < 1 := dyadicVal_lt_one v
    let st0 : LogCCDMState := ⟨3, 2, 1, I₀, 0⟩
    let st1 : LogCCDMState := ⟨2, 2, 11, I₀, 0⟩
    let st2 : LogCCDMState := ⟨1, 2, 27, I₀, 0⟩
    let st3 : LogCCDMState := ⟨0, 2, 51, I₀, 0⟩
    let st4 : LogCCDMState := ⟨0, 1, 51, I₀, 0⟩
    let st5 : LogCCDMState := ⟨0, 0, 51, I₀, 0⟩
    have hs0 : logCCDMState 16 32 3 2 1 I₀ 0 = st0 := by rw [logCCDMState_zero]
    have hstep0 : logCCDMStep 16 32 st0 = (st1, 0) := by
      rw [logCCDMStep_def]
      have hc0 : logCCDMCandZero 16 32 st0 = 11 := by
        dsimp only [st0]
        rw [logCCDMCandZero_def, show (3 : ℕ) + 2 = 5 by rfl, hp3, hm5]; norm_num
      have hlt0 : ¬ logExpLUT 16 32 11 ≤ I₀ := by linarith
      simp only [st0, st1, OfNat.ofNat_ne_zero, ↓reduceIte, hc0, hlt0]
    have hs1 : logCCDMState 16 32 3 2 1 I₀ 1 = st1 := by rw [logCCDMState_succ, hs0, hstep0]
    have hstep1 : logCCDMStep 16 32 st1 = (st2, 0) := by
      rw [logCCDMStep_def]
      have hc0 : logCCDMCandZero 16 32 st1 = 27 := by
        dsimp only [st1]
        rw [logCCDMCandZero_def, show (2 : ℕ) + 2 = 4 by rfl, hp2, hm4]; norm_num
      have hlt1 : ¬ logExpLUT 16 32 27 ≤ I₀ := by linarith
      simp only [st1, st2, OfNat.ofNat_ne_zero, ↓reduceIte, hc0, hlt1]
    have hs2 : logCCDMState 16 32 3 2 1 I₀ 2 = st2 := by rw [logCCDMState_succ, hs1, hstep1]
    have hstep2 : logCCDMStep 16 32 st2 = (st3, 0) := by
      rw [logCCDMStep_def]
      have hc0 : logCCDMCandZero 16 32 st2 = 51 := by
        dsimp only [st2]
        rw [logCCDMCandZero_def, show (1 : ℕ) + 2 = 3 by rfl, hp1, hm3]; norm_num
      have hlt2 : ¬ logExpLUT 16 32 51 ≤ I₀ := by linarith
      simp only [st2, st3, Nat.one_ne_zero, ↓reduceIte, hc0, hlt2]
    have hs3 : logCCDMState 16 32 3 2 1 I₀ 3 = st3 := by rw [logCCDMState_succ, hs2, hstep2]
    have hstep3 : logCCDMStep 16 32 st3 = (st4, 1) := by
      rw [logCCDMStep_def]
      have hc1 : logCCDMCandOne 16 32 st3 = 51 := by
        dsimp only [st3]
        rw [logCCDMCandOne_def, show (0 : ℕ) + 2 = 2 by rfl, hp2, hm2]; norm_num
      simp only [st3, st4, ↓reduceIte, hc1]
    have hs4 : logCCDMState 16 32 3 2 1 I₀ 4 = st4 := by rw [logCCDMState_succ, hs3, hstep3]
    have hstep4 : logCCDMStep 16 32 st4 = (st5, 1) := by
      rw [logCCDMStep_def]
      have hc1 : logCCDMCandOne 16 32 st4 = 51 := by
        dsimp only [st4]
        rw [logCCDMCandOne_def, show (0 : ℕ) + 1 = 1 by rfl, hp1, lgMinus_one]; norm_num
      simp only [st4, st5, ↓reduceIte, hc1]
    ext i
    rw [logCCDMSeq_def]
    fin_cases i
    · change (logCCDMStep 16 32 (logCCDMState 16 32 3 2 1 I₀ 0)).2.1 = _; rw [hs0, hstep0]; rfl
    · change (logCCDMStep 16 32 (logCCDMState 16 32 3 2 1 I₀ 1)).2.1 = _; rw [hs1, hstep1]; rfl
    · change (logCCDMStep 16 32 (logCCDMState 16 32 3 2 1 I₀ 2)).2.1 = _; rw [hs2, hstep2]; rfl
    · change (logCCDMStep 16 32 (logCCDMState 16 32 3 2 1 I₀ 3)).2.1 = _; rw [hs3, hstep3]; rfl
    · change (logCCDMStep 16 32 (logCCDMState 16 32 3 2 1 I₀ 4)).2.1 = _; rw [hs4, hstep4]; rfl
  refine ⟨hF11, hconst, fun hinj ↦ ?_⟩
  have heq : (![0, 0, 0] : Fin 3 → Fin 2) = ![1, 1, 1] :=
    hinj ((hconst ![0, 0, 0]).trans (hconst ![1, 1, 1]).symm)
  exact absurd (congrFun heq 0) (by decide)

/-- Erratum witness (Algorithm 2 line 3, line 655; `Lg⁺` domain `1 ≤ n ≤ N`, line 623):
when `remZero = 0` (`n₀ = 0`), `0` lies outside the `1 ≤ n ≤ N` domain of `Lg⁺`. Evaluating the
unguarded index `s_n - Lg⁺(0) + Lg⁻(n₁)` with totalized `Lg⁺(0) = 0` yields a strictly positive
threshold `F(s_n + Lg⁻(n₁)) > 0 = I_n`, so an unguarded test `F(s_{n,0}) ≤ I_n` at `I_n = 0`
would emit `0` when zero `0`s remain (`remZero = 0`). -/
theorem erratum_alg2_remZero_unguarded (S M : ℕ) (hS : 0 < S) (hM : 0 < M)
    (n₁ : ℕ) (s_n : ℤ) :
    0 < logExpLUT S M (s_n - (lgPlus S M 0 : ℤ) + (lgMinus S M n₁ : ℤ)) :=
  logExpLUT_pos hS hM _

/-- Erratum counterexample (Section IV-A, eq. (18), lines 732 and 736): at `(S, M) = (16, 32)`,
`C = [3, 2]` (`γ = 50`), both equalities `|C_cc| = F(1) / F(1 + γ)` and
`F(1 + γ) = 2 ^ (-⌊γ / S⌋) * F(1)` fail (`248 / 29 ≠ 10` and `29 / 8 ≠ 31 / 8`). -/
theorem erratum_eq18_exact_equality_false :
    logCCDMGamma 16 32 3 2 = 50 ∧
    logExpLUT 16 32 (1 + logCCDMGamma 16 32 3 2) ≠
      (2 : ℝ) ^ (-(logCCDMGamma 16 32 3 2 / (16 : ℤ))) * logExpLUT 16 32 1 ∧
    logExpLUT 16 32 1 / logExpLUT 16 32 (1 + logCCDMGamma 16 32 3 2) ≠
      ((constCompWords 5 ![3, 2]).card : ℝ) := by
  have hgam := logCCDM_three_two_witness.1
  have hF1 : logExpLUT 16 32 1 = 31 := figure3_lut16_32_table.2.1
  have hF51 : logExpLUT 16 32 51 = 29 / 8 := by
    have := logExpLUT_16_32_shift 3 48 (by decide)
    norm_num [lut1632Table_def, zpow_neg] at this
    exact this
  have hcard : ((constCompWords 5 ![3, 2]).card : ℝ) = 10 := by
    rw [constCompWords_three_two_witness.1]; norm_num
  rw [hgam, show (1 : ℤ) + 50 = 51 by rfl, hF1, hF51, hcard,
    show (50 : ℤ) / (16 : ℤ) = 3 by decide]
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

private lemma logExpLUT_one_two (s : ℤ) : logExpLUT 1 2 s = (2 : ℝ) ^ (1 - s) := by
  have h1 : logExpLUT 1 2 1 = 1 := by
    simpa only [Nat.cast_one] using
      logExpLUT_eq_nat_of_pow_le (S := 1) (M := 2) (r := 1) (c := 1)
        (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have hs : s = 1 + (s - 1) * (1 : ℕ) := by push_cast; ring
  conv_lhs => rw [hs]
  rw [logExpLUT_add_mul, h1, mul_one, neg_sub]

private lemma lgPlus_one_two (n : ℕ) (hn : 0 < n) : lgPlus 1 2 n = Nat.clog 2 n := by
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using lgPlus_le_mul_clog 1 2 n
  · rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · simp only [Nat.clog_one_right, lgPlus_one, le_refl]
    · refine le_lgPlus_of_exists (by decide) (by decide) hn (Nat.clog_pos (by decide) hgt)
        (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ?_
      rw [logExpLUT_one_two, logExpLUT_one_two]
      simp only [Nat.cast_one, sub_self, zpow_zero]
      have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
        by_contra hle
        have h1 := Nat.clog_mono_right 2 (not_lt.mp hle)
        rw [Nat.clog_pow 2 _ (by decide)] at h1
        have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hgt
        omega
      have hpowR : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hpow
      have hcalc : (n : ℝ) * (2 : ℝ) ^ (1 - ((1 : ℤ) + ((Nat.clog 2 n - 1 : ℕ) : ℤ))) =
          (n : ℝ) * ((2 : ℝ) ^ (Nat.clog 2 n - 1))⁻¹ := by
        rw [show (1 : ℤ) - ((1 : ℤ) + ((Nat.clog 2 n - 1 : ℕ) : ℤ)) =
          -((Nat.clog 2 n - 1 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast]
      rw [hcalc, lt_mul_inv_iff₀ (by positivity), one_mul]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowR

private lemma lgMinus_one_two (n : ℕ) (hn : 0 < n) : lgMinus 1 2 n = Nat.log 2 n := by
  refine le_antisymm ?_ ?_
  · refine lgMinus_le_of_exists (by decide) (by decide) hn
      (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ?_
    rw [logExpLUT_one_two, logExpLUT_one_two]
    simp only [Nat.cast_one, sub_self, zpow_zero]
    have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hpowR : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hpow
    have hcalc : (n : ℝ) * (2 : ℝ) ^ (1 - ((1 : ℤ) + ((Nat.log 2 n + 1 : ℕ) : ℤ))) =
        (n : ℝ) * ((2 : ℝ) ^ (Nat.log 2 n + 1))⁻¹ := by
      rw [show (1 : ℤ) - ((1 : ℤ) + ((Nat.log 2 n + 1 : ℕ) : ℤ)) =
        -((Nat.log 2 n + 1 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast]
    rw [hcalc, mul_inv_lt_iff₀ (by positivity), one_mul]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowR
  · refine le_lgMinus_of_forall (by decide) (by decide) hn fun s hs ↦ ?_
    obtain rfl : s = 1 := by
      have := Finset.mem_Icc.mp hs; omega
    rw [logExpLUT_one_two, logExpLUT_one_two]
    simp only [Nat.cast_one, sub_self, zpow_zero]
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hpowR : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hcalc : (n : ℝ) * (2 : ℝ) ^ (1 - ((1 : ℤ) + (Nat.log 2 n : ℤ))) =
        (n : ℝ) * ((2 : ℝ) ^ Nat.log 2 n)⁻¹ := by
      rw [show (1 : ℤ) - ((1 : ℤ) + (Nat.log 2 n : ℤ)) = -(Nat.log 2 n : ℤ) by ring,
        zpow_neg, zpow_natCast]
    rw [hcalc, le_mul_inv_iff₀ (by positivity), one_mul]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowR

/-- Erratum counterexample (Section IV-A, line 736): even with `n₀, n₁ ≥ 1` and `2 * S ≤ M`
(`M = 2 ^ 1`), `γ` can be strictly negative (`γ = -1` at `S = 1, M = 2, n₀ = 6, n₁ = 1`). -/
theorem erratum_gamma_negative :
    0 < (6 : ℕ) ∧ 0 < (1 : ℕ) ∧ 2 * (1 : ℕ) ≤ 2 ∧ logCCDMGamma 1 2 6 1 = -1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [logCCDMGamma_def]
  have hIcc7 : (Finset.Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
  have hIcc6 : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  have hIcc1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc7, hIcc6, hIcc1]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  simp only [lgMinus_one_two 1 (by decide), lgMinus_one_two 2 (by decide),
    lgMinus_one_two 3 (by decide), lgMinus_one_two 4 (by decide),
    lgMinus_one_two 5 (by decide), lgMinus_one_two 6 (by decide),
    lgMinus_one_two 7 (by decide),
    lgPlus_one_two 1 (by decide), lgPlus_one_two 2 (by decide),
    lgPlus_one_two 3 (by decide), lgPlus_one_two 4 (by decide),
    lgPlus_one_two 5 (by decide), lgPlus_one_two 6 (by decide)]
  decide

end WitnessesAndErrata

end Papers.arxiv_2207_04040
