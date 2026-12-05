module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataMainEvent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Unbounded-`δ` Counterexample for Literal `thm:main_thm`

Compiling counterexample on genuine `gmmSample`, `laSimMatrix`, and `IsLASDPFeasible` carriers
showing why the literal `thm:main_thm` statement (`MAIN.tex` lines 574–592, `arXiv:2209.15097v1`)
without a cap on `(1 + δ) log n` relative to `p` and `n` fails as `δ → +∞` even when all
universal constants `C₁, …, C₇ > 0` (`C₃ < 1`) and all hypotheses `(H1)–(H5)` are satisfied,
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592),
  and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section UnboundedDeltaMainCounterexample

private lemma log_le_two_mul_sqrt_ec {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h1 : Real.log √x ≤ √x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith only [h1]

private lemma main_ex_h5_and_logn {C3 : ℝ} (hC3_pos : 0 < C3) (hC3_lt : C3 < 1) :
    let p := max 64 (Nat.ceil ((12 / (1 - C3)) ^ 2))
    let m₀ := p ^ 2
    let n := 2 * m₀
    let M := max 16 ((8 / (1 - C3)) ^ 2)
    let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := ![1, M • 1]
    64 ≤ p ∧ 4096 ≤ m₀ ∧ 16 ≤ M ∧ 1 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 5 * √(p : ℝ) ∧
      ∀ k l : Fin 2, k ≠ l →
        C3 * (1 + Real.log (n : ℝ) / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
  intro p m₀ n M Sigma
  have hp64 : 64 ≤ p := le_max_left _ _
  have hm4096 : 4096 ≤ m₀ := by dsimp [m₀]; nlinarith only [hp64]
  have hM16 : 16 ≤ M := le_max_left _ _
  have hp_pos : 0 < p := by omega
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp64
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm4096
  have hn_eq : (n : ℝ) = 2 * (p : ℝ) ^ 2 := by dsimp [n, m₀]; push_cast; ring
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hn_ge : (3 : ℝ) ≤ n := by linarith only [hm₀_r, show (n : ℝ) = 2 * m₀ by simp [n]]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (h1.trans hn_ge))
  have hrt_p1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hp_r])
  have hrt_p_pos : 0 < √(p : ℝ) := by linarith only [hrt_p1]
  have hlogn_le : Real.log (n : ℝ) ≤ 5 * √(p : ℝ) := by
    rw [hn_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogp : Real.log (p : ℝ) ≤ 2 * √(p : ℝ) := log_le_two_mul_sqrt_ec (by linarith only [hp_r])
    push_cast; linarith only [hlog2, hlogp, hrt_p1]
  have h1C3_pos : 0 < 1 - C3 := sub_pos.mpr hC3_lt
  have hp_ceil : (12 / (1 - C3)) ^ 2 ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 64 (Nat.ceil ((12 / (1 - C3)) ^ 2))))
  have hp_sqrt : 12 / (1 - C3) ≤ √(p : ℝ) := Real.le_sqrt_of_sq_le hp_ceil
  have hM_sqrt : 8 / (1 - C3) ≤ √M := Real.le_sqrt_of_sq_le (le_max_right 16 ((8 / (1 - C3)) ^ 2))
  have hrhs_le : C3 * (1 + Real.log (n : ℝ) / p + (p : ℝ) / n) ≤ (1 + C3) / 2 := by
    have hlog_div : Real.log (n : ℝ) / (p : ℝ) ≤ 5 / √(p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrt_p_pos]
      calc Real.log (n : ℝ) * √(p : ℝ) ≤ (5 * √(p : ℝ)) * √(p : ℝ) :=
            mul_le_mul_of_nonneg_right hlogn_le hrt_p_pos.le
        _ = 5 * (p : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (by linarith only [hp_r])]
    have hp_div : (p : ℝ) / (n : ℝ) ≤ 1 / √(p : ℝ) := by
      rw [hn_eq, div_le_div_iff₀ (by positivity) hrt_p_pos]
      have hsq : √(p : ℝ) ≤ (p : ℝ) := by
        nlinarith only [hrt_p1, Real.sq_sqrt (by linarith only [hp_r] : (0 : ℝ) ≤ p)]
      nlinarith only [hsq, hp_r]
    have h6 : 6 / √(p : ℝ) ≤ (1 - C3) / 2 := by
      rw [div_le_div_iff₀ hrt_p_pos (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hp_sqrt h1C3_pos.le
      rw [div_mul_cancel₀ _ h1C3_pos.ne'] at hmul
      linarith only [hmul]
    have hsum : Real.log (n : ℝ) / (p : ℝ) + (p : ℝ) / (n : ℝ) ≤ (1 - C3) / 2 := calc
      Real.log (n : ℝ) / (p : ℝ) + (p : ℝ) / (n : ℝ) ≤ 5 / √(p : ℝ) + 1 / √(p : ℝ) :=
        add_le_add hlog_div hp_div
      _ = 6 / √(p : ℝ) := by ring
      _ ≤ (1 - C3) / 2 := h6
    have h1 : C3 * (Real.log (n : ℝ) / (p : ℝ) + (p : ℝ) / (n : ℝ)) ≤ (1 - C3) / 2 := by
      nlinarith only [hC3_pos, hC3_lt, hsum]
    linarith only [h1]
  refine ⟨hp64, hm4096, hM16, hlogn_ge, hlogn_le, fun k l hkl ↦ ?_⟩
  refine hrhs_le.trans ?_
  have hS0 : Sigma 0 = (1 : ℝ) • 1 := by simp [Sigma]
  have hS1 : Sigma 1 = M • 1 := by rfl
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
    rcases (show l = 0 ∨ l = 1 by fin_cases l <;> simp) with rfl | rfl
  · exact absurd rfl hkl
  · rw [hS0, hS1, klDivEigRatio_smul_one_eq hp_pos zero_lt_one (by linarith only [hM16])
      (by linarith only [hM16]), div_one, abs_of_pos (by linarith only [hM16]),
      le_div_iff₀ (by linarith only [hM16])]
    have hlogM : Real.log M ≤ 2 * √M := log_le_two_mul_sqrt_ec (by linarith only [hM16])
    have hM_mul_C3 : 8 ≤ (1 - C3) * √M := by
      have hmul := mul_le_mul_of_nonneg_right hM_sqrt h1C3_pos.le
      rwa [div_mul_cancel₀ _ h1C3_pos.ne', mul_comm] at hmul
    have hrt_nn : 0 ≤ √M := Real.sqrt_nonneg M
    have hM_half : Real.log M ≤ ((1 - C3) / 2) * (M - 1) := calc
      Real.log M ≤ 2 * √M := hlogM
      _ = (8 * √M) / 4 := by ring
      _ ≤ ((1 - C3) * √M) * √M / 4 := by gcongr
      _ = ((1 - C3) / 2) * (M / 2) := by
          rw [mul_assoc, Real.mul_self_sqrt (by linarith only [hM16])]; ring
      _ ≤ ((1 - C3) / 2) * (M - 1) := by gcongr; linarith only [hM16]
    linarith only [hM_half]
  · rw [hS1, hS0, klDivEigRatio_smul_one_eq hp_pos (by linarith only [hM16]) zero_lt_one
      (by linarith only [hM16])]
    have h1M_pos : 0 < 1 - M⁻¹ := by
      have : M⁻¹ ≤ 1 / 16 :=
        (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM16).trans_eq (one_div (16 : ℝ)).symm
      linarith only [this]
    have hneg : M⁻¹ - 1 = -(1 - M⁻¹) := by ring
    rw [one_div, Real.log_inv, hneg, abs_neg, abs_of_pos h1M_pos, le_div_iff₀ h1M_pos]
    have hlogM2 : 2 ≤ Real.log M := two_le_log_of_sixteen_le hM16
    have hM_inv_pos : 0 < M⁻¹ := inv_pos.mpr (by linarith only [hM16])
    nlinarith only [hlogM2, h1M_pos, hM_inv_pos, hC3_pos, hC3_lt]
  · exact absurd rfl hkl

private lemma main_ex_snr_bound {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀)
    {M C2 C4 C5 C6 : ℝ} (hM : 16 ≤ M) (hC2 : 0 < C2) (hC4 : 0 < C4)
    (hC5 : 0 < C5) (hC6 : 0 < C6) :
    let n := 2 * m₀
    let D₀ := max 1 (max (2 * (3 + mainCw p m₀) / mainR0 p m₀ M)
      (max (16 * (m₀ : ℝ) ^ 2 * (p : ℝ) / mainR0 p m₀ M)
        (max (mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)))
          (4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) /
            (mainC0 p m₀ M * √(mainCEps p m₀ M))))))
    ∃ C_T : ℝ, 0 < C_T ∧ D₀ ^ 2 ≤ C_T ∧ ∀ k : ℕ, 4 ≤ k →
      let beta := 1 - (k : ℝ)⁻¹
      let eta := (1 / 2 : ℝ)
      let delta := ((k : ℝ) - 1) ^ 2 * (C2 * √M / 2)
      (snrThresholdE1 p n delta beta eta M (m₀ : ℝ) (m₀ : ℝ) C4 +
        snrThresholdE2 p n 2 beta eta M (m₀ : ℝ) C5 C6) * Real.log n ≤ C_T * (k : ℝ) ^ 4 := by
  intro n D₀
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hn_eq : (n : ℝ) = 2 * (m₀ : ℝ) := by dsimp [n]; push_cast; ring
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hn3 : (3 : ℝ) ≤ n := by linarith only [hm₀_r, hn_eq]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (h1.trans hn3))
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hp_r])
  let Rn_bd : ℝ := (√((p : ℝ) * Real.log (n : ℝ)) / (m₀ : ℝ) + Real.log (n : ℝ) / (m₀ : ℝ)) /
    Real.log (n : ℝ)
  let B1 : ℝ := M + √(M ^ 2 + (p : ℝ) / ((m₀ : ℝ) * Real.log (n : ℝ)) + C4 * Rn_bd)
  let A1 : ℝ := 16 * (1 + C2 * √M) * M ^ ((5 : ℝ) / 2) * B1
  let A2a : ℝ := 2 * C5 * (M - 1) ^ 3 * M ^ 2 * ((p : ℝ) / Real.log (n : ℝ) + 1)
  let A2b : ℝ := (16 * C6 / (9 * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
    (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ))
  let C_T : ℝ := max (D₀ ^ 2) ((A1 + A2a + A2b) * Real.log (n : ℝ) + 1)
  have hRn_nn : 0 ≤ Rn_bd := by positivity
  have hA1_nn : 0 ≤ A1 := by positivity
  have hA2a_nn : 0 ≤ A2a := by
    have : 0 ≤ M - 1 := by linarith only [hM]
    positivity
  have hA2b_nn : 0 ≤ A2b := by
    have : 0 < M - 1 := by linarith only [hM]
    positivity
  have hCT_pos : 0 < C_T := by
    have : 0 < (A1 + A2a + A2b) * Real.log (n : ℝ) + 1 := by positivity
    exact this.trans_le (le_max_right _ _)
  refine ⟨C_T, hCT_pos, le_max_left _ _, fun k hk ↦ ?_⟩
  intro beta eta delta
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith only [hk4]
  have hk_pos : (0 : ℝ) < k := by linarith only [hk1]
  have h1b : 1 - beta = (k : ℝ)⁻¹ := by dsimp [beta]; ring
  have hbeta_ge : (3 / 4 : ℝ) ≤ beta := by
    dsimp [beta]
    have : (k : ℝ)⁻¹ ≤ 1 / 4 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 4) hk4).trans_eq (one_div (4 : ℝ)).symm
    linarith only [this]
  have hbeta_pos : 0 < beta := by linarith only [hbeta_ge]
  have hdelta_nn : 0 ≤ delta := by positivity
  have hdelta_le : delta ≤ (C2 * √M / 2) * (k : ℝ) ^ 2 := by
    dsimp [delta]
    have hsq : ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (mul_comm _ _)
  have h1b_le1 : (1 - beta) ^ 2 ≤ 1 := by
    rw [h1b]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk1)
  have h1d_ge1 : 1 ≤ 1 + delta := by linarith only [hdelta_nn]
  have hE1_le : snrThresholdE1 p n delta beta eta M (m₀ : ℝ) (m₀ : ℝ) C4 ≤ A1 * (k : ℝ) ^ 4 := by
    rw [snrThresholdE1_def]
    set Rn := ((1 - beta) ^ 2 / ((1 + delta) * Real.log (n : ℝ))) *
      (√((p : ℝ) * Real.log (n : ℝ)) / (m₀ : ℝ) + Real.log (n : ℝ) / (m₀ : ℝ))
    have hRn_le : Rn ≤ Rn_bd := by
      have h1 : (1 - beta) ^ 2 / ((1 + delta) * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hlogn_ge])]
        nlinarith only [h1b_le1, h1d_ge1, hlogn_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
        0 ≤ √((p : ℝ) * Real.log (n : ℝ)) / (m₀ : ℝ) + Real.log (n : ℝ) / (m₀ : ℝ))
      exact h2.trans_eq (by dsimp [Rn_bd]; ring)
    have hmid_le : (1 - beta) ^ 2 / (1 + delta) * ((p : ℝ) / ((m₀ : ℝ) * Real.log (n : ℝ))) ≤
        (p : ℝ) / ((m₀ : ℝ) * Real.log (n : ℝ)) := by
      have h1 : (1 - beta) ^ 2 / (1 + delta) ≤ 1 := (div_le_one (by positivity)).mpr
        (h1b_le1.trans h1d_ge1)
      exact mul_le_of_le_one_left (by positivity) h1
    have hB1_le : M + √(M ^ 2 + (1 - beta) ^ 2 / (1 + delta) *
          ((p : ℝ) / ((m₀ : ℝ) * Real.log (n : ℝ))) + C4 * Rn) ≤ B1 := by
      dsimp [B1]; gcongr
    have houter : 4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) ≤
        16 * (1 + C2 * √M) * M ^ ((5 : ℝ) / 2) * (k : ℝ) ^ 4 := by
      have hid : ((1 - beta) ^ 2 * eta ^ 2)⁻¹ = 4 * (k : ℝ) ^ 2 := by
        rw [h1b]; dsimp [eta]; field_simp [hk_pos.ne']; ring
      have hk2 : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      have h12d : 1 + 2 * delta ≤ (1 + C2 * √M) * (k : ℝ) ^ 2 := by
        linarith only [hk2, hdelta_le, show (1 + C2 * √M) * (k : ℝ) ^ 2 =
          (k : ℝ) ^ 2 + 2 * ((C2 * √M / 2) * (k : ℝ) ^ 2) by ring]
      rw [div_eq_mul_inv, hid]
      calc 4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) * (4 * (k : ℝ) ^ 2)
          ≤ 4 * ((1 + C2 * √M) * (k : ℝ) ^ 2) * M ^ ((5 : ℝ) / 2) * (4 * (k : ℝ) ^ 2) := by
            gcongr
        _ = 16 * (1 + C2 * √M) * M ^ ((5 : ℝ) / 2) * (k : ℝ) ^ 4 := by ring
    exact (mul_le_mul houter hB1_le (by positivity) (by positivity)).trans_eq (by dsimp [A1]; ring)
  have hE2_le : snrThresholdE2 p n 2 beta eta M (m₀ : ℝ) C5 C6 ≤ (A2a + A2b) * (k : ℝ) ^ 4 := by
    rw [snrThresholdE2_def]
    have hM1_pos : 0 < M - 1 := by linarith only [hM]
    have hterm1 : (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
        ((p : ℝ) / Real.log (n : ℝ) + 1) ≤ A2a * (k : ℝ) ^ 4 := by
      have hid : ((1 - beta) * (1 - eta))⁻¹ = 2 * (k : ℝ) := by
        rw [h1b]; dsimp [eta]; field_simp [hk_pos.ne']; ring
      have hk_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
      rw [div_eq_mul_inv, hid]
      calc C5 * (M - 1) ^ 3 * M ^ 2 * (2 * (k : ℝ)) * ((p : ℝ) / Real.log (n : ℝ) + 1)
          = A2a * (k : ℝ) := by dsimp [A2a]; ring
        _ ≤ A2a * (k : ℝ) ^ 4 := by gcongr
    have hterm2 : (C6 * ((2 : ℕ) : ℝ) ^ 2 * (1 - beta) / beta) *
        min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
            (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ)))
          (((M - 1) * M ^ 2 / beta) *
            (√((p : ℝ) ^ 3 / Real.log (n : ℝ)) + √((p : ℝ) * Real.log (n : ℝ))) *
            ((n : ℝ) / √(m₀ : ℝ))) ≤ A2b * (k : ℝ) ^ 4 := by
      have hc1 : C6 * ((2 : ℕ) : ℝ) ^ 2 * (1 - beta) / beta ≤ 4 * C6 / 3 := by
        have h1b_b : (1 - beta) / beta ≤ 1 / 3 := by
          rw [div_le_iff₀ hbeta_pos]; linarith only [hbeta_ge]
        calc C6 * ((2 : ℕ) : ℝ) ^ 2 * (1 - beta) / beta
            = (4 * C6) * ((1 - beta) / beta) := by norm_num; ring
          _ ≤ (4 * C6) * (1 / 3) := by gcongr
          _ = 4 * C6 / 3 := by ring
      have hmin_le : min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
            (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ)))
          (((M - 1) * M ^ 2 / beta) *
            (√((p : ℝ) ^ 3 / Real.log (n : ℝ)) + √((p : ℝ) * Real.log (n : ℝ))) *
            ((n : ℝ) / √(m₀ : ℝ))) ≤
          (1 / ((3 / 4 : ℝ) * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
            (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ)) := by
        refine (min_le_left _ _).trans ?_
        have h1 : 1 / (beta * (M - 1) ^ 2) ≤ 1 / ((3 / 4 : ℝ) * (M - 1) ^ 2) := by
          gcongr
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h1 (by positivity)) (by positivity)) (by positivity)
      have hmin_nn : 0 ≤ min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
            (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ)))
          (((M - 1) * M ^ 2 / beta) *
            (√((p : ℝ) ^ 3 / Real.log (n : ℝ)) + √((p : ℝ) * Real.log (n : ℝ))) *
            ((n : ℝ) / √(m₀ : ℝ))) := le_min (by positivity) (by positivity)
      have hprod : (C6 * ((2 : ℕ) : ℝ) ^ 2 * (1 - beta) / beta) *
          min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / (m₀ : ℝ)) *
              (1 + Real.log (p : ℝ) / Real.log (n : ℝ)) * ((p : ℝ) / Real.log (n : ℝ)))
            (((M - 1) * M ^ 2 / beta) *
              (√((p : ℝ) ^ 3 / Real.log (n : ℝ)) + √((p : ℝ) * Real.log (n : ℝ))) *
              ((n : ℝ) / √(m₀ : ℝ))) ≤ A2b := by
        refine (mul_le_mul hc1 hmin_le hmin_nn (by positivity)).trans_eq ?_
        dsimp [A2b]; field_simp [hM1_pos.ne']; ring
      have hk4_ge1 : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
      calc _ ≤ A2b := hprod
        _ ≤ A2b * (k : ℝ) ^ 4 := le_mul_of_one_le_right hA2b_nn hk4_ge1
    linarith only [hterm1, hterm2]
  calc (snrThresholdE1 p n delta beta eta M (m₀ : ℝ) (m₀ : ℝ) C4 +
          snrThresholdE2 p n 2 beta eta M (m₀ : ℝ) C5 C6) * Real.log n
      ≤ (A1 * (k : ℝ) ^ 4 + (A2a + A2b) * (k : ℝ) ^ 4) * Real.log n := by
        gcongr
    _ = ((A1 + A2a + A2b) * Real.log n) * (k : ℝ) ^ 4 := by ring
    _ ≤ C_T * (k : ℝ) ^ 4 := by
        gcongr
        linarith only [le_max_right (D₀ ^ 2) ((A1 + A2a + A2b) * Real.log (n : ℝ) + 1)]

private lemma mainRectSets_prob_ge {p m₀ : ℕ} (hp : 64 ≤ p) (hm₀ : 4096 ≤ m₀)
    {M C_T : ℝ} (hM : 16 ≤ M) (hCT1 : 1 ≤ C_T) {k : ℕ} (hk : 4 ≤ k)
    (hd_r0 : (3 + mainCw p m₀) * (√(M * C_T) * (k : ℝ) ^ 2)⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2) :
    let n := 2 * m₀
    let d := √(M * C_T) * (k : ℝ) ^ 2
    let c_coord := mainCw p m₀ * gaussianPDFReal 0 1 (mainR0 p m₀ M + 2) * (M * C_T)⁻¹ ^ 2
    0 < c_coord ∧
      c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p) ≤
        ∏ i : Fin n, ∏ r : Fin p, (gaussianReal 0 1).real (mainRectSets p m₀ M d i r) := by
  intro n d c_coord
  have hp_r : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hk_r : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hMC_ge1 : 1 ≤ M * C_T := by nlinarith only [hM, hCT1]
  have hMC_pos : 0 < M * C_T := by linarith only [hMC_ge1]
  have hd1 : 1 ≤ d :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hMC_ge1)
      (one_le_pow₀ (by linarith only [hk_r]))
  have hcw_pos : 0 < mainCw p m₀ := by rw [mainCw_def]; positivity
  have hcw_le1 : mainCw p m₀ ≤ 1 := by
    rw [mainCw_def, inv_le_one_iff₀]; right
    have hm2 : 1 ≤ 4 * (m₀ : ℝ) ^ 2 := by nlinarith only [hm₀_r]
    nlinarith only [hp_r, hm2]
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp hm₀ hM
  have hR0_pos : 0 < mainR0 p m₀ M := by linarith only [hR0_ge1]
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (mainR0 p m₀ M + 2) :=
    gaussianPDFReal_pos 0 1 (mainR0 p m₀ M + 2) one_ne_zero
  have hcoord_pos : 0 < c_coord := by positivity
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
  have hcw_inv_le1 : mainCw p m₀ * d⁻¹ ^ 4 ≤ 1 :=
    (mul_le_mul hcw_le1 hd_inv_le1 hd_inv_pos.le zero_le_one).trans_eq (one_mul 1)
  have hd_inv_eq : d⁻¹ ^ 4 = (M * C_T)⁻¹ ^ 2 * (k : ℝ)⁻¹ ^ 8 := by
    have hsq : d ^ 2 = M * C_T * (k : ℝ) ^ 4 := by
      dsimp [d]; rw [mul_pow, Real.sq_sqrt hMC_pos.le]; ring
    calc d⁻¹ ^ 4 = ((d ^ 2) ^ 2)⁻¹ := by ring
      _ = ((M * C_T * (k : ℝ) ^ 4) ^ 2)⁻¹ := by rw [hsq]
      _ = (M * C_T)⁻¹ ^ 2 * (k : ℝ)⁻¹ ^ 8 := by
          rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow]; ring
  have hfactor : ∀ (i : Fin n) (r : Fin p),
      c_coord * (k : ℝ)⁻¹ ^ 8 ≤ (gaussianReal 0 1).real (mainRectSets p m₀ M d i r) := by
    intro i r
    have hc_eq : c_coord * (k : ℝ)⁻¹ ^ 8 =
        (mainCw p m₀ * d⁻¹ ^ 4) * gaussianPDFReal 0 1 (mainR0 p m₀ M + 2) := by
      dsimp [c_coord]; rw [hd_inv_eq]; ring
    rw [hc_eq]
    rw [mainRectSets_apply]
    split_ifs
    · have hwidth : mainCw p m₀ * d⁻¹ ^ 4 ≤
          (mainR0 p m₀ M - 2 * d⁻¹ ^ 4) - (mainR0 p m₀ M - 3 * d⁻¹ ^ 4) := by
        have hle := mul_le_of_le_one_left hd_inv_pos.le hcw_le1
        linarith only [hle]
      refine (mul_le_mul_of_nonneg_right hwidth hpdf_pos.le).trans
        (measureReal_gaussianReal_Icc_ge (by linarith only [hd_inv_pos])
          (by nlinarith only [hd_r0, hcw_pos, hd_inv_pos, hR0_pos])
          (by linarith only [hd_inv_pos]))
    · have hwidth : mainCw p m₀ * d⁻¹ ^ 4 ≤
          mainCw p m₀ * d⁻¹ ^ 4 - -mainCw p m₀ * d⁻¹ ^ 4 := by
        nlinarith only [hcw_pos, hd_inv_pos]
      refine (mul_le_mul_of_nonneg_right hwidth hpdf_pos.le).trans
        (measureReal_gaussianReal_Icc_ge (by nlinarith only [hcw_pos, hd_inv_pos])
          (by linarith only [hcw_inv_le1, hR0_pos])
          (by linarith only [hcw_inv_le1, hR0_pos]))
    · have hwidth : mainCw p m₀ * d⁻¹ ^ 4 ≤ (mainR0 p m₀ M + 2) - (mainR0 p m₀ M + 1) := by
        linarith only [hcw_inv_le1]
      refine (mul_le_mul_of_nonneg_right hwidth hpdf_pos.le).trans
        (measureReal_gaussianReal_Icc_ge (by norm_num) (by linarith only [hR0_pos]) le_rfl)
    · have hwidth : mainCw p m₀ * d⁻¹ ^ 4 ≤ (1 : ℝ) - (-1 : ℝ) := by
        linarith only [hcw_inv_le1]
      refine (mul_le_mul_of_nonneg_right hwidth hpdf_pos.le).trans
        (measureReal_gaussianReal_Icc_ge (by norm_num) (by linarith only [hR0_pos])
          (by linarith only [hR0_pos]))
  refine ⟨hcoord_pos, ?_⟩
  have hrow : ∀ i : Fin n,
      (c_coord * (k : ℝ)⁻¹ ^ 8) ^ p ≤
        ∏ r : Fin p, (gaussianReal 0 1).real (mainRectSets p m₀ M d i r) := fun i ↦ by
    calc (c_coord * (k : ℝ)⁻¹ ^ 8) ^ p
        = ∏ _r : Fin p, (c_coord * (k : ℝ)⁻¹ ^ 8) := by simp
      _ ≤ ∏ r : Fin p, (gaussianReal 0 1).real (mainRectSets p m₀ M d i r) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦ hfactor i r
  have hprod : ((c_coord * (k : ℝ)⁻¹ ^ 8) ^ p) ^ n ≤
      ∏ i : Fin n, ∏ r : Fin p, (gaussianReal 0 1).real (mainRectSets p m₀ M d i r) := by
    calc ((c_coord * (k : ℝ)⁻¹ ^ 8) ^ p) ^ n
        = ∏ _i : Fin n, (c_coord * (k : ℝ)⁻¹ ^ 8) ^ p := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hrow i
  refine hprod.trans_eq' ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 2 <;> ring

private lemma main_ex_witness_of_bounds {p m₀ : ℕ} {M C1 C2 C3 C4 C5 C6 C7 C_T : ℝ}
    (hp64 : 64 ≤ p) (hm4096 : 4096 ≤ m₀) (hM16 : 16 ≤ M)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hC7 : 0 < C7)
    (hlogn_ge : 1 ≤ Real.log ((2 * m₀ : ℕ) : ℝ))
    (hH5_raw : ∀ k l : Fin 2, k ≠ l →
      C3 * (1 + Real.log ((2 * m₀ : ℕ) : ℝ) / p + (p : ℝ) / (2 * m₀ : ℕ)) ≤
        klDivEigRatio ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) k)
          ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) l))
    (hD0_sq : (max 1 (max (2 * (3 + mainCw p m₀) / mainR0 p m₀ M)
      (max (16 * (m₀ : ℝ) ^ 2 * (p : ℝ) / mainR0 p m₀ M)
        (max (mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)))
          (4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) /
            (mainC0 p m₀ M * √(mainCEps p m₀ M))))))) ^ 2 ≤ C_T)
    (hsnr_k : ∀ k : ℕ, 4 ≤ k →
      let beta := 1 - (k : ℝ)⁻¹
      let eta := (1 / 2 : ℝ)
      let delta := ((k : ℝ) - 1) ^ 2 * (C2 * √M / 2)
      (snrThresholdE1 p (2 * m₀) delta beta eta M (m₀ : ℝ) (m₀ : ℝ) C4 +
        snrThresholdE2 p (2 * m₀) 2 beta eta M (m₀ : ℝ) C5 C6) *
          Real.log ((2 * m₀ : ℕ) : ℝ) ≤ C_T * (k : ℝ) ^ 4) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p' n K : ℕ)
      (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p'))
      (Sigma : Fin K → Matrix (Fin p') (Fin p') ℝ)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p')) (delta beta eta : ℝ),
      iIndepFun Z P ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p'))) P) ∧
      0 < p' ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ m : Fin K, (Sigma m).PosDef) ∧
      0 < delta ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      max ((1 - beta) ^ 2 / beta ^ 2)
          ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
            (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
          (C1 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n ∧
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) * (C2 * √(covRatioOpNorm Sigma) / (K : ℝ)) ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (snrThresholdE1 p' n delta beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) (minClusterSize z) C4 +
          snrThresholdE2 p' n K beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma ∧
      (∀ k l : Fin K, k ≠ l →
        C3 * (1 + Real.log n / p' + (p' : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      P.real {ω |
        IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
        ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
              (clusterLiftedMatrix (clusterFiber z)) ≤
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
          Zhat = clusterLiftedMatrix (clusterFiber z) ∧
            ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} <
        1 - C7 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ∧
      P.real {ω |
        ∃ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat ∧
          (∀ Z' : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z' →
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Z' ≤
              lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat) ∧
          ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} <
        1 - C7 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let n := 2 * m₀
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := ![1, M • 1]
  have hp_pos : 0 < p := by omega
  have hm₀_pos : 0 < m₀ := by omega
  have hn_ge : 2 ≤ n := by dsimp [n]; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < M := by linarith only [hM16]
  let D₀ := max 1 (max (2 * (3 + mainCw p m₀) / mainR0 p m₀ M)
    (max (16 * (m₀ : ℝ) ^ 2 * (p : ℝ) / mainR0 p m₀ M)
      (max (mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)))
        (4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) /
          (mainC0 p m₀ M * √(mainCEps p m₀ M))))))
  have hD0_ge1 : 1 ≤ D₀ := le_max_left _ _
  have hCT1 : 1 ≤ C_T := (one_le_pow₀ hD0_ge1 (n := 2)).trans hD0_sq
  have hCT_pos : 0 < C_T := by linarith only [hCT1]
  have hD0_le_sqrt : D₀ ≤ √C_T := Real.le_sqrt_of_sq_le hD0_sq
  obtain ⟨hR0_ge1, _⟩ := one_le_mainR0 hp64 hm4096 hM16
  have hR0_pos : 0 < mainR0 p m₀ M := by linarith only [hR0_ge1]
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (mainR0 p m₀ M + 2) :=
    gaussianPDFReal_pos 0 1 (mainR0 p m₀ M + 2) one_ne_zero
  have hcw_pos : 0 < mainCw p m₀ := by rw [mainCw_def]; positivity
  let c_coord : ℝ := mainCw p m₀ * gaussianPDFReal 0 1 (mainR0 p m₀ M + 2) * (M * C_T)⁻¹ ^ 2
  have hc_coord_pos : 0 < c_coord := by positivity
  let α : ℝ := C2 * √M / 2
  have hα_pos : 0 < α := by positivity
  let tailRatio : ℝ := 8 * C7 * ((8 * n * p + 1).factorial : ℝ) /
    (c_coord ^ (n * p) * α ^ (8 * n * p + 1))
  have htail_pos : 0 < tailRatio := by positivity
  let K₀ : ℝ := max 4 (max (16 * C1) (max (2 / α + 2) (tailRatio + 1)))
  let k : ℕ := Nat.ceil K₀
  have hk_ge_K0 : K₀ ≤ (k : ℝ) := Nat.le_ceil K₀
  have hk4_r : (4 : ℝ) ≤ k := (le_max_left _ _).trans hk_ge_K0
  have hk4 : 4 ≤ k := by exact_mod_cast hk4_r
  have hk1_r : (1 : ℝ) ≤ k := by linarith only [hk4_r]
  have hk_pos : (0 : ℝ) < k := by linarith only [hk1_r]
  have hk_C1 : 16 * C1 ≤ (k : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hk_ge_K0)
  have hk_α : 2 / α + 2 ≤ (k : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_ge_K0))
  have hk_tail : tailRatio < (k : ℝ) := by
    have : tailRatio + 1 ≤ (k : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_ge_K0))
    linarith only [this, htail_pos]
  let beta : ℝ := 1 - (k : ℝ)⁻¹
  let eta : ℝ := 1 / 2
  let delta : ℝ := ((k : ℝ) - 1) ^ 2 * α
  let d : ℝ := √(M * C_T) * (k : ℝ) ^ 2
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp_pos⟩ 1
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀]
  let z : Fin n → Fin 2 := mainZ m₀
  have hm_eq : minHarmonicClusterSize z = (m₀ : ℝ) := minHarmonicClusterSize_mainZ
  have hnMin_eq : minClusterSize z = (m₀ : ℝ) := minClusterSize_mainZ
  have hM_eq : covRatioOpNorm Sigma = M := by
    have hSig : Sigma = fun q : Fin 2 ↦ if q.1 = 0 then (1 : Matrix (Fin p) (Fin p) ℝ) else
        M • 1 := funext fun q ↦ by
      rcases (show q = 0 ∨ q = 1 by fin_cases q <;> simp) with rfl | rfl <;> rfl
    rw [hSig]
    exact covRatioOpNorm_two_scale_eq hp_pos le_rfl (by linarith only [hM16])
  have hSigma_posDef : ∀ m : Fin 2, (Sigma m).PosDef := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
    · simpa [Sigma] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    · simpa [Sigma] using smul_one_posDef_ec hM_pos
  have h1b : 1 - beta = (k : ℝ)⁻¹ := by dsimp [beta]; ring
  have hbeta_ge : (3 / 4 : ℝ) ≤ beta := by
    dsimp [beta]
    have : (k : ℝ)⁻¹ ≤ 1 / 4 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 4) hk4_r).trans_eq (one_div (4 : ℝ)).symm
    linarith only [this]
  have hbeta_ge_half : (1 / 2 : ℝ) ≤ beta := by linarith only [hbeta_ge]
  have hbeta_pos : 0 < beta := by linarith only [hbeta_ge]
  have hbeta_lt : beta < 1 := by
    dsimp [beta]; linarith only [inv_pos.mpr hk_pos]
  have hk_sub_ge3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hk4_r]
  have hdelta_ge1 : 1 ≤ delta := by
    have h1 : 2 / α ≤ (k : ℝ) - 1 := by linarith only [hk_α]
    have hmul := mul_le_mul_of_nonneg_right h1 hα_pos.le
    rw [div_mul_cancel₀ _ hα_pos.ne'] at hmul
    have hsq : (k : ℝ) - 1 ≤ ((k : ℝ) - 1) ^ 2 := le_self_pow₀ (by linarith only [hk_sub_ge3])
      (by norm_num)
    have h2 : ((k : ℝ) - 1) * α ≤ delta := mul_le_mul_of_nonneg_right hsq hα_pos.le
    linarith only [hmul, h2]
  have hdelta_pos : 0 < delta := by linarith only [hdelta_ge1]
  have hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
      ((1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
      (C1 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n := by
    rw [hM_eq, hm_eq]
    have hdiv : C1 * (n : ℝ) / (m₀ : ℝ) = 2 * C1 := by
      have hm₀_ne : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀_pos.ne'
      dsimp [n]; push_cast; field_simp [hm₀_ne]
    have hb2_ge : (1 / 4 : ℝ) ≤ beta ^ 2 := by nlinarith only [hbeta_ge_half]
    have hden_ge : (1 / 4 : ℝ) ≤ beta ^ 2 * max ((M - 1) ^ 2) 1 := by
      have h1 : 1 ≤ max ((M - 1) ^ 2) 1 := le_max_right _ _
      nlinarith only [hb2_ge, h1]
    have hk_inv_le1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_r
    have hbr1 : (1 - beta) ^ 2 / beta ^ 2 ≤ 4 * (k : ℝ)⁻¹ := by
      rw [h1b, div_le_iff₀ (by positivity : 0 < beta ^ 2)]
      have hsq : (k : ℝ)⁻¹ ^ 2 ≤ (k : ℝ)⁻¹ := by
        simpa [sq] using mul_le_mul_of_nonneg_left hk_inv_le1 (inv_nonneg.mpr hk_pos.le)
      nlinarith only [hb2_ge, hsq]
    have hbr2 : (1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 /
        (beta ^ 2 * max ((M - 1) ^ 2) 1) ≤ 8 * (k : ℝ)⁻¹ := by
      rw [h1b, div_le_iff₀ (by positivity : 0 < beta ^ 2 * max ((M - 1) ^ 2) 1)]
      dsimp [eta]
      have hnum : (k : ℝ)⁻¹ * (1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ 2 = 2 * (k : ℝ)⁻¹ := by ring
      rw [hnum]
      nlinarith only [hden_ge, show (0 : ℝ) ≤ (k : ℝ)⁻¹ by positivity]
    have hmax_le : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 / (beta ^ 2 * max ((M - 1) ^ 2) 1)) ≤
        8 * (k : ℝ)⁻¹ :=
      max_le (hbr1.trans (by linarith only [show (0 : ℝ) ≤ (k : ℝ)⁻¹ by positivity])) hbr2
    have hprod : max ((1 - beta) ^ 2 / beta ^ 2)
        ((1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 / (beta ^ 2 * max ((M - 1) ^ 2) 1)) *
        (C1 * (n : ℝ) / (m₀ : ℝ)) ≤ 1 := by
      rw [hdiv]
      calc max ((1 - beta) ^ 2 / beta ^ 2)
            ((1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 / (beta ^ 2 * max ((M - 1) ^ 2) 1)) *
            (2 * C1)
          ≤ (8 * (k : ℝ)⁻¹) * (2 * C1) := by gcongr
        _ = (16 * C1) * (k : ℝ)⁻¹ := by ring
        _ ≤ (k : ℝ) * (k : ℝ)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hk_pos.ne'
    exact hprod.trans hlogn_ge
  have hH2 : delta ≤ (beta ^ 2 / (1 - beta) ^ 2) * (C2 * √(covRatioOpNorm Sigma) / (2 : ℝ)) := by
    rw [hM_eq]
    have hrat : beta / (1 - beta) = (k : ℝ) - 1 := by
      rw [h1b]; dsimp [beta]; field_simp [hk_pos.ne']
    have hsq : beta ^ 2 / (1 - beta) ^ 2 = ((k : ℝ) - 1) ^ 2 := by
      rw [← div_pow, hrat]
    rw [hsq]
  have hH3 : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z := by
    rw [hm_eq]
    have h1d : 1 + delta ≤ 2 * delta := by linarith only [hdelta_ge1]
    have h4 : 4 * (1 + delta) ^ 2 ≤ 16 * delta ^ 2 := by nlinarith only [h1d, hdelta_pos]
    have hdiv : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ 16 :=
      (div_le_iff₀ (sq_pos_of_pos hdelta_pos)).mpr h4
    have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm4096
    linarith only [hdiv, hm₀_r]
  have hsep_eq : centroidSepSq μ Sigma = C_T * (k : ℝ) ^ 4 := by
    have hd_eq : d = √(M * (C_T * (k : ℝ) ^ 4)) := by
      dsimp [d]; symm
      rw [show M * (C_T * (k : ℝ) ^ 4) = (M * C_T) * ((k : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hμ : μ = fun j : Fin 2 ↦ if j.1 = 0 then 0 else
        √(M * (C_T * (k : ℝ) ^ 4)) • e₀ := funext fun j ↦ by
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;> simp [μ, hd_eq]
    have hSig : Sigma = fun j : Fin 2 ↦ if j.1 = 0 then (1 : Matrix (Fin p) (Fin p) ℝ) else
        M • 1 := funext fun j ↦ by
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;> rfl
    rw [hμ, hSig]
    exact centroidSepSq_two_scale_eq hp_pos (by linarith only [hM16]) (by positivity)
  have hH4 : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
        (minHarmonicClusterSize z) (minClusterSize z) C4 +
      snrThresholdE2 p n 2 beta eta (covRatioOpNorm Sigma)
        (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma := by
    rw [hM_eq, hm_eq, hnMin_eq, hsep_eq]
    exact hsnr_k k hk4
  have hd_ge_D0 : D₀ ≤ d := by
    have hrt_M : 4 ≤ √M := Real.le_sqrt_of_sq_le (by linarith only [hM16])
    have hk2_ge1 : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1_r
    have hD0_nn : 0 ≤ D₀ := by linarith only [hD0_ge1]
    have hMC_eq : √(M * C_T) = √M * √C_T := Real.sqrt_mul hM_pos.le C_T
    calc D₀ ≤ √C_T := hD0_le_sqrt
      _ ≤ √M * √C_T := le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [hrt_M])
      _ = √(M * C_T) := hMC_eq.symm
      _ ≤ √(M * C_T) * (k : ℝ) ^ 2 := le_mul_of_one_le_right (Real.sqrt_nonneg _) hk2_ge1
  have hd1 : 1 ≤ d := hD0_ge1.trans hd_ge_D0
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_le_d2 : d ≤ d ^ 2 := by nlinarith only [hd1]
  have hd_le_d4 : d ≤ d ^ 4 := le_self_pow₀ hd1 (by norm_num)
  have hd_inv_pos : 0 < d⁻¹ ^ 4 := by positivity
  have hd_r0 : (3 + mainCw p m₀) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M / 2 := by
    have hD : 2 * (3 + mainCw p m₀) / mainR0 p m₀ M ≤ D₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hle : 2 * (3 + mainCw p m₀) / mainR0 p m₀ M ≤ d ^ 4 := hD.trans (hd_ge_D0.trans hd_le_d4)
    have h1 := (div_le_iff₀ hR0_pos).mp hle
    have h2 : (3 + mainCw p m₀) ≤ (mainR0 p m₀ M / 2) * d ^ 4 := by linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right h2 hd_inv_pos.le
    calc (3 + mainCw p m₀) * d⁻¹ ^ 4
        ≤ ((mainR0 p m₀ M / 2) * d ^ 4) * d⁻¹ ^ 4 := hmul
      _ = mainR0 p m₀ M / 2 := by field_simp [hd_pos.ne']
  have hd_m0 : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) * d⁻¹ ^ 4 ≤ mainR0 p m₀ M := by
    have hD : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) / mainR0 p m₀ M ≤ D₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hle : 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) / mainR0 p m₀ M ≤ d ^ 4 :=
      hD.trans (hd_ge_D0.trans hd_le_d4)
    have h1 := (div_le_iff₀ hR0_pos).mp hle
    have hmul := mul_le_mul_of_nonneg_right h1 hd_inv_pos.le
    calc 16 * (m₀ : ℝ) ^ 2 * (p : ℝ) * d⁻¹ ^ 4
        ≤ (d ^ 4 * mainR0 p m₀ M) * d⁻¹ ^ 4 := hmul
      _ = mainR0 p m₀ M := by field_simp [hd_pos.ne']
  have hd_big : mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ≤ d := by
    have hD : mainR0 p m₀ M + 1 + √M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ≤ D₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    exact hD.trans hd_ge_D0
  have hc0_pos : 0 < mainC0 p m₀ M := by
    have hm₀_r : (4096 : ℝ) ≤ m₀ := by exact_mod_cast hm4096
    have hm2 : 0 < (m₀ : ℝ) - 2 := by linarith only [hm₀_r]
    have h1M_pos : 0 < 1 - M⁻¹ := by
      have : M⁻¹ ≤ 1 / 16 :=
        (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hM16).trans_eq (one_div (16 : ℝ)).symm
      linarith only [this]
    rw [mainC0_def]; positivity
  have hceps_pos : 0 < mainCEps p m₀ M :=
    lt_min (by positivity) (sq_pos_of_pos (by positivity))
  have hd_dom : 4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) ≤
      mainC0 p m₀ M * √(mainCEps p m₀ M) * d ^ 2 := by
    have hD : 4 * (7 / 2 * (1 - M⁻¹) * mainR0 p m₀ M + mainCDiag p m₀ M * mainCEps p m₀ M) /
        (mainC0 p m₀ M * √(mainCEps p m₀ M)) ≤ D₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    exact ((div_le_iff₀ (by positivity : 0 < mainC0 p m₀ M * √(mainCEps p m₀ M))).mp
      (hD.trans (hd_ge_D0.trans hd_le_d2))).trans_eq (mul_comm _ _)
  let Ω := Fin n → Fin p → ℝ
  let μ₁ : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  let P : Measure Ω := Measure.pi fun _ ↦ μ₁
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ WithLp.toLp 2 (ω i)
  obtain ⟨hindep, hZ, hbox_prob⟩ := exists_pi_product_stdGaussian p n
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let E_rect : Set Ω := {ω | ∀ i r, ω i r ∈ mainRectSets p m₀ M d i r}
  have hmeas_E : MeasurableSet E_rect := by
    have hset : E_rect = Set.pi Set.univ fun i ↦ Set.pi Set.univ fun r ↦
        mainRectSets p m₀ M d i r :=
      Set.ext fun _ ↦ ⟨fun h _ _ _ _ ↦ h _ _, fun h i r ↦ h i trivial r trivial⟩
    rw [hset]
    refine MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun r ↦ ?_
    rw [mainRectSets_apply]; split_ifs <;> exact measurableSet_Icc
  have hrect_lb : c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p) ≤ P.real E_rect := by
    have hprob := (mainRectSets_prob_ge hp64 hm4096 hM16 hCT1 hk4 hd_r0).2
    exact hprob.trans_eq (hbox_prob (mainRectSets p m₀ M d)).symm
  let Event₁ : Set Ω := {ω |
    IsLASDPFeasible n 2 (clusterLiftedMatrix (clusterFiber z)) ∧
    ∀ Zhat : Fin 2 → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n 2 Zhat →
      lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
          (clusterLiftedMatrix (clusterFiber z)) ≤
        lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
      Zhat = clusterLiftedMatrix (clusterFiber z) ∧
        ∑ k : Fin 2, Zhat k = liftedPartitionMatrix (clusterFiber z)}
  let Event₂ : Set Ω := {ω |
    ∃ Zhat : Fin 2 → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n 2 Zhat ∧
      (∀ Z' : Fin 2 → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n 2 Z' →
        lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Z' ≤
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat) ∧
      ∑ k : Fin 2, Zhat k = liftedPartitionMatrix (clusterFiber z)}
  have hsub₂ : Event₂ ⊆ E_rectᶜ := by
    intro ω hω hE
    obtain ⟨Zhat, hZhat, hmax, hsum⟩ := hω
    let ε := mainCEps p m₀ M * d⁻¹ ^ 4
    have hε_pos : 0 < ε := mul_pos hceps_pos hd_inv_pos
    have hd_inv_le1 : d⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
    have hε_le : ε ≤ (4 * (m₀ : ℝ))⁻¹ :=
      (mul_le_of_le_one_right hceps_pos.le hd_inv_le1).trans (min_le_left _ _)
    have hm4 : 4 ≤ m₀ := le_trans (by decide) hm4096
    have hPertFeas : IsLASDPFeasible (2 * m₀) 2 (mainPerturbZ m₀ ε) :=
      isLASDPFeasible_mainPerturbZ hm4 hε_pos hε_le
    obtain ⟨h01, h10, hstrict⟩ := mainRectEvent_objective_strict hp64 hm4096 hM16 hd1 hd_r0
      hd_m0 hd_big hd_dom ω hE
    dsimp only at h01 h10 hstrict
    have hle_pert := hmax (mainPerturbZ m₀ ε) hPertFeas
    have hsum' : Zhat 0 + Zhat 1 = liftedPartitionMatrix (clusterFiber (mainZ m₀)) := by
      rw [← Fin.sum_univ_two, hsum]
    let X_rect := gmmSample (mainZ m₀) ![0, d • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)]
      ![1, M • 1] (fun i (_ : Unit) ↦ WithLp.toLp 2 (ω i)) ()
    let A_rect := fun m ↦ laSimMatrix ((![1, M • 1] : Fin 2 → Matrix (Fin p) (Fin p) ℝ) m) X_rect
    have hle_star := @lasdpObjective_le_of_sum_eq_liftedPartitionMatrix m₀ (by omega : 2 ≤ m₀)
      A_rect Zhat hZhat hsum' h01 h10
    have hXeq : gmmSample z μ Sigma Z ω = X_rect := by
      funext i; simp only [gmmSample_apply, X_rect, z, μ, Sigma, Z, e₀]
    have hAeq : (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) = A_rect := by
      funext m; simp only [A_rect, hXeq, Sigma]
    rw [hAeq] at hle_pert
    linarith only [hle_pert, hle_star, hstrict]
  have hsub₁ : Event₁ ⊆ Event₂ := by
    intro ω ⟨hfeas, huniq⟩
    refine ⟨clusterLiftedMatrix (clusterFiber z), hfeas, fun Z' hZ' ↦ ?_,
      (liftedPartitionMatrix_def (clusterFiber z)).symm⟩
    by_contra! hgt
    have hsum_ne := (huniq Z' hZ' hgt.le).1
    have hstrict : lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Z' <
        lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Z' :=
      hsum_ne ▸ hgt
    exact lt_irrefl _ hstrict
  have htail_lt : C7 * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-delta) <
      c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p) := by
    have hnr_eq : (n : ℝ) ^ (-delta) = (Real.exp (delta * Real.log (n : ℝ)))⁻¹ := by
      rw [Real.rpow_def_of_pos hn_pos (-delta), ← Real.exp_neg]; congr 1; ring
    have hx_ge : (k : ℝ) * α ≤ delta * Real.log (n : ℝ) := by
      have hk_sq : (k : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith only [hk4_r]
      calc (k : ℝ) * α ≤ ((k : ℝ) - 1) ^ 2 * α := by gcongr
        _ = delta := by rfl
        _ ≤ delta * Real.log (n : ℝ) := le_mul_of_one_le_right hdelta_pos.le hlogn_ge
    let N := 8 * n * p + 1
    have hexp_ge : ((k : ℝ) * α) ^ N / (N.factorial : ℝ) ≤
        Real.exp (delta * Real.log (n : ℝ)) := by
      have hterm_le : (delta * Real.log (n : ℝ)) ^ N / (N.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (N + 1), (delta * Real.log (n : ℝ)) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i ↦ (delta * Real.log (n : ℝ)) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      have hsum_le : ∑ i ∈ Finset.range (N + 1),
          (delta * Real.log (n : ℝ)) ^ i / (i.factorial : ℝ) ≤
          Real.exp (delta * Real.log (n : ℝ)) :=
        Real.sum_le_exp_of_nonneg (by positivity) (N + 1)
      have hpow_le : ((k : ℝ) * α) ^ N / (N.factorial : ℝ) ≤
          (delta * Real.log (n : ℝ)) ^ N / (N.factorial : ℝ) := by gcongr
      exact hpow_le.trans (hterm_le.trans hsum_le)
    have hnr_le : (n : ℝ) ^ (-delta) ≤
        (N.factorial : ℝ) / ((k : ℝ) ^ N * α ^ N) := by
      rw [hnr_eq, ← mul_pow, ← inv_div]
      exact inv_anti₀ (by positivity) hexp_ge
    have hmain_pos : 0 < c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p) := by positivity
    have hk_tail' : tailRatio * (k : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hk_pos]; exact hk_tail
    calc C7 * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-delta)
        = (8 * C7) * (n : ℝ) ^ (-delta) := by ring
      _ ≤ (8 * C7) * ((N.factorial : ℝ) / ((k : ℝ) ^ N * α ^ N)) := by gcongr
      _ = (tailRatio * (k : ℝ)⁻¹) * (c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p)) := by
          dsimp [tailRatio, N]
          rw [pow_succ', inv_pow]
          field_simp [hc_coord_pos.ne', hα_pos.ne', hk_pos.ne']
      _ < 1 * (c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p)) :=
          mul_lt_mul_of_pos_right hk_tail' hmain_pos
      _ = c_coord ^ (n * p) * (k : ℝ)⁻¹ ^ (8 * n * p) := one_mul _
  have hEv₂_lt : P.real Event₂ < 1 - C7 * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
    have h1 : P.real Event₂ ≤ P.real E_rectᶜ := measureReal_mono hsub₂ (measure_ne_top P _)
    rw [probReal_compl_eq_one_sub hmeas_E] at h1
    linarith only [h1, hrect_lb, htail_lt]
  have hEv₁_lt : P.real Event₁ < 1 - C7 * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-delta) :=
    (measureReal_mono hsub₁ (measure_ne_top P _)).trans_lt hEv₂_lt
  exact ⟨Ω, inferInstance, P, p, n, 2, z, μ, Sigma, Z, delta, beta, eta, hindep, hZ,
    hp_pos, hn_ge, le_rfl, hSigma_posDef, hdelta_pos, hbeta_pos, hbeta_lt, by norm_num [eta],
    by norm_num [eta], hH1, hH2, hH3, hH4, hH5_raw,
    by simpa only [Nat.cast_ofNat] using hEv₁_lt,
    by simpa only [Nat.cast_ofNat] using hEv₂_lt⟩

/-- **Unbounded-`δ` counterexample for literal `thm:main_thm` (`MAIN.tex` lines 574–592)**:
for every positive constants `C₁, C₂, C₃, C₄, C₅, C₆, C₇` with `C₃ < 1`, there exist `(Ω, P)`,
dimensions `(p, n, K = 2)`, balanced partition `z`, centroids `μ`, heterogeneous covariances
`Σ = ![1, M • 1]`, independent standard Gaussian `Z`, and `(δ, β, η)` satisfying every literal
hypothesis `(H1)–(H5)` of `thm:main_thm` (`MAIN.tex` lines 576–590), yet both the unique-maximizer
event of `thm_main_thm` and the weaker global-maximizer sum-recovery event
`∑ k, Zhat k = liftedPartitionMatrix (clusterFiber z)` occur with probability strictly less than
`1 - C₇ K³ n^{-δ}`. -/
theorem errata_thm_main_thm_unbounded_delta_counterexample
    (C1 C2 C3 C4 C5 C6 C7 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3) (hC3_lt : C3 < 1)
    (hC4 : 0 < C4) (hC5 : 0 < C5) (hC6 : 0 < C6) (hC7 : 0 < C7) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p n K : ℕ)
      (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta beta eta : ℝ),
      iIndepFun Z P ∧
      (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ m : Fin K, (Sigma m).PosDef) ∧
      0 < delta ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      max ((1 - beta) ^ 2 / beta ^ 2)
          ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
            (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
          (C1 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n ∧
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) * (C2 * √(covRatioOpNorm Sigma) / (K : ℝ)) ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) (minClusterSize z) C4 +
          snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
            (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma ∧
      (∀ k l : Fin K, k ≠ l →
        C3 * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      P.real {ω |
        IsLASDPFeasible n K (clusterLiftedMatrix (clusterFiber z)) ∧
        ∀ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat →
          lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
              (clusterLiftedMatrix (clusterFiber z)) ≤
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat →
          Zhat = clusterLiftedMatrix (clusterFiber z) ∧
            ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} <
        1 - C7 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ∧
      P.real {ω |
        ∃ Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Zhat ∧
          (∀ Z' : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z' →
            lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Z' ≤
              lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat) ∧
          ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z)} <
        1 - C7 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  obtain ⟨hp64, hm4096, hM16, hlogn_ge, _, hH5_raw⟩ := main_ex_h5_and_logn hC3 hC3_lt
  obtain ⟨_, _, hD0_sq, hsnr_k⟩ := main_ex_snr_bound hp64 hm4096 hM16 hC2 hC4 hC5 hC6
  exact main_ex_witness_of_bounds hp64 hm4096 hM16 hC1 hC2 hC7 hlogn_ge hH5_raw hD0_sq hsnr_k

end UnboundedDeltaMainCounterexample

end Papers.arxiv_2209_15097

end
