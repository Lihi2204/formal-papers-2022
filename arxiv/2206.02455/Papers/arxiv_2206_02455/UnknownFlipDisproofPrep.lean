module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.UnknownFlipAlgorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Disproof Scales, Non-Vacuity, and One-Dimensional Toolkit for Theorem 6 Disproofs

Auxiliary scale constructions, standing-hypothesis non-vacuity
(`thm6_standing_hypotheses_nonempty`), and one-dimensional Gaussian, fourth-moment, Markov
sign-pair, and slice-probability tools supporting the high-flip corollary and Case-2 disproofs of
Theorem `\ref{thm: Estimation error for algorithm}` in `UnknownFlipDisproof.lean` for
`arXiv:2206.02455`:

1. **Disproof scale parameters & non-vacuity**: `disproof_scale_exists`,
   `disproof_scale_derived`, `disproof_scale_param_bounds`, `thm6_standing_hypotheses_nonempty`.
2. **One-dimensional Gaussian and Markov pair toolkit**: `unitVec1`, `stdGaussPi`, `oneDimYB`,
   `oneDimYA`, `oneDimCross`, `signPairAvg`, `maxEigenval_one_eq`,
   `oneDim_empBlockCov_one_zero_zero`, `oneDim_flipEstimator_sub`.
3. **Shared stage helpers**: `oneDim_thm6LowDimRate_claim_le`, `oneDim_stepB_Gs_prob`,
   `oneDim_stepB_slice_prob`, `θAfn1`, `measurable_θAfn1`, `δBfn1`, `measurable_δBfn1`,
   `δBfn1_neg`, `oneDim_stepA_thr_lt`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section `\ref{sec:Mean-estimation-under}`,
    Algorithm `\ref{alg:Mean estimation with unknown delta}`,
    Theorem `\ref{thm: Estimation error for algorithm}`, Eqs. (12)--(13).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2206_02455

/-! ### 1. Disproof Scale Construction and Standing-Hypothesis Non-Vacuity -/

section ScalesAndNonVacuity

private lemma rpow_quarter_eq_of_eq_pow4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = b ^ 4) :
    a ^ ((1 : ℝ) / 4) = b := by
  refine (pow_left_inj₀ (Real.rpow_nonneg ha _) hb (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num [h]

/-- Existence of arbitrarily large even scale parameters `(R, n, δ)` with `n = R^16` and
`δ = R⁻²` satisfying all dimension, flip, and low-dimensional regime conditions of Theorem 6. -/
lemma disproof_scale_exists (M0 lamθ lamδ : ℝ) (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) :
    ∃ (R n : ℕ) (δ : ℝ),
      4096 ≤ R ∧ Even R ∧ M0 ≤ (R : ℝ) ∧ 65536 * lamδ ^ 2 * lamθ ^ 2 ≤ (R : ℝ) ∧
      n = R ^ 16 ∧ 32 ≤ n ∧ Even n ∧
      1 / (n : ℝ) ≤ δ ∧ δ ≤ 1 / 2 ∧ δ = ((R : ℝ) ^ 2)⁻¹ ∧
      Real.log n ≤ 32 * Real.sqrt R ∧
      (1 : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 ∧
      (1 : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * (n : ℝ) := by
  let K : ℕ := Nat.ceil (max 2048 (max M0 (65536 * lamδ ^ 2 * lamθ ^ 2)))
  let R : ℕ := 2 * K; let n : ℕ := R ^ 16; let δ : ℝ := ((R : ℝ) ^ 2)⁻¹
  have hK_le := Nat.le_ceil (max 2048 (max M0 (65536 * lamδ ^ 2 * lamθ ^ 2)))
  have hR_4096 : 4096 ≤ R := by
    have : 2048 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK_le
    dsimp [R]; omega
  have hR_even : Even R := ⟨K, by dsimp [R]; omega⟩
  have hK_R : (K : ℝ) ≤ (R : ℝ) := by dsimp [R]; push_cast; linarith
  have hM0_R : M0 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hK_le.trans hK_R)
  have hlam_R : 65536 * lamδ ^ 2 * lamθ ^ 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hK_le.trans hK_R)
  have hR_pos : (0 : ℝ) < R := by positivity
  have hn_32 : 32 ≤ n := le_trans (by omega) (Nat.le_self_pow (by omega) R)
  have hn_even : Even n := by
    rcases hR_even with ⟨k, hk⟩
    exact ⟨k * R ^ 15, by dsimp [n]; rw [show R ^ 16 = R * R ^ 15 by ring, hk]; ring⟩
  have hn_real : (n : ℝ) = (R : ℝ) ^ 16 := by dsimp [n]; push_cast; ring
  have hδ_low : 1 / (n : ℝ) ≤ δ := by
    rw [hn_real, one_div]; exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ R)) (by omega))
  have hR4096 : (4096 : ℝ) ≤ R := by exact_mod_cast hR_4096
  have hδ1 : δ ≤ 1 / 2 :=
    (one_div (2 : ℝ)).symm ▸ inv_anti₀ (by norm_num) (by nlinarith only [hR4096])
  have hlog_ge : 1 ≤ Real.log n := one_le_log_of_three_le (by omega)
  have hlog_le : Real.log n ≤ 32 * Real.sqrt R := by
    calc Real.log n = (16 : ℕ) * Real.log R := by rw [hn_real, Real.log_pow]
      _ = 16 * Real.log (Real.sqrt R ^ 2) := by rw [Real.sq_sqrt hR_pos.le]; norm_num
      _ = 32 * Real.log (Real.sqrt R) := by rw [Real.log_pow _ 2]; ring
      _ ≤ 32 * Real.sqrt R := by
          linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR_pos)]
  have hlog_sq : Real.log n ^ 2 ≤ 1024 * (R : ℝ) :=
    (pow_le_pow_left₀ (by linarith only [hlog_ge]) hlog_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hR_pos.le]; norm_num)
  have hquad_lt : 64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2 < δ ^ 4 * (n : ℝ) := by
    have hδn : δ ^ 4 * (n : ℝ) = (R : ℝ) ^ 8 := by
      dsimp [δ]; rw [hn_real]; field_simp [hR_pos.ne']
    have hLHS : 64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2 ≤ (R : ℝ) ^ 2 := by
      calc 64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2
          ≤ 64 * lamδ ^ 2 * lamθ ^ 2 * (1024 * R) :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = (65536 * lamδ ^ 2 * lamθ ^ 2) * R := by ring
        _ ≤ R * R := mul_le_mul_of_nonneg_right hlam_R hR_pos.le
        _ = R ^ 2 := by ring
    exact hLHS.trans_lt ((pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < R))
      (by omega : 2 < 8)).trans_eq hδn.symm)
  have hlow_dim :
      (1 : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hquad_lt.le
  have hdim : (1 : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    refine max_le ?_ (by exact_mod_cast (by omega : 16 ≤ n))
    have h1 : 4 * lamθ ^ 2 * Real.log n ^ 2 ≤ 64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith only [hlamδ]) (sq_nonneg lamθ)) (sq_nonneg _)
    exact h1.trans (hquad_lt.le.trans (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (by linarith only [hδ1]))))
  exact ⟨R, n, δ, hR_4096, hR_even, hM0_R, hlam_R, rfl, hn_32, hn_even, hδ_low, hδ1, rfl,
    hlog_le, hdim, hlow_dim⟩

/-- Derived algebraic and asymptotic scale bounds for `n = R^16`, `δ = R⁻²`, `u = R⁻¹`. -/
lemma disproof_scale_derived {R n : ℕ} {δ : ℝ} (hR : 4096 ≤ R) (hR_even : Even R)
    (hn_eq : n = R ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹) :
    let u : ℝ := (R : ℝ)⁻¹
    0 < u ∧ u ≤ 1 / 4096 ∧ (R : ℝ) * u = 1 ∧ (R : ℝ) ^ 2 * u ^ 2 = 1 ∧ δ = u ^ 2 ∧
      Real.sqrt R ≤ R ∧ Real.sqrt R * u ≤ 1 / 64 ∧ 2 * (n / 2) = n ∧ 6 ≤ n / 2 ∧
      2 * ((n / 2 : ℕ) : ℝ) = (R : ℝ) ^ 16 ∧
      (7 / 5 : ℝ) * u ^ 8 ≤ (Real.sqrt (n / 2 : ℕ))⁻¹ ∧
      (Real.sqrt (n / 2 : ℕ))⁻¹ ≤ (3 / 2 : ℝ) * u ^ 8 ∧
      ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) = u ^ 4 ∧
      ((1 : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) = u ^ 3 ∧
      Real.sqrt (1 / (n : ℝ)) = u ^ 8 ∧ Real.sqrt (δ * 1 / n) = u ^ 9 ∧ 1 ≤ Real.log n := by
  intro u
  have hR_pos : (0 : ℝ) < R := by positivity
  have hR4096 : (4096 : ℝ) ≤ R := by exact_mod_cast hR
  have hn_real : (n : ℝ) = (R : ℝ) ^ 16 := by rw [hn_eq]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hu_le : u ≤ 1 / 4096 := (one_div (4096 : ℝ)).symm ▸ inv_anti₀ (by norm_num) hR4096
  have hRu : (R : ℝ) * u = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hRu2 : (R : ℝ) ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hRu, one_pow]
  have hδu : δ = u ^ 2 := by rw [hδ_eq]; dsimp [u]; ring
  have hsqrt_64 : (64 : ℝ) ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by linarith only [hR4096])
  have hsqrt_le : Real.sqrt R ≤ R := Real.sqrt_le_iff.mpr ⟨hR_pos.le, by nlinarith only [hR4096]⟩
  have hsqrtR_u : Real.sqrt R * u ≤ 1 / 64 := by
    calc Real.sqrt R * u = (Real.sqrt R ^ 2 * u) / Real.sqrt R := by
          rw [sq, mul_assoc, mul_div_cancel_left₀ _ (by linarith only [hsqrt_64])]
      _ = 1 / Real.sqrt R := by rw [Real.sq_sqrt hR_pos.le, hRu]
      _ ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hsqrt_64
  have hn_dvd : 2 ∣ n := by
    rcases hR_even with ⟨k, hk⟩
    exact ⟨k * R ^ 15, by rw [hn_eq, show R ^ 16 = R * R ^ 15 by ring, hk]; ring⟩
  have h2m : 2 * (n / 2) = n := Nat.mul_div_cancel' hn_dvd
  have hm6 : 6 ≤ n / 2 := by
    have : 12 ≤ n := le_trans (by omega) (hn_eq ▸ Nat.le_self_pow (by omega) R)
    omega
  have h2m_real : 2 * ((n / 2 : ℕ) : ℝ) = (R : ℝ) ^ 16 := by
    have : ((2 * (n / 2) : ℕ) : ℝ) = (R : ℝ) ^ 16 := by rw [h2m]; exact hn_real
    push_cast at this; exact this
  have hm_inv_sq : (Real.sqrt (n / 2 : ℕ))⁻¹ ^ 2 = 2 * (u ^ 8) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      show ((n / 2 : ℕ) : ℝ) = (R : ℝ) ^ 16 / 2 by linarith only [h2m_real]]
    dsimp [u]; field_simp [hR_pos.ne']
  have hm_lo : (7 / 5 : ℝ) * u ^ 8 ≤ (Real.sqrt (n / 2 : ℕ))⁻¹ :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
      (by rw [hm_inv_sq, mul_pow]; nlinarith only [pow_nonneg hu0.le 16])
  have hm_hi : (Real.sqrt (n / 2 : ℕ))⁻¹ ≤ (3 / 2 : ℝ) * u ^ 8 :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
      (by rw [hm_inv_sq, mul_pow]; nlinarith only [pow_nonneg hu0.le 16])
  have hq4 : ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) = u ^ 4 :=
    rpow_quarter_eq_of_eq_pow4 (by positivity) (by positivity) (by rw [hn_real]; dsimp [u]; ring)
  have hq3 : ((1 : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) = u ^ 3 :=
    rpow_quarter_eq_of_eq_pow4 (by positivity) (by positivity)
      (by rw [hn_real, hδu]; dsimp [u]; field_simp [hR_pos.ne'])
  have hs8 : Real.sqrt (1 / (n : ℝ)) = u ^ 8 := by
    rw [show (1 : ℝ) / n = (u ^ 8) ^ 2 from by rw [hn_real]; dsimp [u]; ring,
      Real.sqrt_sq (by positivity)]
  have hs9 : Real.sqrt (δ * 1 / n) = u ^ 9 := by
    rw [show δ * 1 / n = (u ^ 9) ^ 2 from by rw [hn_real, hδu]; dsimp [u]; ring,
      Real.sqrt_sq (by positivity)]
  have hlog_ge : 1 ≤ Real.log n := by
    have hn3 : 3 ≤ n := le_trans (by omega) (hn_eq ▸ Nat.le_self_pow (by omega) R)
    exact one_le_log_of_three_le hn3
  exact ⟨hu0, hu_le, hRu, hRu2, hδu, hsqrt_le, hsqrtR_u, h2m, hm6, h2m_real, hm_lo, hm_hi, hq4,
    hq3, hs8, hs9, hlog_ge⟩

/-- Tuning-parameter and claimed-constant bounds derived from `R` at scale `n = R^16`. -/
lemma disproof_scale_param_bounds {R n : ℕ} {lamθ lamδ c₁ Cp : ℝ} (hR : 4096 ≤ R)
    (hn_eq : n = R ^ 16) (hlog_ge : 1 ≤ Real.log n) (hlog_le : Real.log n ≤ 32 * Real.sqrt R)
    (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hlamR : 65536 * lamδ ^ 2 * lamθ ^ 2 ≤ (R : ℝ))
    (hCpR : 320 * Cp ≤ (R : ℝ)) (hc₁R : 1000000 * c₁ ^ 2 ≤ (R : ℝ)) :
    lamθ * Real.log n ≤ (1 / 8 : ℝ) * R ∧ 8 ≤ 8 * lamδ * lamθ * Real.log n ∧
      8 * lamδ * lamθ * Real.log n ≤ R ∧ c₁ * Real.log n ≤ (1 / 30 : ℝ) * R ∧
      Cp / (n : ℝ) ≤ 1 / 320 := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by rw [hn_eq]; exact Nat.one_le_pow _ _ (by omega)
    positivity
  have h256 : 256 * (lamδ * lamθ) ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le (by linarith only [hlamR,
      show (256 * (lamδ * lamθ)) ^ 2 = 65536 * lamδ ^ 2 * lamθ ^ 2 by ring])
  have hlamθ_log : lamθ * Real.log n ≤ (1 / 8 : ℝ) * R := by
    have h1 : lamθ ≤ Real.sqrt R / 256 := by nlinarith only [h256, hlamθ, hlamδ]
    calc lamθ * Real.log n ≤ (Real.sqrt R / 256) * (32 * Real.sqrt R) :=
          mul_le_mul h1 hlog_le (by linarith only [hlog_ge]) (by positivity)
      _ = (1 / 8 : ℝ) * R := by
          rw [show (Real.sqrt R / 256) * (32 * Real.sqrt R) = (1 / 8 : ℝ) * Real.sqrt R ^ 2
            by ring, Real.sq_sqrt hR_pos.le]
  have hK_lo : 8 ≤ 8 * lamδ * lamθ * Real.log n := by
    have h1 : 1 ≤ lamδ * lamθ := one_le_mul_of_one_le_of_one_le hlamδ hlamθ
    nlinarith only [h1, hlog_ge]
  have hK_hi : 8 * lamδ * lamθ * Real.log n ≤ R := by
    calc 8 * lamδ * lamθ * Real.log n ≤ 8 * (Real.sqrt R / 256) * (32 * Real.sqrt R) :=
          mul_le_mul (by linarith only [h256]) hlog_le (by linarith only [hlog_ge]) (by positivity)
      _ = R := by
          rw [show 8 * (Real.sqrt R / 256) * (32 * Real.sqrt R) = Real.sqrt R ^ 2 by ring,
            Real.sq_sqrt hR_pos.le]
  have h1 : 1000 * c₁ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le
    (by linarith only [hc₁R, show (1000 * c₁) ^ 2 = 1000000 * c₁ ^ 2 by ring])
  have hc1_log : c₁ * Real.log n ≤ (1 / 30 : ℝ) * R := by
    calc c₁ * Real.log n ≤ (Real.sqrt R / 1000) * (32 * Real.sqrt R) :=
          mul_le_mul (by linarith only [h1]) hlog_le (by linarith only [hlog_ge]) (by positivity)
      _ ≤ (1 / 30 : ℝ) * R := by
          rw [show (Real.sqrt R / 1000) * (32 * Real.sqrt R) =
            (32 / 1000 : ℝ) * Real.sqrt R ^ 2 by ring, Real.sq_sqrt hR_pos.le]
          linarith only [hR_pos]
  have hCp_n : Cp / (n : ℝ) ≤ 1 / 320 := by
    have hRn : (R : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by rw [hn_eq]; exact Nat.le_self_pow (by omega) R : R ≤ n)
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [hCpR, hRn]
  exact ⟨hlamθ_log, hK_lo, hK_hi, hc1_log, hCp_n⟩

/-- All standing hypotheses of Theorem 6 (including the low-dimensional regime `d ≤ ... * δ^4 * n`
and `‖θ‖ = √δ`) are jointly satisfiable on genuine `d = 1` models for any `lamθ, lamδ ≥ 1`. -/
theorem thm6_standing_hypotheses_nonempty {lamθ lamδ : ℝ}
    (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) :
    ∃ (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      32 ≤ n ∧ 1 ≤ d ∧ Even n ∧
      (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16 ∧
      1 / (n : ℝ) ≤ δ ∧ δ ≤ 1 / 2 ∧
      (d : ℝ) ≤ 1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2) * δ ^ 4 * n ∧
      ‖θ‖ = Real.sqrt δ := by
  obtain ⟨R, n, δ, hR, _, _, _, hn_eq, hn32, hn_even, hδ_low, hδ1, hδ_eq, _, hdim, hlow⟩ :=
    disproof_scale_exists 0 lamθ lamδ hlamθ hlamδ
  have hR_pos : (0 : ℝ) < R := by positivity
  let θ : EuclideanSpace ℝ (Fin 1) := (R : ℝ)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)
  have hθ_norm : ‖θ‖ = Real.sqrt δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ), norm_one, mul_one,
      hδ_eq, Real.sqrt_inv, Real.sqrt_sq hR_pos.le]
  exact ⟨n, 1, δ, θ, hn32, le_rfl, hn_even, by simpa using hdim, hδ_low, hδ1,
    by simpa using hlow, hθ_norm⟩

end ScalesAndNonVacuity

/-! ### 2. One-Dimensional Gaussian, Fourth-Moment, and Markov Pair Toolkit -/

section OneDimToolkit

open TauCeti.Probability

/-- One-dimensional signal vector `r • e₀` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitVec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  r • EuclideanSpace.single 0 (1 : ℝ)

lemma unitVec1_def (r : ℝ) : unitVec1 r = r • EuclideanSpace.single 0 (1 : ℝ) := by rfl

lemma norm_unitVec1 {r : ℝ} (hr : 0 ≤ r) : ‖unitVec1 r‖ = r := by
  rw [unitVec1_def, norm_smul, Real.norm_of_nonneg hr,
    PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ), norm_one, mul_one]

/-- Product measure of `N` independent standard normal random variables. -/
noncomputable def stdGaussPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

lemma stdGaussPi_def (N : ℕ) : stdGaussPi N = Measure.pi fun _ ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussPi (N : ℕ) : IsProbabilityMeasure (stdGaussPi N) := by
  rw [stdGaussPi_def]; infer_instance

private lemma iIndepFun_stdGaussPi (N : ℕ) :
    iIndepFun (fun (j : Fin N) (w : Fin N → ℝ) ↦ w j) (stdGaussPi N) := by
  rw [stdGaussPi_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma mp_eval_stdGaussPi {N : ℕ} (j : Fin N) :
    MeasurePreserving (fun w : Fin N → ℝ ↦ w j) (stdGaussPi N) (gaussianReal 0 1) := by
  rw [stdGaussPi_def]; exact measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j

private lemma integrable_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ :=
  (hf.integrable_comp hg.aestronglyMeasurable).mpr hg

private lemma integral_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  simpa [hf.map_eq] using (integral_map (μ := μ) (φ := f) hf.measurable.aemeasurable
    (hf.map_eq.symm ▸ hg)).symm

private lemma integral_poly8_stdGaussPi {N : ℕ} (j : Fin N) (c8 c6 c4 c2 c0 : ℝ) :
    Integrable (fun w : Fin N → ℝ ↦
        c8 * w j ^ 8 + c6 * w j ^ 6 + c4 * w j ^ 4 + c2 * w j ^ 2 + c0) (stdGaussPi N) ∧
      ∫ w : Fin N → ℝ, c8 * w j ^ 8 + c6 * w j ^ 6 + c4 * w j ^ 4 + c2 * w j ^ 2 + c0
          ∂stdGaussPi N = 105 * c8 + 15 * c6 + 3 * c4 + c2 + c0 := by
  have ip := TauCeti.integrable_pow_gaussianReal 0 1
  have hm := integral_sub_pow_two_mul_gaussianReal 0 1
  have hi (k : ℕ) (c : ℝ) : Integrable (fun x : ℝ ↦ c * x ^ k) (gaussianReal 0 1) :=
    (ip k).const_mul c
  have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hm 1
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by simpa using hm 2
  have h6 : ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
    have h := hm 3; norm_num [Nat.doubleFactorial] at h; simpa using h
  have h8 : ∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1 = 105 := by
    have h := hm 4; norm_num [Nat.doubleFactorial] at h; simpa using h
  have ha1 : Integrable (fun x : ℝ ↦ c8 * x ^ 8 + c6 * x ^ 6) (gaussianReal 0 1) :=
    (hi 8 c8).add (hi 6 c6)
  have ha2 : Integrable (fun x : ℝ ↦ c8 * x ^ 8 + c6 * x ^ 6 + c4 * x ^ 4) (gaussianReal 0 1) :=
    ha1.add (hi 4 c4)
  have ha3 : Integrable (fun x : ℝ ↦ c8 * x ^ 8 + c6 * x ^ 6 + c4 * x ^ 4 + c2 * x ^ 2)
      (gaussianReal 0 1) := ha2.add (hi 2 c2)
  have hg_int : Integrable (fun x : ℝ ↦ c8 * x ^ 8 + c6 * x ^ 6 + c4 * x ^ 4 + c2 * x ^ 2 + c0)
      (gaussianReal 0 1) := ha3.add (integrable_const c0)
  have hg_val : ∫ x : ℝ, c8 * x ^ 8 + c6 * x ^ 6 + c4 * x ^ 4 + c2 * x ^ 2 + c0
      ∂gaussianReal 0 1 = 105 * c8 + 15 * c6 + 3 * c4 + c2 + c0 := by
    rw [integral_add ha3 (integrable_const c0), integral_add ha2 (hi 2 c2),
      integral_add ha1 (hi 4 c4), integral_add (hi 8 c8) (hi 6 c6)]
    simp only [integral_const_mul, h8, h6, h4, h2, integral_const, probReal_univ, smul_eq_mul,
      one_mul]; ring
  exact ⟨integrable_of_mp (mp_eval_stdGaussPi j) hg_int,
    (integral_of_mp (mp_eval_stdGaussPi j) hg_int.aestronglyMeasurable).trans hg_val⟩

private lemma integral_stdGaussPi_mul_pow {N : ℕ} {a b : Fin N} (hab : a ≠ b) (p : ℕ) :
    Integrable (fun w : Fin N → ℝ ↦ (w a * w b) ^ p) (stdGaussPi N) ∧
    ∫ w : Fin N → ℝ, (w a * w b) ^ p ∂stdGaussPi N =
      (∫ x : ℝ, x ^ p ∂gaussianReal 0 1) ^ 2 := by
  have hind := ((iIndepFun_stdGaussPi N).indepFun hab).comp
    (continuous_pow p).measurable (continuous_pow p).measurable
  have hint (j : Fin N) :=
    integrable_of_mp (mp_eval_stdGaussPi j) (TauCeti.integrable_pow_gaussianReal 0 1 p)
  rw [show (fun w : Fin N → ℝ ↦ (w a * w b) ^ p) =
      fun w ↦ (fun x : ℝ ↦ x ^ p) (w a) * (fun x : ℝ ↦ x ^ p) (w b) from by ext w; ring]
  refine ⟨IndepFun.integrable_mul hind (hint a) (hint b), ?_⟩
  have hm := IndepFun.integral_fun_mul_eq_mul_integral hind (hint a).aestronglyMeasurable
    (hint b).aestronglyMeasurable
  dsimp only [Function.comp_def] at hm
  have hpow : AEStronglyMeasurable (fun x : ℝ ↦ x ^ p) (gaussianReal 0 1) :=
    (continuous_pow p : Continuous (fun x : ℝ ↦ x ^ p)).measurable.aestronglyMeasurable
  rw [hm, integral_of_mp (mp_eval_stdGaussPi a) hpow, integral_of_mp (mp_eval_stdGaussPi b) hpow,
    sq]

private lemma stdGaussPi_scaledSum_moments {N m : ℕ} (hm : 1 ≤ m) {S : Fin m → Set (Fin N)}
    (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) {f : Fin m → (Fin N → ℝ) → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_block : ∀ i, @Measurable _ ℝ
      (blockSigma (fun (j : Fin N) (w : Fin N → ℝ) ↦ w j) (S i)) _ (f i))
    (hf_int4 : ∀ i, Integrable (fun w ↦ f i w ^ 4) (stdGaussPi N))
    (hf_mean : ∀ i, ∫ w, f i w ∂stdGaussPi N = 0) {v2 v4 : ℝ}
    (hf_sq : ∀ i, ∫ w, f i w ^ 2 ∂stdGaussPi N = v2)
    (hf_four : ∀ i, ∫ w, f i w ^ 4 ∂stdGaussPi N = v4) :
    ∫ w, ((Real.sqrt m)⁻¹ * ∑ i : Fin m, f i w) ^ 2 ∂stdGaussPi N = v2 ∧
      MemLp (fun w ↦ (Real.sqrt m)⁻¹ * ∑ i : Fin m, f i w) 4 (stdGaussPi N) ∧
      ∫ w, ((Real.sqrt m)⁻¹ * ∑ i : Fin m, f i w) ^ 4 ∂stdGaussPi N ≤ v4 / m + 3 * v2 ^ 2 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have ⟨hsum_sq, _, hsum_mem4, hsum_four⟩ := integral_sum_pow_four_le_of_disjointBlocks (f := f)
    (iIndepFun_stdGaussPi N) (fun j ↦ measurable_pi_apply j) hS hf_meas hf_block hf_int4 hf_mean
    Finset.univ
  refine ⟨?_, hsum_mem4.const_mul _, ?_⟩
  · rw [show (fun w ↦ ((Real.sqrt m)⁻¹ * ∑ i : Fin m, f i w) ^ 2) =
        fun w ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, f i w) ^ 2 from by
        ext w; rw [mul_pow, inv_pow, Real.sq_sqrt hm0.le],
      integral_const_mul, hsum_sq]
    simp only [hf_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
  · rw [show (fun w ↦ ((Real.sqrt m)⁻¹ * ∑ i : Fin m, f i w) ^ 4) =
        fun w ↦ ((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, f i w) ^ 4 from by
        ext w; rw [mul_pow, inv_pow,
        show (Real.sqrt m) ^ 4 = ((Real.sqrt m) ^ 2) ^ 2 by ring, Real.sq_sqrt hm0.le],
      integral_const_mul]
    have h4eq : ∑ i : Fin m, ∫ w, f i w ^ 4 ∂stdGaussPi N +
        3 * (∑ i : Fin m, ∫ w, f i w ^ 2 ∂stdGaussPi N) ^ 2 =
        (m : ℝ) * v4 + 3 * (m : ℝ) ^ 2 * v2 ^ 2 := by
      simp [hf_four, hf_sq]; ring
    exact (mul_le_mul_of_nonneg_left (hsum_four.trans_eq h4eq)
      (by positivity)).trans_eq (by field_simp [hm0.ne'])

/-- Normalized adjacent-pair Gaussian noise quadratic `m^(-1/2) ∑ w_{2i+1} w_{2i}`. -/
noncomputable def oneDimYB (m : ℕ) (w : Fin (2 * m) → ℝ) : ℝ :=
  (Real.sqrt m)⁻¹ * ∑ i : Fin m, w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩

lemma oneDimYB_def (m : ℕ) (w : Fin (2 * m) → ℝ) :
    oneDimYB m w =
      (Real.sqrt m)⁻¹ *
        ∑ i : Fin m, w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩ := by rfl

lemma measurable_oneDimYB (m : ℕ) : Measurable (oneDimYB m) := by
  rw [show oneDimYB m = fun w : Fin (2 * m) → ℝ ↦ (Real.sqrt m)⁻¹ *
      ∑ i : Fin m, w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩ from
    funext (oneDimYB_def m)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop)

private lemma oneDimYB_moments {m : ℕ} (hm : 1 ≤ m) :
    ∫ w, oneDimYB m w ^ 2 ∂stdGaussPi (2 * m) = 1 ∧
      MemLp (oneDimYB m) 4 (stdGaussPi (2 * m)) ∧
      ∫ w, oneDimYB m w ^ 4 ∂stdGaussPi (2 * m) ≤ 9 / (m : ℝ) + 3 := by
  let S : Fin m → Set (Fin (2 * m)) := fun i ↦ {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
  have hS : Pairwise (fun a b ↦ Disjoint (S a) (S b)) := fun a b hab ↦
    Set.disjoint_iff.mpr fun x ⟨hxa, hxb⟩ ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxa hxb
      rcases hxa with rfl | rfl <;> rcases hxb with h | h <;>
        have hval := congrArg Fin.val h <;> simp at hval <;> omega
  let Z : Fin (2 * m) → (Fin (2 * m) → ℝ) → ℝ := fun j w ↦ w j
  have hblk (i : Fin m) : @Measurable _ ℝ (blockSigma Z (S i)) _
      (fun w ↦ w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩) :=
    (measurable_blockSigma_of_mem (Z := Z) (i := ⟨2 * i.val + 1, by omega⟩)
      (Set.mem_insert_of_mem _ rfl)).mul (measurable_blockSigma_of_mem
        (Z := Z) (i := ⟨2 * i.val, by omega⟩) (Set.mem_insert _ _))
  have hne (i : Fin m) : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.val, by omega⟩ :=
    fun h ↦ by have hval := congrArg Fin.val h; simp at hval
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  simp_rw [oneDimYB_def]
  have ⟨hsq, hm4, h4le⟩ := stdGaussPi_scaledSum_moments hm hS
    (f := fun i (w : Fin (2 * m) → ℝ) ↦ w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩)
    (fun i ↦ (by fun_prop : Measurable (fun w : Fin (2 * m) → ℝ ↦
      w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩))) hblk
    (fun i ↦ (integral_stdGaussPi_mul_pow (hne i) 4).1)
    (fun i ↦ by simpa [integral_id_gaussianReal] using (integral_stdGaussPi_mul_pow (hne i) 1).2)
    (v2 := 1) (v4 := 9)
    (fun i ↦ by simpa [integral_sq_gaussianReal] using (integral_stdGaussPi_mul_pow (hne i) 2).2)
    (fun i ↦ by
      simpa [h4, show (3 : ℝ) ^ 2 = 9 by norm_num] using
        (integral_stdGaussPi_mul_pow (hne i) 4).2)
  exact ⟨hsq, hm4, h4le.trans_eq (by ring)⟩

/-- Signed Paley--Zygmund band probability lower bound for `oneDimYB`. -/
lemma oneDim_Y_B_lower_tail {m : ℕ} (hm : 6 ≤ m) :
    (31 / 512 : ℝ) ≤ (stdGaussPi (2 * m)).real {w | 1 / 2 ≤ oneDimYB m w ∧ oneDimYB m w ≤ 16} ∧
      (31 / 512 : ℝ) ≤
        (stdGaussPi (2 * m)).real {w | 1 / 2 ≤ -oneDimYB m w ∧ -oneDimYB m w ≤ 16} := by
  let μ := stdGaussPi (2 * m)
  have ⟨hsq, hmem4, h4⟩ := oneDimYB_moments (by omega : 1 ≤ m)
  have h4' : ∫ w, oneDimYB m w ^ 4 ∂μ ≤ 9 / 2 := h4.trans (by
    have : (6 : ℝ) ≤ m := by exact_mod_cast hm
    calc 9 / (m : ℝ) + 3 ≤ 9 / 6 + 3 := by gcongr
      _ = 9 / 2 := by norm_num)
  have hband : (31 / 256 : ℝ) ≤ μ.real {w | 1 / 2 ≤ |oneDimYB m w| ∧ |oneDimYB m w| ≤ 16} := by
    linarith only [sq_tail_band_prob_ge (measurable_oneDimYB m) hmem4 hsq h4' (by norm_num)
      (θ := 1 / 4) (by norm_num) (by norm_num) (a := 1 / 2) (b := 16) (by norm_num) (by norm_num)]
  let σ : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) := fun w j ↦ if j.val % 2 = 0 then -w j else w j
  have hσ_meas : Measurable σ :=
    measurable_pi_iff.mpr fun j ↦ by dsimp [σ]; split_ifs <;> fun_prop
  have hσ_map : Measure.map σ μ = μ := by
    have heach (j : Fin (2 * m)) :
        Measure.map (fun x : ℝ ↦ if j.val % 2 = 0 then -x else x) (gaussianReal 0 1) =
          gaussianReal 0 1 := by
      split_ifs <;> [simpa using (gaussianReal_map_neg (μ := 0) (v := 1)); exact Measure.map_id]
    simpa [μ, stdGaussPi_def, σ, heach] using Measure.pi_map_pi
      (μ := fun _ : Fin (2 * m) ↦ gaussianReal 0 1)
      (f := fun j x ↦ if j.val % 2 = 0 then -x else x) (fun j ↦ by split_ifs <;> fun_prop)
  have hσ_YB (w : Fin (2 * m) → ℝ) : oneDimYB m (σ w) = -oneDimYB m w := by
    dsimp [oneDimYB, σ]; rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [show (2 * i.val + 1) % 2 ≠ 0 by omega, show (2 * i.val) % 2 = 0 by omega,
      ↓reduceIte]; ring
  let Apos : Set (Fin (2 * m) → ℝ) := {w | 1 / 2 ≤ oneDimYB m w ∧ oneDimYB m w ≤ 16}
  let Aneg : Set (Fin (2 * m) → ℝ) := {w | 1 / 2 ≤ -oneDimYB m w ∧ -oneDimYB m w ≤ 16}
  have hsymm : μ.real Apos = μ.real Aneg := by
    have hAm : MeasurableSet Apos := (measurableSet_le measurable_const
      (measurable_oneDimYB m)).inter (measurableSet_le (measurable_oneDimYB m) measurable_const)
    calc μ.real Apos = (Measure.map σ μ).real Apos := by rw [hσ_map]
      _ = μ.real (σ ⁻¹' Apos) := by simp [Measure.real, Measure.map_apply hσ_meas hAm]
      _ = μ.real Aneg := by congr 1; ext w; simp [Apos, Aneg, hσ_YB w]
  have hcov : {w | 1 / 2 ≤ |oneDimYB m w| ∧ |oneDimYB m w| ≤ 16} ⊆ Apos ∪ Aneg := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Apos, Aneg] at hw ⊢
    rcases le_total 0 (oneDimYB m w) with h0 | h0 <;>
      [exact Or.inl (by simpa [abs_of_nonneg h0] using hw);
        exact Or.inr (by simpa [abs_of_nonpos h0] using hw)]
  have hpos_ge : (31 / 512 : ℝ) ≤ μ.real Apos := by
    linarith only [hband, hsymm,
      (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le Apos Aneg)]
  exact ⟨hpos_ge, hsymm ▸ hpos_ge⟩

/-- Chebyshev upper-tail bound for `oneDimYB`. -/
lemma oneDim_Y_B_upper_tail {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussPi (2 * m)).real {w | τ < |oneDimYB m w|} ≤ 1 / τ ^ 2 := by
  have ⟨hsq, hmem4, _⟩ := oneDimYB_moments hm
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (markov_abs_sq_le
      ((hmem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq) hsq.le hτ)

/-- Normalized chi-squared noise fluctuation `n^(-1/2) ∑ (w_j² - 1)`. -/
noncomputable def oneDimYA (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ j : Fin n, (w j ^ 2 - 1)

lemma oneDimYA_def (n : ℕ) (w : Fin n → ℝ) :
    oneDimYA n w = (Real.sqrt n)⁻¹ * ∑ j : Fin n, (w j ^ 2 - 1) := by rfl

lemma measurable_oneDimYA (n : ℕ) : Measurable (oneDimYA n) := by
  rw [show oneDimYA n = fun w : Fin n → ℝ ↦
      (Real.sqrt n)⁻¹ * ∑ j : Fin n, (w j ^ 2 - 1) from funext (oneDimYA_def n)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
    ((measurable_pi_apply _).pow_const 2).sub measurable_const)

/-- Paley--Zygmund band lower bound for `oneDimYA`. -/
lemma oneDim_Y_A_lower_tail {n : ℕ} (hn : 16 ≤ n) :
    (1 / 6 : ℝ) ≤ (stdGaussPi n).real {w | 1 / 2 ≤ |oneDimYA n w| ∧ |oneDimYA n w| ≤ 10} := by
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 (x : ℝ) : x ^ 2 - 1 = 0 * x ^ 8 + 0 * x ^ 6 + 0 * x ^ 4 + 1 * x ^ 2 + (-1) := by ring
  have hp2 (x : ℝ) : (x ^ 2 - 1) ^ 2 = 0 * x ^ 8 + 0 * x ^ 6 + 1 * x ^ 4 + (-2) * x ^ 2 + 1 := by
    ring
  have hp4 (x : ℝ) : (x ^ 2 - 1) ^ 4 = 1 * x ^ 8 + (-4) * x ^ 6 + 6 * x ^ 4 + (-4) * x ^ 2 + 1 :=
    by ring
  simp_rw [oneDimYA_def]
  have ⟨hsq, hmem4, h4⟩ := stdGaussPi_scaledSum_moments (by omega : 1 ≤ n)
    (S := fun j : Fin n ↦ {j}) (fun _ _ hab ↦ Set.disjoint_singleton.mpr hab)
    (f := fun (j : Fin n) (w : Fin n → ℝ) ↦ w j ^ 2 - 1)
    (fun j ↦ ((measurable_pi_apply j).pow_const 2).sub measurable_const)
    (fun j ↦ ((measurable_blockSigma_of_mem (Z := fun (i : Fin n) (w : Fin n → ℝ) ↦ w i)
      (S := {j}) (i := j) rfl).pow_const 2).sub measurable_const)
    (fun j ↦ by
      rw [show (fun w : Fin n → ℝ ↦ (w j ^ 2 - 1) ^ 4) = _ from funext fun w ↦ hp4 (w j)]
      exact (integral_poly8_stdGaussPi j 1 (-4) 6 (-4) 1).1)
    (fun j ↦ by
      rw [show (fun w : Fin n → ℝ ↦ w j ^ 2 - 1) = _ from funext fun w ↦ hp1 (w j),
        (integral_poly8_stdGaussPi j 0 0 0 1 (-1)).2]; norm_num)
    (v2 := 2) (v4 := 60)
    (fun j ↦ by
      rw [show (fun w : Fin n → ℝ ↦ (w j ^ 2 - 1) ^ 2) = _ from funext fun w ↦ hp2 (w j),
        (integral_poly8_stdGaussPi j 0 0 1 (-2) 1).2]; norm_num)
    (fun j ↦ by
      rw [show (fun w : Fin n → ℝ ↦ (w j ^ 2 - 1) ^ 4) = _ from funext fun w ↦ hp4 (w j),
        (integral_poly8_stdGaussPi j 1 (-4) 6 (-4) 1).2]; norm_num)
  have h4' : ∫ w, oneDimYA n w ^ 4 ∂stdGaussPi n ≤ 16 := h4.trans (by
    have : (60 : ℝ) / n ≤ 60 / 16 := by gcongr
    linarith only [this])
  exact (by norm_num : (1 / 6 : ℝ) ≤ (1 - 1 / 8) ^ 2 * 2 ^ 2 / 16 - 2 / 10 ^ 2).trans
    (sq_tail_band_prob_ge (measurable_oneDimYA n) hmem4 hsq h4' (by norm_num) (θ := 1 / 8)
      (by norm_num) (by norm_num) (a := 1 / 2) (b := 10) (by norm_num) (by norm_num))

/-- Top eigenvalue of a `1 × 1` Hermitian matrix equals its `(0, 0)` entry. -/
lemma maxEigenval_one_eq {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.IsHermitian) :
    maxEigenval A = A 0 0 := by
  obtain ⟨hnorm, hmul⟩ := maxEigenvec_spec (d := 1) zero_lt_one hA
  have hv0 : (maxEigenvec A).ofLp 0 ≠ 0 := fun h0 ↦ by
    have hzero : maxEigenvec A = 0 := by ext i; rw [Fin.eq_zero i]; exact h0
    simp [hzero] at hnorm
  have hcoord := congrFun hmul 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at hcoord
  exact mul_right_cancel₀ hv0 (by linarith only [hcoord])

/-- Normalized signed Gaussian cross sum `m^(-1/2) ∑ c_i w_{g(i)}`. -/
noncomputable def oneDimCross {N m : ℕ} (g : Fin m ↪ Fin N) (c : Fin m → ℝ)
    (w : Fin N → ℝ) : ℝ :=
  (Real.sqrt m)⁻¹ * ∑ i : Fin m, c i * w (g i)

lemma oneDimCross_def {N m : ℕ} (g : Fin m ↪ Fin N) (c : Fin m → ℝ) (w : Fin N → ℝ) :
    oneDimCross g c w = (Real.sqrt m)⁻¹ * ∑ i : Fin m, c i * w (g i) := by rfl

lemma measurable_oneDimCross {N m : ℕ} (g : Fin m ↪ Fin N) (c : Fin m → ℝ) :
    Measurable (oneDimCross g c) := by
  rw [show oneDimCross g c = fun w : Fin N → ℝ ↦
      (Real.sqrt m)⁻¹ * ∑ i : Fin m, c i * w (g i) from funext (oneDimCross_def g c)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.mul (measurable_pi_apply _))

/-- Chebyshev upper-tail bound for `oneDimCross` with `±1` coefficients. -/
lemma oneDim_cross_tail {N m : ℕ} (hm : 0 < m) (g : Fin m ↪ Fin N) (c : Fin m → ℝ)
    (hc : ∀ i, c i ^ 2 = 1) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussPi N).real {w | τ < |oneDimCross g c w|} ≤ 1 / τ ^ 2 := by
  have hp2 (i : Fin m) (x : ℝ) :
      (c i * x) ^ 2 = 0 * x ^ 8 + 0 * x ^ 6 + 0 * x ^ 4 + 1 * x ^ 2 + 0 := by
    linear_combination x ^ 2 * hc i
  have hp4 (i : Fin m) (x : ℝ) :
      (c i * x) ^ 4 = 0 * x ^ 8 + 0 * x ^ 6 + 1 * x ^ 4 + 0 * x ^ 2 + 0 := by
    have hc4 : c i ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc i, one_pow]
    rw [mul_pow, hc4]; ring
  simp_rw [oneDimCross_def]
  have ⟨hsq, hmem4, _⟩ := stdGaussPi_scaledSum_moments hm
    (S := fun i : Fin m ↦ {g i}) (fun _ _ hab ↦ Set.disjoint_singleton.mpr (g.injective.ne hab))
    (f := fun (i : Fin m) (w : Fin N → ℝ) ↦ c i * w (g i))
    (fun i ↦ measurable_const.mul (measurable_pi_apply (g i)))
    (fun i ↦ measurable_const.mul (measurable_blockSigma_of_mem
      (Z := fun (j : Fin N) (w : Fin N → ℝ) ↦ w j) (S := {g i}) (i := g i) rfl))
    (fun i ↦ by
      rw [show (fun w : Fin N → ℝ ↦ (c i * w (g i)) ^ 4) = _ from funext fun w ↦ hp4 i (w (g i))]
      exact (integral_poly8_stdGaussPi (g i) 0 0 1 0 0).1)
    (fun i ↦ by
      rw [integral_of_mp (mp_eval_stdGaussPi (g i)) (g := fun x : ℝ ↦ c i * x)
          (continuous_const.mul continuous_id).measurable.aestronglyMeasurable,
        integral_const_mul, integral_id_gaussianReal, mul_zero])
    (v2 := 1) (v4 := 3)
    (fun i ↦ by
      rw [show (fun w : Fin N → ℝ ↦ (c i * w (g i)) ^ 2) = _ from funext fun w ↦ hp2 i (w (g i)),
        (integral_poly8_stdGaussPi (g i) 0 0 0 1 0).2]; norm_num)
    (fun i ↦ by
      rw [show (fun w : Fin N → ℝ ↦ (c i * w (g i)) ^ 4) = _ from funext fun w ↦ hp4 i (w (g i)),
        (integral_poly8_stdGaussPi (g i) 0 0 1 0 0).2]; norm_num)
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
    (measure_ne_top _ _)).trans (markov_abs_sq_le
      ((hmem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq) hsq.le hτ)

/-- Empirical average of adjacent sign products `m⁻¹ ∑ S_{2i+2} S_{2i+1}`. -/
noncomputable def signPairAvg (m : ℕ) (s : Fin (2 * m + 1) → Bool) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩)

lemma signPairAvg_def (m : ℕ) (s : Fin (2 * m + 1) → Bool) :
    signPairAvg m s = (m : ℝ)⁻¹ * ∑ i : Fin m,
      signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩) := by rfl

private lemma integral_signVal_boolBernoulli {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ b : Bool, signVal b ∂boolBernoulli δ = -markovCorr δ := by
  have h := integral_signVal_mul_markovSignMeasure (n := 1) hδ0 hδ1 (i := 0) (j := 1) (by decide)
  have heq : (fun sf : Bool × (Fin 1 → Bool) ↦
        signVal (markovPathFromInnovations sf 0) * signVal (markovPathFromInnovations sf 1)) =
      fun sf ↦ -signVal (sf.2 0) := by
    ext sf; have h0 := markovPathFromInnovations_zero sf
    have h1 : markovPathFromInnovations sf 1 = (sf.1 ^^ sf.2 0) := by
      simpa [h0] using markovPathFromInnovations_succ sf 0
    rw [h0, h1, signVal_xor, ← mul_assoc, signVal_mul_self, one_mul]
  have hmp := integral_of_mp ((measurePreserving_eval (fun _ : Fin 1 ↦ boolBernoulli δ) 0).comp
    (measurePreserving_snd (μ := boolBernoulli (1 / 2)))) (g := fun x : Bool ↦ signVal x)
    Measurable.of_discrete.aestronglyMeasurable
  dsimp only [Function.comp_def] at hmp
  rw [markovSignMeasure_def, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, heq, integral_neg, markovInnovationMeasure_def,
    hmp] at h
  simp only [Fin.val_one, Fin.val_zero, Nat.sub_zero, pow_one] at h; linarith only [h]

/-- Chebyshev concentration bound for `signPairAvg` around `markovCorr δ`. -/
lemma signPairAvg_l2_tail {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    (markovSignMeasure (2 * m) δ).real {s | τ ≤ |signPairAvg m s - markovCorr δ|} ≤
      (4 * δ / m) / τ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by positivity
  let idx : Fin m → Fin (2 * m) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  let ν : Measure (Fin (2 * m) → Bool) := Measure.pi fun _ ↦ boolBernoulli δ
  let f : Fin m → (Fin (2 * m) → Bool) → ℝ := fun i b ↦ -signVal (b (idx i)) - markovCorr δ
  have heval (i : Fin m) :=
    measurePreserving_eval (fun _ : Fin (2 * m) ↦ boolBernoulli δ) (idx i)
  have hsign := integral_signVal_boolBernoulli hδ0 hδ1
  have hf_mean (i : Fin m) : ∫ b, f i b ∂ν = 0 := by
    have hm := integral_of_mp (heval i) (g := fun x : Bool ↦ -signVal x - markovCorr δ)
      Measurable.of_discrete.aestronglyMeasurable
    dsimp only [f] at *; rw [hm, integral_sub Integrable.of_finite (integrable_const _),
      integral_neg, hsign, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hf_sq (i : Fin m) : ∫ b, f i b ^ 2 ∂ν = 4 * δ * (1 - δ) := by
    have hm := integral_of_mp (heval i) (g := fun x : Bool ↦
      1 + (2 * markovCorr δ * signVal x + markovCorr δ ^ 2))
      Measurable.of_discrete.aestronglyMeasurable
    rw [show (fun b ↦ f i b ^ 2) = fun b ↦
          (fun x : Bool ↦ 1 + (2 * markovCorr δ * signVal x + markovCorr δ ^ 2)) (b (idx i))
        from by ext b; dsimp [f]; linear_combination signVal_sq (b (idx i)),
      hm, integral_add (integrable_const _) (Integrable.of_finite
        (f := fun y : Bool ↦ 2 * markovCorr δ * signVal y + markovCorr δ ^ 2)),
      integral_add (Integrable.of_finite (f := fun y : Bool ↦ 2 * markovCorr δ * signVal y))
        (integrable_const _),
      integral_const_mul, hsign, integral_const, integral_const, probReal_univ, smul_eq_mul,
      one_mul, markovCorr_def]; ring
  have ⟨hsum_sq, _, _, _⟩ := integral_sum_pow_four_le_of_disjointBlocks (f := f)
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable) (fun _ ↦ Measurable.of_discrete)
    (S := fun i : Fin m ↦ {idx i}) (fun _ _ hab ↦ Set.disjoint_singleton.mpr (by
      intro h; apply hab; ext; have hval := congrArg Fin.val h; simp [idx] at hval; omega))
    (fun _ ↦ Measurable.of_discrete)
    (fun i ↦ (Measurable.of_discrete (α := Bool) (f := fun x ↦ -signVal x - markovCorr δ)).comp
      (measurable_blockSigma_of_mem (Z := fun (j : Fin (2 * m)) (b : Fin (2 * m) → Bool) ↦ b j)
        (S := {idx i}) (i := idx i) rfl))
    (fun _ ↦ Integrable.of_finite) hf_mean Finset.univ
  have hg_sq : ∫ s, (signPairAvg m s - markovCorr δ) ^ 2 ∂markovSignMeasure (2 * m) δ ≤
      4 * δ / m := by
    have heq : (fun sf : Bool × (Fin (2 * m) → Bool) ↦
          (signPairAvg m (markovPathFromInnovations sf) - markovCorr δ) ^ 2) =
        fun sf ↦ (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, f i sf.2) ^ 2 := by
      ext sf; dsimp [signPairAvg, f]
      have hsum_eq : ∑ i : Fin m,
            signVal (markovPathFromInnovations sf ⟨2 * i.val + 2, by omega⟩) *
              signVal (markovPathFromInnovations sf ⟨2 * i.val + 1, by omega⟩) =
          ∑ i : Fin m, -signVal (sf.2 (idx i)) := Finset.sum_congr rfl fun i _ ↦ by
        have hstep := markovPathFromInnovations_succ sf (idx i)
        rw [show (idx i).succ = ⟨2 * i.val + 2, by omega⟩ from rfl,
          show (idx i).castSucc = ⟨2 * i.val + 1, by omega⟩ from rfl] at hstep
        rw [hstep, signVal_xor]; linear_combination -signVal (sf.2 (idx i)) *
          signVal_mul_self (markovPathFromInnovations sf ⟨2 * i.val + 1, by omega⟩)
      rw [hsum_eq, show (m : ℝ)⁻¹ * (∑ i : Fin m, -signVal (sf.2 (idx i))) - markovCorr δ =
          (m : ℝ)⁻¹ * ∑ i : Fin m, (-signVal (sf.2 (idx i)) - markovCorr δ) from by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
        field_simp [hm0.ne'], mul_pow]
    have hmp := integral_of_mp (measurePreserving_snd : MeasurePreserving Prod.snd
      ((boolBernoulli (1 / 2)).prod ν) ν) (g := fun b ↦ (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, f i b) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable
    rw [markovSignMeasure_def, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, heq, markovInnovationMeasure_def, hmp,
      integral_const_mul, hsum_sq, Finset.sum_congr rfl fun i _ ↦ hf_sq i,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (by field_simp [hm0.ne'] :
      (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * (4 * δ * (1 - δ))) = 4 * δ * (1 - δ) / m).trans_le
      (div_le_div_of_nonneg_right (by nlinarith [hδ0]) hm0.le)
  exact markov_abs_sq_le Integrable.of_finite hg_sq hτ

/-- Exact 1D expansion of `(empBlockCov 1 n (gaussianMarkovSample (unitVec1 r) (s, z))) 0 0 - 1`.
-/
lemma oneDim_empBlockCov_one_zero_zero {n : ℕ} (_ : 1 ≤ n) (r : ℝ)
    (s : Fin (1 * n + 1) → Bool) (z : Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) :
    let w : Fin (1 * n) → ℝ := fun j ↦ (z j).ofLp 0
    (empBlockCov 1 n (gaussianMarkovSample (unitVec1 r) (s, z))) 0 0 - 1 =
      r ^ 2 + 2 * r * (Real.sqrt (1 * n : ℕ))⁻¹ *
          oneDimCross (Function.Embedding.refl (Fin (1 * n))) (fun j ↦ signVal (s j.succ)) w +
        (Real.sqrt (1 * n : ℕ))⁻¹ * oneDimYA (1 * n) w := by
  intro w; have hn0 : (0 : ℝ) < n := by positivity
  have hsqrt : (Real.sqrt (1 * n : ℕ))⁻¹ * (Real.sqrt (1 * n : ℕ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [show ((1 * n : ℕ) : ℝ) = n by simp, ← mul_inv, Real.mul_self_sqrt hn0.le]
  let e : Fin (1 * n) ≃ Fin n := finCongr (one_mul n)
  have havg (i : Fin n) :
      (blockSampleAvg 1 n (gaussianMarkovSample (unitVec1 r) (s, z)) i).ofLp 0 =
        signVal (s (e.symm i).succ) * r + w (e.symm i) := by
    rw [blockSampleAvg_def]; simp only [Nat.cast_one, inv_one, one_smul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, show blockIndex (ℓ := n) i 0 = e.symm i from by
      ext; simp [blockIndex_def, e], gaussianMarkovSample_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitVec1_def, w, show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 by
      simp, mul_one, mul_comm]
  rw [empBlockCov_def]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.vecMulVec_apply, havg]
  rw [Equiv.sum_comp e.symm (fun j : Fin (1 * n) ↦
    (signVal (s j.succ) * r + w j) * (signVal (s j.succ) * r + w j))]
  have hsum : ∑ j : Fin (1 * n), (signVal (s j.succ) * r + w j) * (signVal (s j.succ) * r + w j) =
      (n : ℝ) * r ^ 2 + 2 * r * ∑ j : Fin (1 * n), signVal (s j.succ) * w j +
        ∑ j : Fin (1 * n), (w j ^ 2 - 1) + (n : ℝ) := by
    calc _ = ∑ j : Fin (1 * n),
          (r ^ 2 + 2 * r * (signVal (s j.succ) * w j) + (w j ^ 2 - 1) + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by linear_combination r ^ 2 * signVal_sq (s j.succ)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, one_mul]
  rw [hsum]; dsimp only [oneDimCross, oneDimYA]; simp only [Function.Embedding.refl_apply]
  have hn_inv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn0.ne'
  linear_combination (r ^ 2 + 1) * hn_inv - (2 * r * ∑ j : Fin (1 * n), signVal (s j.succ) * w j +
    ∑ j : Fin (1 * n), (w j ^ 2 - 1)) * hsqrt

/-- Embedding of `Fin m` into the even indices of `Fin (2 * m)`. -/
def evenEmb (m : ℕ) : Fin m ↪ Fin (2 * m) :=
  ⟨fun i ↦ ⟨2 * i.val, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

/-- Embedding of `Fin m` into the odd indices of `Fin (2 * m)`. -/
def oddEmb (m : ℕ) : Fin m ↪ Fin (2 * m) :=
  ⟨fun i ↦ ⟨2 * i.val + 1, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

lemma evenEmb_apply (m : ℕ) (i : Fin m) : evenEmb m i = ⟨2 * i.val, by omega⟩ := by rfl

lemma oddEmb_apply (m : ℕ) (i : Fin m) : oddEmb m i = ⟨2 * i.val + 1, by omega⟩ := by rfl

private lemma oneDim_corr_alg {invθ2 invm invsm r θ2 δ Scc Sww Scw0 Scw1 : ℝ}
    (hθ : invθ2 * θ2 = 1) (hsm : invsm * invsm = invm) :
    invθ2 * (invm * (r ^ 2 * Scc + Sww + r * Scw0 + r * Scw1)) - δ =
      invθ2 * ((r ^ 2 - θ2) * δ + invsm * (invsm * Sww) + r ^ 2 * (invm * Scc - δ) +
        r * invsm * (invsm * Scw0) + r * invsm * (invsm * Scw1)) := by
  rw [← mul_assoc invsm invsm Sww, mul_assoc r invsm, ← mul_assoc invsm invsm Scw0,
    mul_assoc r invsm, ← mul_assoc invsm invsm Scw1, hsm]
  linear_combination δ * hθ

/-- Exact 1D expansion of `flipEstimator m θA (gaussianMarkovSample (unitVec1 r) (s, z)) - δ`. -/
lemma oneDim_flipEstimator_sub {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (θA : EuclideanSpace ℝ (Fin 1)) (hθA : θA ≠ 0) (δ : ℝ)
    (s : Fin (2 * m + 1) → Bool) (z : Fin (2 * m) → EuclideanSpace ℝ (Fin 1)) :
    let w : Fin (2 * m) → ℝ := fun j ↦ (z j).ofLp 0
    flipEstimator m θA (gaussianMarkovSample (unitVec1 r) (s, z)) - δ =
      -((2 * ‖θA‖ ^ 2)⁻¹ * ((r ^ 2 - ‖θA‖ ^ 2) * markovCorr δ + (Real.sqrt m)⁻¹ * oneDimYB m w +
        r ^ 2 * (signPairAvg m s - markovCorr δ) + r * (Real.sqrt m)⁻¹ *
          oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w +
        r * (Real.sqrt m)⁻¹ *
          oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w)) := by
  intro w; have hm0 : (0 : ℝ) < m := by positivity
  have hsqrt : (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = (m : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hm0.le]
  have hθA2 : ‖θA‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hθA)
  have hterm (i : Fin m) : inner ℝ (gaussianMarkovSample (unitVec1 r) (s, z) ⟨2 * i.val + 1,
        by omega⟩) (gaussianMarkovSample (unitVec1 r) (s, z) ⟨2 * i.val, by omega⟩) =
      r ^ 2 * (signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩)) +
        w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * i.val, by omega⟩ +
        r * (signVal (s ⟨2 * i.val + 2, by omega⟩) * w ⟨2 * i.val, by omega⟩) +
        r * (signVal (s ⟨2 * i.val + 1, by omega⟩) * w ⟨2 * i.val + 1, by omega⟩) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial]
    rw [gaussianMarkovSample_apply, gaussianMarkovSample_apply,
      show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)).succ = ⟨2 * i.val + 2, by omega⟩ from rfl,
      show (⟨2 * i.val, by omega⟩ : Fin (2 * m)).succ = ⟨2 * i.val + 1, by omega⟩ from rfl]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec1_def,
      show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 by simp, mul_one, w]
    ring
  have hcorr : corrEstimator m θA (gaussianMarkovSample (unitVec1 r) (s, z)) - markovCorr δ =
      (‖θA‖ ^ 2)⁻¹ * ((r ^ 2 - ‖θA‖ ^ 2) * markovCorr δ + (Real.sqrt m)⁻¹ * oneDimYB m w +
        r ^ 2 * (signPairAvg m s - markovCorr δ) + r * (Real.sqrt m)⁻¹ *
          oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w +
        r * (Real.sqrt m)⁻¹ *
          oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w) := by
    rw [corrEstimator_def, one_div]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [signPairAvg, oneDimYB, oneDimCross]
    simp only [evenEmb_apply, oddEmb_apply]
    exact oneDim_corr_alg (inv_mul_cancel₀ hθA2) hsqrt
  have hmc : 1 - 2 * δ = markovCorr δ := (markovCorr_def δ).symm
  rw [flipEstimator_def]; linear_combination (-hcorr + hmc) / 2

end OneDimToolkit

/-! ### 3. Shared Stage Helpers for Three-Stage One-Dimensional Disproofs -/

section SharedDisproofStageHelpers

/-- Product space of the three sample-splitting blocks `(x₁, x₂), x₃` in dimension `d`. -/
abbrev StageQ (n d : ℕ) :=
  ((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) × (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d))) ×
    (Fin n → EuclideanSpace ℝ (Fin d))

/-- Bound on the claimed low-dimensional Theorem 6 error at `n = R^16`, `δ = R⁻²`. -/
lemma oneDim_thm6LowDimRate_claim_le {R n : ℕ} {δ lamθ lamδ c₁ r : ℝ} (hR : 4096 ≤ R)
    (hn_eq : n = R ^ 16) (hs9 : Real.sqrt (δ * 1 / n) = (R : ℝ)⁻¹ ^ 9) (hlamθ0 : 0 ≤ lamθ)
    (hc1_log : c₁ * Real.log n ≤ (1 / 30 : ℝ) * R)
    (hr_lo1 : lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < r)
    (hr_lo2 : Real.sqrt (8 * lamδ * lamθ * Real.log n) *
      ((1 : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < r)
    (hr_hi : r ≤ Real.sqrt δ) :
    c₁ * Real.log n * thm6LowDimRate n 1 δ lamθ lamδ r ≤
      (1 / 30 : ℝ) * r⁻¹ * (R : ℝ)⁻¹ ^ 8 := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < (R : ℝ)⁻¹ := by positivity
  have hRu : (R : ℝ) * (R : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hn3 : 3 ≤ n := le_trans (by omega) (hn_eq ▸ Nat.le_self_pow (by omega) R)
  have hlog0 : 0 ≤ Real.log n := by linarith only [one_le_log_of_three_le hn3]
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr_lo1
  rw [thm6LowDimRate_def, Nat.cast_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr_lo1.not_ge),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr_lo2.not_ge),
    ite_eq_left_iff.mpr (fun h ↦ absurd hr_hi h), hs9]
  calc c₁ * Real.log n * (1 / r * (R : ℝ)⁻¹ ^ 9)
      ≤ ((1 / 30 : ℝ) * R) * (1 / r * (R : ℝ)⁻¹ ^ 9) :=
        mul_le_mul_of_nonneg_right hc1_log (by positivity)
    _ = (1 / 30 : ℝ) * r⁻¹ * ((R : ℝ) * (R : ℝ)⁻¹) * (R : ℝ)⁻¹ ^ 8 := by ring
    _ = (1 / 30 : ℝ) * r⁻¹ * (R : ℝ)⁻¹ ^ 8 := by rw [hRu, mul_one]

/-- Markov sign-pair concentration at `n = R^16`, `δ = R⁻²`. -/
lemma oneDim_stepB_Gs_prob {R m : ℕ} {δ : ℝ} (hm : 6 ≤ m) (hR : 4096 ≤ R)
    (h2m : 2 * (m : ℝ) = (R : ℝ) ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹) :
    (99 / 100 : ℝ) ≤ (markovSignMeasure (2 * m) δ).real
      {s | |signPairAvg m s - markovCorr δ| ≤ (R : ℝ)⁻¹ ^ 8} := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < (R : ℝ)⁻¹ := by positivity
  have hu_le : (R : ℝ)⁻¹ ≤ 1 / 4096 := (one_div (4096 : ℝ)).symm ▸
    inv_anti₀ (by norm_num) (by exact_mod_cast hR)
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; positivity
  have hδ1 : δ ≤ 1 := by
    have hR4096 : (4096 : ℝ) ≤ R := by exact_mod_cast hR
    rw [hδ_eq]; exact inv_le_one_of_one_le₀ (by nlinarith only [hR4096])
  have htail := signPairAvg_l2_tail (by omega : 1 ≤ m) hδ0 hδ1 (pow_pos hu0 8)
  have hsub : {s | |signPairAvg m s - markovCorr δ| ≤ (R : ℝ)⁻¹ ^ 8}ᶜ ⊆
      {s | (R : ℝ)⁻¹ ^ 8 ≤ |signPairAvg m s - markovCorr δ|} := fun s hs ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hs ⊢; exact hs.le
  have hle : (4 * δ / m) / ((R : ℝ)⁻¹ ^ 8) ^ 2 ≤ 1 / 100 := by
    have heq : (4 * δ / m) / ((R : ℝ)⁻¹ ^ 8) ^ 2 = 8 * (R : ℝ)⁻¹ ^ 2 := by
      have hm_eq : (m : ℝ) = (R : ℝ) ^ 16 / 2 := by linarith only [h2m]
      rw [hm_eq, hδ_eq]; field_simp [hR_pos.ne']; ring
    rw [heq]; nlinarith only [hu0, hu_le]
  have hcompl := (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans hle)
  rw [probReal_compl_eq_one_sub .of_discrete] at hcompl; linarith only [hcompl]

/-- Step-B 1D slice probability lower bound combining Markov sign pairs and Gaussian cross terms. -/
lemma oneDim_stepB_slice_prob {R m : ℕ} {δ r : ℝ} (hm : 6 ≤ m) (hR : 4096 ≤ R)
    (h2m : 2 * (m : ℝ) = (R : ℝ) ^ 16) (hδ_eq : δ = ((R : ℝ) ^ 2)⁻¹)
    {A : Set (Fin (2 * m) → EuclideanSpace ℝ (Fin 1))} (hA : MeasurableSet A)
    {YBset : Set (Fin (2 * m) → ℝ)} (hYB_meas : MeasurableSet YBset) {pyb p : ℝ}
    (hpyb_ge : 1 / 200 ≤ pyb) (hp_le : p ≤ (99 / 100 : ℝ) * (pyb - 1 / 200))
    (hpyb : pyb ≤ (stdGaussPi (2 * m)).real YBset)
    (hmem : ∀ (s : Fin (2 * m + 1) → Bool) (z : Fin (2 * m) → EuclideanSpace ℝ (Fin 1)),
      let w : Fin (2 * m) → ℝ := fun j ↦ (z j).ofLp 0
      |signPairAvg m s - markovCorr δ| ≤ (R : ℝ)⁻¹ ^ 8 → w ∈ YBset →
      |oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w| ≤ 20 →
      |oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤ 20 →
      gaussianMarkovSample (unitVec1 r) (s, z) ∈ A) :
    p ≤ (gaussianMarkovMeasure (2 * m) 1 δ (unitVec1 r)).real A := by
  let Gz : (Fin (2 * m + 1) → Bool) → Set (Fin (2 * m) → ℝ) := fun s ↦
    YBset ∩ {w | |oneDimCross (evenEmb m)
        (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w| ≤ 20}
      ∩ {w | |oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤ 20}
  have hGz_meas : ∀ s, MeasurableSet (Gz s) := fun s ↦
    (hYB_meas.inter (measurableSet_le (continuous_abs.measurable.comp
      (measurable_oneDimCross _ _)) measurable_const)).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_oneDimCross _ _))
        measurable_const)
  have hcross_compl (g : Fin m ↪ Fin (2 * m)) (c : Fin m → ℝ) (hc : ∀ i, c i ^ 2 = 1) :
      (stdGaussPi (2 * m)).real {w | |oneDimCross g c w| ≤ 20}ᶜ ≤ 1 / 400 := by
    rw [show {w | |oneDimCross g c w| ≤ 20}ᶜ = {w | 20 < |oneDimCross g c w|} from by
      ext w; simp [not_le]]
    exact (oneDim_cross_tail (by omega) g c hc (by norm_num : (0 : ℝ) < 20)).trans (by norm_num)
  refine hp_le.trans (prob_oneDim_gaussianMarkov_ge_of_slice _ hA hGz_meas
    (fun s hs z hz ↦ hmem s z hs hz.1.1 hz.1.2 hz.2)
    (by norm_num) (by linarith only [hpyb_ge]) (oneDim_stepB_Gs_prob hm hR h2m hδ_eq)
    (fun s _ ↦ ?_))
  have hsub : YBset ⊆ (Gz s) ∪
      {w | |oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w| ≤ 20}ᶜ ∪
      {w | |oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤ 20}ᶜ :=
    fun w hw ↦ by
      by_cases h1 :
          |oneDimCross (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩)) w| ≤ 20 <;>
        by_cases h2 :
          |oneDimCross (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩)) w| ≤ 20 <;>
        simp_all [Gz]
  have hmu := (measureReal_mono (μ := stdGaussPi (2 * m)) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hc1 := hcross_compl (evenEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 2, by omega⟩))
    fun i ↦ signVal_sq _
  have hc2 := hcross_compl (oddEmb m) (fun i ↦ signVal (s ⟨2 * i.val + 1, by omega⟩))
    fun i ↦ signVal_sq _
  rw [← stdGaussPi_def]
  linarith only [hpyb, hmu, hc1, hc2]

/-- Step-A estimator `pcaEstimator 1 n (1/2)` in dimension `d = 1`. -/
noncomputable def θAfn1 (n : ℕ) :
    (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
  pcaEstimator (d := 1) 1 n (1 / 2)

lemma θAfn1_def (n : ℕ) : θAfn1 n = pcaEstimator (d := 1) 1 n (1 / 2) := by rfl

lemma measurable_θAfn1 (n : ℕ) : Measurable (θAfn1 n) := by
  rw [θAfn1_def]; exact measurable_pcaEstimator (1 / 2)

/-- Step-B flip-probability estimator `flipEstimator (n/2) (θAfn1 n p.1) p.2` in dimension `d = 1`.
-/
noncomputable def δBfn1 (n : ℕ)
    (p : (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1))) : ℝ :=
  flipEstimator (n / 2) (θAfn1 n p.1) p.2

lemma δBfn1_def (n : ℕ)
    (p : (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1))) :
    δBfn1 n p = flipEstimator (n / 2) (θAfn1 n p.1) p.2 := by rfl

lemma measurable_δBfn1 (n : ℕ) : Measurable (δBfn1 n) := by
  rw [show δBfn1 n = fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1)) ↦
    flipEstimator (n / 2) (θAfn1 n p.1) p.2 from funext (δBfn1_def n)]
  exact Measurable.comp
    (g := fun q : EuclideanSpace ℝ (Fin 1) × (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1)) ↦
      flipEstimator (n / 2) q.1 q.2)
    (f := fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin 1)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1)) ↦ (θAfn1 n p.1, p.2))
    (measurable_flipEstimator_prod (n / 2) 1)
    (((measurable_θAfn1 n).comp measurable_fst).prodMk measurable_snd)

lemma δBfn1_neg (n : ℕ) (x₁ : Fin (1 * n) → EuclideanSpace ℝ (Fin 1))
    (x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin 1)) : δBfn1 n (x₁, -x₂) = δBfn1 n (x₁, x₂) := by
  rw [δBfn1_def, δBfn1_def]; exact flipEstimator_neg (θAfn1 n x₁) x₂

/-- Lower bound showing `‖θA‖` clears the Step-A zero-stopping threshold when `u^3 ≤ r`. -/
lemma oneDim_stepA_thr_lt {R n : ℕ} {lamθ r : ℝ} (hR : 4096 ≤ R)
    (hlamθ_log : lamθ * Real.log n ≤ (1 / 8 : ℝ) * R)
    (hq4 : ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) = (R : ℝ)⁻¹ ^ 4)
    {θA : EuclideanSpace ℝ (Fin 1)} (hr_lo : (R : ℝ)⁻¹ ^ 3 ≤ r)
    (hlo2 : (99 / 100 : ℝ) * r ^ 2 ≤ ‖θA‖ ^ 2) :
    2 * lamθ * Real.log n * ((1 : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θA‖ := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu0 : 0 < (R : ℝ)⁻¹ := by positivity
  have hRu : (R : ℝ) * (R : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
  have hcut : 2 * lamθ * Real.log n * (R : ℝ)⁻¹ ^ 4 ≤ (1 / 4 : ℝ) * (R : ℝ)⁻¹ ^ 3 := by
    calc 2 * lamθ * Real.log n * (R : ℝ)⁻¹ ^ 4
        = 2 * (lamθ * Real.log n) * (R : ℝ)⁻¹ ^ 4 := by ring
      _ ≤ 2 * ((1 / 8 : ℝ) * R) * (R : ℝ)⁻¹ ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamθ_log zero_le_two)
            (pow_nonneg hu0.le 4)
      _ = (1 / 4 : ℝ) * ((R : ℝ) * (R : ℝ)⁻¹) * (R : ℝ)⁻¹ ^ 3 := by ring
      _ = (1 / 4 : ℝ) * (R : ℝ)⁻¹ ^ 3 := by rw [hRu, mul_one]
  have hsq : ((1 / 4 : ℝ) * (R : ℝ)⁻¹ ^ 3) ^ 2 < ‖θA‖ ^ 2 := by
    have : (R : ℝ)⁻¹ ^ 6 ≤ r ^ 2 := by nlinarith only [hr_lo, pow_pos hu0 3]
    nlinarith only [hlo2, this, pow_pos hu0 6]
  rw [hq4]; exact hcut.trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq)

end SharedDisproofStageHelpers

end Papers.arxiv_2206_02455
