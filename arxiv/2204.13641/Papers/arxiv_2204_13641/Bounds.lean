module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Manzano, Daniele Musso, Álvaro
   Leitao, "Real Quantum Amplitude Estimation", arXiv:2204.13641,
   https://arxiv.org/abs/2204.13641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13641.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Bounds for RQAE (Theorem 3.1 Items 1–4, 6 and Appendix A.1–A.4, A.6)

This module proves all deterministic and trigonometric bounds of Theorem 3.1 (`the:properties`)
and Appendix A (`sec:proof`) of Manzano–Musso–Leitao, *Real Quantum Amplitude Estimation*
(`arXiv:2204.13641`):

## Main results

* `Papers.arxiv_2204_13641.epsPStep_le_epsP`: Proposition 1 (`eq:precision_bound`),
  `ε^p_i ≤ ε^p(q)`.
* `Papers.arxiv_2204_13641.amplified_angle_error_le`: key trigonometric upper bound `dise1`
  (`main.tex:1033`), `f(ε^p_i; k_i, p̂_i) ≤ f̄(ε^p_i)`.
* `Papers.arxiv_2204_13641.ratio_uncapped_ge_q` and
  `Papers.arxiv_2204_13641.ValidTrace.ampRatio_ge_q`: Proposition 2
  (`eq:amplification_policy_bound`), `q_i ≥ q` for every uncapped step and every pre-final step
  `1 ≤ i ≤ I - 2` of Algorithm 1.
* `Papers.arxiv_2204_13641.followingStep_kMax_epsA_le` and
  `Papers.arxiv_2204_13641.rqaePMF_lastK_le_kMax`: Proposition 3 (`eq:depth_bound`),
  `k_I ≤ k_I^max` and `ε_I^a(k_I^max) ≤ ε`.
* `Papers.arxiv_2204_13641.rqaePMF_terminated` and
  `Papers.arxiv_2204_13641.rqaePMF_iter_lt_maxIter`: Proposition 4 (`eq:max_iterations_bound`),
  deterministic termination with `ε_I^a ≤ ε` and `I < T(q, ε)`.
* `Papers.arxiv_2204_13641.rqaePMF_groverCalls_lt_oracleBound` and
  `Papers.arxiv_2204_13641.rqaePMF_oracleCalls_lt_oracleABound`: Proposition 6
  (`eq:oracle_bound` and Appendix A.6 `N_oracle^A` bound).
* `Papers.arxiv_2204_13641.min_k2_of_q_eq_20`: Section 3.2 remark (`qset`, `main.tex:948-952`).
-/

public section

namespace Papers.arxiv_2204_13641

open Real

/-! ### Proposition 1: Per-Iteration Error Bound (`Appendix A.1`, `eq:precision_bound`) -/

/-- **Theorem 3.1, Proposition 1 (`main.tex:500, 995`)**: the per-iteration Hoeffding error
satisfies `ε^p_i ≤ ε^p(q)` whenever `1 < q`, `1 < T(q, ε)`, and `0 < γ < 1`. -/
theorem epsPStep_le_epsP {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    epsPStep q ε γ ≤ epsP q := by
  have hεp0 : 0 < epsP q := (epsP_bounds hq).1
  have hNreal_pos : 0 < realShots q ε γ := realShots_pos hq hT hγ0 hγ1
  have hN_pos : (0 : ℝ) < (numShots q ε γ : ℝ) := Nat.cast_pos.mpr (numShots_pos hq hT hγ0 hγ1)
  have hle : realShots q ε γ ≤ (numShots q ε γ : ℝ) := realShots_le_numShots q ε γ
  have hlog_pos : 0 < Real.log (2 * maxIter q ε / γ) := by
    apply Real.log_pos
    rw [one_lt_div hγ0]
    linarith
  have hsq : epsPStep q ε γ ^ 2 ≤ epsP q ^ 2 := by
    rw [epsPStep_sq hq hT hγ0 hγ1, two_div_gammaStep]
    have hmul : 2 * realShots q ε γ * epsP q ^ 2 = Real.log (2 * maxIter q ε / γ) :=
      two_mul_realShots_mul_epsP_sq hq
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    calc
      Real.log (2 * maxIter q ε / γ) = 2 * realShots q ε γ * epsP q ^ 2 := hmul.symm
      _ ≤ 2 * (numShots q ε γ : ℝ) * epsP q ^ 2 := by nlinarith
      _ = epsP q ^ 2 * (2 * (numShots q ε γ : ℝ)) := by ring
  nlinarith [epsPStep_nonneg q ε γ]

/-! ### Core Trigonometric Inequalities (`Appendix A.2–A.4`, `dise1`, `target_bou`) -/

/-- Subadditivity of `sin` on `[0, π / 2]`: for `0 ≤ y ≤ x ≤ π / 2`,
`sin x - sin y ≤ sin (x - y)`. -/
theorem sin_sub_le_sin_sub {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ π / 2) :
    sin x - sin y ≤ sin (x - y) := by
  have hu0 : 0 ≤ x - y := by linarith
  have hu1 : x - y ≤ π / 2 := by linarith
  have hy1 : y ≤ π / 2 := by linarith
  have hsin_u : 0 ≤ sin (x - y) := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [pi_pos])
  have hsin_y : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [pi_pos])
  have hcos_u : cos (x - y) ≤ 1 := cos_le_one _
  have hcos_y : cos y ≤ 1 := cos_le_one _
  have hadd : sin x = sin (x - y) * cos y + cos (x - y) * sin y := by
    rw [← sin_add, sub_add_cancel]
  nlinarith

/-- Concavity-free elementary proof of the arcsin–sqrt increment bound:
for `0 ≤ p₁ ≤ p₂ ≤ 1`, `arcsin (√p₂) - arcsin (√p₁) ≤ arcsin (√(p₂ - p₁))`. -/
theorem arcsin_sqrt_sub_le_arcsin_sqrt_sub {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    arcsin (Real.sqrt p₂) - arcsin (Real.sqrt p₁) ≤ arcsin (Real.sqrt (p₂ - p₁)) := by
  set A := arcsin (Real.sqrt p₂)
  set B := arcsin (Real.sqrt p₁)
  have hsqrt1_nn : 0 ≤ Real.sqrt p₁ := Real.sqrt_nonneg _
  have hsqrt2_nn : 0 ≤ Real.sqrt p₂ := Real.sqrt_nonneg _
  have hsqrt1_le : Real.sqrt p₁ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt2_le : Real.sqrt p₂ ≤ 1 := Real.sqrt_le_one.mpr hp₂
  have hB0 : 0 ≤ B := arcsin_nonneg.mpr hsqrt1_nn
  have hBA : B ≤ A := arcsin_le_arcsin (Real.sqrt_le_sqrt h12)
  have hA_le : A ≤ π / 2 := arcsin_le_pi_div_two _
  have hsinA : sin A = Real.sqrt p₂ := sin_arcsin (by linarith) hsqrt2_le
  have hsinB : sin B = Real.sqrt p₁ := sin_arcsin (by linarith) hsqrt1_le
  have hcosA : 0 ≤ cos A := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hA_le⟩
  have hsinB_nn : 0 ≤ sin B := by rw [hsinB]; exact hsqrt1_nn
  have hsin_diff_nn : 0 ≤ sin (A - B) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hsin_le_sum : sin (A - B) ≤ sin (A + B) := by
    have hdiff : sin (A + B) - sin (A - B) = 2 * cos A * sin B := by
      rw [sin_add, sin_sub]; ring
    nlinarith
  have hprod : sin (A - B) * sin (A + B) = sin A ^ 2 - sin B ^ 2 := by
    rw [sin_sub, sin_add]
    have h1 := sin_sq_add_cos_sq A
    have h2 := sin_sq_add_cos_sq B
    nlinarith
  have hsq_le : sin (A - B) ^ 2 ≤ p₂ - p₁ := by
    calc
      sin (A - B) ^ 2 = sin (A - B) * sin (A - B) := sq _
      _ ≤ sin (A - B) * sin (A + B) := mul_le_mul_of_nonneg_left hsin_le_sum hsin_diff_nn
      _ = sin A ^ 2 - sin B ^ 2 := hprod
      _ = p₂ - p₁ := by rw [hsinA, hsinB, Real.sq_sqrt (by linarith), Real.sq_sqrt hp₁]
  have hsin_le_sqrt : sin (A - B) ≤ Real.sqrt (p₂ - p₁) := by
    rw [← Real.sqrt_sq hsin_diff_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hAB_mem : A - B ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith⟩
  rw [← arcsin_sin hAB_mem.1 hAB_mem.2]
  exact arcsin_le_arcsin hsin_le_sqrt

/-- Interval bounds on `pMin pHat εp` and `pMax pHat εp` when `pHat ∈ [0, 1]` and `0 ≤ εp`. -/
theorem pMin_pMax_bounds {pHat εp : ℝ} (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ εp) :
    0 ≤ pMin pHat εp ∧ pMin pHat εp ≤ pMax pHat εp ∧ pMax pHat εp ≤ 1 ∧
      pMax pHat εp - pMin pHat εp ≤ min (2 * εp) 1 := by
  rw [pMin_eq, pMax_eq]
  refine ⟨le_max_right _ _, ?_, min_le_right _ _, ?_⟩
  · exact le_min (by exact max_le (by linarith) (by linarith [hp.1]))
      (max_le (by linarith [hp.2]) zero_le_one)
  · apply le_min
    · have h1 : min (pHat + εp) 1 ≤ pHat + εp := min_le_left _ _
      have h2 : pHat - εp ≤ max (pHat - εp) 0 := le_max_left _ _
      linarith
    · have h1 : min (pHat + εp) 1 ≤ 1 := min_le_right _ _
      have h2 : (0 : ℝ) ≤ max (pHat - εp) 0 := le_max_right _ _
      linarith

/-- Nonnegativity and sharp upper bound on `2 ε_i^a` for any subsequent iteration (`main.tex:1101`,
eq. `target_bou`):
`0 ≤ 2 ε_i^a ≤ sin (arcsin (√(min (2 ε^p) 1)) / (2k + 1))`. -/
theorem followingStep_two_epsA_bounds (b : ℝ) (k : ℕ) {εp pHat : ℝ}
    (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ εp) :
    0 ≤ 2 * (followingStep b k εp pHat).epsA ∧
      2 * (followingStep b k εp pHat).epsA ≤
        sin (arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1)) := by
  have ⟨hpMin0, hle, hpMax1, hdiff⟩ := pMin_pMax_bounds hp hε
  have hKpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hKge1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hA_le : arcsin (Real.sqrt (pMax pHat εp)) ≤ π / 2 := arcsin_le_pi_div_two _
  have hB_nn : 0 ≤ arcsin (Real.sqrt (pMin pHat εp)) := arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hBA : arcsin (Real.sqrt (pMin pHat εp)) ≤ arcsin (Real.sqrt (pMax pHat εp)) :=
    arcsin_le_arcsin (Real.sqrt_le_sqrt hle)
  have hθMin_nn : 0 ≤ thetaMin k pHat εp := by
    rw [thetaMin_eq]; exact div_nonneg hB_nn (le_of_lt hKpos)
  have hθ_le : thetaMin k pHat εp ≤ thetaMax k pHat εp := by
    rw [thetaMin_eq, thetaMax_eq]; exact div_le_div_of_nonneg_right hBA (le_of_lt hKpos)
  have hθMax_le : thetaMax k pHat εp ≤ π / 2 := by
    rw [thetaMax_eq]
    calc
      arcsin (Real.sqrt (pMax pHat εp)) / (2 * (k : ℝ) + 1)
          ≤ (π / 2) / 1 := div_le_div₀ (by linarith [pi_pos]) hA_le zero_lt_one hKge1
      _ = π / 2 := div_one _
  have h2eps : 2 * (followingStep b k εp pHat).epsA =
      sin (thetaMax k pHat εp) - sin (thetaMin k pHat εp) := by
    rw [IntervalState.epsA_eq, followingStep_aMax, followingStep_aMin]
    ring
  rw [h2eps]
  constructor
  · have hsin_le : sin (thetaMin k pHat εp) ≤ sin (thetaMax k pHat εp) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθMax_le hθ_le
    linarith
  · have hsub1 : sin (thetaMax k pHat εp) - sin (thetaMin k pHat εp) ≤
        sin (thetaMax k pHat εp - thetaMin k pHat εp) :=
      sin_sub_le_sin_sub hθMin_nn hθ_le hθMax_le
    have hdiff_angle : thetaMax k pHat εp - thetaMin k pHat εp ≤
        arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) := by
      rw [thetaMax_eq, thetaMin_eq, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hKpos)
      calc
        arcsin (Real.sqrt (pMax pHat εp)) - arcsin (Real.sqrt (pMin pHat εp))
            ≤ arcsin (Real.sqrt (pMax pHat εp - pMin pHat εp)) :=
              arcsin_sqrt_sub_le_arcsin_sqrt_sub hpMin0 hle hpMax1
        _ ≤ arcsin (Real.sqrt (min (2 * εp) 1)) :=
              arcsin_le_arcsin (Real.sqrt_le_sqrt hdiff)
    have hrhs_le : arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) ≤ π / 2 := by
      calc
        arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1)
            ≤ (π / 2) / 1 :=
              div_le_div₀ (by linarith [pi_pos]) (arcsin_le_pi_div_two _) zero_lt_one hKge1
        _ = π / 2 := div_one _
    exact hsub1.trans
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hrhs_le hdiff_angle)

/-- **Key inequality `dise1` (`main.tex:1033`)**:
`(2k + 1) arcsin (2 ε_i^a) ≤ arcsin (√(min (2 ε^p) 1))` for all `k : ℕ`, `p̂ ∈ [0, 1]`,
`0 ≤ ε^p`. -/
theorem amplified_angle_error_le (b : ℝ) (k : ℕ) {εp pHat : ℝ}
    (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ εp) :
    (2 * (k : ℝ) + 1) * arcsin (2 * (followingStep b k εp pHat).epsA) ≤
      arcsin (Real.sqrt (min (2 * εp) 1)) := by
  have hKpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hKge1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ⟨_, hsin_le⟩ := followingStep_two_epsA_bounds b k hp hε
  have hrhs_nn : 0 ≤ arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) :=
    div_nonneg (arcsin_nonneg.mpr (Real.sqrt_nonneg _)) (le_of_lt hKpos)
  have hrhs_le : arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) ≤ π / 2 := by
    calc
      arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1)
          ≤ (π / 2) / 1 :=
            div_le_div₀ (by linarith [pi_pos]) (arcsin_le_pi_div_two _) zero_lt_one hKge1
      _ = π / 2 := div_one _
  have harcsin : arcsin (2 * (followingStep b k εp pHat).epsA) ≤
      arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) := by
    calc
      arcsin (2 * (followingStep b k εp pHat).epsA)
          ≤ arcsin (sin (arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1))) :=
            arcsin_le_arcsin hsin_le
      _ = arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1) :=
            arcsin_sin (by linarith [pi_pos]) hrhs_le
  calc
    (2 * (k : ℝ) + 1) * arcsin (2 * (followingStep b k εp pHat).epsA)
        ≤ (2 * (k : ℝ) + 1) * (arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left harcsin (le_of_lt hKpos)
    _ = arcsin (Real.sqrt (min (2 * εp) 1)) := by field_simp

/-- Corollary of `dise1` when `ε^p ≤ ε^p(q)` and `1 < q`:
`(2k + 1) arcsin (2 ε_i^a) ≤ π / (2 (q + 2))`. -/
theorem followingStep_angle_le_baseAngle (b : ℝ) (k : ℕ) {q εp pHat : ℝ}
    (hq : 1 < q) (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 ≤ εp) (hε : εp ≤ epsP q) :
    (2 * (k : ℝ) + 1) * arcsin (2 * (followingStep b k εp pHat).epsA) ≤ baseAngle q := by
  have h2eps : 2 * epsP q ≤ 1 := by linarith [(epsP_bounds hq).2]
  calc
    (2 * (k : ℝ) + 1) * arcsin (2 * (followingStep b k εp pHat).epsA)
        ≤ arcsin (Real.sqrt (min (2 * εp) 1)) := amplified_angle_error_le b k hp hε0
    _ ≤ arcsin (Real.sqrt (2 * epsP q)) :=
          arcsin_le_arcsin (Real.sqrt_le_sqrt (le_trans (min_le_left _ _) (by linarith)))
    _ = baseAngle q := arcsin_sqrt_two_epsP hq

/-- Upper bound on the first-iteration width (`main.tex:1066`):
`2 ε₁^a ≤ ε₁^p / |b₁|`. -/
theorem firstStep_two_epsA_le {b₁ εp pSum pDiff : ℝ} (hb : b₁ ≠ 0) :
    2 * (firstStep b₁ εp pSum pDiff).epsA ≤ εp / |b₁| := by
  rw [IntervalState.epsA_eq, firstStep_aMax, firstStep_aMin]
  have h1 : min ((pSum - pDiff) / (4 * b₁) + εp / |2 * b₁|) 1 ≤
      (pSum - pDiff) / (4 * b₁) + εp / |2 * b₁| := min_le_left _ _
  have h2 : (pSum - pDiff) / (4 * b₁) - εp / |2 * b₁| ≤
      max ((pSum - pDiff) / (4 * b₁) - εp / |2 * b₁|) (-1) := le_max_left _ _
  have habs : |2 * b₁| = 2 * |b₁| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcancel : 2 * (εp / |2 * b₁|) = εp / |b₁| := by
    rw [habs]
    have hbabs : |b₁| ≠ 0 := abs_ne_zero.mpr hb
    field_simp
  linarith

/-- First-iteration angle bound (`main.tex:1066, 1081`):
`arcsin (2 ε₁^a) ≤ π / (2 (q + 2))` whenever `1 < q` and `ε₁^p ≤ ε^p(q)`. -/
theorem firstStep_arcsin_two_epsA_le {q εp pSum pDiff : ℝ}
    (hq : 1 < q) (hε : εp ≤ epsP q) :
    arcsin (2 * (firstStep (b1 q) εp pSum pDiff).epsA) ≤ baseAngle q := by
  have hb0 : 0 < b1 q := (b1_bounds hq).1
  have hba := baseAngle_mem_Ioo hq
  calc
    arcsin (2 * (firstStep (b1 q) εp pSum pDiff).epsA)
        ≤ arcsin (εp / |b1 q|) := arcsin_le_arcsin (firstStep_two_epsA_le (ne_of_gt hb0))
    _ ≤ arcsin (epsP q / |b1 q|) :=
          arcsin_le_arcsin (div_le_div_of_nonneg_right hε (abs_nonneg _))
    _ = arcsin (sin (baseAngle q)) := by rw [epsP_div_abs_b1 hq]
    _ = baseAngle q := arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])

/-! ### Proposition 2: Amplification Policy (`Appendix A.2`, `eq:amplification_policy_bound`) -/

/-- **Theorem 3.1, Proposition 2 — uncapped ratio (`main.tex:504, 1045, 1081`)**:
whenever `(2 k + 1) arcsin (2 ε_i^a) ≤ π / (2 (q + 2))` and `0 < ε_i^a`, the uncapped next
Grover exponent `nextKUncapped ε_i^a` satisfies
`q ≤ (2 k_{i+1}^uncapped + 1) / (2 k + 1)`. -/
theorem ratio_uncapped_ge_q {q epsA : ℝ} (k : ℕ) (hq : 1 < q) (h0 : 0 < epsA)
    (hangle : (2 * (k : ℝ) + 1) * arcsin (2 * epsA) ≤ baseAngle q) :
    q ≤ (2 * (nextKUncapped epsA : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
  have hKpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hKge1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_pos : 0 < arcsin (2 * epsA) := arcsin_pos.mpr (by linarith)
  have hfl : π / (2 * arcsin (2 * epsA)) - 2 < 2 * (nextKUncapped epsA : ℝ) + 1 :=
    pi_div_sub_two_lt_nextKUncapped h0
  have hstep1 : π / (2 * ((2 * (k : ℝ) + 1) * arcsin (2 * epsA))) - 2 ≤
      (2 * (nextKUncapped epsA : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    have hdiv : (π / (2 * arcsin (2 * epsA)) - 2) / (2 * (k : ℝ) + 1) ≤
        (2 * (nextKUncapped epsA : ℝ) + 1) / (2 * (k : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_of_lt hfl) (le_of_lt hKpos)
    have htwo : 2 / (2 * (k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hKpos]
      linarith
    have hsplit : (π / (2 * arcsin (2 * epsA)) - 2) / (2 * (k : ℝ) + 1) =
        π / (2 * ((2 * (k : ℝ) + 1) * arcsin (2 * epsA))) - 2 / (2 * (k : ℝ) + 1) := by
      rw [sub_div, div_div]
      congr 1
      ring_nf
    linarith
  have hstep2 : q ≤ π / (2 * ((2 * (k : ℝ) + 1) * arcsin (2 * epsA))) - 2 := by
    have hden_pos : 0 < 2 * ((2 * (k : ℝ) + 1) * arcsin (2 * epsA)) := by positivity
    have hba_pos : 0 < baseAngle q := (baseAngle_mem_Ioo hq).1
    have hquot : π / (2 * baseAngle q) ≤
        π / (2 * ((2 * (k : ℝ) + 1) * arcsin (2 * epsA))) :=
      div_le_div_of_nonneg_left (le_of_lt pi_pos) hden_pos (by linarith)
    have heval : π / (2 * baseAngle q) = q + 2 := pi_div_two_mul_baseAngle hq
    linarith
  exact hstep2.trans hstep1

/-- Uncapped Proposition 2 specialized to the first iteration (`i = 1`, `k₁ = 0`,
`main.tex:1048-1082`). -/
theorem ratio_uncapped_firstStep_ge_q {q εp pSum pDiff : ℝ}
    (hq : 1 < q) (hε : εp ≤ epsP q)
    (hpos : 0 < (firstStep (b1 q) εp pSum pDiff).epsA) :
    q ≤ (2 * (nextKUncapped (firstStep (b1 q) εp pSum pDiff).epsA : ℝ) + 1) /
      (2 * (0 : ℕ) + 1) := by
  apply ratio_uncapped_ge_q 0 hq hpos
  simpa using firstStep_arcsin_two_epsA_le hq hε

/-- Uncapped Proposition 2 specialized to any subsequent iteration (`i ≥ 2`,
`main.tex:1000-1047`). -/
theorem ratio_uncapped_followingStep_ge_q (b : ℝ) (k : ℕ) {q εp pHat : ℝ}
    (hq : 1 < q) (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 ≤ εp) (hε : εp ≤ epsP q)
    (hpos : 0 < (followingStep b k εp pHat).epsA) :
    q ≤ (2 * (nextKUncapped (followingStep b k εp pHat).epsA : ℝ) + 1) / (2 * (k : ℝ) + 1) :=
  ratio_uncapped_ge_q k hq hpos (followingStep_angle_le_baseAngle b k hq hp hε0 hε)

/-! ### Proposition 3: Circuit Depth Bound (`Appendix A.3`, `eq:depth_bound`) -/

/-- **Theorem 3.1, Proposition 3 (`main.tex:508, 1085-1093`)**: running an iteration at
`k = k_I^max` deterministically achieves `ε_I^a(k_I^max) ≤ ε`, guaranteeing loop termination. -/
theorem followingStep_kMax_epsA_le (b : ℝ) {q ε εp pHat : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hp : pHat ∈ Set.Icc (0 : ℝ) 1) (hεp0 : 0 ≤ εp) (hεp : εp ≤ epsP q) :
    (followingStep b (kMax q ε) εp pHat).epsA ≤ ε := by
  have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
  have hKpos : (0 : ℝ) < (KMax q ε : ℝ) := Nat.cast_pos.mpr (KMax_pos q ε)
  have hKeq : (2 * (kMax q ε : ℝ) + 1) = (KMax q ε : ℝ) := by
    rw [KMax_eq]; push_cast; rfl
  have hangle : arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (kMax q ε : ℝ) + 1) ≤
      arcsin (2 * ε) := by
    rw [hKeq, div_le_iff₀ hKpos]
    have hnum : arcsin (Real.sqrt (min (2 * εp) 1)) ≤ arcsin (Real.sqrt (2 * epsP q)) :=
      arcsin_le_arcsin (Real.sqrt_le_sqrt (le_trans (min_le_left _ _) (by linarith)))
    have hKge : arcsin (Real.sqrt (2 * epsP q)) ≤ arcsin (2 * ε) * (KMax q ε : ℝ) := by
      have h := ratio_le_KMax q ε
      rw [div_le_iff₀ ha_pos] at h
      linarith
    exact hnum.trans hKge
  have h2eps_le := (followingStep_two_epsA_bounds b (kMax q ε) hp hεp0).2
  have hsin_mono :
      sin (arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (kMax q ε : ℝ) + 1)) ≤
        sin (arcsin (2 * ε)) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 ≤ arcsin (Real.sqrt (min (2 * εp) 1)) / (2 * (kMax q ε : ℝ) + 1) :=
        div_nonneg (arcsin_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
      linarith [pi_pos]
    · exact arcsin_le_pi_div_two _
    · exact hangle
  rw [sin_arcsin (by linarith) (by linarith)] at hsin_mono
  linarith

/-! ### Inductive Loop Invariant, Termination, and Propositions 4 & 6 -/

/-- Structural deterministic invariant satisfied by every state `s` reachable by Algorithm 1.
Captures: (1) `k₁ = 0`, (2) all `k_i ≤ k_I^max`, (3) pre-final amplification ratios `q_i ≥ q`,
(4) active-state angular bound and full ratio growth while `ε < s.epsA`, and
(5) penultimate amplification bound `K_{I-1} < baseAngle q / arcsin (2 ε)` upon termination. -/
structure ValidTrace (q ε : ℝ) (s : RQAEState) : Prop where
  /-- History is nonempty (`I ≥ 1`). -/
  kHist_ne_nil : s.kHist ≠ []
  /-- First iteration is unamplified (`k₁ = 0`). -/
  head_eq_zero : s.kHist.headD 1 = 0
  /-- Every Grover exponent is bounded by `k_I^max` (`eq:depth_bound`). -/
  all_k_le_kMax : ∀ k ∈ s.kHist, k ≤ kMax q ε
  /-- Every pre-final consecutive amplification ratio satisfies `q_i ≥ q`. -/
  preFinal_ratio_ge : ∀ idx, idx + 2 < s.kHist.length → q ≤ s.ampRatio idx
  /-- While the loop has not yet terminated (`ε < s.epsA`), every consecutive ratio so far
  satisfies `q_i ≥ q`. -/
  active_ratio_ge : ε < s.epsA → ∀ idx, idx + 1 < s.kHist.length → q ≤ s.ampRatio idx
  /-- While the loop has not yet terminated, the amplified angle bound holds:
  `(2 k_i + 1) arcsin (2 ε_i^a) ≤ π / (2 (q + 2))`. -/
  active_angle_le : ε < s.epsA → (2 * (s.lastK : ℝ) + 1) * arcsin (2 * s.epsA) ≤ baseAngle q
  /-- Whenever the loop has terminated with `I ≥ 2`, the penultimate amplification factor
  satisfies `2 k_{I-1} + 1 < baseAngle q / arcsin (2 ε)` (`main.tex:1106`). -/
  term_penult_lt : s.epsA ≤ ε → 2 ≤ s.kHist.length →
    2 * (s.kHist.getD (s.kHist.length - 2) 0 : ℝ) + 1 < baseAngle q / arcsin (2 * ε)

namespace ValidTrace

/-- Helper: `getLastD` equals `getLast?.getD` for any list and default. -/
private theorem getLastD_eq_option_getD (l : List ℕ) (d : ℕ) :
    l.getLastD d = l.getLast?.getD d := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp [List.getLast?_cons_cons]

/-- Helper: `getD` at the last index of a nonempty list equals `getLastD`. -/
private theorem getD_length_sub_one_eq_getLastD {l : List ℕ} (_hne : l ≠ []) :
    l.getD (l.length - 1) 0 = l.getLastD 0 := by
  rw [List.getD_eq_getElem?_getD, getLastD_eq_option_getD, List.getLast?_eq_getElem?]

/-- Helper: `getD` on `l ++ [k]` at an index `< l.length`. -/
private theorem getD_append_left {l : List ℕ} (k : ℕ) {i : ℕ} (hi : i < l.length) :
    (l ++ [k]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: `getD` on `l ++ [k]` at index `l.length`. -/
private theorem getD_append_right (l : List ℕ) (k : ℕ) :
    (l ++ [k]).getD l.length 0 = k := by
  simp [List.getD_eq_getElem?_getD]

/-- Helper: `getLastD` on `l ++ [k]` equals `k`. -/
private theorem getLastD_append_singleton (l : List ℕ) (k : ℕ) :
    (l ++ [k]).getLastD 0 = k := by
  rw [getLastD_eq_option_getD]
  simp

/-- Helper: `headD` on `l ++ [k]` equals `l.headD 1` when `l ≠ []`. -/
private theorem headD_append_of_ne_nil {l : List ℕ} (hne : l ≠ []) (k : ℕ) :
    (l ++ [k]).headD 1 = l.headD 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => rfl

/-- Helper: `getD 0` equals `headD 1` for a nonempty list. -/
private theorem getD_zero_eq_headD {l : List ℕ} (hne : l ≠ []) :
    l.getD 0 0 = l.headD 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => rfl

/-- The last exponent `s.lastK` is bounded by `kMax q ε` (`eq:depth_bound`). -/
theorem lastK_le_kMax {q ε : ℝ} {s : RQAEState} (h : ValidTrace q ε s) :
    s.lastK ≤ kMax q ε := by
  rw [RQAEState.lastK_eq]
  have hmem : s.kHist.getLastD 0 ∈ s.kHist := by
    rw [getLastD_eq_option_getD, List.getLast?_eq_some_getLast h.kHist_ne_nil]
    exact List.getLast_mem h.kHist_ne_nil
  exact h.all_k_le_kMax _ hmem

/-- `1 ≤ s.iter` for every valid trace. -/
theorem one_le_iter {q ε : ℝ} {s : RQAEState} (h : ValidTrace q ε s) : 1 ≤ s.iter := by
  rw [RQAEState.iter_eq]
  exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr h.kHist_ne_nil |>.ne')

/-- For an active valid trace (`ε < s.epsA`), every amplification factor `K_m = 2 k_m + 1`
satisfies `q^m ≤ K_m` (0-indexed: `m = 0` gives `K_0 = 1`). -/
theorem pow_le_ampFactor_of_active {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (h : ValidTrace q ε s) (hact : ε < s.epsA) :
    ∀ m, m < s.kHist.length → q ^ m ≤ 2 * (s.kHist.getD m 0 : ℝ) + 1 := by
  intro m hm
  induction m with
  | zero =>
    rw [pow_zero, getD_zero_eq_headD h.kHist_ne_nil, h.head_eq_zero]
    norm_num
  | succ m ih =>
    have hm' : m < s.kHist.length := Nat.lt_of_succ_lt hm
    have hih := ih hm'
    have hratio := h.active_ratio_ge hact m hm
    rw [RQAEState.ampRatio_eq] at hratio
    have hden_pos : (0 : ℝ) < 2 * (s.kHist.getD m 0 : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hden_pos] at hratio
    calc
      q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
      _ ≤ q * (2 * (s.kHist.getD m 0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
      _ ≤ 2 * (s.kHist.getD (m + 1) 0 : ℝ) + 1 := hratio

/-- Geometric growth along pre-final entries of ANY valid trace: for `m + 1 < s.kHist.length`
(so `m ≤ I - 2` in 0-based indexing), if `m ≤ j` and `j + 1 < s.kHist.length`, then
`q ^ (j - m) * (2 k_m + 1) ≤ 2 k_j + 1`. -/
theorem pow_mul_ampFactor_le_preFinal {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (h : ValidTrace q ε s) {m j : ℕ}
    (hmj : m ≤ j) (hj : j + 1 < s.kHist.length) :
    q ^ (j - m) * (2 * (s.kHist.getD m 0 : ℝ) + 1) ≤
      2 * (s.kHist.getD j 0 : ℝ) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  clear hmj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hj' : m + d + 1 < s.kHist.length := by omega
    have hih := ih hj'
    have hratio := h.preFinal_ratio_ge (m + d) (by omega)
    rw [RQAEState.ampRatio_eq] at hratio
    have hden_pos : (0 : ℝ) < 2 * (s.kHist.getD (m + d) 0 : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hden_pos] at hratio
    have heq : m + (d + 1) = m + d + 1 := by omega
    rw [heq]
    calc
      q ^ (d + 1) * (2 * (s.kHist.getD m 0 : ℝ) + 1)
          = q * (q ^ d * (2 * (s.kHist.getD m 0 : ℝ) + 1)) := by rw [pow_succ']; ring
      _ ≤ q * (2 * (s.kHist.getD (m + d) 0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
      _ ≤ 2 * (s.kHist.getD (m + d + 1) 0 : ℝ) + 1 := hratio

/-- **Active-state iteration bound**: if `ValidTrace q ε s` and `ε < s.epsA`, then
`s.iter + 1 < T(q, ε)` (`main.tex:1106-1118`). -/
theorem iter_add_one_lt_maxIter_of_active {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h : ValidTrace q ε s) (hact : ε < s.epsA) :
    (s.iter : ℝ) + 1 < maxIter q ε := by
  have hlen_pos : 0 < s.kHist.length := List.length_pos_iff.mpr h.kHist_ne_nil
  have h1 : q ^ (s.kHist.length - 1) ≤ 2 * (s.lastK : ℝ) + 1 := by
    rw [RQAEState.lastK_eq, ← getD_length_sub_one_eq_getLastD h.kHist_ne_nil]
    exact h.pow_le_ampFactor_of_active hq hact (s.kHist.length - 1) (by omega)
  have h2 : 2 * (s.lastK : ℝ) + 1 < baseAngle q / arcsin (2 * ε) := by
    have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
    have h2eps_le : 2 * s.epsA ≤ 1 := by
      have hangle := h.active_angle_le hact
      have hKge1 : (1 : ℝ) ≤ 2 * (s.lastK : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) s.lastK]
      have harc_le : arcsin (2 * s.epsA) ≤ baseAngle q := by
        have ha_nn : 0 ≤ arcsin (2 * s.epsA) := arcsin_nonneg.mpr (by linarith)
        nlinarith
      have hlt_half : arcsin (2 * s.epsA) < π / 2 := by
        linarith [(baseAngle_mem_Ioo hq).2, pi_pos]
      exact le_of_lt (arcsin_lt_pi_div_two.mp hlt_half)
    have hlt_arc : arcsin (2 * ε) < arcsin (2 * s.epsA) :=
      arcsin_lt_arcsin (by linarith) (by linarith) h2eps_le
    have hKpos : (0 : ℝ) < 2 * (s.lastK : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ ha_pos]
    calc
      (2 * (s.lastK : ℝ) + 1) * arcsin (2 * ε)
          < (2 * (s.lastK : ℝ) + 1) * arcsin (2 * s.epsA) :=
            mul_lt_mul_of_pos_left hlt_arc hKpos
      _ ≤ baseAngle q := h.active_angle_le hact
  have hpow : q ^ ((s.kHist.length - 1 : ℕ) : ℝ) < q ^ (maxIter q ε - 2) := by
    rw [rpow_natCast, rpow_maxIter_sub_two hq hε0 hε1]
    exact lt_of_le_of_lt h1 h2
  have hexp : ((s.kHist.length - 1 : ℕ) : ℝ) < maxIter q ε - 2 :=
    (rpow_lt_rpow_left_iff hq).mp hpow
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hexp
  rw [RQAEState.iter_eq]
  linarith

/-- **Proposition 4 (`eq:max_iterations_bound`, `main.tex:512, 1117`)**:
every valid trace satisfies `s.iter < T(q, ε)` whenever `1 < T(q, ε)`. -/
theorem iter_lt_maxIter {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (h : ValidTrace q ε s) :
    (s.iter : ℝ) < maxIter q ε := by
  by_cases hact : ε < s.epsA
  · linarith [h.iter_add_one_lt_maxIter_of_active hq hε0 hε1 hact]
  · have hle : s.epsA ≤ ε := le_of_not_gt hact
    by_cases hlen : s.kHist.length = 1
    · rw [RQAEState.iter_eq, hlen, Nat.cast_one]
      exact hT
    · have hlen2 : 2 ≤ s.kHist.length := by
        have := h.one_le_iter
        rw [RQAEState.iter_eq] at this
        omega
      have hpenult := h.term_penult_lt hle hlen2
      have hgrowth := h.pow_mul_ampFactor_le_preFinal hq (m := 0) (j := s.kHist.length - 2)
        (Nat.zero_le _) (by omega)
      rw [Nat.sub_zero, getD_zero_eq_headD h.kHist_ne_nil, h.head_eq_zero] at hgrowth
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at hgrowth
      have hpow : q ^ ((s.kHist.length - 2 : ℕ) : ℝ) < q ^ (maxIter q ε - 2) := by
        rw [rpow_natCast, rpow_maxIter_sub_two hq hε0 hε1]
        exact lt_of_le_of_lt hgrowth hpenult
      have hexp : ((s.kHist.length - 2 : ℕ) : ℝ) < maxIter q ε - 2 :=
        (rpow_lt_rpow_left_iff hq).mp hpow
      rw [Nat.cast_sub hlen2, Nat.cast_ofNat] at hexp
      rw [RQAEState.iter_eq]
      linarith

/-- **Key bound `eq:max_iterations_inequality` (`main.tex:1122, 1152`)**:
for any terminated valid trace with `I ≥ 2` and any intermediate index `m` (`1 ≤ m ≤ I - 2` in
0-based indexing, i.e. `m + 1 < I`), the amplification factor `K_{m+1}` satisfies
`2 k_m + 1 < q ^ (T - I + m)` (matching `∏_{j=1}^i q_j < q^{T - I + i}` with `m = i`). -/
theorem ampFactor_lt_rpow_maxIter {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h : ValidTrace q ε s) (hterm : s.epsA ≤ ε)
    {m : ℕ} (hm : m + 1 < s.kHist.length) :
    2 * (s.kHist.getD m 0 : ℝ) + 1 <
      q ^ (maxIter q ε - (s.kHist.length : ℝ) + (m : ℝ)) := by
  have hlen2 : 2 ≤ s.kHist.length := by omega
  have hpenult : 2 * (s.kHist.getD (s.kHist.length - 2) 0 : ℝ) + 1 <
      q ^ (maxIter q ε - 2) := by
    rw [rpow_maxIter_sub_two hq hε0 hε1]
    exact h.term_penult_lt hterm hlen2
  have hgrowth := h.pow_mul_ampFactor_le_preFinal hq
    (m := m) (j := s.kHist.length - 2) (by omega) (by omega)
  have hq_pos : 0 < q := by linarith
  have hpow_pos : 0 < q ^ (s.kHist.length - 2 - m) := pow_pos hq_pos _
  have hlt : 2 * (s.kHist.getD m 0 : ℝ) + 1 <
      q ^ (maxIter q ε - 2) / q ^ ((s.kHist.length - 2 - m : ℕ) : ℝ) := by
    rw [rpow_natCast, lt_div_iff₀ hpow_pos, mul_comm]
    exact lt_of_le_of_lt hgrowth hpenult
  rw [← rpow_sub hq_pos] at hlt
  have hexp : maxIter q ε - 2 - ((s.kHist.length - 2 - m : ℕ) : ℝ) =
      maxIter q ε - (s.kHist.length : ℝ) + (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hlen2]
    push_cast
    ring
  rwa [hexp] at hlt

end ValidTrace

/-! ### Preservation of `ValidTrace` Across Algorithm 1 (`firstIterPMF` and `stepPMF`) -/

/-- Every state in the support of `firstIterPMF` satisfies `ValidTrace q ε` and has `iter = 1`. -/
theorem validTrace_of_mem_support_firstIterPMF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hT : 1 < maxIter q ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (firstIterPMF O q ε γ).support) :
    ValidTrace q ε s ∧ s.iter = 1 := by
  rw [firstIterPMF_eq, PMF.mem_support_map_iff] at hs
  rcases hs with ⟨ω, _, rfl⟩
  have hεp : epsPStep q ε γ ≤ epsP q := epsPStep_le_epsP hq hT hγ0 hγ1
  refine ⟨{
    kHist_ne_nil := List.cons_ne_nil _ _
    head_eq_zero := rfl
    all_k_le_kMax := fun k hk => by
      simp only [List.mem_singleton] at hk
      subst hk
      exact Nat.zero_le _
    preFinal_ratio_ge := fun idx hidx => by simp at hidx
    active_ratio_ge := fun _ idx hidx => by simp at hidx
    active_angle_le := fun _ => by
      simp only [RQAEState.lastK_eq, List.getLastD_cons, List.getLastD_nil, Nat.cast_zero,
        mul_zero, zero_add, one_mul, RQAEState.epsA_eq]
      exact firstStep_arcsin_two_epsA_le hq hεp
    term_penult_lt := fun _ hlen => by simp at hlen
  }, by rw [RQAEState.iter_eq]; rfl⟩

/-- One step of `stepPMF` preserves `ValidTrace q ε` and advances `iter` by `1` whenever
`ε < s.epsA` (staying fixed once `s.epsA ≤ ε`). -/
theorem validTrace_stepPMF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s s' : RQAEState} (hs : ValidTrace q ε s) (hstep : s' ∈ (stepPMF O q ε γ s).support) :
    ValidTrace q ε s' ∧ (s.epsA ≤ ε → s' = s) ∧ (ε < s.epsA → s'.iter = s.iter + 1) := by
  by_cases hle : s.epsA ≤ ε
  · rw [stepPMF_of_le O q ε γ hle, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact ⟨hs, fun _ => rfl, fun hgt => absurd hgt (not_lt.mpr hle)⟩
  · have hact : ε < s.epsA := lt_of_not_ge hle
    rw [stepPMF_of_gt O q ε γ hact, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨ω, _, rfl⟩
    set kNew := nextK q ε s.epsA
    have hkNew_le : kNew ≤ kMax q ε := by
      rw [show kNew = nextK q ε s.epsA from rfl, nextK_eq]
      exact Nat.min_le_right _ _
    have hpHat : empFreq ω ∈ Set.Icc (0 : ℝ) 1 := empFreq_mem_Icc ω
    have hεp0 : 0 ≤ epsPStep q ε γ := epsPStep_nonneg q ε γ
    have hεp_le : epsPStep q ε γ ≤ epsP q := epsPStep_le_epsP hq hT hγ0 hγ1
    have hangle_new :
        (2 * (kNew : ℝ) + 1) *
            arcsin (2 * (followingStep (-s.aMin) kNew (epsPStep q ε γ) (empFreq ω)).epsA) ≤
          baseAngle q :=
      followingStep_angle_le_baseAngle (-s.aMin) kNew hq hpHat hεp0 hεp_le
    have hlast_angle : (2 * (s.lastK : ℝ) + 1) * arcsin (2 * s.epsA) ≤ baseAngle q :=
      hs.active_angle_le hact
    have hpenult_lt : 2 * (s.lastK : ℝ) + 1 < baseAngle q / arcsin (2 * ε) := by
      have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
      have hKge1 : (1 : ℝ) ≤ 2 * (s.lastK : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) s.lastK]
      have h2eps_le : 2 * s.epsA ≤ 1 := by
        have ha_nn : 0 ≤ arcsin (2 * s.epsA) := arcsin_nonneg.mpr (by linarith)
        have harc_le : arcsin (2 * s.epsA) ≤ baseAngle q := by nlinarith
        exact le_of_lt (arcsin_lt_pi_div_two.mp (by linarith [(baseAngle_mem_Ioo hq).2, pi_pos]))
      have hlt_arc : arcsin (2 * ε) < arcsin (2 * s.epsA) :=
        arcsin_lt_arcsin (by linarith) (by linarith) h2eps_le
      have hKpos : (0 : ℝ) < 2 * (s.lastK : ℝ) + 1 := by positivity
      rw [lt_div_iff₀ ha_pos]
      exact (mul_lt_mul_of_pos_left hlt_arc hKpos).trans_le hlast_angle
    have hratio_uncapped :
        q ≤ (2 * (nextKUncapped s.epsA : ℝ) + 1) / (2 * (s.lastK : ℝ) + 1) :=
      ratio_uncapped_ge_q s.lastK hq (by linarith) hlast_angle
    have hlen_pos : 0 < s.kHist.length := List.length_pos_iff.mpr hs.kHist_ne_nil
    refine ⟨{
      kHist_ne_nil := by simp
      head_eq_zero := by
        rw [RQAEState.advance_kHist, ValidTrace.headD_append_of_ne_nil hs.kHist_ne_nil,
          hs.head_eq_zero]
      all_k_le_kMax := fun k hk => by
        rw [RQAEState.advance_kHist, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact hs.all_k_le_kMax k hk
        · exact hkNew_le
      preFinal_ratio_ge := fun idx hidx => by
        rw [RQAEState.advance_kHist, List.length_append, List.length_singleton] at hidx
        have hidx' : idx + 1 < s.kHist.length := by omega
        rw [RQAEState.ampRatio_eq, RQAEState.advance_kHist,
          ValidTrace.getD_append_left kNew hidx',
          ValidTrace.getD_append_left kNew (by omega), ← RQAEState.ampRatio_eq]
        exact hs.active_ratio_ge hact idx hidx'
      active_ratio_ge := fun hact' idx hidx => by
        rw [RQAEState.advance_kHist, List.length_append, List.length_singleton] at hidx
        by_cases hlt : idx + 1 < s.kHist.length
        · rw [RQAEState.ampRatio_eq, RQAEState.advance_kHist,
            ValidTrace.getD_append_left kNew hlt,
            ValidTrace.getD_append_left kNew (by omega), ← RQAEState.ampRatio_eq]
          exact hs.active_ratio_ge hact idx hlt
        · have heq : idx + 1 = s.kHist.length := by omega
          have hidx_eq : idx = s.kHist.length - 1 := by omega
          have hkNew_eq : kNew = nextKUncapped s.epsA := by
            by_contra hne
            have hcap : kNew = kMax q ε := by
              have hdef : kNew = min (nextKUncapped s.epsA) (kMax q ε) := nextK_eq q ε s.epsA
              rw [hdef] at hne ⊢
              exact (min_choice (nextKUncapped s.epsA) (kMax q ε)).resolve_left hne
            have hterm' : (s.advance kNew
                (followingStep (-s.aMin) kNew (epsPStep q ε γ) (empFreq ω))).epsA ≤ ε := by
              rw [RQAEState.epsA_eq, RQAEState.advance_interval, hcap]
              exact followingStep_kMax_epsA_le (-s.aMin) hε0 hε1 hpHat hεp0 hεp_le
            exact not_lt.mpr hterm' hact'
          rw [RQAEState.ampRatio_eq, RQAEState.advance_kHist, heq,
            ValidTrace.getD_append_right, hidx_eq,
            ValidTrace.getD_append_left kNew (by omega),
            ValidTrace.getD_length_sub_one_eq_getLastD hs.kHist_ne_nil,
            ← RQAEState.lastK_eq, hkNew_eq]
          exact hratio_uncapped
      active_angle_le := fun _ => by
        rw [RQAEState.lastK_eq, RQAEState.advance_kHist, ValidTrace.getLastD_append_singleton,
          RQAEState.epsA_eq, RQAEState.advance_interval]
        exact hangle_new
      term_penult_lt := fun _ _ => by
        rw [RQAEState.advance_kHist, List.length_append, List.length_singleton]
        have hsub : s.kHist.length + 1 - 2 = s.kHist.length - 1 := by omega
        rw [hsub, ValidTrace.getD_append_left kNew (by omega),
          ValidTrace.getD_length_sub_one_eq_getLastD hs.kHist_ne_nil, ← RQAEState.lastK_eq]
        exact hpenult_lt
    }, fun hle' => absurd hact (not_lt.mpr hle'), fun _ => by
      simp [RQAEState.iter_eq]⟩

/-- After `r` iterations of `stepPMF` starting from `firstIterPMF`, every state `s` in the support
satisfies `ValidTrace q ε s`, and either it has already terminated (`s.epsA ≤ ε`) or
`s.iter = r + 1`. -/
theorem validTrace_iterBind {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (r : ℕ) {s : RQAEState}
    (hs : s ∈ (iterBind (stepPMF O q ε γ) r (firstIterPMF O q ε γ)).support) :
    ValidTrace q ε s ∧ (s.epsA ≤ ε ∨ s.iter = r + 1) := by
  induction r generalizing s with
  | zero =>
    rw [iterBind_zero] at hs
    have ⟨hv, hit⟩ := validTrace_of_mem_support_firstIterPMF O hq hT hγ0 hγ1 hs
    exact ⟨hv, Or.inr hit⟩
  | succ r ih =>
    rw [iterBind_succ_right, PMF.mem_support_bind_iff] at hs
    rcases hs with ⟨s₀, hs₀, hstep⟩
    have ⟨hv₀, hdisj₀⟩ := ih hs₀
    have ⟨hv, hfix, hinc⟩ := validTrace_stepPMF O hq hε0 hε1 hT hγ0 hγ1 hv₀ hstep
    refine ⟨hv, ?_⟩
    by_cases hle : s₀.epsA ≤ ε
    · rw [hfix hle]
      exact Or.inl hle
    · have hact : ε < s₀.epsA := lt_of_not_ge hle
      have hit₀ : s₀.iter = r + 1 := hdisj₀.resolve_left hle
      exact Or.inr (by rw [hinc hact, hit₀])

/-- Every state in the support of `rqaePMF` satisfies `ValidTrace q ε s`. -/
theorem rqaePMF_validTrace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    ValidTrace q ε s := by
  rw [rqaePMF_eq] at hs
  exact (validTrace_iterBind O hq hε0 hε1 hT hγ0 hγ1 (maxIterNat q ε - 1) hs).1

/-- **Deterministic termination**: every state `s ∈ (rqaePMF O q ε γ).support` has already
terminated with `s.epsA ≤ ε`. -/
theorem rqaePMF_terminated {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    s.epsA ≤ ε := by
  rw [rqaePMF_eq] at hs
  have ⟨hv, hdisj⟩ := validTrace_iterBind O hq hε0 hε1 hT hγ0 hγ1 (maxIterNat q ε - 1) hs
  by_contra hnot
  have hact : ε < s.epsA := lt_of_not_ge hnot
  have hit : s.iter = maxIterNat q ε := by
    have h1 := (maxIterNat_bounds hT).1
    have h2 := hdisj.resolve_left hnot
    omega
  have hlt := hv.iter_add_one_lt_maxIter_of_active hq hε0 hε1 hact
  rw [hit, maxIterNat_add_one hT] at hlt
  exact not_lt.mpr (Nat.le_ceil (maxIter q ε)) hlt

/-- **Theorem 3.1, Proposition 3 (`eq:depth_bound`, `main.tex:508`)**:
every state in the support of `rqaePMF` satisfies `s.lastK ≤ k_I^max`. -/
theorem rqaePMF_lastK_le_kMax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    s.lastK ≤ kMax q ε :=
  (rqaePMF_validTrace O hq hε0 hε1 hT hγ0 hγ1 hs).lastK_le_kMax

/-- **Theorem 3.1, Proposition 4 (`eq:max_iterations_bound`, `main.tex:512`)**:
every state in the support of `rqaePMF` finishes in strictly fewer than `T(q, ε)` iterations:
`1 ≤ s.iter` and `(s.iter : ℝ) < T(q, ε)`. -/
theorem rqaePMF_iter_lt_maxIter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    1 ≤ s.iter ∧ (s.iter : ℝ) < maxIter q ε := by
  have hv := rqaePMF_validTrace O hq hε0 hε1 hT hγ0 hγ1 hs
  exact ⟨hv.one_le_iter, hv.iter_lt_maxIter hq hε0 hε1 hT⟩

/-- **Theorem 3.1, Proposition 2 on Algorithm 1 traces (`eq:amplification_policy_bound`)**:
for every pre-final step `idx` (`idx + 2 < s.iter`), `q ≤ s.ampRatio idx`. -/
theorem rqaePMF_preFinal_ratio_ge_q {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support)
    {idx : ℕ} (hidx : idx + 2 < s.iter) :
    q ≤ s.ampRatio idx := by
  rw [RQAEState.iter_eq] at hidx
  exact (rqaePMF_validTrace O hq hε0 hε1 hT hγ0 hγ1 hs).preFinal_ratio_ge idx hidx

/-! ### Proposition 6: Oracle Call Upper Bounds (`Appendix A.6`, `eq:oracle_bound`) -/

/-- Geometric series identity for `∑_{m=1}^{I-2} q^{T - I + m} < q^{T - 1} / (q - 1)`
(`main.tex:1152-1158`). -/
private theorem geom_sum_intermediate_lt {q T : ℝ} (hq : 1 < q) (I : ℕ) (hI : 2 ≤ I) :
    (∑ m ∈ Finset.Ico 1 (I - 1), q ^ (T - (I : ℝ) + (m : ℝ))) < q ^ (T - 1) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hsum :
      (∑ m ∈ Finset.Ico 1 (I - 1), q ^ (T - (I : ℝ) + (m : ℝ))) * (q - 1) =
        q ^ (T - 1) - q ^ (T - (I : ℝ) + 1) := by
    have hfactor :
        ∑ m ∈ Finset.Ico 1 (I - 1), q ^ (T - (I : ℝ) + (m : ℝ)) =
          q ^ (T - (I : ℝ) + 1) * ∑ j ∈ Finset.range (I - 2), q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_Ico] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [← rpow_natCast, ← rpow_add hq0]
        congr 1
        rw [Nat.cast_sub hm.1, Nat.cast_one]
        ring
    rw [hfactor, mul_assoc, geom_sum_mul q (I - 2)]
    rw [mul_sub, mul_one, ← rpow_natCast, ← rpow_add hq0]
    congr 2
    rw [Nat.cast_sub hI, Nat.cast_ofNat]
    ring
  rw [lt_div_iff₀ hq1, hsum]
  linarith [rpow_pos_of_pos hq0 (T - (I : ℝ) + 1)]

/-- Sum of intermediate amplification factors `∑_{m=1}^{I-2} (2 k_m + 1) < q^{T - 2} (q / (q - 1))`
for any terminated valid trace with `I ≥ 2`. -/
private theorem sum_intermediate_ampFactors_lt {q ε : ℝ} {s : RQAEState}
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h : ValidTrace q ε s) (hterm : s.epsA ≤ ε) (hI : 2 ≤ s.kHist.length) :
    (∑ m ∈ Finset.Ico 1 (s.kHist.length - 1), (2 * (s.kHist.getD m 0 : ℝ) + 1)) <
      q ^ (maxIter q ε - 2) * (q / (q - 1)) := by
  have hle :
      (∑ m ∈ Finset.Ico 1 (s.kHist.length - 1), (2 * (s.kHist.getD m 0 : ℝ) + 1)) ≤
        ∑ m ∈ Finset.Ico 1 (s.kHist.length - 1),
          q ^ (maxIter q ε - (s.kHist.length : ℝ) + (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    exact le_of_lt (h.ampFactor_lt_rpow_maxIter hq hε0 hε1 hterm (by omega))
  have hlt := geom_sum_intermediate_lt hq s.kHist.length hI (T := maxIter q ε)
  have hrew : q ^ (maxIter q ε - 1) / (q - 1) = q ^ (maxIter q ε - 2) * (q / (q - 1)) := by
    have hq0 : 0 < q := by linarith
    have hexp : maxIter q ε - 1 = (maxIter q ε - 2) + 1 := by ring
    rw [hexp, rpow_add hq0, rpow_one]
    ring
  exact lt_of_le_of_lt hle (by rwa [hrew] at hlt)

/-- Decomposition of `s.kHist.sum` into intermediate amplification factors and `lastK`
(`main.tex:1144`). -/
private theorem sum_kHist_decomp {l : List ℕ} (hl : 2 ≤ l.length) (hhead : l.headD 1 = 0) :
    2 * (l.sum : ℝ) =
      (1 - (l.length : ℝ)) +
        (∑ m ∈ Finset.Ico 1 (l.length - 1), (2 * (l.getD m 0 : ℝ) + 1)) +
        (2 * (l.getLastD 0 : ℝ) + 1) := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsum_all :
      (∑ m ∈ Finset.range l.length, (2 * (l.getD m 0 : ℝ) + 1)) =
        2 * (l.sum : ℝ) + (l.length : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    congr 2
    have hnat : ∑ m ∈ Finset.range l.length, l.getD m 0 = l.sum := by
      clear hl hhead hne
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.length_cons, List.sum_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [ih, add_comm]
    exact_mod_cast hnat
  have hsplit :
      (∑ m ∈ Finset.range l.length, (2 * (l.getD m 0 : ℝ) + 1)) =
        (2 * (l.getD 0 0 : ℝ) + 1) +
          (∑ m ∈ Finset.Ico 1 (l.length - 1), (2 * (l.getD m 0 : ℝ) + 1)) +
          (2 * (l.getD (l.length - 1) 0 : ℝ) + 1) := by
    have h1 : Finset.range l.length = insert (l.length - 1) (Finset.range (l.length - 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    have h2 : Finset.range (l.length - 1) = insert 0 (Finset.Ico 1 (l.length - 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
    ring
  rw [ValidTrace.getD_zero_eq_headD hne, hhead,
    ValidTrace.getD_length_sub_one_eq_getLastD hne] at hsplit
  simp only [Nat.cast_zero, mul_zero, zero_add] at hsplit
  linarith

/-- Decomposition of `(s.kHist.map (fun k => 2 * k + 1)).sum` into `1 + intermediate + K_I`
(`main.tex:1190`). -/
private theorem sum_map_ampFactor_decomp {l : List ℕ} (hl : 2 ≤ l.length) (hhead : l.headD 1 = 0) :
    (((l.map (fun k : ℕ => 2 * k + 1)).sum : ℕ) : ℝ) =
      1 + (∑ m ∈ Finset.Ico 1 (l.length - 1), (2 * (l.getD m 0 : ℝ) + 1)) +
        (2 * (l.getLastD 0 : ℝ) + 1) := by
  have hmap_sum : (l.map (fun k : ℕ => 2 * k + 1)).sum = 2 * l.sum + l.length := by
    clear hl hhead
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  have h1 := sum_kHist_decomp hl hhead
  have hcast : (((l.map (fun k : ℕ => 2 * k + 1)).sum : ℕ) : ℝ) =
      2 * (l.sum : ℝ) + (l.length : ℝ) := by
    exact_mod_cast hmap_sum
  linarith

/-- Intermediate Grover-call upper bound (`main.tex:1164`):
`N_oracle < (N_i / 2) * K_I^max * (1 + q / (q - 1))`. -/
theorem validTrace_groverCalls_lt_intermediate {q ε γ : ℝ} {s : RQAEState}
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : ValidTrace q ε s) (hterm : s.epsA ≤ ε) :
    (s.groverCalls (numShots q ε γ) : ℝ) <
      ((numShots q ε γ : ℝ) / 2) * (KMax q ε : ℝ) * (1 + q / (q - 1)) := by
  have hN_pos : (0 : ℝ) < (numShots q ε γ : ℝ) := Nat.cast_pos.mpr (numShots_pos hq hT hγ0 hγ1)
  have hKMax_pos : (0 : ℝ) < (KMax q ε : ℝ) := Nat.cast_pos.mpr (KMax_pos q ε)
  have hq1 : 0 < q - 1 := by linarith
  have hfac_pos : 0 < 1 + q / (q - 1) := by positivity
  rw [RQAEState.groverCalls_eq, Nat.cast_mul]
  by_cases hlen : s.kHist.length = 1
  · have hsum0 : s.kHist.sum = 0 := by
      cases hs : s.kHist with
      | nil => exact absurd hs h.kHist_ne_nil
      | cons a t =>
        have ht : t = [] := by
          rw [hs, List.length_cons] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        have ha : a = 0 := by
          have := h.head_eq_zero
          rw [hs] at this
          exact this
        subst ht ha
        simp
    rw [hsum0, Nat.cast_zero, mul_zero]
    positivity
  · have hI : 2 ≤ s.kHist.length := by
      have := h.one_le_iter
      rw [RQAEState.iter_eq] at this
      omega
    have hdecomp := sum_kHist_decomp hI h.head_eq_zero
    have hinter := sum_intermediate_ampFactors_lt hq hε0 hε1 h hterm hI
    have hqT_le_KMax : q ^ (maxIter q ε - 2) ≤ (KMax q ε : ℝ) := by
      rw [rpow_maxIter_sub_two hq hε0 hε1, ← arcsin_sqrt_two_epsP hq]
      exact ratio_le_KMax q ε
    have hlast_le : 2 * (s.kHist.getLastD 0 : ℝ) + 1 ≤ (KMax q ε : ℝ) := by
      have hlk := h.lastK_le_kMax
      rw [RQAEState.lastK_eq] at hlk
      rw [KMax_eq]
      have : (s.kHist.getLastD 0 : ℝ) ≤ (kMax q ε : ℝ) := by exact_mod_cast hlk
      push_cast
      linarith
    have h1sub : 1 - (s.kHist.length : ℝ) ≤ 0 := by
      have : (2 : ℝ) ≤ (s.kHist.length : ℝ) := by exact_mod_cast hI
      linarith
    have h2sum_lt : 2 * (s.kHist.sum : ℝ) < (KMax q ε : ℝ) * (1 + q / (q - 1)) := by
      have hterm1 : q ^ (maxIter q ε - 2) * (q / (q - 1)) ≤ (KMax q ε : ℝ) * (q / (q - 1)) :=
        mul_le_mul_of_nonneg_right hqT_le_KMax (by positivity)
      linarith
    nlinarith

/-- **Theorem 3.1, Proposition 6 (`eq:oracle_bound`, `main.tex:521, 1184`)**:
every state in the support of `rqaePMF` satisfies the closed-form Grover oracle call bound
`N_oracle < oracleBound q ε γ`. -/
theorem rqaePMF_groverCalls_lt_oracleBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    (s.groverCalls (numShots q ε γ) : ℝ) < oracleBound q ε γ := by
  have hv := rqaePMF_validTrace O hq hε0 hε1 hT hγ0 hγ1 hs
  have hterm := rqaePMF_terminated O hq hε0 hε1 hT hγ0 hγ1 hs
  have h1 := validTrace_groverCalls_lt_intermediate hq hε0 hε1 hT hγ0 hγ1 hv hterm
  have hN_lt := numShots_lt_nMax hq hT hγ0 hγ1
  have hK_lt := KMax_lt hq hε0 hε1
  have hεp0 : 0 < epsP q := (epsP_bounds hq).1
  have hlog_pos : 0 < Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) := by
    apply Real.log_pos
    rw [one_lt_div hγ0]
    have hsq : 1 ≤ Real.sqrt (Real.exp 1) := by
      rw [Real.one_le_sqrt]
      exact Real.one_le_exp (by norm_num)
    nlinarith
  have hKMax_pos : (0 : ℝ) < (KMax q ε : ℝ) := Nat.cast_pos.mpr (KMax_pos q ε)
  have hfac_pos : 0 < 1 + q / (q - 1) := by
    have : 0 < q - 1 := by linarith
    positivity
  have hstep2 :
      ((numShots q ε γ : ℝ) / 2) * (KMax q ε : ℝ) * (1 + q / (q - 1)) <
        ((1 / (2 * epsP q ^ 2)) *
          Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) / 2) *
          (KMax q ε : ℝ) * (1 + q / (q - 1)) := by
    have hdiv : (numShots q ε γ : ℝ) / 2 <
        (1 / (2 * epsP q ^ 2)) * Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) / 2 :=
      div_lt_div_of_pos_right hN_lt (by norm_num)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdiv hKMax_pos) hfac_pos
  have hstep3 :
      ((1 / (2 * epsP q ^ 2)) *
          Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) / 2) *
          (KMax q ε : ℝ) * (1 + q / (q - 1)) <
        oracleBound q ε γ := by
    rw [oracleBound_eq_epsP_maxIter hq]
    have hcoef_eq :
        ((1 / (2 * epsP q ^ 2)) *
            Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) / 2) =
          (1 / (2 * epsP q) ^ 2) *
            Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) := by
      field_simp
    rw [hcoef_eq]
    have hcoef_pos : 0 < (1 / (2 * epsP q) ^ 2) *
        Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hK_lt hcoef_pos) hfac_pos
  exact h1.trans (hstep2.trans hstep3)

/-- **Appendix A.6 total `A`/`A†` oracle call bound (`main.tex:1198`)**:
every state in the support of `rqaePMF` satisfies
`N_oracle^A = ∑_{i=1}^I N_i (2 k_i + 1) < N_i (1 + (1 + q / (q - 1)) K_I^max)`. -/
theorem rqaePMF_oracleCalls_lt_oracleABound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ (rqaePMF O q ε γ).support) :
    (s.oracleCalls (numShots q ε γ) : ℝ) < oracleABound q ε γ := by
  have hv := rqaePMF_validTrace O hq hε0 hε1 hT hγ0 hγ1 hs
  have hterm := rqaePMF_terminated O hq hε0 hε1 hT hγ0 hγ1 hs
  have hN_pos : (0 : ℝ) < (numShots q ε γ : ℝ) := Nat.cast_pos.mpr (numShots_pos hq hT hγ0 hγ1)
  have hKMax_pos : (0 : ℝ) < (KMax q ε : ℝ) := Nat.cast_pos.mpr (KMax_pos q ε)
  have hfac_pos : 0 < 1 + q / (q - 1) := by
    have : 0 < q - 1 := by linarith
    positivity
  rw [RQAEState.oracleCalls_eq, Nat.cast_mul, oracleABound_eq]
  refine mul_lt_mul_of_pos_left ?_ hN_pos
  by_cases hlen : s.kHist.length = 1
  · have hsum1 : (s.kHist.map (fun k => 2 * k + 1)).sum = 1 := by
      cases hs' : s.kHist with
      | nil => exact absurd hs' hv.kHist_ne_nil
      | cons a t =>
        have ht : t = [] := by
          rw [hs', List.length_cons] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        have ha : a = 0 := by
          have := hv.head_eq_zero
          rw [hs'] at this
          exact this
        subst ht ha
        simp
    rw [hsum1, Nat.cast_one]
    have : 0 < (1 + q / (q - 1)) * (KMax q ε : ℝ) := mul_pos hfac_pos hKMax_pos
    linarith
  · have hI : 2 ≤ s.kHist.length := by
      have := hv.one_le_iter
      rw [RQAEState.iter_eq] at this
      omega
    have hdecomp := sum_map_ampFactor_decomp hI hv.head_eq_zero
    have hinter := sum_intermediate_ampFactors_lt hq hε0 hε1 hv hterm hI
    have hqT_le_KMax : q ^ (maxIter q ε - 2) ≤ (KMax q ε : ℝ) := by
      rw [rpow_maxIter_sub_two hq hε0 hε1, ← arcsin_sqrt_two_epsP hq]
      exact ratio_le_KMax q ε
    have hlast_le : 2 * (s.kHist.getLastD 0 : ℝ) + 1 ≤ (KMax q ε : ℝ) := by
      have hlk := hv.lastK_le_kMax
      rw [RQAEState.lastK_eq] at hlk
      rw [KMax_eq]
      have : (s.kHist.getLastD 0 : ℝ) ≤ (kMax q ε : ℝ) := by exact_mod_cast hlk
      push_cast
      linarith
    have hterm1 : q ^ (maxIter q ε - 2) * (q / (q - 1)) ≤ (KMax q ε : ℝ) * (q / (q - 1)) :=
      mul_le_mul_of_nonneg_right hqT_le_KMax (by
        have : 0 < q - 1 := by linarith
        positivity)
    linarith

/-! ### Section 3.2 Remark (`eq:qset`, `main.tex:948-952`) -/

/-- **Section 3.2 analytical remark (`main.tex:948-952`, eq. `qset`)**:
when `q = 20` and `k₁ = 0`, any natural exponent `k₂` satisfying
`(2 k₂ + 1) / (2 k₁ + 1) ≥ 20` must satisfy `k₂ ≥ 10`. -/
theorem min_k2_of_q_eq_20 {k₂ : ℕ}
    (hq : (20 : ℝ) ≤ (2 * (k₂ : ℝ) + 1) / (2 * (0 : ℕ) + 1)) :
    10 ≤ k₂ := by
  have hk : (19 : ℝ) ≤ 2 * (k₂ : ℝ) := by
    norm_num at hq
    linarith
  have hcast : (10 : ℕ) ≤ k₂ := by
    by_contra hlt
    have hle : k₂ ≤ 9 := by omega
    have hleR : (k₂ : ℝ) ≤ 9 := by exact_mod_cast hle
    linarith
  exact hcast

end Papers.arxiv_2204_13641
