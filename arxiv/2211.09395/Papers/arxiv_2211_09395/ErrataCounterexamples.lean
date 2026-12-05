module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer,
   "Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
   Systems", arXiv:2211.09395 (v1), https://arxiv.org/abs/2211.09395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09395.BisectionAlgorithm

/-!
# Counterexamples for Compiled Source Statement Discrepancies

Provides concrete, genuine-carrier counterexamples demonstrating the three mathematical
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2211.09395v1`:

1. `erratum_mlDetector_missing_log`: In `eqn:ML_detector` (line 137), `eqn:ML_detector_splitted`
   (line 172), and `eqn:ML_detector_splitted2` (line 202), replacing `- M ln(σ² + ‖s‖²)` by
   `- M (σ² + ‖s‖²)` reverses the ML decision between two valid multi-level constellation points
   satisfying the average unit power constraint (`K = 2, M = 1, σ² = 1`).
2. `erratum_klDef_missing_log`: In `eq:KL_def` (line 145), omitting `\ln` inside
   `M⁻¹ E_{f(Y|s_i)}[f(Y|s_i)/f(Y|s_k)]` yields `1` instead of `0` when `s_i = s_k` (`M = 1, K = 1,
   σ² = 1`).
3. `erratum_alg1_upper_bracket_insufficient`: In Algorithm 1 (`alg.1`, line 273), the parameter
   inequality `(1 - r_u^{2^{l_α}}) / (1 - r_u) ≤ 2^{l_α} (1 + σ²) / σ²` only enforces
   `α_0²(r_u) ≥ 0` (`r_u ≤ r_max`), not `r_star ≤ r_u`; at `N = 2, σ² = 1, T_v = 1 / 2`,
   `r_u = 11 / 10`, the condition holds yet `r_u < r_star` and Algorithm 1 never updates `r_u`.

## Source correspondence

- `main-Final.tex`:
  - `erratum_mlDetector_missing_log`: `eqn:ML_detector` (line 137), `eqn:ML_detector_splitted`
    (line 172), `eqn:ML_detector_splitted2` (line 202).
  - `erratum_klDef_missing_log`: `eq:KL_def` (line 145).
  - `erratum_alg1_upper_bracket_insufficient`: `alg.1` (line 273).
-/

namespace Papers.arxiv_2211_09395

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Missing logarithm in `eqn:ML_detector` / `eqn:ML_detector_splitted` -/

/-- Counterexample showing that `paperMLScore` (which omits `ln` in `- M ln(σ² + ‖s‖²)`) can
strictly prefer a lower-likelihood constellation point over a higher-likelihood constellation point
under all standing system assumptions (`M = 1, K = 2, σ² = 1`, unit direction `v = ![1, 0]`, and
amplitudes `α₁ = √(1/2), α₂ = √(3/2)` with average power `1`). -/
theorem erratum_mlDetector_missing_log :
    let v : Fin 2 → ℂ := ![1, 0]
    let α₁ : ℝ := Real.sqrt (1 / 2)
    let α₂ : ℝ := Real.sqrt (3 / 2)
    let s₁ : Fin 2 → ℂ := (α₁ : ℂ) • v
    let s₂ : Fin 2 → ℂ := (α₂ : ℂ) • v
    let Y : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(Real.sqrt 3 : ℂ), 0]]
    sqNorm v = 1 ∧
      0 < α₁ ∧ α₁ < α₂ ∧
      (2 : ℝ)⁻¹ * (α₁ ^ 2 + α₂ ^ 2) = 1 ∧
      paperMLScore 1 Y s₂ < paperMLScore 1 Y s₁ ∧
      exactLogLikelihoodScore 1 Y s₁ < exactLogLikelihoodScore 1 Y s₂ ∧
      condPdf 1 2 1 s₁ Y < condPdf 1 2 1 s₂ Y := by
  intro v α₁ α₂ s₁ s₂ Y
  have hv : sqNorm v = 1 := by
    simp [v, sqNorm_def, Fin.sum_univ_two]
  have hα₁_pos : 0 < α₁ := Real.sqrt_pos.mpr (by norm_num)
  have hα₁_sq : α₁ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hα₂_sq : α₂ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hα_lt : α₁ < α₂ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpow : (2 : ℝ)⁻¹ * (α₁ ^ 2 + α₂ ^ 2) = 1 := by
    rw [hα₁_sq, hα₂_sq]
    norm_num
  have hquad : signalQuadForm Y v = 3 := by
    rw [signalQuadForm_eq_sum_normSq]
    simp only [Y, v, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_one, star_zero, mul_one, mul_zero, add_zero, Complex.normSq_ofReal]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hpaper₁ : paperMLScore 1 Y s₁ = -(1 / 2 : ℝ) := by
    dsimp only [s₁]
    rw [paperMLScore_polar 1 Y α₁ hv, hα₁_sq, hquad]
    norm_num
  have hpaper₂ : paperMLScore 1 Y s₂ = -(7 / 10 : ℝ) := by
    dsimp only [s₂]
    rw [paperMLScore_polar 1 Y α₂ hv, hα₂_sq, hquad]
    norm_num
  have hexact₁ : exactLogLikelihoodScore 1 Y s₁ = 1 - Real.log (3 / 2) := by
    dsimp only [s₁]
    rw [exactLogLikelihoodScore_polar 1 Y α₁ hv, hα₁_sq, hquad]
    norm_num
  have hexact₂ : exactLogLikelihoodScore 1 Y s₂ = 9 / 5 - Real.log (5 / 2) := by
    dsimp only [s₂]
    rw [exactLogLikelihoodScore_polar 1 Y α₂ hv, hα₂_sq, hquad]
    norm_num
  have hexact_lt : exactLogLikelihoodScore 1 Y s₁ < exactLogLikelihoodScore 1 Y s₂ := by
    rw [hexact₁, hexact₂]
    have hlog_div : Real.log (5 / 2) - Real.log (3 / 2) = Real.log (5 / 3) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog_ub : Real.log (5 / 3) ≤ 5 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hpdf_lt : condPdf 1 2 1 s₁ Y < condPdf 1 2 1 s₂ Y := by
    have hK : 1 ≤ (2 : ℕ) := by decide
    have hσ : (0 : ℝ) < 1 := zero_lt_one
    rw [← Real.log_lt_log_iff (condPdf_pos hK hσ s₁ Y) (condPdf_pos hK hσ s₂ Y), ← sub_neg]
    have hsub := log_condPdf_sub_eq hK hσ Y s₁ s₂
    linarith
  refine ⟨hv, hα₁_pos, hα_lt, hpow, ?_, hexact_lt, hpdf_lt⟩
  linarith

/-! ### 2. Missing logarithm in `eq:KL_def` -/

/-- Counterexample showing that the literal integral `M⁻¹ ∫ Y, f(Y | s) / f(Y | s) dY` displayed
in `eq:KL_def` (line 145, omitting `\ln` inside the expectation) evaluates to `1` rather than `0`
at `s_i = s_k = ![1]` (`M = 1, K = 1, σ² = 1`), whereas the true relative entropy per antenna is
`0`. -/
theorem erratum_klDef_missing_log :
    let s : Fin 1 → ℂ := ![1]
    sqNorm s = 1 ∧
      (1 : ℝ)⁻¹ *
          (∫ Y : Matrix (Fin 1) (Fin 1) ℂ,
            condPdf 1 1 1 s Y / condPdf 1 1 1 s Y ∂simoCondMeasure 1 1 1 s) = 1 ∧
      (1 : ℝ)⁻¹ *
          (InformationTheory.klDiv (simoCondMeasure 1 1 1 s) (simoCondMeasure 1 1 1 s)).toReal =
        0 ∧
      gaussianKLPerAntenna 1 s s = 0 := by
  intro s
  have hs : sqNorm s = 1 := by
    simp [s, sqNorm_def]
  have hK : 1 ≤ (1 : ℕ) := le_rfl
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hquot :
      (fun Y : Matrix (Fin 1) (Fin 1) ℂ ↦ condPdf 1 1 1 s Y / condPdf 1 1 1 s Y) =
        fun _ ↦ (1 : ℝ) := by
    funext Y
    exact div_self (condPdf_pos hK hσ s Y).ne'
  have hint :
      (1 : ℝ)⁻¹ *
          (∫ Y : Matrix (Fin 1) (Fin 1) ℂ,
            condPdf 1 1 1 s Y / condPdf 1 1 1 s Y ∂simoCondMeasure 1 1 1 s) = 1 := by
    rw [hquot, integral_const, probReal_univ]
    norm_num
  have hkl :
      (1 : ℝ)⁻¹ *
          (InformationTheory.klDiv (simoCondMeasure 1 1 1 s) (simoCondMeasure 1 1 1 s)).toReal =
        0 := by
    rw [InformationTheory.klDiv_self]
    simp
  have hgkl : gaussianKLPerAntenna 1 s s = 0 := by
    have h0 := toReal_klDiv_simoCondMeasure le_rfl hK hσ s s
    simpa [hkl] using h0.symm
  exact ⟨hs, hint, hkl, hgkl⟩

/-! ### 3. Incomplete upper-bracket condition in Algorithm 1 (`alg.1`, line 273) -/

/-- Counterexample showing that satisfying the Algorithm 1 parameter condition
`(1 - r_u^{2^{l_α}}) / (1 - r_u) ≤ 2^{l_α} (1 + σ²) / σ²` (`alg.1`, line 273) does not guarantee
that `[r_l, r_u]` brackets `r_star`: for `N = 2` (`l_α = 1`), `σ² = 1`, `T_v = 1 / 2`, `r_l = 1`,
and `r_u = 11 / 10`, the inequality holds (`21 / 10 ≤ 4`), yet `r_u < r_star` and Algorithm 1 keeps
`r_u^{(k)} = 11 / 10` at every iteration `k`. -/
theorem erratum_alg1_upper_bracket_insufficient :
    let hN : 2 ≤ (2 : ℕ) := by decide
    let hσ : (0 : ℝ) < 1 := zero_lt_one
    let hT : (0 : ℝ) < 1 / 2 := by norm_num
    let r_u : ℝ := 11 / 10
    1 < r_u ∧
      (1 - r_u ^ (2 : ℕ)) / (1 - r_u) ≤ (2 : ℝ) * (1 + 1) / 1 ∧
      0 < alg1Objective 2 1 (1 / 2) r_u ∧
      r_u < optimalRatio hN hσ hT ∧
      ∀ k : ℕ, (alg1Interval 2 1 (1 / 2) 1 r_u k).2 = r_u := by
  intro hN hσ hT r_u
  have hru_gt1 : 1 < r_u := by
    dsimp only [r_u]
    norm_num
  have hparam : (1 - r_u ^ (2 : ℕ)) / (1 - r_u) ≤ (2 : ℝ) * (1 + 1) / 1 := by
    dsimp only [r_u]
    norm_num
  have haz : alphaZeroSq 2 1 r_u = 19 / 21 := by
    rw [← alg1AlphaZeroSq_eq_alphaZeroSq (by omega) (zero_lt_one.trans hru_gt1) hru_gt1.ne',
      alg1AlphaZeroSq_def]
    dsimp only [r_u]
    norm_num
  have hobj_pos : 0 < alg1Objective 2 1 (1 / 2) r_u := by
    have ha : alg1AlphaZeroSq 2 1 r_u = 19 / 21 := by
      rw [alg1AlphaZeroSq_def]
      dsimp only [r_u]
      norm_num
    have hd_ub : dInterOfRatio r_u ≤ 1 / 110 := by
      rw [dInterOfRatio_def]
      have hinv : r_u⁻¹ = 10 / 11 := by
        dsimp only [r_u]
        norm_num
      have hlog_eq : -Real.log (10 / 11) = Real.log (11 / 10) := by
        rw [← Real.log_inv]
        norm_num
      have hlog_ub : Real.log (11 / 10) ≤ 11 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [hinv]
      linarith
    rw [alg1Objective_def, ha]
    linarith
  have hrmax_lt : r_u < rMaxRatio hN hσ := by
    by_contra! hle
    have hanti := strictAntiOn_alphaZeroSq hN hσ (one_lt_rMaxRatio hN hσ).le hru_gt1.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · have haz' := haz
      rw [← heq, alphaZeroSq_rMaxRatio] at haz'
      norm_num at haz'
    · have hlt_a := hanti hlt
      rw [alphaZeroSq_rMaxRatio, haz] at hlt_a
      norm_num at hlt_a
  have hopt_gt : r_u < optimalRatio hN hσ hT := by
    have hfun_pos : 0 < optimalRatioFun 2 1 (1 / 2) r_u := by
      rw [← alg1Objective_eq_optimalRatioFun (by omega) 1 (1 / 2) hru_gt1]
      exact hobj_pos
    have hanti_opt := strictAntiOn_optimalRatioFun hN hσ hT
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hfp := hfun_pos
      rw [← heq, optimalRatioFun_optimalRatio] at hfp
      linarith
    · have hlt_f := hanti_opt ⟨(one_lt_optimalRatio hN hσ hT).le,
        (optimalRatio_lt_rMaxRatio hN hσ hT).le⟩ ⟨hru_gt1.le, hrmax_lt.le⟩ hlt
      rw [optimalRatioFun_optimalRatio] at hlt_f
      linarith
  have hru_const : ∀ k : ℕ, (alg1Interval 2 1 (1 / 2) 1 r_u k).2 = r_u := by
    have hinv : ∀ k : ℕ,
        1 ≤ (alg1Interval 2 1 (1 / 2) 1 r_u k).1 ∧
          (alg1Interval 2 1 (1 / 2) 1 r_u k).1 < r_u ∧
          (alg1Interval 2 1 (1 / 2) 1 r_u k).2 = r_u := by
      intro k
      induction k with
      | zero =>
        rw [alg1Interval_zero]
        exact ⟨le_rfl, hru_gt1, rfl⟩
      | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        rw [alg1Interval_succ]
        dsimp only
        set m := ((alg1Interval 2 1 (1 / 2) 1 r_u k).1 +
          (alg1Interval 2 1 (1 / 2) 1 r_u k).2) / 2
        have hm_gt1 : 1 < m := by
          dsimp only [m]
          linarith
        have hm_lt_ru : m < r_u := by
          dsimp only [m]
          linarith
        have hm_obj_pos : 0 < alg1Objective 2 1 (1 / 2) m := by
          rw [alg1Objective_eq_optimalRatioFun (by omega) 1 (1 / 2) hm_gt1]
          have hanti := strictAntiOn_optimalRatioFun hN hσ hT
          have hlt_f := hanti ⟨hm_gt1.le, (hm_lt_ru.trans hrmax_lt).le⟩
            ⟨(one_lt_optimalRatio hN hσ hT).le, (optimalRatio_lt_rMaxRatio hN hσ hT).le⟩
            (hm_lt_ru.trans hopt_gt)
          rw [optimalRatioFun_optimalRatio] at hlt_f
          exact hlt_f
        split_ifs
        exact ⟨hm_gt1.le, hm_lt_ru, h3⟩
    exact fun k ↦ (hinv k).2.2
  exact ⟨hru_gt1, hparam, hobj_pos, hopt_gt, hru_const⟩

end

end Papers.arxiv_2211_09395
