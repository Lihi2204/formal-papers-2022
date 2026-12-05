module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2207_12382.DiscreteHorseRace

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Pinsker Outer Confidence Sequences, Stirling Asymptotics, and Bernoulli Witness

This module formalizes the closed-form Pinsker outer confidence sequence for the discrete and
continuous two-horse Krichevsky–Trofimov (KT) confidence sets, the Stirling asymptotic width
analysis in the non-degenerate regime `S_t = Θ(t)` and `t - S_t = Θ(t)`, and the canonical
infinite-horizon i.i.d. `Bern(1 / 4)` joint non-vacuity witness, proved under standard Lean
axioms:

1. **Pinsker outer confidence sequence**: squared radius `hrPinskerRadiusSq`, strict positivity,
   sublevel equivalence with `binKLReal`, open-interval inclusion via binary Pinsker's inequality,
   and time-uniform `1 - δ` coverage for `[0, 1]`-valued and `{0, 1}`-valued processes.
2. **Stirling asymptotic behavior**: explicit non-asymptotic Stirling remainder bound for Euler's
   beta function `abs_log_beta_sub_stirling_le`, uniform `O(1 / t)` expansion of
   `(1 / t) * log (1 / ktBetaRatio t x)` on `[c * t, (1 - c) * t]` for `c ∈ (0, 1 / 2]`, and the
   resulting `O(1 / t)` and `o(1)` width asymptotics for `2 * hrPinskerRadiusSq` and its square
   root.
3. **Canonical `Bern(1 / 4)` i.i.d. witness**: infinite-horizon product space
   `(ℕ → Bool, bernoulliQuarterIIDMeasure)` and coordinate process `bernoulliQuarterIIDProcess`
   with conditional mean `1 / 4`, variance `3 / 16`, strict filtration growth, and joint coverage.

## Main declarations

* `Papers.arxiv_2207_12382.hrPinskerRadiusSq`,
  `Papers.arxiv_2207_12382.hrPinskerRadiusSq_pos`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_inv_lt_iff_binKLReal_lt`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_subset_pinsker_Ioo`,
  `Papers.arxiv_2207_12382.hr_pinsker_interval_coverage_of_mem_Icc`,
  `Papers.arxiv_2207_12382.hr_pinsker_interval_coverage`
* `Papers.arxiv_2207_12382.abs_log_beta_sub_stirling_le`,
  `Papers.arxiv_2207_12382.exists_abs_inv_mul_log_inv_ktBetaRatio_sub_le`,
  `Papers.arxiv_2207_12382.exists_abs_two_mul_hrPinskerRadiusSq_sub_le`,
  `Papers.arxiv_2207_12382.tendsto_two_mul_hrPinskerRadiusSq_sub`,
  `Papers.arxiv_2207_12382.tendsto_sqrt_two_mul_hrPinskerRadiusSq_sub`
* `Papers.arxiv_2207_12382.bernoulliQuarterIIDMeasure`,
  `Papers.arxiv_2207_12382.bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.condExp_bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.variance_bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.bernoulliQuarterIID_hr_witness`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex` and `appendix.tex`):

* `\label{cor:hr_interval}` (`main_text.tex:520–541`, `appendix.tex:151–164`):
  `Papers.arxiv_2207_12382.hrPinskerRadiusSq`,
  `Papers.arxiv_2207_12382.hrPinskerRadiusSq_pos`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_inv_lt_iff_binKLReal_lt`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_subset_pinsker_Ioo`,
  `Papers.arxiv_2207_12382.hr_pinsker_interval_coverage_of_mem_Icc`,
  `Papers.arxiv_2207_12382.hr_pinsker_interval_coverage`.
* Asymptotic behavior remark and Footnote 3 (`main_text.tex:543–561`):
  `Papers.arxiv_2207_12382.abs_log_beta_sub_stirling_le`,
  `Papers.arxiv_2207_12382.exists_abs_inv_mul_log_inv_ktBetaRatio_sub_le`,
  `Papers.arxiv_2207_12382.exists_abs_two_mul_hrPinskerRadiusSq_sub_le`,
  `Papers.arxiv_2207_12382.tendsto_two_mul_hrPinskerRadiusSq_sub`,
  `Papers.arxiv_2207_12382.tendsto_sqrt_two_mul_hrPinskerRadiusSq_sub`.
* `\label{sec:exp:evolution}` (`main_text.tex:1180–1188`):
  `Papers.arxiv_2207_12382.bernoulliQuarterIIDMeasure`,
  `Papers.arxiv_2207_12382.bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.condExp_bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.variance_bernoulliQuarterIIDProcess`,
  `Papers.arxiv_2207_12382.bernoulliQuarterIID_hr_witness`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory unitInterval

/-! ### Pinsker outer confidence sequence -/

private lemma mem_Icc_of_eq_zero_or_one {u : ℝ} (hu : u = 0 ∨ u = 1) :
    u ∈ Set.Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp

private lemma sum_mem_Icc_natCast {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin t, y i) ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
  ⟨Finset.sum_nonneg fun i _ ↦ (hy i).1,
    (Finset.sum_le_sum fun i _ ↦ (hy i).2).trans_eq (by simp)⟩

/-- Squared-radius auxiliary function `g_t(x; δ)` for the Pinsker outer confidence interval:
`(1 / t) * log (1 / δ) + (1 / t) * log (exp (-t * Real.binEntropy (x / t)) / ktBetaRatio t x)`. -/
noncomputable def hrPinskerRadiusSq (t : ℕ) (x δ : ℝ) : ℝ :=
  (1 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) *
    Real.log (Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) / ktBetaRatio t x)

/-- Definitional formula for `hrPinskerRadiusSq`. -/
theorem hrPinskerRadiusSq_def (t : ℕ) (x δ : ℝ) :
    hrPinskerRadiusSq t x δ = (1 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) *
      Real.log (Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) / ktBetaRatio t x) := by rfl

/-- Strict positivity of `hrPinskerRadiusSq t x δ` for `1 ≤ t`, `x ∈ Set.Icc 0 (t : ℝ)`, and
`δ ∈ Set.Ioc 0 1`, guarding `Real.sqrt (hrPinskerRadiusSq t x δ / 2)` strictly away from `0`. -/
theorem hrPinskerRadiusSq_pos {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    0 < hrPinskerRadiusSq t x δ := by
  have hinv_t : 0 < 1 / (t : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hgap : 1 < Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) / ktBetaRatio t x :=
    (one_lt_div (ktBetaRatio_pos hx)).mpr (ktBetaRatio_lt_exp_neg_mul_binEntropy ht hx)
  rw [hrPinskerRadiusSq_def]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg hinv_t.le (Real.log_nonneg (one_le_one_div hδ.1 hδ.2)))
    (mul_pos hinv_t (Real.log_pos hgap))

/-- Equivalence between `asymmetricKTPotential t x (1 / m) (1 / (1 - m)) < 1 / δ` and
`binKLReal (x / t) m < hrPinskerRadiusSq t x δ` for `1 ≤ t`, `x ∈ Set.Icc 0 (t : ℝ)`,
`m ∈ Set.Ioo 0 1`, and `0 < δ`. -/
theorem asymmetricKTPotential_inv_lt_iff_binKLReal_lt {t : ℕ} (ht : 1 ≤ t) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (t : ℝ)) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {δ : ℝ} (hδ : 0 < δ) :
    asymmetricKTPotential t x (1 / m) (1 / (1 - m)) < 1 / δ ↔
      binKLReal (x / t) m < hrPinskerRadiusSq t x δ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_mem : x / (t : ℝ) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hx.1 ht_pos.le, (div_le_one ht_pos).mpr hx.2⟩
  have hm0 : 0 < 1 / m := one_div_pos.mpr hm.1
  have hm1 : 0 < 1 / (1 - m) := one_div_pos.mpr (sub_pos.mpr hm.2)
  have hkt_pos : 0 < ktBetaRatio t x := ktBetaRatio_pos hx
  have hpot_pos : 0 < asymmetricKTPotential t x (1 / m) (1 / (1 - m)) :=
    asymmetricKTPotential_pos hx hm0 hm1
  have hlog_pot : Real.log (asymmetricKTPotential t x (1 / m) (1 / (1 - m))) =
      -x * Real.log m - ((t : ℝ) - x) * Real.log (1 - m) + Real.log (ktBetaRatio t x) := by
    rw [asymmetricKTPotential_def,
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos hm0 _) (Real.rpow_pos_of_pos hm1 _)).ne'
        hkt_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hm0 _).ne' (Real.rpow_pos_of_pos hm1 _).ne',
      Real.log_rpow hm0, Real.log_rpow hm1, one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  have hlin1 : (t : ℝ) * (x / (t : ℝ)) = x := mul_div_cancel₀ x ht_pos.ne'
  have hlin2 : (t : ℝ) * (1 - x / (t : ℝ)) = (t : ℝ) - x := by linarith
  have ht_kl : (t : ℝ) * binKLReal (x / t) m =
      -x * Real.log m - ((t : ℝ) - x) * Real.log (1 - m) -
        (t : ℝ) * Real.binEntropy (x / t) := by
    rw [binKLReal_eq_neg_mul_log_sub_binEntropy hp_mem hm]
    linear_combination -Real.log m * hlin1 - Real.log (1 - m) * hlin2
  have ht_g : (t : ℝ) * hrPinskerRadiusSq t x δ =
      Real.log (1 / δ) - (t : ℝ) * Real.binEntropy (x / t) - Real.log (ktBetaRatio t x) := by
    rw [hrPinskerRadiusSq_def, Real.log_div (Real.exp_pos _).ne' hkt_pos.ne', Real.log_exp]
    field_simp [ht_pos.ne']; ring
  rw [← Real.log_lt_log_iff hpot_pos (one_div_pos.mpr hδ),
    (mul_lt_mul_iff_right₀ ht_pos (b := binKLReal (x / t) m)).symm,
    hlog_pot, ht_kl, ht_g]
  constructor <;> intro h <;> linarith

/-- **Pinsker outer-interval inclusion**: for `1 ≤ t`, `y : Fin t → ℝ` (`∀ i, y i ∈ Set.Icc 0 1`),
and `δ ∈ Set.Ioc 0 1`, letting `S := ∑ i, y i`,
`Set.Ioo (hrLower t y δ) (hrUpper t y δ) ⊆
  Set.Ioo (S / t - √(hrPinskerRadiusSq t S δ / 2)) (S / t + √(hrPinskerRadiusSq t S δ / 2))`. -/
theorem hrConfidenceSet_subset_pinsker_Ioo {t : ℕ} (ht : 1 ≤ t) {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let S := ∑ i, y i
    Set.Ioo (hrLower t y δ) (hrUpper t y δ) ⊆
      Set.Ioo (S / t - Real.sqrt (hrPinskerRadiusSq t S δ / 2))
        (S / t + Real.sqrt (hrPinskerRadiusSq t S δ / 2)) := by
  intro S m hm_Ioo
  rw [← (hrConfidenceSet_eq_Ioo hy δ).2.2.2, mem_hrConfidenceSet_iff] at hm_Ioo
  obtain ⟨hm, hall⟩ := hm_Ioo
  have hS : S ∈ Set.Icc (0 : ℝ) (t : ℝ) := sum_mem_Icc_natCast hy
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_mem : S / (t : ℝ) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hS.1 ht_pos.le, (div_le_one ht_pos).mpr hS.2⟩
  have hkl_lt :=
    (asymmetricKTPotential_inv_lt_iff_binKLReal_lt ht hS hm hδ.1).mp (hall t ht le_rfl)
  have hpinsker := two_mul_sq_sub_le_binKLReal hp_mem hm
  have hg_pos : 0 < hrPinskerRadiusSq t S δ / 2 := half_pos (hrPinskerRadiusSq_pos ht hS hδ)
  set r := Real.sqrt (hrPinskerRadiusSq t S δ / 2)
  have hsq_lt : (m - S / t) ^ 2 < r ^ 2 := by
    rw [Real.sq_sqrt hg_pos.le]; linarith [show (m - S / t) ^ 2 = (S / t - m) ^ 2 by ring]
  have habs : |m - S / t| < r := by
    have h := sq_lt_sq.mp hsq_lt; rwa [abs_of_pos (Real.sqrt_pos.mpr hg_pos)] at h
  rw [abs_lt] at habs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

section PinskerCoverage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ}

/-- **Continuous `[0, 1]`-valued Pinsker outer confidence sequence**: for `[0, 1]`-valued `Y` with
conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (S_t / t - √(g_t(S_t; δ) / 2))
  (S_t / t + √(g_t(S_t; δ) / 2))} ≤ δ`. -/
theorem hr_pinsker_interval_coverage_of_mem_Icc (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1, let S := ∑ i : Fin t, Y i.val ω
      μ ∉ Set.Ioo (S / t - Real.sqrt (hrPinskerRadiusSq t S δ / 2))
        (S / t + Real.sqrt (hrPinskerRadiusSq t S δ / 2))} ≤ δ := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (hr_interval_coverage_of_mem_Icc hY_meas hY_mem hμ hY_mean hδ)
  rintro ω ⟨t, ht, hnot⟩
  exact ⟨t, ht, fun hmem ↦
    hnot (hrConfidenceSet_subset_pinsker_Ioo ht (fun i : Fin t ↦ hY_mem i.val ω) hδ hmem)⟩

/-- **Discrete two-horse Pinsker outer confidence sequence**: for `{0, 1}`-valued `Y` with
conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (S_t / t - √(g_t(S_t; δ) / 2))
  (S_t / t + √(g_t(S_t; δ) / 2))} ≤ δ`. -/
theorem hr_pinsker_interval_coverage (hY_meas : ∀ t, Measurable (Y t))
    (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1, let S := ∑ i : Fin t, Y i.val ω
      μ ∉ Set.Ioo (S / t - Real.sqrt (hrPinskerRadiusSq t S δ / 2))
        (S / t + Real.sqrt (hrPinskerRadiusSq t S δ / 2))} ≤ δ :=
  hr_pinsker_interval_coverage_of_mem_Icc hY_meas
    (fun t ω ↦ mem_Icc_of_eq_zero_or_one (hY_bin t ω)) hμ hY_mean hδ

end PinskerCoverage

/-! ### Stirling asymptotic behavior in the non-degenerate linear-count regime -/

private lemma abs_log_Gamma_sub_stirling_le {u : ℝ} (hu : 0 < u) :
    |Real.log (Real.Gamma u) -
      ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2)| ≤ 2 / u := by
  have hδ0 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hδπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : (u : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hu.le
  have hs : |(u : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by rw [harg, abs_zero]; linarith
  have hs0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ0 hδπ hs hs0
  have hnorm_u : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu.le]
  have hnorm_G : ‖Complex.Gamma (u : ℂ)‖ = Real.Gamma u := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hu).le]
  rw [hnorm_G, hnorm_u, harg, Complex.ofReal_re, Complex.ofReal_im, Real.cos_pi_div_two] at h
  simpa using h

/-- **Non-asymptotic Stirling bound for Euler's beta function**: for all `x > 0` and `y > 0`,
`|log B(x, y) - ((x - 1 / 2) log x + (y - 1 / 2) log y - (x + y - 1 / 2) log (x + y)
  + log (2π) / 2)| ≤ 2 / x + 2 / y + 2 / (x + y)`. -/
theorem abs_log_beta_sub_stirling_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (ProbabilityTheory.beta x y) -
      ((x - 1 / 2) * Real.log x + (y - 1 / 2) * Real.log y -
        (x + y - 1 / 2) * Real.log (x + y) + Real.log (2 * Real.pi) / 2)| ≤
      2 / x + 2 / y + 2 / (x + y) := by
  have hxy : 0 < x + y := add_pos hx hy
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hGxy : 0 < Real.Gamma (x + y) := Real.Gamma_pos_of_pos hxy
  have hlogB : Real.log (ProbabilityTheory.beta x y) =
      Real.log (Real.Gamma x) + Real.log (Real.Gamma y) - Real.log (Real.Gamma (x + y)) := by
    rw [ProbabilityTheory.beta, Real.log_div (mul_pos hGx hGy).ne' hGxy.ne',
      Real.log_mul hGx.ne' hGy.ne']
  let ex := Real.log (Real.Gamma x) -
    ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)
  let ey := Real.log (Real.Gamma y) -
    ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)
  let exy := Real.log (Real.Gamma (x + y)) -
    ((x + y - 1 / 2) * Real.log (x + y) - (x + y) + Real.log (2 * Real.pi) / 2)
  have hsplit : Real.log (ProbabilityTheory.beta x y) -
      ((x - 1 / 2) * Real.log x + (y - 1 / 2) * Real.log y -
        (x + y - 1 / 2) * Real.log (x + y) + Real.log (2 * Real.pi) / 2) =
      ex + ey - exy := by rw [hlogB]; dsimp only [ex, ey, exy]; ring
  rw [hsplit]
  calc |ex + ey - exy|
      ≤ |ex + ey| + |exy| := abs_sub _ _
    _ ≤ |ex| + |ey| + |exy| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 / x + 2 / y + 2 / (x + y) := add_le_add
        (add_le_add (abs_log_Gamma_sub_stirling_le hx) (abs_log_Gamma_sub_stirling_le hy))
        (abs_log_Gamma_sub_stirling_le hxy)

private lemma abs_mul_log_add_sub_log_le {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) :
    |z * (Real.log (z + a) - Real.log z)| ≤ a := by
  have hza : 0 < z + a := by linarith
  have hnn : 0 ≤ Real.log (z + a) - Real.log z :=
    sub_nonneg.mpr (Real.log_le_log hz (by linarith))
  have hle : Real.log (z + a) - Real.log z ≤ a / z := by
    rw [← Real.log_div hza.ne' hz.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hza hz)).trans_eq (by field_simp; ring)
  rw [abs_of_nonneg (mul_nonneg hz.le hnn)]
  exact (mul_le_mul_of_nonneg_left hle hz.le).trans_eq (mul_div_cancel₀ a hz.ne')

/-- **Stirling asymptotic expansion of `(1 / t) log (1 / ktBetaRatio t x)`**: for every
`c ∈ Set.Ioc 0 (1 / 2)`, there exists `C > 0` such that for all `t ≥ 1` and
`x ∈ Set.Icc (c * t) ((1 - c) * t)`,
`|(1 / t) * log (1 / ktBetaRatio t x) - (Real.binEntropy (x / t) + (1 / (2 * t)) * log t)| ≤ C / t`.
-/
theorem exists_abs_inv_mul_log_inv_ktBetaRatio_sub_le {c : ℝ} (hc : c ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C > 0, ∀ (t : ℕ), 1 ≤ t → ∀ x ∈ Set.Icc (c * (t : ℝ)) ((1 - c) * (t : ℝ)),
      |(1 / (t : ℝ)) * Real.log (1 / ktBetaRatio t x) -
        (Real.binEntropy (x / t) + (1 / (2 * (t : ℝ))) * Real.log t)| ≤ C / (t : ℝ) := by
  let Kconst := |Real.log Real.pi - Real.log (2 * Real.pi) / 2|
  let C : ℝ := 4 / c + 7 / 2 + Kconst
  have hc0 : 0 < c := hc.1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht x hx ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  let y : ℝ := (t : ℝ) - x
  have hx_ge_c : c ≤ x := (le_mul_of_one_le_right hc0.le ht1).trans hx.1
  have hy_ge_c : c ≤ y :=
    (le_mul_of_one_le_right hc0.le ht1).trans (by dsimp only [y]; linarith [hx.2])
  have hx_pos : 0 < x := lt_of_lt_of_le hc0 hx_ge_c
  have hy_pos : 0 < y := lt_of_lt_of_le hc0 hy_ge_c
  have hxhalf_pos : 0 < x + 1 / 2 := by linarith
  have hyhalf_pos : 0 < y + 1 / 2 := by linarith
  have hbeta_pos : 0 < ProbabilityTheory.beta (x + 1 / 2) (y + 1 / 2) :=
    beta_pos hxhalf_pos hyhalf_pos
  have hlog_kt : Real.log (1 / ktBetaRatio t x) =
      Real.log Real.pi - Real.log (ProbabilityTheory.beta (x + 1 / 2) (y + 1 / 2)) := by
    rw [ktBetaRatio_def, beta_half_half, one_div_div, Real.log_div Real.pi_pos.ne' hbeta_pos.ne']
  have h1m : 1 - x / (t : ℝ) = y / (t : ℝ) := by dsimp only [y]; field_simp [ht_pos.ne']
  have ht_ent : (t : ℝ) * Real.binEntropy (x / t) =
      -x * Real.log x - y * Real.log y + (t : ℝ) * Real.log t := by
    have hlinx : (t : ℝ) * (x / (t : ℝ)) = x := mul_div_cancel₀ x ht_pos.ne'
    have hliny : (t : ℝ) * (y / (t : ℝ)) = y := mul_div_cancel₀ y ht_pos.ne'
    have hxy_t : x + y = (t : ℝ) := by dsimp only [y]; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, h1m]
    dsimp only
    rw [Real.log_div hx_pos.ne' ht_pos.ne', Real.log_div hy_pos.ne' ht_pos.ne']
    linear_combination -(Real.log x - Real.log t) * hlinx -
      (Real.log y - Real.log t) * hliny - Real.log t * hxy_t
  let S_beta : ℝ := x * Real.log (x + 1 / 2) + y * Real.log (y + 1 / 2) -
    ((t : ℝ) + 1 / 2) * Real.log ((t : ℝ) + 1) + Real.log (2 * Real.pi) / 2
  have hstirling :
      |Real.log (ProbabilityTheory.beta (x + 1 / 2) (y + 1 / 2)) - S_beta| ≤ 4 / c + 1 := by
    have hraw := abs_log_beta_sub_stirling_le hxhalf_pos hyhalf_pos
    have hsum_xy : x + 1 / 2 + (y + 1 / 2) = (t : ℝ) + 1 := by dsimp only [y]; ring
    have heq_s : (x + 1 / 2 - 1 / 2) * Real.log (x + 1 / 2) +
        (y + 1 / 2 - 1 / 2) * Real.log (y + 1 / 2) -
        (x + 1 / 2 + (y + 1 / 2) - 1 / 2) * Real.log (x + 1 / 2 + (y + 1 / 2)) +
        Real.log (2 * Real.pi) / 2 = S_beta := by
      rw [hsum_xy]; dsimp only [S_beta]; ring
    rw [heq_s, hsum_xy] at hraw
    have hb1 : 2 / (x + 1 / 2) ≤ 2 / c :=
      div_le_div_of_nonneg_left zero_le_two hc0 (by linarith)
    have hb2 : 2 / (y + 1 / 2) ≤ 2 / c :=
      div_le_div_of_nonneg_left zero_le_two hc0 (by linarith)
    have hb3 : 2 / ((t : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h24 : 2 / c + 2 / c = 4 / c := by ring
    linarith
  have hbx : |x * (Real.log (x + 1 / 2) - Real.log x)| ≤ 1 / 2 :=
    abs_mul_log_add_sub_log_le hx_pos (by norm_num)
  have hby : |y * (Real.log (y + 1 / 2) - Real.log y)| ≤ 1 / 2 :=
    abs_mul_log_add_sub_log_le hy_pos (by norm_num)
  have hbt : |(t : ℝ) * (Real.log ((t : ℝ) + 1) - Real.log t)| ≤ 1 :=
    abs_mul_log_add_sub_log_le ht_pos zero_le_one
  have hbthalf : |(1 / 2 : ℝ) * (Real.log ((t : ℝ) + 1) - Real.log t)| ≤ 1 / 2 := by
    have hd_nn : 0 ≤ Real.log ((t : ℝ) + 1) - Real.log t :=
      sub_nonneg.mpr (Real.log_le_log ht_pos (by linarith))
    have htd : (t : ℝ) * (Real.log ((t : ℝ) + 1) - Real.log t) ≤ 1 := by
      simpa only [abs_of_nonneg (mul_nonneg ht_pos.le hd_nn)] using hbt
    have hd1 : Real.log ((t : ℝ) + 1) - Real.log t ≤ 1 :=
      (le_mul_of_one_le_left hd_nn ht1).trans htd
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hd_nn)]; linarith
  let eB := Real.log (ProbabilityTheory.beta (x + 1 / 2) (y + 1 / 2)) - S_beta
  let ex := x * (Real.log (x + 1 / 2) - Real.log x)
  let ey := y * (Real.log (y + 1 / 2) - Real.log y)
  let et := (t : ℝ) * (Real.log ((t : ℝ) + 1) - Real.log t)
  let eth := (1 / 2 : ℝ) * (Real.log ((t : ℝ) + 1) - Real.log t)
  let ec := Real.log Real.pi - Real.log (2 * Real.pi) / 2
  let N := Real.log (1 / ktBetaRatio t x) -
    ((t : ℝ) * Real.binEntropy (x / t) + (1 / 2) * Real.log t)
  have hN_eq : N = -eB - ex - ey + et + eth + ec := by
    dsimp only [N, eB, S_beta, ex, ey, et, eth, ec]
    rw [hlog_kt, ht_ent]; ring
  have hN_le : |N| ≤ C := by
    rw [hN_eq]
    have htri : |-eB - ex - ey + et + eth + ec| ≤
        |eB| + |ex| + |ey| + |et| + |eth| + |ec| := by
      calc |-eB - ex - ey + et + eth + ec|
          ≤ |-eB - ex - ey + et + eth| + |ec| := abs_add_le _ _
        _ ≤ |-eB - ex - ey + et| + |eth| + |ec| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |-eB - ex - ey| + |et| + |eth| + |ec| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ |-eB - ex| + |ey| + |et| + |eth| + |ec| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
        _ ≤ |-eB| + |ex| + |ey| + |et| + |eth| + |ec| :=
            add_le_add
              (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ = |eB| + |ex| + |ey| + |et| + |eth| + |ec| := by rw [abs_neg]
    have hsum_le : |eB| + |ex| + |ey| + |et| + |eth| + |ec| ≤ C := by
      dsimp only [C, Kconst, ec]; linarith [hstirling, hbx, hby, hbt, hbthalf]
    exact htri.trans hsum_le
  have hdiv_eq : (1 / (t : ℝ)) * Real.log (1 / ktBetaRatio t x) -
      (Real.binEntropy (x / t) + (1 / (2 * (t : ℝ))) * Real.log t) = N / (t : ℝ) := by
    dsimp only [N]; field_simp [ht_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos ht_pos]
  exact div_le_div_of_nonneg_right hN_le ht_pos.le

/-- **Uniform `O(1 / t)` asymptotic expansion of `2 * hrPinskerRadiusSq`**: for every
`c ∈ Set.Ioc 0 (1 / 2)`, there exists `C > 0` such that for all `δ : ℝ`, `t ≥ 1`, and
`x ∈ Set.Icc (c * t) ((1 - c) * t)`,
`|2 * hrPinskerRadiusSq t x δ - ((2 / t) * log (1 / δ) + (1 / t) * log t)| ≤ C / t`. -/
theorem exists_abs_two_mul_hrPinskerRadiusSq_sub_le {c : ℝ} (hc : c ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C > 0, ∀ (δ : ℝ) (t : ℕ), 1 ≤ t → ∀ x ∈ Set.Icc (c * (t : ℝ)) ((1 - c) * (t : ℝ)),
      |2 * hrPinskerRadiusSq t x δ -
        ((2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t)| ≤ C / (t : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_abs_inv_mul_log_inv_ktBetaRatio_sub_le hc
  refine ⟨2 * C₀, mul_pos zero_lt_two hC₀, fun δ t ht x hx ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
    ⟨(mul_nonneg hc.1.le ht_pos.le).trans hx.1,
      hx.2.trans (mul_le_of_le_one_left ht_pos.le (by linarith [hc.1]))⟩
  have hkt_pos : 0 < ktBetaRatio t x := ktBetaRatio_pos hx_Icc
  have hlog_div : Real.log (Real.exp (-(t : ℝ) * Real.binEntropy (x / t)) / ktBetaRatio t x) =
      -(t : ℝ) * Real.binEntropy (x / t) + Real.log (1 / ktBetaRatio t x) := by
    rw [Real.log_div (Real.exp_pos _).ne' hkt_pos.ne', Real.log_exp, one_div, Real.log_inv]
    ring
  have hdiff : 2 * hrPinskerRadiusSq t x δ -
      ((2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t) =
      2 * ((1 / (t : ℝ)) * Real.log (1 / ktBetaRatio t x) -
        (Real.binEntropy (x / t) + (1 / (2 * (t : ℝ))) * Real.log t)) := by
    rw [hrPinskerRadiusSq_def, hlog_div]; field_simp [ht_pos.ne']; ring
  rw [hdiff, abs_mul, abs_of_pos zero_lt_two, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbound t ht x hx) zero_le_two

/-- **Vanishing `o(1)` remainder for `2 * hrPinskerRadiusSq`**: whenever `c ∈ Set.Ioc 0 (1 / 2)`
and `S t ∈ Set.Icc (c * t) ((1 - c) * t)` eventually as `t → ∞`,
`2 * hrPinskerRadiusSq t (S t) δ - ((2 / t) * log (1 / δ) + (1 / t) * log t) → 0`. -/
theorem tendsto_two_mul_hrPinskerRadiusSq_sub {c : ℝ} (hc : c ∈ Set.Ioc 0 (1 / 2))
    {S : ℕ → ℝ} (hS : ∀ᶠ (t : ℕ) in atTop, S t ∈ Set.Icc (c * (t : ℝ)) ((1 - c) * (t : ℝ)))
    (δ : ℝ) :
    Tendsto (fun t : ℕ ↦ 2 * hrPinskerRadiusSq t (S t) δ -
      ((2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_two_mul_hrPinskerRadiusSq_sub_le hc
  have hlim : Tendsto (fun t : ℕ ↦ C * (1 / (t : ℝ))) atTop (𝓝 (C * 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ (hlim.congr fun t ↦ (div_eq_mul_one_div C (t : ℝ)).symm)
  filter_upwards [eventually_ge_atTop 1, hS] with t ht hSt
  rw [Real.norm_eq_abs]
  exact hbound δ t ht (S t) hSt

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
    rcases le_total b a with hba | hab
    · have hprod : b ≤ Real.sqrt a * Real.sqrt b := by
        calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
          _ ≤ Real.sqrt a * Real.sqrt b :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)
      rw [abs_of_nonneg (sub_nonneg.mpr hba), sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
    · have hprod : a ≤ Real.sqrt a * Real.sqrt b := by
        calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
          _ ≤ Real.sqrt a * Real.sqrt b :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)
      rw [abs_of_nonpos (sub_nonpos.mpr hab), sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- **Asymptotic width equivalence for the Pinsker outer confidence sequence**: for
`c ∈ Set.Ioc 0 (1 / 2)`, `δ ∈ Set.Ioc 0 1`, and `S t ∈ Set.Icc (c * t) ((1 - c) * t)` eventually
as `t → ∞`,
`√(2 * hrPinskerRadiusSq t (S t) δ) - √((2 / t) * log (1 / δ) + (1 / t) * log t) → 0`. -/
theorem tendsto_sqrt_two_mul_hrPinskerRadiusSq_sub {c : ℝ} (hc : c ∈ Set.Ioc 0 (1 / 2))
    {S : ℕ → ℝ} (hS : ∀ᶠ (t : ℕ) in atTop, S t ∈ Set.Icc (c * (t : ℝ)) ((1 - c) * (t : ℝ)))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    Tendsto (fun t : ℕ ↦ Real.sqrt (2 * hrPinskerRadiusSq t (S t) δ) -
      Real.sqrt ((2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℕ ↦ Real.sqrt |2 * hrPinskerRadiusSq t (S t) δ -
      ((2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t)|)
      atTop (𝓝 (Real.sqrt |0|)) :=
    (Real.continuous_sqrt.tendsto |0|).comp (tendsto_two_mul_hrPinskerRadiusSq_sub hc hS δ).abs
  rw [abs_zero, Real.sqrt_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hS] with t ht hSt
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hSt_Icc : S t ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
    ⟨(mul_nonneg hc.1.le ht_pos.le).trans hSt.1,
      hSt.2.trans (mul_le_of_le_one_left ht_pos.le (by linarith [hc.1]))⟩
  have ha : 0 ≤ 2 * hrPinskerRadiusSq t (S t) δ :=
    mul_nonneg zero_le_two (hrPinskerRadiusSq_pos ht hSt_Icc hδ).le
  have hb : 0 ≤ (2 / (t : ℝ)) * Real.log (1 / δ) + (1 / (t : ℝ)) * Real.log t :=
    add_nonneg (mul_nonneg (div_nonneg zero_le_two ht_pos.le)
      (Real.log_nonneg (one_le_one_div hδ.1 hδ.2)))
      (mul_nonneg (one_div_nonneg.mpr ht_pos.le) (Real.log_nonneg ht1))
  rw [Real.norm_eq_abs]
  exact abs_sqrt_sub_sqrt_le ha hb

/-! ### Canonical infinite-horizon `Bern(1 / 4)` i.i.d. witness -/

/-- Infinite-horizon product probability measure `⊗_{t : ℕ} Bern(true, false, 1 / 4)` on
`ℕ → Bool`. -/
noncomputable def bernoulliQuarterIIDMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩

/-- Definitional formula for `bernoulliQuarterIIDMeasure`. -/
theorem bernoulliQuarterIIDMeasure_def :
    bernoulliQuarterIIDMeasure = Measure.infinitePi fun _ : ℕ ↦
      bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩ := by rfl

/-- `bernoulliQuarterIIDMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBernoulliQuarterIIDMeasure :
    IsProbabilityMeasure bernoulliQuarterIIDMeasure := by
  rw [bernoulliQuarterIIDMeasure_def]; infer_instance

/-- Canonical `{0, 1}`-valued sequential coordinate process `Y_t(ω) = if ω t then 1 else 0` on
`ℕ → Bool`. -/
def bernoulliQuarterIIDProcess (t : ℕ) (ω : ℕ → Bool) : ℝ := if ω t then 1 else 0

/-- Definitional formula for `bernoulliQuarterIIDProcess`. -/
theorem bernoulliQuarterIIDProcess_def (t : ℕ) (ω : ℕ → Bool) :
    bernoulliQuarterIIDProcess t ω = if ω t then 1 else 0 := by rfl

@[simp, grind =]
theorem bernoulliQuarterIIDProcess_apply (t : ℕ) (ω : ℕ → Bool) :
    bernoulliQuarterIIDProcess t ω = if ω t then 1 else 0 := by rfl

/-- Coordinate measurability of `bernoulliQuarterIIDProcess t`. -/
theorem measurable_bernoulliQuarterIIDProcess (t : ℕ) : Measurable (bernoulliQuarterIIDProcess t) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply t)

/-- Every sample value of `bernoulliQuarterIIDProcess` lies in `{0, 1}` everywhere on `ℕ → Bool`. -/
theorem bernoulliQuarterIIDProcess_eq_zero_or_one (t : ℕ) (ω : ℕ → Bool) :
    bernoulliQuarterIIDProcess t ω = 0 ∨ bernoulliQuarterIIDProcess t ω = 1 := by
  cases ω t <;> simp

private lemma integral_comp_bernoulliQuarterIIDProcess (t : ℕ) (g : ℝ → ℝ) :
    ∫ ω, g (bernoulliQuarterIIDProcess t ω) ∂bernoulliQuarterIIDMeasure =
      (1 / 4 : ℝ) * g 1 + (3 / 4 : ℝ) * g 0 := by
  let p₀ : I := ⟨1 / 4, by constructor <;> norm_num⟩
  let μ₀ : Measure Bool := bernoulliMeasure true false p₀
  have hmp : MeasurePreserving (Function.eval t) bernoulliQuarterIIDMeasure μ₀ := by
    rw [bernoulliQuarterIIDMeasure_def]; exact measurePreserving_eval_infinitePi (fun _ ↦ μ₀) t
  let φ : Bool → ℝ := fun b ↦ g (if b then 1 else 0)
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hcomp : (fun ω : ℕ → Bool ↦ g (bernoulliQuarterIIDProcess t ω)) =
      fun ω ↦ φ (Function.eval t ω) := rfl
  rw [hcomp, ← integral_map (measurable_pi_apply t).aemeasurable hφ_meas.aestronglyMeasurable,
    hmp.map_eq, integral_bernoulliMeasure]
  simp only [φ, p₀, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]; ring

private lemma integral_bernoulliQuarterIIDProcess (t : ℕ) :
    ∫ ω, bernoulliQuarterIIDProcess t ω ∂bernoulliQuarterIIDMeasure = 1 / 4 := by
  have h := integral_comp_bernoulliQuarterIIDProcess t id
  dsimp only [id_eq] at h; linarith

private lemma iIndepFun_bernoulliQuarterIIDProcess :
    iIndepFun bernoulliQuarterIIDProcess bernoulliQuarterIIDMeasure := by
  let p₀ : I := ⟨1 / 4, by constructor <;> norm_num⟩
  let μ₀ : Measure Bool := bernoulliMeasure true false p₀
  have heval : iIndepFun (fun t (ω : ℕ → Bool) ↦ ω t) bernoulliQuarterIIDMeasure := by
    rw [bernoulliQuarterIIDMeasure_def,
      iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    congr; funext t; exact ((measurePreserving_eval_infinitePi (fun _ ↦ μ₀) t).map_eq).symm
  exact heval.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)

/-- Conditional expectation `P[Y_t | ℱ_t] = 1 / 4` almost everywhere for every step `t : ℕ` of the
canonical i.i.d. `Bern(1 / 4)` process. -/
theorem condExp_bernoulliQuarterIIDProcess (t : ℕ) :
    bernoulliQuarterIIDMeasure[bernoulliQuarterIIDProcess t |
      (prefixFiltration bernoulliQuarterIIDProcess measurable_bernoulliQuarterIIDProcess) t]
        =ᵐ[bernoulliQuarterIIDMeasure] fun _ ↦ (1 / 4 : ℝ) := by
  let ℱ := prefixFiltration bernoulliQuarterIIDProcess measurable_bernoulliQuarterIIDProcess
  have hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (bernoulliQuarterIIDProcess k) := fun k ↦
    (measurable_prefixFiltration_succ bernoulliQuarterIIDProcess
      measurable_bernoulliQuarterIIDProcess k).stronglyMeasurable
  have hindep := iIndepFun_bernoulliQuarterIIDProcess.indep_prefixFiltration
    measurable_bernoulliQuarterIIDProcess
  simpa only [id_eq, integral_bernoulliQuarterIIDProcess t] using
    condExp_comp_of_indep (P := bernoulliQuarterIIDMeasure) hsm hindep id measurable_id t

/-- Exact variance `Var[Y_t] = 3 / 16` at every step `t : ℕ` of the canonical i.i.d. `Bern(1 / 4)`
process. -/
theorem variance_bernoulliQuarterIIDProcess (t : ℕ) :
    variance (bernoulliQuarterIIDProcess t) bernoulliQuarterIIDMeasure = 3 / 16 := by
  rw [variance_eq_integral (measurable_bernoulliQuarterIIDProcess t).aemeasurable,
    integral_bernoulliQuarterIIDProcess t]
  have hvar := integral_comp_bernoulliQuarterIIDProcess t (fun u : ℝ ↦ (u - 1 / 4) ^ 2)
  linarith [show (1 / 4 : ℝ) * ((1 : ℝ) - 1 / 4) ^ 2 + (3 / 4 : ℝ) * ((0 : ℝ) - 1 / 4) ^ 2 =
    3 / 16 by norm_num]

private lemma prefixFiltration_bernoulliQuarterIIDProcess_strictMono :
    StrictMono
      (prefixFiltration bernoulliQuarterIIDProcess measurable_bernoulliQuarterIIDProcess) := by
  let ℱ := prefixFiltration bernoulliQuarterIIDProcess measurable_bernoulliQuarterIIDProcess
  refine strictMono_nat_of_lt_succ fun t ↦ lt_of_le_of_ne (ℱ.mono (Nat.le_succ t)) fun heq ↦ ?_
  classical
  let ω₀ : ℕ → Bool := fun _ ↦ false
  let ω₁ : ℕ → Bool := Function.update ω₀ t true
  let msep : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := fun s ↦ ω₀ ∈ s ↔ ω₁ ∈ s
      measurableSet_empty := Iff.rfl
      measurableSet_compl := fun _ hs ↦ not_iff_not.mpr hs
      measurableSet_iUnion := fun f hf ↦ by
        simp only [mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hf i).mp hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hf i).mpr hi⟩⟩ }
  have hle : ℱ t ≤ msep := by
    rw [prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_; rintro _ ⟨A, _, rfl⟩
    change (bernoulliQuarterIIDProcess k ω₀ ∈ A) ↔ (bernoulliQuarterIIDProcess k ω₁ ∈ A)
    simp [bernoulliQuarterIIDProcess_apply, ω₁, Function.update_of_ne hk.ne]
  have hm_succ : MeasurableSet[ℱ (t + 1)]
      (bernoulliQuarterIIDProcess t ⁻¹' Set.Ioi (1 / 2 : ℝ)) :=
    measurable_prefixFiltration_succ bernoulliQuarterIIDProcess
      measurable_bernoulliQuarterIIDProcess t measurableSet_Ioi
  have h0 : ω₀ ∉ bernoulliQuarterIIDProcess t ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
    simp only [Set.mem_preimage, Set.mem_Ioi, bernoulliQuarterIIDProcess_apply, ω₀,
      Bool.false_eq_true, ↓reduceIte]; norm_num
  have h1 : ω₁ ∈ bernoulliQuarterIIDProcess t ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
    simp only [Set.mem_preimage, Set.mem_Ioi, bernoulliQuarterIIDProcess_apply, ω₁,
      Function.update_self, ↓reduceIte]; norm_num
  exact h0 ((hle _ (heq ▸ hm_succ)).mpr h1)

/-- **Intended-domain joint non-vacuity witness (`Bern(1 / 4)` i.i.d. process)**: the infinite
product space `(ℕ → Bool, bernoulliQuarterIIDMeasure)` and `{0, 1}`-valued process
`bernoulliQuarterIIDProcess` simultaneously satisfy all hypotheses of the discrete two-horse KT
and Pinsker confidence-sequence theorems with `μ = 1 / 4`, `Var[Y_0] = 3 / 16`, strictly growing
prefix filtration across all horizons, and time-uniform error at most `δ` for all `δ ∈ (0, 1]`. -/
theorem bernoulliQuarterIID_hr_witness :
    let P := bernoulliQuarterIIDMeasure
    let Y := bernoulliQuarterIIDProcess
    let hY_meas := measurable_bernoulliQuarterIIDProcess
    (∀ t ω, Y t ω = 0 ∨ Y t ω = 1) ∧ StrictMono (prefixFiltration Y hY_meas) ∧
      (∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (1 / 4 : ℝ)) ∧
      variance (Y 0) P = 3 / 16 ∧
      (∀ {δ : ℝ}, δ ∈ Set.Ioc 0 1 →
        P.real {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo (hrLower t (fun i : Fin t ↦ Y i.val ω) δ)
          (hrUpper t (fun i : Fin t ↦ Y i.val ω) δ)} ≤ δ ∧
        P.real {ω | ∃ t ≥ 1, let S := ∑ i : Fin t, Y i.val ω
          (1 / 4 : ℝ) ∉ Set.Ioo (S / t - Real.sqrt (hrPinskerRadiusSq t S δ / 2))
            (S / t + Real.sqrt (hrPinskerRadiusSq t S δ / 2))} ≤ δ) := by
  have hμ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨bernoulliQuarterIIDProcess_eq_zero_or_one,
    prefixFiltration_bernoulliQuarterIIDProcess_strictMono, condExp_bernoulliQuarterIIDProcess,
    variance_bernoulliQuarterIIDProcess 0,
    fun hδ ↦ ⟨hr_interval_coverage measurable_bernoulliQuarterIIDProcess
        bernoulliQuarterIIDProcess_eq_zero_or_one hμ condExp_bernoulliQuarterIIDProcess hδ,
      hr_pinsker_interval_coverage measurable_bernoulliQuarterIIDProcess
        bernoulliQuarterIIDProcess_eq_zero_or_one hμ condExp_bernoulliQuarterIIDProcess hδ⟩⟩

end Papers.arxiv_2207_12382
