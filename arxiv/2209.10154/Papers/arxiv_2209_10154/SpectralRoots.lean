module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v1), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Spectral Roots and Fundamental Frequency ODE for the Log-Damped Wave Equation

This module establishes the spectral analysis in Fourier frequency space for the wave equation
with critical logarithmic damping `u_tt - Δu + μ log(I + (-Δ)^{1/2}) u_t = 0`:

1. **Damping threshold for `μ > 2`**: unique positive root `δ = dampingThreshold μ` of
   `μ log(1 + r) - 2r = 0`, sign characterization on `(0, δ)` and `(δ, ∞)`, and nonpositivity for
   `μ ≤ 2`.
2. **Characteristic roots and low-frequency bounds**: `charDiscrim`, `charRootPlus`,
   `charRootMinus`, algebraic identities, `log(1 + r) ≍ r` on `[0, δ]`, the sharp repaired
   bounds on `λ₊ - λ₋`, `λ₊`, `λ₋` near `r = 0`, a formal refutation of the literal
   same-constant orientation (`not_lemma31_same_constants`), and the `μ = 2` oscillatory
   asymptotics `r² - log²(1 + r) ≍ r³`.
3. **Smooth `2 × 2` fundamental solution matrix**: `odeSol0`, `odeSol1`, and their derivatives
   `odeDeriv0`, `odeDeriv1` across the oscillatory, critical, and diffusive regimes, with
   initial values, global ODE verification, continuity in `t`, measurability in `r`, regime
   formulas, uniform energy bounds, and an elementary Lyapunov exponential decay estimate.

## Main declarations

- `Papers.arxiv_2209_10154.existsUnique_threshold`, `Papers.arxiv_2209_10154.dampingThreshold`,
  `Papers.arxiv_2209_10154.dampingThreshold_pos`,
  `Papers.arxiv_2209_10154.dampingThreshold_spec`,
  `Papers.arxiv_2209_10154.dampingThreshold_gt_half_sub`,
  `Papers.arxiv_2209_10154.mu_log_sub_two_mul_pos`,
  `Papers.arxiv_2209_10154.mu_log_sub_two_mul_neg`,
  `Papers.arxiv_2209_10154.mu_log_sub_two_mul_nonpos_of_le_two`,
  `Papers.arxiv_2209_10154.mu_log_sub_two_mul_neg_of_le_two`.
- `Papers.arxiv_2209_10154.charDiscrim`, `Papers.arxiv_2209_10154.charRootPlus`,
  `Papers.arxiv_2209_10154.charRootMinus`,
  `Papers.arxiv_2209_10154.charRootPlus_sub_charRootMinus`,
  `Papers.arxiv_2209_10154.charRootPlus_add_charRootMinus`,
  `Papers.arxiv_2209_10154.charRootPlus_mul_charRootMinus`,
  `Papers.arxiv_2209_10154.charRootPlus_sq_add_sq_eq`,
  `Papers.arxiv_2209_10154.charRootMinus_sq_add_sq_eq`.
- `Papers.arxiv_2209_10154.log_one_add_equiv_on_Icc`,
  `Papers.arxiv_2209_10154.lemma31_root_bounds`,
  `Papers.arxiv_2209_10154.lemma31_root_bounds_split`,
  `Papers.arxiv_2209_10154.not_lemma31_same_constants`,
  `Papers.arxiv_2209_10154.two_sub_log_sq_pos`, `Papers.arxiv_2209_10154.two_sub_log_sq_equiv`.
- `Papers.arxiv_2209_10154.odeSol0`, `Papers.arxiv_2209_10154.odeSol1`,
  `Papers.arxiv_2209_10154.odeDeriv0`, `Papers.arxiv_2209_10154.odeDeriv1`,
  `Papers.arxiv_2209_10154.hasDerivAt_odeSol0`, `Papers.arxiv_2209_10154.hasDerivAt_odeSol1`,
  `Papers.arxiv_2209_10154.hasDerivAt_odeDeriv0`,
  `Papers.arxiv_2209_10154.hasDerivAt_odeDeriv1`,
  `Papers.arxiv_2209_10154.odeSol0_eq_osc`, `Papers.arxiv_2209_10154.odeSol1_eq_osc`,
  `Papers.arxiv_2209_10154.odeSol0_eq_diffusive`,
  `Papers.arxiv_2209_10154.odeSol1_eq_diffusive`,
  `Papers.arxiv_2209_10154.ode_energy_le`, `Papers.arxiv_2209_10154.ode_sol_norm_le`,
  `Papers.arxiv_2209_10154.dampingRate`, `Papers.arxiv_2209_10154.fourier_energy_exp_decay`.

## Source correspondence

- `main.tex`:
  - Section 1 and Section 2:
    threshold `δ`, characteristic roots `λ_±`, and oscillatory solution formula.
  - Section 3 (`\label{roots-real-com}`,
    Lemma 3.1 `\label{ike-705}`, and the Proposition 2.1 `[CI-0]` middle-frequency energy
    estimate): real characteristic roots, low-frequency equivalences, and Lyapunov decay.
  - Section 6: `μ = 2` equivalence `r² - log²(1 + r) ~ r³`.

## Formalization Notes

- In `main.tex` (Section 3, Lemma 3.1 `\label{ike-705}`, lines
  527–530, and remark on line 580), the statement claims a single pair `c > 0`, `d > 0`
  simultaneously satisfying `(1) c log(1+r) ≤ λ₊ - λ₋ ≤ d log(1+r)`, `(2) -c r ≤ λ₊ ≤ -d r`,
  and `(3) -c log(1+r) ≤ λ₋ ≤ -d log(1+r)` on `[0, δ₁]`. As formalized in
  `not_lemma31_same_constants`, no single pair `(c, d)` satisfies `(1)` and `(3)` for any
  `μ > 2`, because `(1)` forces `c < √(μ² - 4)` whereas `(3)` near `r = 0` forces
  `(μ + √(μ² - 4)) / 2 ≤ c`. Reversing `-c` and `-d` in `(2)`–`(3)` (so `c` is uniformly the
  lower ratio bound and `d` the upper ratio bound, `lemma31_root_bounds`) or using separate
  constants per inequality (`lemma31_root_bounds_split`) restores the true estimate used in the
  remainder of the paper. (Line 530 also has a minor typographical omission `\log(+r)` for
  `\log(1+r)`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open Real Set

/-! ### Damping Threshold for `μ > 2` -/

private lemma hasDerivAt_thresholdFn (μ : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun x ↦ μ * Real.log (1 + x) - 2 * x) (μ / (1 + r) - 2) r := by
  have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + r)) r := by
    simpa [one_div] using (((hasDerivAt_id' r).const_add 1).log (by linarith : 1 + r ≠ 0))
  convert (hlog.const_mul μ).fun_sub ((hasDerivAt_id' r).const_mul 2) using 1
  ring

private lemma thresholdFn_continuousOn (μ : ℝ) :
    ContinuousOn (fun x ↦ μ * Real.log (1 + x) - 2 * x) (Set.Ici 0) := fun x hx ↦
  (hasDerivAt_thresholdFn μ (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt

private lemma thresholdFn_strictMonoOn (μ : ℝ) :
    StrictMonoOn (fun x ↦ μ * Real.log (1 + x) - 2 * x) (Set.Icc 0 ((μ - 2) / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 ((μ - 2) / 2))
    ((thresholdFn_continuousOn μ).mono Set.Icc_subset_Ici_self)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_thresholdFn μ (by linarith [hx.1])).deriv, sub_pos,
    lt_div_iff₀ (by linarith [hx.1])]
  linarith [hx.2]

private lemma thresholdFn_strictAntiOn {μ : ℝ} (hμ : 2 < μ) :
    StrictAntiOn (fun x ↦ μ * Real.log (1 + x) - 2 * x) (Set.Ici ((μ - 2) / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici ((μ - 2) / 2))
    ((thresholdFn_continuousOn μ).mono (Set.Ici_subset_Ici.mpr (by linarith)))
  intro x hx
  have hx' : (μ - 2) / 2 < x := by
    rw [interior_Ici] at hx
    exact Set.mem_Ioi.mp hx
  rw [(hasDerivAt_thresholdFn μ (by linarith)).deriv, sub_lt_zero, div_lt_iff₀ (by linarith)]
  linarith

private lemma thresholdFn_neg_at_upper {μ : ℝ} (hμ : 2 < μ) :
    μ * Real.log (1 + (μ ^ 2 + 2 * μ)) - 2 * (μ ^ 2 + 2 * μ) < 0 := by
  have h1 : 1 + (μ ^ 2 + 2 * μ) = (μ + 1) ^ 2 := by ring
  have hlog : Real.log ((μ + 1) ^ 2) = 2 * Real.log (μ + 1) := by rw [Real.log_pow]; norm_num
  have hle : Real.log (μ + 1) ≤ μ := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < μ + 1)
  rw [h1, hlog]; nlinarith

/-- For `μ > 2`, there exists a unique positive real `δ` satisfying `μ * log (1 + δ) - 2 * δ = 0`.
-/
theorem existsUnique_threshold {μ : ℝ} (hμ : 2 < μ) :
    ∃! δ : ℝ, 0 < δ ∧ μ * Real.log (1 + δ) - 2 * δ = 0 := by
  set r₀ : ℝ := (μ - 2) / 2
  set R : ℝ := μ ^ 2 + 2 * μ
  have hr₀_pos : 0 < r₀ := by simp only [r₀]; linarith
  have hr₀_lt_R : r₀ < R := by simp only [r₀, R]; nlinarith
  have hf_r₀_pos : 0 < μ * Real.log (1 + r₀) - 2 * r₀ := by
    have h := (thresholdFn_strictMonoOn μ) ⟨le_rfl, hr₀_pos.le⟩ ⟨hr₀_pos.le, le_rfl⟩ hr₀_pos
    simpa using h
  have hf_R_neg : μ * Real.log (1 + R) - 2 * R < 0 := thresholdFn_neg_at_upper hμ
  have hcont : ContinuousOn (fun x ↦ μ * Real.log (1 + x) - 2 * x) (Set.Icc r₀ R) :=
    (thresholdFn_continuousOn μ).mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr hr₀_pos.le))
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc' hr₀_lt_R.le hcont
    ⟨hf_R_neg.le, hf_r₀_pos.le⟩
  refine ⟨δ, ⟨lt_of_lt_of_le hr₀_pos hδ_mem.1, hδ_eq⟩, fun δ' ⟨hδ'_pos, hδ'_eq⟩ ↦ ?_⟩
  have hδ'_gt_r₀ : r₀ < δ' := by
    by_contra hle; push Not at hle
    have hpos := (thresholdFn_strictMonoOn μ) ⟨le_rfl, hr₀_pos.le⟩ ⟨hδ'_pos.le, hle⟩ hδ'_pos
    simp only [add_zero, Real.log_one, mul_zero, sub_self] at hpos
    linarith
  have hanti := thresholdFn_strictAntiOn hμ
  rcases lt_trichotomy δ' δ with hlt | heq | hgt
  · exact absurd (hanti hδ'_gt_r₀.le hδ_mem.1 hlt) (by linarith)
  · exact heq
  · exact absurd (hanti hδ_mem.1 hδ'_gt_r₀.le hgt) (by linarith)

/-- For `μ > 2`, the unique positive threshold `δ` solving `μ * log (1 + δ) - 2 * δ = 0`.
Returns `0` for `μ ≤ 2`. -/
def dampingThreshold (μ : ℝ) : ℝ :=
  if h : 2 < μ then Classical.choose (existsUnique_threshold h).exists else 0

/-- Definitional unfolding of `dampingThreshold`. -/
theorem dampingThreshold_def (μ : ℝ) :
    dampingThreshold μ =
      if h : 2 < μ then Classical.choose (existsUnique_threshold h).exists else 0 := by rfl

/-- When `μ ≤ 2`, `dampingThreshold μ = 0`. -/
theorem dampingThreshold_of_le_two {μ : ℝ} (hμ : μ ≤ 2) : dampingThreshold μ = 0 := by
  rw [dampingThreshold_def, dite_eq_right (not_lt_of_ge hμ)]

/-- For `μ > 2`, `dampingThreshold μ` is strictly positive. -/
theorem dampingThreshold_pos {μ : ℝ} (hμ : 2 < μ) : 0 < dampingThreshold μ := by
  rw [dampingThreshold_def, dite_eq_left hμ]
  exact (Classical.choose_spec (existsUnique_threshold hμ).exists).1

/-- For `μ > 2`, `dampingThreshold μ` solves `μ * log (1 + δ) - 2 * δ = 0`. -/
theorem dampingThreshold_spec {μ : ℝ} (hμ : 2 < μ) :
    μ * Real.log (1 + dampingThreshold μ) - 2 * dampingThreshold μ = 0 := by
  rw [dampingThreshold_def, dite_eq_left hμ]
  exact (Classical.choose_spec (existsUnique_threshold hμ).exists).2

/-- Uniqueness characterization of `dampingThreshold μ` for `μ > 2`. -/
theorem eq_dampingThreshold_of_spec {μ δ : ℝ} (hμ : 2 < μ) (hδ : 0 < δ)
    (heq : μ * Real.log (1 + δ) - 2 * δ = 0) : δ = dampingThreshold μ :=
  (existsUnique_threshold hμ).unique ⟨hδ, heq⟩ ⟨dampingThreshold_pos hμ, dampingThreshold_spec hμ⟩

/-- For `μ > 2`, `(μ - 2) / 2 < dampingThreshold μ`. -/
theorem dampingThreshold_gt_half_sub {μ : ℝ} (hμ : 2 < μ) :
    (μ - 2) / 2 < dampingThreshold μ := by
  by_contra hle; push Not at hle
  have hpos := (thresholdFn_strictMonoOn μ) ⟨le_rfl, by linarith⟩
    ⟨(dampingThreshold_pos hμ).le, hle⟩ (dampingThreshold_pos hμ)
  have hspec := dampingThreshold_spec hμ
  simp only [add_zero, Real.log_one, mul_zero, sub_self] at hpos
  linarith

/-- For `μ > 2` and `0 < r < dampingThreshold μ`, `μ * log (1 + r) - 2 * r > 0`. -/
theorem mu_log_sub_two_mul_pos {μ r : ℝ} (hμ : 2 < μ) (hr0 : 0 < r)
    (hrδ : r < dampingThreshold μ) : 0 < μ * Real.log (1 + r) - 2 * r := by
  by_cases hr_le : r ≤ (μ - 2) / 2
  · simpa using (thresholdFn_strictMonoOn μ) ⟨le_rfl, by linarith⟩ ⟨hr0.le, hr_le⟩ hr0
  · push Not at hr_le
    simpa [dampingThreshold_spec hμ] using
      (thresholdFn_strictAntiOn hμ) (Set.mem_Ici.mpr hr_le.le)
        (Set.mem_Ici.mpr (dampingThreshold_gt_half_sub hμ).le) hrδ

/-- For `μ > 2` and `0 ≤ r ≤ dampingThreshold μ`, `μ * log (1 + r) - 2 * r ≥ 0`. -/
theorem mu_log_sub_two_mul_nonneg {μ r : ℝ} (hμ : 2 < μ) (hr0 : 0 ≤ r)
    (hrδ : r ≤ dampingThreshold μ) : 0 ≤ μ * Real.log (1 + r) - 2 * r := by
  rcases hr0.eq_or_lt with rfl | hr0'; · simp
  rcases hrδ.eq_or_lt with rfl | hrδ'; · rw [dampingThreshold_spec hμ]
  exact (mu_log_sub_two_mul_pos hμ hr0' hrδ').le

/-- For `μ > 2` and `dampingThreshold μ < r`, `μ * log (1 + r) - 2 * r < 0`. -/
theorem mu_log_sub_two_mul_neg {μ r : ℝ} (hμ : 2 < μ) (hδr : dampingThreshold μ < r) :
    μ * Real.log (1 + r) - 2 * r < 0 := by
  have hgt_r₀ : (μ - 2) / 2 ≤ dampingThreshold μ := (dampingThreshold_gt_half_sub hμ).le
  simpa [dampingThreshold_spec hμ] using
    (thresholdFn_strictAntiOn hμ) hgt_r₀ (hgt_r₀.trans hδr.le) hδr

/-- For `μ ≤ 2` and `0 ≤ r`, `μ * log (1 + r) - 2 * r ≤ 0`. -/
theorem mu_log_sub_two_mul_nonpos_of_le_two {μ r : ℝ} (hμ : μ ≤ 2) (hr : 0 ≤ r) :
    μ * Real.log (1 + r) - 2 * r ≤ 0 := by
  have h1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + r) ≤ r := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)
  nlinarith

/-- For `μ ≤ 2` and `0 < r`, `μ * log (1 + r) - 2 * r < 0`. -/
theorem mu_log_sub_two_mul_neg_of_le_two {μ r : ℝ} (hμ : μ ≤ 2) (hr : 0 < r) :
    μ * Real.log (1 + r) - 2 * r < 0 := by
  have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have h2 : Real.log (1 + r) < r := by
    simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + r) (by linarith)
  nlinarith

/-! ### Characteristic Discriminant and Real Roots -/

/-- Characteristic discriminant `μ² log²(1 + r) - 4 r²` of `y'' + μ log(1 + r) y' + r² y = 0`. -/
def charDiscrim (μ r : ℝ) : ℝ :=
  μ ^ 2 * (Real.log (1 + r)) ^ 2 - 4 * r ^ 2

/-- Definitional unfolding of `charDiscrim`. -/
theorem charDiscrim_def (μ r : ℝ) :
    charDiscrim μ r = μ ^ 2 * (Real.log (1 + r)) ^ 2 - 4 * r ^ 2 := by rfl

/-- Factorization of `charDiscrim` as `(μ log(1 + r) - 2r)(μ log(1 + r) + 2r)`. -/
theorem charDiscrim_eq_mul (μ r : ℝ) :
    charDiscrim μ r = (μ * Real.log (1 + r) - 2 * r) * (μ * Real.log (1 + r) + 2 * r) := by
  rw [charDiscrim_def]; ring

/-- Larger characteristic root `(-μ log(1 + r) + √(charDiscrim μ r)) / 2`. -/
def charRootPlus (μ r : ℝ) : ℝ :=
  (-μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r)) / 2

/-- Smaller characteristic root `(-μ log(1 + r) - √(charDiscrim μ r)) / 2`. -/
def charRootMinus (μ r : ℝ) : ℝ :=
  (-μ * Real.log (1 + r) - Real.sqrt (charDiscrim μ r)) / 2

/-- Definitional unfolding of `charRootPlus`. -/
theorem charRootPlus_def (μ r : ℝ) :
    charRootPlus μ r = (-μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r)) / 2 := by rfl

/-- Definitional unfolding of `charRootMinus`. -/
theorem charRootMinus_def (μ r : ℝ) :
    charRootMinus μ r = (-μ * Real.log (1 + r) - Real.sqrt (charDiscrim μ r)) / 2 := by rfl

/-- Difference of the characteristic roots equals `√(charDiscrim μ r)`. -/
@[simp]
theorem charRootPlus_sub_charRootMinus (μ r : ℝ) :
    charRootPlus μ r - charRootMinus μ r = Real.sqrt (charDiscrim μ r) := by
  rw [charRootPlus_def, charRootMinus_def]; ring

/-- Sum of the characteristic roots equals `-μ * log(1 + r)`. -/
@[simp]
theorem charRootPlus_add_charRootMinus (μ r : ℝ) :
    charRootPlus μ r + charRootMinus μ r = -μ * Real.log (1 + r) := by
  rw [charRootPlus_def, charRootMinus_def]; ring

/-- Vieta product identity `λ₊ * λ₋ = r²` when `0 ≤ charDiscrim μ r`. -/
theorem charRootPlus_mul_charRootMinus {μ r : ℝ} (h : 0 ≤ charDiscrim μ r) :
    charRootPlus μ r * charRootMinus μ r = r ^ 2 := by
  rw [charRootPlus_def, charRootMinus_def]
  have hsq : (Real.sqrt (charDiscrim μ r)) ^ 2 = μ ^ 2 * (Real.log (1 + r)) ^ 2 - 4 * r ^ 2 :=
    Real.sq_sqrt h
  nlinarith

/-- Characteristic quadratic identity `λ₊² + r² = -μ log(1 + r) λ₊` when `0 ≤ charDiscrim μ r`.
-/
theorem charRootPlus_sq_add_sq_eq {μ r : ℝ} (h : 0 ≤ charDiscrim μ r) :
    (charRootPlus μ r) ^ 2 + r ^ 2 = -μ * Real.log (1 + r) * charRootPlus μ r := by
  have hmul := charRootPlus_mul_charRootMinus h
  have hadd := charRootPlus_add_charRootMinus μ r
  linear_combination charRootPlus μ r * hadd - hmul

/-- Characteristic quadratic identity `λ₋² + r² = -μ log(1 + r) λ₋` when `0 ≤ charDiscrim μ r`.
-/
theorem charRootMinus_sq_add_sq_eq {μ r : ℝ} (h : 0 ≤ charDiscrim μ r) :
    (charRootMinus μ r) ^ 2 + r ^ 2 = -μ * Real.log (1 + r) * charRootMinus μ r := by
  have hmul := charRootPlus_mul_charRootMinus h
  have hadd := charRootPlus_add_charRootMinus μ r
  linear_combination charRootMinus μ r * hadd - hmul

/-- Nonnegativity of `charDiscrim μ r` for `μ > 2` and `0 ≤ r ≤ dampingThreshold μ`. -/
theorem charDiscrim_nonneg_of_le_threshold {μ r : ℝ} (hμ : 2 < μ) (hr0 : 0 ≤ r)
    (hrδ : r ≤ dampingThreshold μ) : 0 ≤ charDiscrim μ r := by
  rw [charDiscrim_eq_mul]
  exact mul_nonneg (mu_log_sub_two_mul_nonneg hμ hr0 hrδ)
    (by have := Real.log_nonneg (by linarith : 1 ≤ 1 + r); nlinarith)

/-- Strict positivity of `charDiscrim μ r` for `μ > 2` and `0 < r < dampingThreshold μ`. -/
theorem charDiscrim_pos_of_lt_threshold {μ r : ℝ} (hμ : 2 < μ) (hr0 : 0 < r)
    (hrδ : r < dampingThreshold μ) : 0 < charDiscrim μ r := by
  rw [charDiscrim_eq_mul]
  exact mul_pos (mu_log_sub_two_mul_pos hμ hr0 hrδ)
    (by have := Real.log_pos (by linarith : 1 < 1 + r); nlinarith)

/-- Negativity of `charDiscrim μ r` for `μ > 2` and `r > dampingThreshold μ`. -/
theorem charDiscrim_neg_of_threshold_lt {μ r : ℝ} (hμ : 2 < μ)
    (hδr : dampingThreshold μ < r) : charDiscrim μ r < 0 := by
  rw [charDiscrim_eq_mul]
  have hrpos : 0 < r := (dampingThreshold_pos hμ).trans hδr
  exact mul_neg_of_neg_of_pos (mu_log_sub_two_mul_neg hμ hδr)
    (by have := Real.log_pos (by linarith : 1 < 1 + r); nlinarith)

/-- Negativity of `charDiscrim μ r` for `0 ≤ μ ≤ 2` and `r > 0`. -/
theorem charDiscrim_neg_of_le_two {μ r : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) (hr : 0 < r) :
    charDiscrim μ r < 0 := by
  rw [charDiscrim_eq_mul]
  exact mul_neg_of_neg_of_pos (mu_log_sub_two_mul_neg_of_le_two hμ2 hr)
    (by have := Real.log_pos (by linarith : 1 < 1 + r); nlinarith)

/-- Rationalized representation `-2 * charRootPlus μ r = 4 r² / (μ log(1+r) + √(charDiscrim μ r))`.
-/
theorem neg_two_mul_charRootPlus_eq {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hD : 0 ≤ charDiscrim μ r) :
    -2 * charRootPlus μ r =
      4 * r ^ 2 / (μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r)) := by
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have hden : 0 < μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r) :=
    add_pos_of_pos_of_nonneg (mul_pos hμ hlog) (Real.sqrt_nonneg _)
  rw [eq_div_iff hden.ne', charRootPlus_def]
  have hsq : (Real.sqrt (charDiscrim μ r)) ^ 2 = μ ^ 2 * (Real.log (1 + r)) ^ 2 - 4 * r ^ 2 :=
    Real.sq_sqrt hD
  linarith

/-! ### Low-Frequency Equivalences and Asymptotics -/

private lemma div_one_add_le_log_one_add {r : ℝ} (hr : -1 < r) :
    r / (1 + r) ≤ Real.log (1 + r) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + r)
  have hne : 1 + r ≠ 0 := by linarith
  have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
  rwa [heq] at h

/-- On `[0, δ]` (`0 ≤ δ`), `log(1 + r)` is bounded above and below by positive multiples of `r`.
-/
theorem log_one_add_equiv_on_Icc {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c₁ > 0, ∃ d₁ > 0, ∀ r ∈ Set.Icc 0 δ,
      c₁ * r ≤ Real.log (1 + r) ∧ Real.log (1 + r) ≤ d₁ * r := by
  refine ⟨1 / (1 + δ), by positivity, 1, one_pos, fun r hr ↦ ?_⟩
  have hinv : 1 / (1 + δ) ≤ 1 / (1 + r) :=
    one_div_le_one_div_of_le (by linarith [hr.1]) (by linarith [hr.2])
  have hlow : 1 / (1 + δ) * r ≤ Real.log (1 + r) := by
    calc 1 / (1 + δ) * r ≤ 1 / (1 + r) * r := mul_le_mul_of_nonneg_right hinv hr.1
      _ = r / (1 + r) := by ring
      _ ≤ Real.log (1 + r) := div_one_add_le_log_one_add (by linarith [hr.1])
  have hup : Real.log (1 + r) ≤ 1 * r := by
    have := Real.log_le_sub_one_of_pos (by linarith [hr.1] : 0 < 1 + r)
    linarith
  exact ⟨hlow, hup⟩

/-- Low-frequency equivalence for the real characteristic roots on `[0, δ₁]` when `μ > 2`, using
consistent lower and upper ratio constants `c ≤ |ratio| ≤ d` across all three bounds. -/
theorem lemma31_root_bounds {μ : ℝ} (hμ : 2 < μ) :
    ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ), ∃ c > 0, ∃ d > 0, ∀ r ∈ Set.Icc 0 δ₁,
      (c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
        charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r)) ∧
      (-d * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -c * r) ∧
      (-d * Real.log (1 + r) ≤ charRootMinus μ r ∧
        charRootMinus μ r ≤ -c * Real.log (1 + r)) := by
  set δ := dampingThreshold μ
  set δ₁ := min ((μ - 2) / 4) δ
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (dampingThreshold_pos hμ)
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_right _ _
  have hδ₁_bound : 4 * (1 + δ₁) ^ 2 < μ ^ 2 := by
    have h1 : δ₁ ≤ (μ - 2) / 4 := min_le_left _ _
    nlinarith
  set A₁ := Real.sqrt (μ ^ 2 - 4 * (1 + δ₁) ^ 2)
  set c := min A₁ (min (1 / μ) (μ / 2))
  set d := max μ (2 * (1 + δ₁) / μ)
  have hc_pos : 0 < c :=
    lt_min (Real.sqrt_pos.mpr (by linarith)) (lt_min (by positivity) (by positivity))
  have hd_pos : 0 < d := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_le_δ⟩, c, hc_pos, d, hd_pos, fun r hr ↦ ?_⟩
  have hD := charDiscrim_nonneg_of_le_threshold hμ hr.1 (hr.2.trans hδ₁_le_δ)
  have hlog_nn : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith [hr.1])
  have hlog_le_r : Real.log (1 + r) ≤ r := by
    simpa using Real.log_le_sub_one_of_pos (by linarith [hr.1] : 0 < 1 + r)
  have hr_le_log : r ≤ (1 + δ₁) * Real.log (1 + r) := by
    have hdiv := div_one_add_le_log_one_add (by linarith [hr.1] : -1 < r)
    rw [div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)] at hdiv
    nlinarith [hr.2]
  have hdiff_up : Real.sqrt (charDiscrim μ r) ≤ μ * Real.log (1 + r) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [charDiscrim_def]; nlinarith [sq_nonneg r]
  have hdiff_low : A₁ * Real.log (1 + r) ≤ Real.sqrt (charDiscrim μ r) := by
    rw [← Real.sqrt_sq hlog_nn, ← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    rw [charDiscrim_def]
    have hsq : r ^ 2 ≤ ((1 + δ₁) * Real.log (1 + r)) ^ 2 :=
      pow_le_pow_left₀ hr.1 hr_le_log 2
    nlinarith
  have h1a : c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r := by
    rw [charRootPlus_sub_charRootMinus]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog_nn).trans hdiff_low
  have h1b : charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r) := by
    rw [charRootPlus_sub_charRootMinus]
    exact hdiff_up.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
  have h3a : -d * Real.log (1 + r) ≤ charRootMinus μ r := by
    rw [charRootMinus_def]; have := le_max_left μ (2 * (1 + δ₁) / μ); nlinarith
  have h3b : charRootMinus μ r ≤ -c * Real.log (1 + r) := by
    rw [charRootMinus_def]
    have := (min_le_right A₁ (min (1 / μ) (μ / 2))).trans (min_le_right _ _)
    have := Real.sqrt_nonneg (charDiscrim μ r)
    nlinarith
  have h2 : -d * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -c * r := by
    rcases hr.1.eq_or_lt with rfl | hrpos
    · simp [charRootPlus_def, charDiscrim_def]
    have hrat := neg_two_mul_charRootPlus_eq (by linarith) hrpos hD
    have hden_pos : 0 < μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r) :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.log_pos (by linarith)))
        (Real.sqrt_nonneg _)
    have hlow : 2 * c * r ≤ -2 * charRootPlus μ r := by
      rw [hrat, le_div_iff₀ hden_pos]
      have hden_le : μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r) ≤ 2 * μ * r := by
        nlinarith
      have hc_le : c ≤ 1 / μ := (min_le_right _ _).trans (min_le_left _ _)
      have hmul : 1 / μ * (4 * μ * r) = 4 * r := by field_simp
      have h1 : 2 * c * (2 * μ * r) ≤ 4 * r := by
        have := mul_le_mul_of_nonneg_right hc_le (by positivity : 0 ≤ 4 * μ * r); linarith
      nlinarith
    have hup : -2 * charRootPlus μ r ≤ 2 * d * r := by
      rw [hrat, div_le_iff₀ hden_pos]
      have hden_ge : μ / (1 + δ₁) * r ≤ μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r) := by
        have hsqrt_nn : 0 ≤ Real.sqrt (charDiscrim μ r) := Real.sqrt_nonneg _
        have h1 : μ * r ≤ μ * ((1 + δ₁) * Real.log (1 + r)) :=
          mul_le_mul_of_nonneg_left hr_le_log (by linarith)
        have h2 : μ / (1 + δ₁) * r ≤ μ * Real.log (1 + r) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + δ₁)]; nlinarith
        linarith
      have hd_ge : 2 * (1 + δ₁) / μ ≤ d := le_max_right _ _
      have hmul : 2 * (2 * (1 + δ₁) / μ) * (μ / (1 + δ₁)) = 4 := by field_simp; ring
      have h1 : 4 * r ≤ 2 * d * (μ / (1 + δ₁)) * r := by
        have := mul_le_mul_of_nonneg_right hd_ge (by positivity : 0 ≤ 2 * (μ / (1 + δ₁)) * r)
        nlinarith
      calc 4 * r ^ 2 = (4 * r) * r := by ring
        _ ≤ (2 * d * (μ / (1 + δ₁)) * r) * r := mul_le_mul_of_nonneg_right h1 hrpos.le
        _ = 2 * d * r * (μ / (1 + δ₁) * r) := by ring
        _ ≤ 2 * d * r * (μ * Real.log (1 + r) + Real.sqrt (charDiscrim μ r)) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨h1a, h1b⟩, h2, ⟨h3a, h3b⟩⟩

/-- Componentwise-constant version of `lemma31_root_bounds` preserving the `-cᵢ ... -dᵢ` sign
orientation in parts `(2)` and `(3)` with independent positive constants `(c₁, d₁)`, `(c₂, d₂)`,
`(c₃, d₃)`. -/
theorem lemma31_root_bounds_split {μ : ℝ} (hμ : 2 < μ) :
    ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ),
      (∃ c₁ > 0, ∃ d₁ > 0, ∀ r ∈ Set.Icc 0 δ₁,
        c₁ * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
        charRootPlus μ r - charRootMinus μ r ≤ d₁ * Real.log (1 + r)) ∧
      (∃ c₂ > 0, ∃ d₂ > 0, ∀ r ∈ Set.Icc 0 δ₁,
        -c₂ * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -d₂ * r) ∧
      (∃ c₃ > 0, ∃ d₃ > 0, ∀ r ∈ Set.Icc 0 δ₁,
        -c₃ * Real.log (1 + r) ≤ charRootMinus μ r ∧
        charRootMinus μ r ≤ -d₃ * Real.log (1 + r)) := by
  obtain ⟨δ₁, hδ₁, c, hc, d, hd, h⟩ := lemma31_root_bounds hμ
  exact ⟨δ₁, hδ₁,
    ⟨c, hc, d, hd, fun r hr ↦ (h r hr).1⟩,
    ⟨d, hd, c, hc, fun r hr ↦ (h r hr).2.1⟩,
    ⟨d, hd, c, hc, fun r hr ↦ (h r hr).2.2⟩⟩

/-- Counterexample showing that for every `μ > 2`, no single pair `c > 0`, `d > 0` can satisfy
the literal constant orientation `(1) c log(1+r) ≤ λ₊ - λ₋ ≤ d log(1+r)`,
`(2) -c r ≤ λ₊ ≤ -d r`, and `(3) -c log(1+r) ≤ λ₋ ≤ -d log(1+r)` simultaneously on `[0, δ₁]`.
-/
theorem not_lemma31_same_constants {μ : ℝ} (hμ : 2 < μ) :
    ¬ ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ), ∃ c > 0, ∃ d > 0, ∀ r ∈ Set.Icc 0 δ₁,
      (c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
        charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r)) ∧
      (-c * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -d * r) ∧
      (-c * Real.log (1 + r) ≤ charRootMinus μ r ∧
        charRootMinus μ r ≤ -d * Real.log (1 + r)) := by
  rintro ⟨δ₁, hδ₁, c, _, _, _, hbounds⟩
  have hδ₁_pos : 0 < δ₁ := hδ₁.1
  have hδ₁_le : δ₁ ≤ dampingThreshold μ := hδ₁.2
  set s := Real.sqrt (μ ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = μ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs_lt_μ : s < μ := by nlinarith
  have hc_lt : c < s := by
    have h1 := (hbounds δ₁ ⟨hδ₁_pos.le, le_rfl⟩).1.1
    rw [charRootPlus_sub_charRootMinus] at h1
    have hlog_pos : 0 < Real.log (1 + δ₁) := Real.log_pos (by linarith)
    have hlog_lt : Real.log (1 + δ₁) < δ₁ := by
      simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + δ₁) (by linarith)
    have hD : charDiscrim μ δ₁ < (μ ^ 2 - 4) * (Real.log (1 + δ₁)) ^ 2 := by
      rw [charDiscrim_def]; nlinarith
    have hsqrt_lt : Real.sqrt (charDiscrim μ δ₁) < s * Real.log (1 + δ₁) := by
      rw [← Real.sqrt_sq hlog_pos.le, ← Real.sqrt_mul (by nlinarith)]
      exact Real.sqrt_lt_sqrt (charDiscrim_nonneg_of_le_threshold hμ hδ₁_pos.le hδ₁_le) hD
    nlinarith
  have hwitness : ∃ r ∈ Set.Ioc 0 δ₁,
      r < dampingThreshold μ ∧ (2 * s - μ) * Real.log (1 + r) < Real.sqrt (charDiscrim μ r) := by
    by_cases hms : μ < 2 * s
    · refine ⟨min (δ₁ / 2) (min 1 ((μ - s) * (3 * s - μ) / 24)), ⟨?_, ?_⟩, ?_, ?_⟩
      · exact lt_min (by positivity) (lt_min one_pos (by nlinarith))
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_left _ _).trans_lt (by linarith)
      · set r := min (δ₁ / 2) (min 1 ((μ - s) * (3 * s - μ) / 24))
        have hr_pos : 0 < r := lt_min (by positivity) (lt_min one_pos (by nlinarith))
        have hr_le_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hr_bound : r ≤ (μ - s) * (3 * s - μ) / 24 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h4_bound : 4 * (1 + r) ^ 2 < μ ^ 2 - (2 * s - μ) ^ 2 := by
          have hid : μ ^ 2 - (2 * s - μ) ^ 2 - 4 = (μ - s) * (3 * s - μ) := by nlinarith
          have hstep : 4 * (1 + r) ^ 2 - 4 ≤ 12 * r := by nlinarith
          have hpos_prod : 0 < (μ - s) * (3 * s - μ) := by nlinarith
          linarith
        have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
        have hr_le_log : r ≤ (1 + r) * Real.log (1 + r) := by
          have := div_one_add_le_log_one_add (by linarith : -1 < r)
          rw [div_le_iff₀ (by linarith : 0 < 1 + r)] at this
          nlinarith
        have hr_sq : r ^ 2 ≤ ((1 + r) * Real.log (1 + r)) ^ 2 :=
          pow_le_pow_left₀ hr_pos.le hr_le_log 2
        have hD_gt : (2 * s - μ) ^ 2 * (Real.log (1 + r)) ^ 2 < charDiscrim μ r := by
          rw [charDiscrim_def]; nlinarith [sq_pos_of_pos hlog_pos]
        rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (2 * s - μ) * Real.log (1 + r))]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        nlinarith [sq ((2 * s - μ) * Real.log (1 + r))]
    · push Not at hms
      refine ⟨δ₁ / 2, ⟨by positivity, by linarith⟩, by linarith, ?_⟩
      have hD_pos : 0 < charDiscrim μ (δ₁ / 2) :=
        charDiscrim_pos_of_lt_threshold hμ (by positivity) (by linarith)
      have hle0 : (2 * s - μ) * Real.log (1 + δ₁ / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by linarith))
      exact hle0.trans_lt (Real.sqrt_pos.mpr hD_pos)
  obtain ⟨r, hr, _, hsqrt_gt⟩ := hwitness
  have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith [hr.1])
  have h3 := (hbounds r ⟨hr.1.le, hr.2⟩).2.2.1
  rw [charRootMinus_def] at h3
  nlinarith

/-- For all `r > 0`, `r² - log²(1 + r) > 0`. -/
theorem two_sub_log_sq_pos {r : ℝ} (hr : 0 < r) : 0 < r ^ 2 - (Real.log (1 + r)) ^ 2 := by
  have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have h2 : Real.log (1 + r) < r := by
    simpa using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + r) (by linarith)
  nlinarith

/-- For `μ = 2`, near `r = 0` (`η = 1 / 2 ∈ (0, 1]`),
`(1 / 2) * r³ ≤ r² - log²(1 + r) ≤ 2 * r³` on `[0, η]`. -/
theorem two_sub_log_sq_equiv :
    ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Icc 0 η,
      (1 / 2 : ℝ) * r ^ 3 ≤ r ^ 2 - (Real.log (1 + r)) ^ 2 ∧
        r ^ 2 - (Real.log (1 + r)) ^ 2 ≤ 2 * r ^ 3 := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1
  have hderiv_diff : ∀ x : ℝ, -1 < x →
      HasDerivAt (fun t ↦ t - Real.log (1 + t)) (x / (1 + x)) x := by
    intro x hx
    have hne : 1 + x ≠ 0 := by linarith
    have hlog := ((hasDerivAt_id' x).const_add 1).log hne
    convert (hasDerivAt_id' x).fun_sub hlog using 1; field_simp; ring
  have hlow_mono : MonotoneOn (fun t ↦ t - Real.log (1 + t) - t ^ 2 / 3) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun x hx ↦ ((hderiv_diff x (by linarith [hx.1])).fun_sub
        (((hasDerivAt_id' x).fun_pow 2).div_const 3)).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact ((hderiv_diff x (by linarith [hx.1])).fun_sub
        (((hasDerivAt_id' x).fun_pow 2).div_const 3)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd := (hderiv_diff x (by linarith [hx.1])).fun_sub
        (((hasDerivAt_id' x).fun_pow 2).div_const 3)
      rw [hd.deriv]; norm_num
      have h1x : 0 < 1 + x := by linarith [hx.1]
      rw [div_le_div_iff₀ (by norm_num) h1x]
      nlinarith [hx.1, hx.2]
  have hup_mono : MonotoneOn (fun t ↦ t ^ 2 / 2 - (t - Real.log (1 + t))) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx ↦ ((((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub
        (hderiv_diff x (by linarith [Set.mem_Ici.mp hx]))).continuousAt.continuousWithinAt
    · intro x hx
      have hx0 : 0 < x := by rw [interior_Ici] at hx; exact Set.mem_Ioi.mp hx
      exact ((((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub
        (hderiv_diff x (by linarith))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by rw [interior_Ici] at hx; exact Set.mem_Ioi.mp hx
      have hd := (((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub (hderiv_diff x (by linarith))
      rw [hd.deriv]; norm_num
      have h1x : 0 < 1 + x := by linarith
      rw [div_le_iff₀ h1x]
      nlinarith [hx0]
  have hsub_low : r ^ 2 / 3 ≤ r - Real.log (1 + r) := by
    have h := hlow_mono ⟨le_rfl, by norm_num⟩ hr hr0
    have h0 : (0 : ℝ) - Real.log (1 + 0) - 0 ^ 2 / 3 = 0 := by norm_num
    linarith
  have hsub_up : r - Real.log (1 + r) ≤ r ^ 2 / 2 := by
    have h := hup_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr0 hr0
    have h0 : (0 : ℝ) ^ 2 / 2 - (0 - Real.log (1 + 0)) = 0 := by norm_num
    linarith
  have hlog_low : (2 / 3 : ℝ) * r ≤ Real.log (1 + r) := by
    have hinv : (2 / 3 : ℝ) ≤ 1 / (1 + r) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [hr.2]
    calc (2 / 3 : ℝ) * r ≤ 1 / (1 + r) * r := mul_le_mul_of_nonneg_right hinv hr0
      _ = r / (1 + r) := by ring
      _ ≤ Real.log (1 + r) := div_one_add_le_log_one_add (by linarith)
  have hlog_up : Real.log (1 + r) ≤ r := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)
  have hfac : r ^ 2 - (Real.log (1 + r)) ^ 2 = (r - Real.log (1 + r)) * (r + Real.log (1 + r)) := by
    ring
  rw [hfac]
  constructor
  · have := mul_le_mul hsub_low (by linarith : (5 / 3 : ℝ) * r ≤ r + Real.log (1 + r))
      (by positivity) (by linarith [sq_nonneg r])
    nlinarith [pow_nonneg hr0 3]
  · have := mul_le_mul hsub_up (by linarith : r + Real.log (1 + r) ≤ 2 * r)
      (by linarith : 0 ≤ r + Real.log (1 + r)) (by positivity)
    nlinarith [pow_nonneg hr0 3]

/-! ### Smooth `2 × 2` Fundamental Solution Matrix for `y'' + μ log(1 + r) y' + r² y = 0` -/

/-- Fundamental solution `y₁(t)` of `y'' + μ log(1 + r) y' + r² y = 0` with `y₁(0) = 0`,
`y₁'(0) = 1`. -/
def odeSol1 (μ r t : ℝ) : ℝ :=
  let a := μ * Real.log (1 + r)
  if a ^ 2 < 4 * r ^ 2 then
    let ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
    Real.exp (-(a / 2) * t) * (Real.sin (ω * t) / ω)
  else if a ^ 2 = 4 * r ^ 2 then
    t * Real.exp (-(a / 2) * t)
  else
    (Real.exp (charRootPlus μ r * t) - Real.exp (charRootMinus μ r * t)) /
      (charRootPlus μ r - charRootMinus μ r)

/-- Explicit time derivative `y₁'(t)` of `odeSol1 μ r`. -/
def odeDeriv1 (μ r t : ℝ) : ℝ :=
  let a := μ * Real.log (1 + r)
  if a ^ 2 < 4 * r ^ 2 then
    let ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
    Real.exp (-(a / 2) * t) * (Real.cos (ω * t) - (a / (2 * ω)) * Real.sin (ω * t))
  else if a ^ 2 = 4 * r ^ 2 then
    Real.exp (-(a / 2) * t) * (1 - (a / 2) * t)
  else
    (charRootPlus μ r * Real.exp (charRootPlus μ r * t) -
      charRootMinus μ r * Real.exp (charRootMinus μ r * t)) /
      (charRootPlus μ r - charRootMinus μ r)

/-- Fundamental solution `y₀(t)` of `y'' + μ log(1 + r) y' + r² y = 0` with `y₀(0) = 1`,
`y₀'(0) = 0`, given by `y₁'(t) + μ log(1 + r) y₁(t)`. -/
def odeSol0 (μ r t : ℝ) : ℝ :=
  odeDeriv1 μ r t + μ * Real.log (1 + r) * odeSol1 μ r t

/-- Explicit time derivative `y₀'(t)` of `odeSol0 μ r`, given by `-r² y₁(t)`. -/
def odeDeriv0 (μ r t : ℝ) : ℝ :=
  -(r ^ 2) * odeSol1 μ r t

/-- Definitional unfolding of `odeSol1`. -/
theorem odeSol1_def (μ r t : ℝ) :
    odeSol1 μ r t =
      let a := μ * Real.log (1 + r)
      if a ^ 2 < 4 * r ^ 2 then
        let ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
        Real.exp (-(a / 2) * t) * (Real.sin (ω * t) / ω)
      else if a ^ 2 = 4 * r ^ 2 then
        t * Real.exp (-(a / 2) * t)
      else
        (Real.exp (charRootPlus μ r * t) - Real.exp (charRootMinus μ r * t)) /
          (charRootPlus μ r - charRootMinus μ r) := by rfl

/-- Definitional unfolding of `odeDeriv1`. -/
theorem odeDeriv1_def (μ r t : ℝ) :
    odeDeriv1 μ r t =
      let a := μ * Real.log (1 + r)
      if a ^ 2 < 4 * r ^ 2 then
        let ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
        Real.exp (-(a / 2) * t) * (Real.cos (ω * t) - (a / (2 * ω)) * Real.sin (ω * t))
      else if a ^ 2 = 4 * r ^ 2 then
        Real.exp (-(a / 2) * t) * (1 - (a / 2) * t)
      else
        (charRootPlus μ r * Real.exp (charRootPlus μ r * t) -
          charRootMinus μ r * Real.exp (charRootMinus μ r * t)) /
          (charRootPlus μ r - charRootMinus μ r) := by rfl

/-- Definitional unfolding of `odeSol0`. -/
theorem odeSol0_def (μ r t : ℝ) :
    odeSol0 μ r t = odeDeriv1 μ r t + μ * Real.log (1 + r) * odeSol1 μ r t := by rfl

/-- Definitional unfolding of `odeDeriv0`. -/
theorem odeDeriv0_def (μ r t : ℝ) :
    odeDeriv0 μ r t = -(r ^ 2) * odeSol1 μ r t := by rfl

@[simp]
theorem odeSol1_zero (μ r : ℝ) : odeSol1 μ r 0 = 0 := by
  rw [odeSol1_def]; dsimp only; split_ifs <;> simp

@[simp]
theorem odeDeriv1_zero (μ r : ℝ) : odeDeriv1 μ r 0 = 1 := by
  rw [odeDeriv1_def]; dsimp only
  split_ifs with hlt heq
  · simp
  · simp
  · have hD : 0 < charDiscrim μ r := by
      rw [charDiscrim_def]
      have hgt : 4 * r ^ 2 < (μ * Real.log (1 + r)) ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      linarith
    have hdiff : charRootPlus μ r - charRootMinus μ r ≠ 0 := by
      rw [charRootPlus_sub_charRootMinus]; exact (Real.sqrt_pos.mpr hD).ne'
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact div_self hdiff

@[simp]
theorem odeSol0_zero (μ r : ℝ) : odeSol0 μ r 0 = 1 := by simp [odeSol0_def]

@[simp]
theorem odeDeriv0_zero (μ r : ℝ) : odeDeriv0 μ r 0 = 0 := by simp [odeDeriv0_def]

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  convert ((hasDerivAt_id' t).const_mul c).exp using 1; ring

/-- Derivative of `t ↦ odeSol1 μ r t` equals `odeDeriv1 μ r t` everywhere. -/
theorem hasDerivAt_odeSol1 (μ r t : ℝ) :
    HasDerivAt (odeSol1 μ r) (odeDeriv1 μ r t) t := by
  set a := μ * Real.log (1 + r)
  by_cases hlt : a ^ 2 < 4 * r ^ 2
  · set ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) two_pos
    have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      convert (((hasDerivAt_id' t).const_mul ω).sin.div_const ω) using 1
      field_simp
    have hprod := (hasDerivAt_exp_mul (-(a / 2)) t).fun_mul hsin
    have hfn : (fun s ↦ Real.exp (-(a / 2) * s) * (Real.sin (ω * s) / ω)) = odeSol1 μ r := by
      funext s; rw [odeSol1_def]; dsimp only; rw [ite_eq_left hlt]
    rw [hfn] at hprod
    convert hprod using 1
    rw [odeDeriv1_def]; dsimp only; rw [ite_eq_left hlt]
    dsimp only [a, ω]
    have hsqrt_ne : Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    field_simp; ring
  · by_cases heq : a ^ 2 = 4 * r ^ 2
    · have hprod := (hasDerivAt_id' t).fun_mul (hasDerivAt_exp_mul (-(a / 2)) t)
      have hfn : (fun s ↦ s * Real.exp (-(a / 2) * s)) = odeSol1 μ r := by
        funext s; rw [odeSol1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_left heq]
      rw [hfn] at hprod
      convert hprod using 1
      rw [odeDeriv1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_left heq]; ring
    · set lam₁ := charRootPlus μ r
      set lam₂ := charRootMinus μ r
      have hdiv :=
        ((hasDerivAt_exp_mul lam₁ t).fun_sub (hasDerivAt_exp_mul lam₂ t)).div_const (lam₁ - lam₂)
      have hfn : (fun s ↦ (Real.exp (lam₁ * s) - Real.exp (lam₂ * s)) / (lam₁ - lam₂)) =
          odeSol1 μ r := by
        funext s; rw [odeSol1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_right heq]
      rw [hfn] at hdiv
      convert hdiv using 1
      rw [odeDeriv1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_right heq]

/-- Derivative of `t ↦ odeDeriv1 μ r t` equals
`-(μ * Real.log (1 + r) * odeDeriv1 μ r t + r ^ 2 * odeSol1 μ r t)` everywhere. -/
theorem hasDerivAt_odeDeriv1 (μ r t : ℝ) :
    HasDerivAt (odeDeriv1 μ r)
      (-(μ * Real.log (1 + r) * odeDeriv1 μ r t + r ^ 2 * odeSol1 μ r t)) t := by
  set a := μ * Real.log (1 + r)
  by_cases hlt : a ^ 2 < 4 * r ^ 2
  · set ω := Real.sqrt (4 * r ^ 2 - a ^ 2) / 2
    have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      convert ((hasDerivAt_id' t).const_mul ω).cos using 1; ring
    have hsin : HasDerivAt (fun s ↦ (a / (2 * ω)) * Real.sin (ω * s))
        ((a / (2 * ω)) * (ω * Real.cos (ω * t))) t := by
      convert (((hasDerivAt_id' t).const_mul ω).sin.const_mul (a / (2 * ω))) using 1; ring
    have hprod := (hasDerivAt_exp_mul (-(a / 2)) t).fun_mul (hcos.fun_sub hsin)
    have hfn : (fun s ↦ Real.exp (-(a / 2) * s) *
        (Real.cos (ω * s) - (a / (2 * ω)) * Real.sin (ω * s))) = odeDeriv1 μ r := by
      funext s; rw [odeDeriv1_def]; dsimp only; rw [ite_eq_left hlt]
    rw [hfn] at hprod
    convert hprod using 1
    rw [odeDeriv1_def, odeSol1_def]; dsimp only; rw [ite_eq_left hlt, ite_eq_left hlt]
    dsimp only [a, ω] at *
    set S := Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2)
    have hsqrt_ne : S ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    have hsq : S ^ 2 = 4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2 := Real.sq_sqrt (sub_pos.mpr hlt).le
    field_simp; ring_nf; rw [hsq]; ring
  · by_cases heq : a ^ 2 = 4 * r ^ 2
    · have hlin : HasDerivAt (fun s ↦ 1 - (a / 2) * s) (-(a / 2)) t := by
        convert ((hasDerivAt_id' t).const_mul (a / 2)).const_sub 1 using 1; ring
      have hprod := (hasDerivAt_exp_mul (-(a / 2)) t).fun_mul hlin
      have hfn : (fun s ↦ Real.exp (-(a / 2) * s) * (1 - (a / 2) * s)) = odeDeriv1 μ r := by
        funext s; rw [odeDeriv1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_left heq]
      rw [hfn] at hprod
      convert hprod using 1
      dsimp only [a] at *
      rw [odeDeriv1_def, odeSol1_def]; dsimp only
      simp only [ite_eq_right hlt, ite_eq_left heq]
      linear_combination (t * Real.exp (-(μ * Real.log (1 + r) / 2) * t) / 4) * heq
    · have hD : 0 ≤ charDiscrim μ r := by
        rw [charDiscrim_def]; dsimp only [a] at hlt
        linarith [not_lt.mp hlt]
      set lam₁ := charRootPlus μ r
      set lam₂ := charRootMinus μ r
      have hexp1 :
          HasDerivAt (fun s ↦ lam₁ * Real.exp (lam₁ * s)) (lam₁ ^ 2 * Real.exp (lam₁ * t)) t := by
        convert (hasDerivAt_exp_mul lam₁ t).const_mul lam₁ using 1; ring
      have hexp2 :
          HasDerivAt (fun s ↦ lam₂ * Real.exp (lam₂ * s)) (lam₂ ^ 2 * Real.exp (lam₂ * t)) t := by
        convert (hasDerivAt_exp_mul lam₂ t).const_mul lam₂ using 1; ring
      have hdiv := (hexp1.fun_sub hexp2).div_const (lam₁ - lam₂)
      have hfn : (fun s ↦ (lam₁ * Real.exp (lam₁ * s) - lam₂ * Real.exp (lam₂ * s)) /
          (lam₁ - lam₂)) = odeDeriv1 μ r := by
        funext s; rw [odeDeriv1_def]; dsimp only; rw [ite_eq_right hlt, ite_eq_right heq]
      rw [hfn] at hdiv
      convert hdiv using 1
      dsimp only [a] at hlt heq
      rw [odeDeriv1_def, odeSol1_def]; dsimp only
      simp only [ite_eq_right hlt, ite_eq_right heq]
      have h1 : lam₁ ^ 2 = -(a * lam₁ + r ^ 2) := by linarith [charRootPlus_sq_add_sq_eq hD]
      have h2 : lam₂ ^ 2 = -(a * lam₂ + r ^ 2) := by linarith [charRootMinus_sq_add_sq_eq hD]
      rw [h1, h2]
      dsimp only [a, lam₁, lam₂]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, ← neg_div]
      congr 1; ring

/-- Derivative of `t ↦ odeSol0 μ r t` equals `odeDeriv0 μ r t` everywhere. -/
theorem hasDerivAt_odeSol0 (μ r t : ℝ) :
    HasDerivAt (odeSol0 μ r) (odeDeriv0 μ r t) t := by
  have hd := (hasDerivAt_odeDeriv1 μ r t).fun_add
    ((hasDerivAt_odeSol1 μ r t).const_mul (μ * Real.log (1 + r)))
  have hfn : (fun s ↦ odeDeriv1 μ r s + μ * Real.log (1 + r) * odeSol1 μ r s) = odeSol0 μ r := rfl
  rw [hfn] at hd
  convert hd using 1
  rw [odeDeriv0_def]; ring

/-- Derivative of `t ↦ odeDeriv0 μ r t` equals
`-(μ * Real.log (1 + r) * odeDeriv0 μ r t + r ^ 2 * odeSol0 μ r t)` everywhere. -/
theorem hasDerivAt_odeDeriv0 (μ r t : ℝ) :
    HasDerivAt (odeDeriv0 μ r)
      (-(μ * Real.log (1 + r) * odeDeriv0 μ r t + r ^ 2 * odeSol0 μ r t)) t := by
  have hd := (hasDerivAt_odeSol1 μ r t).const_mul (-(r ^ 2))
  have hfn : (fun s ↦ -(r ^ 2) * odeSol1 μ r s) = odeDeriv0 μ r := rfl
  rw [hfn] at hd
  convert hd using 1
  rw [odeDeriv0_def, odeSol0_def]; ring

/-- Continuity of `t ↦ odeSol0 μ r t`. -/
theorem continuous_odeSol0 (μ r : ℝ) : Continuous (odeSol0 μ r) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_odeSol0 μ r t).continuousAt

/-- Continuity of `t ↦ odeSol1 μ r t`. -/
theorem continuous_odeSol1 (μ r : ℝ) : Continuous (odeSol1 μ r) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_odeSol1 μ r t).continuousAt

/-- Continuity of `t ↦ odeDeriv0 μ r t`. -/
theorem continuous_odeDeriv0 (μ r : ℝ) : Continuous (odeDeriv0 μ r) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_odeDeriv0 μ r t).continuousAt

/-- Continuity of `t ↦ odeDeriv1 μ r t`. -/
theorem continuous_odeDeriv1 (μ r : ℝ) : Continuous (odeDeriv1 μ r) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_odeDeriv1 μ r t).continuousAt

private lemma measurable_charDiscrim (μ : ℝ) : Measurable (charDiscrim μ) := by
  change Measurable (fun r : ℝ ↦ charDiscrim μ r)
  simp only [charDiscrim_def]
  have hlog : Measurable (fun r : ℝ ↦ Real.log (1 + r)) :=
    Real.measurable_log.comp (measurable_const.add measurable_id)
  exact (measurable_const.mul (hlog.pow_const 2)).sub
    (measurable_const.mul (measurable_id.pow_const 2))

private lemma measurable_charRootPlus (μ : ℝ) : Measurable (charRootPlus μ) := by
  change Measurable (fun r : ℝ ↦ charRootPlus μ r)
  simp only [charRootPlus_def]
  have ha : Measurable (fun r : ℝ ↦ -μ * Real.log (1 + r)) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
  exact (ha.add (Real.continuous_sqrt.measurable.comp (measurable_charDiscrim μ))).div_const 2

private lemma measurable_charRootMinus (μ : ℝ) : Measurable (charRootMinus μ) := by
  change Measurable (fun r : ℝ ↦ charRootMinus μ r)
  simp only [charRootMinus_def]
  have ha : Measurable (fun r : ℝ ↦ -μ * Real.log (1 + r)) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
  exact (ha.sub (Real.continuous_sqrt.measurable.comp (measurable_charDiscrim μ))).div_const 2

/-- Measurability of `r ↦ odeSol1 μ r t` for fixed `μ` and `t`. -/
theorem measurable_odeSol1 (μ t : ℝ) : Measurable (fun r ↦ odeSol1 μ r t) := by
  simp only [odeSol1_def]
  have ha : Measurable (fun r : ℝ ↦ μ * Real.log (1 + r)) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
  have ha2 : Measurable (fun r : ℝ ↦ (μ * Real.log (1 + r)) ^ 2) := ha.pow_const 2
  have hr4 : Measurable (fun r : ℝ ↦ 4 * r ^ 2) := measurable_const.mul (measurable_id.pow_const 2)
  have hω : Measurable (fun r : ℝ ↦ Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2) :=
    (Real.continuous_sqrt.measurable.comp (hr4.sub ha2)).div_const 2
  have hexp : Measurable (fun r : ℝ ↦ Real.exp (-(μ * Real.log (1 + r) / 2) * t)) :=
    Real.measurable_exp.comp (((ha.div_const 2).neg).mul_const t)
  have hb1 : Measurable (fun r ↦ Real.exp (-(μ * Real.log (1 + r) / 2) * t) *
      (Real.sin ((Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2) * t) /
        (Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2))) :=
    hexp.mul ((Real.measurable_sin.comp (hω.mul_const t)).div hω)
  have hb2 : Measurable (fun r : ℝ ↦ t * Real.exp (-(μ * Real.log (1 + r) / 2) * t)) :=
    measurable_const.mul hexp
  have hb3 : Measurable (fun r ↦
      (Real.exp (charRootPlus μ r * t) - Real.exp (charRootMinus μ r * t)) /
        (charRootPlus μ r - charRootMinus μ r)) :=
    ((Real.measurable_exp.comp ((measurable_charRootPlus μ).mul_const t)).sub
      (Real.measurable_exp.comp ((measurable_charRootMinus μ).mul_const t))).div
      ((measurable_charRootPlus μ).sub (measurable_charRootMinus μ))
  exact hb1.ite (measurableSet_lt ha2 hr4) (hb2.ite (measurableSet_eq_fun ha2 hr4) hb3)

/-- Measurability of `r ↦ odeDeriv1 μ r t` for fixed `μ` and `t`. -/
theorem measurable_odeDeriv1 (μ t : ℝ) : Measurable (fun r ↦ odeDeriv1 μ r t) := by
  simp only [odeDeriv1_def]
  have ha : Measurable (fun r : ℝ ↦ μ * Real.log (1 + r)) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
  have ha2 : Measurable (fun r : ℝ ↦ (μ * Real.log (1 + r)) ^ 2) := ha.pow_const 2
  have hr4 : Measurable (fun r : ℝ ↦ 4 * r ^ 2) := measurable_const.mul (measurable_id.pow_const 2)
  have hω : Measurable (fun r : ℝ ↦ Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2) :=
    (Real.continuous_sqrt.measurable.comp (hr4.sub ha2)).div_const 2
  have hexp : Measurable (fun r : ℝ ↦ Real.exp (-(μ * Real.log (1 + r) / 2) * t)) :=
    Real.measurable_exp.comp (((ha.div_const 2).neg).mul_const t)
  have h2ω : Measurable (fun r : ℝ ↦
      2 * (Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2)) :=
    measurable_const.mul hω
  have hb1 : Measurable (fun r ↦ Real.exp (-(μ * Real.log (1 + r) / 2) * t) *
      (Real.cos ((Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2) * t) -
        (μ * Real.log (1 + r) /
          (2 * (Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2))) *
          Real.sin ((Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / 2) * t))) :=
    hexp.mul ((Real.measurable_cos.comp (hω.mul_const t)).sub
      ((ha.div h2ω).mul (Real.measurable_sin.comp (hω.mul_const t))))
  have hb2 : Measurable (fun r ↦
      Real.exp (-(μ * Real.log (1 + r) / 2) * t) * (1 - (μ * Real.log (1 + r) / 2) * t)) :=
    hexp.mul (measurable_const.sub ((ha.div_const 2).mul_const t))
  have hb3 : Measurable (fun r ↦
      (charRootPlus μ r * Real.exp (charRootPlus μ r * t) -
        charRootMinus μ r * Real.exp (charRootMinus μ r * t)) /
        (charRootPlus μ r - charRootMinus μ r)) :=
    (((measurable_charRootPlus μ).mul
        (Real.measurable_exp.comp ((measurable_charRootPlus μ).mul_const t))).sub
      ((measurable_charRootMinus μ).mul
        (Real.measurable_exp.comp ((measurable_charRootMinus μ).mul_const t)))).div
      ((measurable_charRootPlus μ).sub (measurable_charRootMinus μ))
  exact hb1.ite (measurableSet_lt ha2 hr4) (hb2.ite (measurableSet_eq_fun ha2 hr4) hb3)

/-- Measurability of `r ↦ odeSol0 μ r t` for fixed `μ` and `t`. -/
theorem measurable_odeSol0 (μ t : ℝ) : Measurable (fun r ↦ odeSol0 μ r t) := by
  simp only [odeSol0_def]
  have ha : Measurable (fun r : ℝ ↦ μ * Real.log (1 + r)) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
  exact (measurable_odeDeriv1 μ t).add (ha.mul (measurable_odeSol1 μ t))

/-- Measurability of `r ↦ odeDeriv0 μ r t` for fixed `μ` and `t`. -/
theorem measurable_odeDeriv0 (μ t : ℝ) : Measurable (fun r ↦ odeDeriv0 μ r t) := by
  simp only [odeDeriv0_def]
  have hneg : Measurable (fun r : ℝ ↦ -(r ^ 2)) := (measurable_id.pow_const 2).neg
  exact hneg.mul (measurable_odeSol1 μ t)

/-! ### Explicit Regime Formulas -/

private lemma osc_freq_eq {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hosc : μ * Real.log (1 + r) < 2 * r) :
    r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2) =
      Real.sqrt (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) := by
  have h1 : 4 - (μ * Real.log (1 + r) / r) ^ 2 =
      (4 * r ^ 2 - (μ * Real.log (1 + r)) ^ 2) / r ^ 2 := by field_simp
  rw [h1, Real.sqrt_div (by
    have hnn := mul_nonneg hμ (Real.log_nonneg (by linarith : 1 ≤ 1 + r))
    nlinarith), Real.sqrt_sq hr.le]
  field_simp

private lemma rpow_neg_half_eq_exp {μ r t : ℝ} (hr : 0 < r) :
    (1 + r) ^ (-(t * μ / 2)) = Real.exp (-(μ * Real.log (1 + r) / 2) * t) := by
  rw [Real.rpow_def_of_pos (by linarith)]; ring_nf

/-- Oscillatory formula for `odeSol1` when `0 ≤ μ`, `0 < r`, and `μ log(1 + r) < 2 r`. -/
theorem odeSol1_eq_osc {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hosc : μ * Real.log (1 + r) < 2 * r) :
    odeSol1 μ r t =
      (1 + r) ^ (-(t * μ / 2)) *
        (2 / (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2))) *
        Real.sin (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2) / 2 * t) := by
  have hlt : (μ * Real.log (1 + r)) ^ 2 < 4 * r ^ 2 := by
    have := mul_nonneg hμ (Real.log_nonneg (by linarith : 1 ≤ 1 + r)); nlinarith
  rw [odeSol1_def]; dsimp only
  rw [ite_eq_left hlt, rpow_neg_half_eq_exp hr, osc_freq_eq hμ hr hosc]; ring

/-- Oscillatory formula for `odeSol0` when `0 ≤ μ`, `0 < r`, and `μ log(1 + r) < 2 r`. -/
theorem odeSol0_eq_osc {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hosc : μ * Real.log (1 + r) < 2 * r) :
    odeSol0 μ r t =
      (1 + r) ^ (-(t * μ / 2)) *
        (Real.cos (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2) / 2 * t) +
          (μ * Real.log (1 + r) / (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2))) *
            Real.sin (r * Real.sqrt (4 - (μ * Real.log (1 + r) / r) ^ 2) / 2 * t)) := by
  have hlt : (μ * Real.log (1 + r)) ^ 2 < 4 * r ^ 2 := by
    have := mul_nonneg hμ (Real.log_nonneg (by linarith : 1 ≤ 1 + r)); nlinarith
  rw [odeSol0_def, odeDeriv1_def, odeSol1_def]; dsimp only
  simp only [ite_eq_left hlt, rpow_neg_half_eq_exp hr, osc_freq_eq hμ hr hosc]; ring

/-- Diffusive formula for `odeSol1` when `0 < r` and `2 r < μ log(1 + r)`. -/
theorem odeSol1_eq_diffusive {μ r t : ℝ} (hr : 0 < r) (hdiff : 2 * r < μ * Real.log (1 + r)) :
    odeSol1 μ r t =
      (Real.exp (charRootPlus μ r * t) - Real.exp (charRootMinus μ r * t)) /
        (charRootPlus μ r - charRootMinus μ r) := by
  have hgt : 4 * r ^ 2 < (μ * Real.log (1 + r)) ^ 2 := by nlinarith
  rw [odeSol1_def]; dsimp only
  rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne']

/-- Diffusive formula for `odeSol0` when `0 < r` and `2 r < μ log(1 + r)`. -/
theorem odeSol0_eq_diffusive {μ r t : ℝ} (hr : 0 < r) (hdiff : 2 * r < μ * Real.log (1 + r)) :
    odeSol0 μ r t =
      (charRootPlus μ r * Real.exp (charRootMinus μ r * t) -
        charRootMinus μ r * Real.exp (charRootPlus μ r * t)) /
        (charRootPlus μ r - charRootMinus μ r) := by
  have hgt : 4 * r ^ 2 < (μ * Real.log (1 + r)) ^ 2 := by nlinarith
  rw [odeSol0_def, odeDeriv1_def, odeSol1_def]; dsimp only
  simp only [ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne']
  have h1 : charRootPlus μ r + μ * Real.log (1 + r) = -charRootMinus μ r := by
    linarith [charRootPlus_add_charRootMinus μ r]
  have h2 : charRootMinus μ r + μ * Real.log (1 + r) = -charRootPlus μ r := by
    linarith [charRootPlus_add_charRootMinus μ r]
  rw [mul_div_assoc', ← add_div]
  congr 1
  linear_combination Real.exp (charRootPlus μ r * t) * h1 -
    Real.exp (charRootMinus μ r * t) * h2

/-! ### Uniform Energy Bounds and Componentwise Estimates -/

private lemma real_ode_energy_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (y₀ y₁ : ℝ) :
    (odeDeriv0 μ r t * y₀ + odeDeriv1 μ r t * y₁) ^ 2 +
        r ^ 2 * (odeSol0 μ r t * y₀ + odeSol1 μ r t * y₁) ^ 2 ≤
      y₁ ^ 2 + r ^ 2 * y₀ ^ 2 := by
  let y : ℝ → ℝ := fun s ↦ odeSol0 μ r s * y₀ + odeSol1 μ r s * y₁
  let v : ℝ → ℝ := fun s ↦ odeDeriv0 μ r s * y₀ + odeDeriv1 μ r s * y₁
  let E : ℝ → ℝ := fun s ↦ v s ^ 2 + r ^ 2 * y s ^ 2
  have hy : ∀ s, HasDerivAt y (v s) s := fun s ↦
    ((hasDerivAt_odeSol0 μ r s).mul_const y₀).fun_add ((hasDerivAt_odeSol1 μ r s).mul_const y₁)
  have hv : ∀ s, HasDerivAt v (-(μ * Real.log (1 + r) * v s + r ^ 2 * y s)) s := fun s ↦ by
    convert ((hasDerivAt_odeDeriv0 μ r s).mul_const y₀).fun_add
      ((hasDerivAt_odeDeriv1 μ r s).mul_const y₁) using 1
    simp only [v, y]; ring
  have hE : ∀ s, HasDerivAt E (-2 * (μ * Real.log (1 + r)) * v s ^ 2) s := fun s ↦ by
    convert ((hv s).pow 2).fun_add (((hy s).pow 2).const_mul (r ^ 2)) using 1; ring
  have ha_nn : 0 ≤ μ * Real.log (1 + r) := mul_nonneg hμ (Real.log_nonneg (by linarith))
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun s ↦ (hE s).differentiableAt) fun s ↦ by
    rw [(hE s).deriv]; nlinarith [sq_nonneg (v s)]
  simpa [E, v, y] using hanti ht

/-- Energy inequality for any complex linear combination of the fundamental solutions: for
`μ ≥ 0`, `r ≥ 0`, and `t ≥ 0`,
`‖w'(t)‖² + r² ‖w(t)‖² ≤ ‖w₁‖² + r² ‖w₀‖²`. -/
theorem ode_energy_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) (w₀ w₁ : ℂ) :
    ‖(odeDeriv0 μ r t : ℂ) * w₀ + (odeDeriv1 μ r t : ℂ) * w₁‖ ^ 2 +
        r ^ 2 * ‖(odeSol0 μ r t : ℂ) * w₀ + (odeSol1 μ r t : ℂ) * w₁‖ ^ 2 ≤
      ‖w₁‖ ^ 2 + r ^ 2 * ‖w₀‖ ^ 2 := by
  have hre := real_ode_energy_le hμ hr ht w₀.re w₁.re
  have him := real_ode_energy_le hμ hr ht w₀.im w₁.im
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith

/-- Uniform norm growth bound for any complex linear combination of the fundamental solutions:
`‖w(t)‖ ≤ ‖w₀‖ + t * (‖w₁‖ + r * ‖w₀‖)` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem ode_sol_norm_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) (w₀ w₁ : ℂ) :
    ‖(odeSol0 μ r t : ℂ) * w₀ + (odeSol1 μ r t : ℂ) * w₁‖ ≤
      ‖w₀‖ + t * (‖w₁‖ + r * ‖w₀‖) := by
  let w : ℝ → ℂ := fun s ↦ (odeSol0 μ r s : ℂ) * w₀ + (odeSol1 μ r s : ℂ) * w₁
  let wt : ℝ → ℂ := fun s ↦ (odeDeriv0 μ r s : ℂ) * w₀ + (odeDeriv1 μ r s : ℂ) * w₁
  have hw : ∀ s, HasDerivAt w (wt s) s := fun s ↦ by
    have h0 := (hasDerivAt_odeSol0 μ r s).smul_const w₀
    have h1 := (hasDerivAt_odeSol1 μ r s).smul_const w₁
    convert h0.fun_add h1 using 1
  have hbound : ∀ s ∈ Set.Icc 0 t, ‖wt s‖ ≤ ‖w₁‖ + r * ‖w₀‖ := fun s hs ↦ by
    have he := ode_energy_le hμ hr hs.1 w₀ w₁
    have hsq : ‖wt s‖ ^ 2 ≤ (‖w₁‖ + r * ‖w₀‖) ^ 2 := by
      have : 0 ≤ r ^ 2 * ‖w s‖ ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg _)
      have : 0 ≤ 2 * ‖w₁‖ * (r * ‖w₀‖) := by positivity
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hw s).hasDerivWithinAt) hbound (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [show w 0 = w₀ by simp [w], sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hmvt
  calc ‖w t‖ = ‖w₀ + (w t - w₀)‖ := by ring_nf
    _ ≤ ‖w₀‖ + ‖w t - w₀‖ := norm_add_le _ _
    _ ≤ ‖w₀‖ + (‖w₁‖ + r * ‖w₀‖) * t := add_le_add le_rfl hmvt
    _ = ‖w₀‖ + t * (‖w₁‖ + r * ‖w₀‖) := by ring

/-- Componentwise bound `|odeSol0 μ r t| ≤ 1` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem abs_odeSol0_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |odeSol0 μ r t| ≤ 1 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [odeSol0_def, odeDeriv1_def, odeSol1_def]
  have he := real_ode_energy_le hμ hr ht 1 0
  simp only [mul_one, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_pow] at he
  have hsq : odeSol0 μ r t ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg (odeDeriv0 μ r t), sq_pos_of_pos hr_pos]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- Componentwise bound `|odeSol1 μ r t| ≤ t` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem abs_odeSol1_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |odeSol1 μ r t| ≤ t := by
  simpa using ode_sol_norm_le hμ hr ht 0 1

/-- Componentwise energy bound `r * |odeSol1 μ r t| ≤ 1` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem mul_abs_odeSol1_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r * |odeSol1 μ r t| ≤ 1 := by
  have he := real_ode_energy_le hμ hr ht 0 1
  simp only [mul_zero, zero_add, mul_one, zero_pow (by norm_num : 2 ≠ 0), one_pow] at he
  have hsq : (r * odeSol1 μ r t) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (odeDeriv1 μ r t)]
  simpa [abs_mul, abs_of_nonneg hr] using abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- Componentwise bound `|odeDeriv0 μ r t| ≤ r` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem abs_odeDeriv0_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |odeDeriv0 μ r t| ≤ r := by
  have he := real_ode_energy_le hμ hr ht 1 0
  simp only [mul_one, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_pow] at he
  have hsq : odeDeriv0 μ r t ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (odeSol0 μ r t))]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hr)

/-- Componentwise bound `|odeDeriv1 μ r t| ≤ 1` for `μ ≥ 0`, `r ≥ 0`, `t ≥ 0`. -/
theorem abs_odeDeriv1_le {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |odeDeriv1 μ r t| ≤ 1 := by
  have he := real_ode_energy_le hμ hr ht 0 1
  simp only [mul_zero, zero_add, mul_one, zero_pow (by norm_num : 2 ≠ 0), one_pow] at he
  have hsq : odeDeriv1 μ r t ^ 2 ≤ 1 ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (odeSol1 μ r t))]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-! ### Elementary Lyapunov Exponential Decay Estimate -/

/-- Spectral damping rate `μ r² log(1 + r) / (r² + (μ log(1 + r))²)` for the Fourier-mode
energy. -/
def dampingRate (μ r : ℝ) : ℝ :=
  μ * r ^ 2 * Real.log (1 + r) / (r ^ 2 + (μ * Real.log (1 + r)) ^ 2)

/-- Definitional unfolding of `dampingRate`. -/
theorem dampingRate_def (μ r : ℝ) :
    dampingRate μ r =
      μ * r ^ 2 * Real.log (1 + r) / (r ^ 2 + (μ * Real.log (1 + r)) ^ 2) := by rfl

/-- Positivity of `dampingRate μ r` for `0 < μ` and `0 < r`. -/
theorem dampingRate_pos {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) : 0 < dampingRate μ r := by
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  rw [dampingRate_def]; positivity

private lemma abs_mul_le_quarter_add {ρ r a b : ℝ} (hρ_pos : 0 < ρ) (hρ : ρ ≤ r / 2) :
    |ρ * (a * b)| ≤ 1 / 4 * b ^ 2 + 1 / 4 * r ^ 2 * a ^ 2 := by
  have h1 : |ρ * (a * b)| ≤ (r / 2) * (|a| * |b|) := by
    rw [abs_mul, abs_of_pos hρ_pos, abs_mul]
    exact mul_le_mul_of_nonneg_right hρ (by positivity)
  have h2 : (r / 2) * (|a| * |b|) ≤ 1 / 4 * b ^ 2 + 1 / 4 * r ^ 2 * a ^ 2 := by
    nlinarith [sq_nonneg (|b| - r * |a|), sq_abs a, sq_abs b]
  exact h1.trans h2

private lemma lyapunov_deriv_nonpos {a r ρ y v : ℝ} (ha_pos : 0 < a) (hρ_le_a : ρ ≤ a)
    (hρa_le_r2 : ρ * a ≤ r ^ 2) (hρ_le_half_r : ρ ≤ r / 2) (hρ_pos : 0 < ρ) :
    (-2 * a + 3 / 2 * ρ) * v ^ 2 + (-ρ / 2 * r ^ 2 + ρ ^ 2 * a / 4) * y ^ 2 +
        ρ ^ 2 / 2 * (y * v) ≤ 0 := by
  have hcoeff_v : -2 * a + 3 / 2 * ρ ≤ -(1 / 2) * a := by linarith
  have hcoeff_y : -ρ / 2 * r ^ 2 + ρ ^ 2 * a / 4 ≤ -(ρ / 4) * r ^ 2 := by
    have : ρ ^ 2 * a = ρ * (ρ * a) := by ring
    nlinarith
  have hρ3 : ρ ^ 3 ≤ 2 * a * r ^ 2 := by
    have h1 : ρ ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq' (by linarith) hρ_le_half_r
    have h2 : ρ ^ 3 = ρ ^ 2 * ρ := by ring
    nlinarith [sq_nonneg r]
  have hid : 2 * a * (1 / 2 * a * v ^ 2 + ρ / 4 * r ^ 2 * y ^ 2 - ρ ^ 2 / 2 * (y * v)) =
      (a * v - ρ ^ 2 / 2 * y) ^ 2 + (a * ρ * r ^ 2 / 2 - ρ ^ 4 / 4) * y ^ 2 := by ring
  have hdisc : 0 ≤ a * ρ * r ^ 2 / 2 - ρ ^ 4 / 4 := by nlinarith
  have hquad_2a :
      0 ≤ 2 * a * (1 / 2 * a * v ^ 2 + ρ / 4 * r ^ 2 * y ^ 2 - ρ ^ 2 / 2 * (y * v)) := by
    rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
  have hquad : 0 ≤ 1 / 2 * a * v ^ 2 + ρ / 4 * r ^ 2 * y ^ 2 - ρ ^ 2 / 2 * (y * v) := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * a) hlt]
  nlinarith [sq_nonneg v, sq_nonneg y]

private lemma real_fourier_energy_exp_decay {μ r t : ℝ} (hμ : 0 < μ) (hr : 0 < r) (ht : 0 ≤ t)
    (y₀ y₁ : ℝ) :
    r ^ 2 * (odeSol0 μ r t * y₀ + odeSol1 μ r t * y₁) ^ 2 ≤
      4 * Real.exp (-(dampingRate μ r / 2) * t) * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2) := by
  set a := μ * Real.log (1 + r)
  set ρ := dampingRate μ r
  have ha_pos : 0 < a := mul_pos hμ (Real.log_pos (by linarith))
  have hden_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hρ_def : ρ = a * r ^ 2 / (r ^ 2 + a ^ 2) := by simp only [ρ, dampingRate_def, a]; ring
  have hρ_pos : 0 < ρ := dampingRate_pos hμ hr
  have hρ_le_a : ρ ≤ a := by rw [hρ_def, div_le_iff₀ hden_pos]; nlinarith [sq_nonneg a]
  have hρa_le_r2 : ρ * a ≤ r ^ 2 := by
    rw [hρ_def, div_mul_eq_mul_div, div_le_iff₀ hden_pos]; nlinarith [sq_nonneg r]
  have hρ_le_half_r : ρ ≤ r / 2 := by
    rw [hρ_def, div_le_div_iff₀ hden_pos two_pos]
    have h2 : 2 * a * r ≤ r ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (r - a)]
    nlinarith [sq_nonneg r]
  let y : ℝ → ℝ := fun s ↦ odeSol0 μ r s * y₀ + odeSol1 μ r s * y₁
  let v : ℝ → ℝ := fun s ↦ odeDeriv0 μ r s * y₀ + odeDeriv1 μ r s * y₁
  let V : ℝ → ℝ := fun s ↦ v s ^ 2 + r ^ 2 * y s ^ 2 + ρ * (y s * v s + (a / 2) * y s ^ 2)
  have hy : ∀ s, HasDerivAt y (v s) s := fun s ↦
    ((hasDerivAt_odeSol0 μ r s).mul_const y₀).fun_add ((hasDerivAt_odeSol1 μ r s).mul_const y₁)
  have hv : ∀ s, HasDerivAt v (-(a * v s + r ^ 2 * y s)) s := fun s ↦ by
    convert ((hasDerivAt_odeDeriv0 μ r s).mul_const y₀).fun_add
      ((hasDerivAt_odeDeriv1 μ r s).mul_const y₁) using 1
    simp only [v, y, a]; ring
  have hV : ∀ s, HasDerivAt V ((-2 * a + ρ) * v s ^ 2 - ρ * r ^ 2 * y s ^ 2) s := fun s ↦ by
    have hd1 := ((hv s).pow 2).fun_add (((hy s).pow 2).const_mul (r ^ 2))
    have hd2 := (((hy s).fun_mul (hv s)).fun_add (((hy s).pow 2).const_mul (a / 2))).const_mul ρ
    convert hd1.fun_add hd2 using 1; ring
  let F : ℝ → ℝ := fun s ↦ Real.exp ((ρ / 2) * s) * V s
  have hF : ∀ s, HasDerivAt F (Real.exp ((ρ / 2) * s) *
      (((-2 * a + 3 / 2 * ρ) * v s ^ 2) +
        (-ρ / 2 * r ^ 2 + ρ ^ 2 * a / 4) * y s ^ 2 + (ρ ^ 2 / 2) * (y s * v s))) s := fun s ↦ by
    convert (hasDerivAt_exp_mul (ρ / 2) s).fun_mul (hV s) using 1; simp only [V]; ring
  have hanti : Antitone F := antitone_of_deriv_nonpos (fun s ↦ (hF s).differentiableAt) fun s ↦ by
    rw [(hF s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (lyapunov_deriv_nonpos ha_pos hρ_le_a hρa_le_r2 hρ_le_half_r hρ_pos)
  have hV_exp : V t ≤ Real.exp (-(ρ / 2) * t) * V 0 := by
    have h1 : Real.exp ((ρ / 2) * t) * V t ≤ V 0 := by simpa [F] using hanti ht
    calc V t = Real.exp (-(ρ / 2) * t) * (Real.exp ((ρ / 2) * t) * V t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp [neg_mul]
      _ ≤ Real.exp (-(ρ / 2) * t) * V 0 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hcross_t := neg_abs_le (ρ * (y t * v t)) |>.trans'
    (neg_le_neg (abs_mul_le_quarter_add hρ_pos hρ_le_half_r))
  have hV_low : 3 / 4 * (r ^ 2 * y t ^ 2) ≤ V t := by
    have : 0 ≤ ρ * (a / 2 * y t ^ 2) := by positivity
    have : 0 ≤ 3 / 4 * v t ^ 2 := by positivity
    dsimp only [V]; linarith
  have hV_0 : V 0 ≤ 7 / 4 * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2) := by
    have hcross_0 := (le_abs_self (ρ * (y₀ * y₁))).trans
      (abs_mul_le_quarter_add hρ_pos hρ_le_half_r)
    have ha0 : ρ * (a / 2 * y₀ ^ 2) ≤ 1 / 2 * r ^ 2 * y₀ ^ 2 := by
      have : ρ * (a / 2 * y₀ ^ 2) = (ρ * a) * (y₀ ^ 2 / 2) := by ring
      nlinarith [sq_nonneg y₀]
    dsimp only [V]
    rw [show y 0 = y₀ by simp [y], show v 0 = y₁ by simp [v]]
    nlinarith [sq_nonneg y₀, sq_nonneg y₁]
  have hexp_nn : 0 ≤ Real.exp (-(ρ / 2) * t) := (Real.exp_pos _).le
  calc r ^ 2 * y t ^ 2 ≤ 4 / 3 * V t := by linarith
    _ ≤ 4 / 3 * (Real.exp (-(ρ / 2) * t) * V 0) := by linarith
    _ ≤ 4 / 3 * (Real.exp (-(ρ / 2) * t) * (7 / 4 * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2))) := by gcongr
    _ = 7 / 3 * Real.exp (-(ρ / 2) * t) * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2) := by ring
    _ ≤ 4 * Real.exp (-(ρ / 2) * t) * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2) := by
      have hnn : 0 ≤ Real.exp (-(ρ / 2) * t) * (r ^ 2 * y₀ ^ 2 + y₁ ^ 2) := by positivity
      linarith

/-- Elementary Lyapunov exponential decay estimate in Fourier space: for `0 < μ`, `0 < r`, and
`0 ≤ t`,
`r² ‖w(t)‖² ≤ 4 exp(-(dampingRate μ r / 2) * t) (r² ‖w₀‖² + ‖w₁‖²)`. -/
theorem fourier_energy_exp_decay {μ r t : ℝ} (hμ : 0 < μ) (hr : 0 < r) (ht : 0 ≤ t)
    (w₀ w₁ : ℂ) :
    r ^ 2 * ‖(odeSol0 μ r t : ℂ) * w₀ + (odeSol1 μ r t : ℂ) * w₁‖ ^ 2 ≤
      4 * Real.exp (-(dampingRate μ r / 2) * t) * (r ^ 2 * ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  have hre := real_fourier_energy_exp_decay hμ hr ht w₀.re w₁.re
  have him := real_fourier_energy_exp_decay hμ hr ht w₀.im w₁.im
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith

end Papers.arxiv_2209_10154
