module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.CarlesonDuality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Carleson-Measure Necessity for $2 \le p < \infty$ and Counterexample for $1 < p < 2$

Second part of Section 7 (Proposition 7.4, lines 1540--1623) of Raymond
Cheng and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.isDiskCarlesonMeasure_of_lintegral_le_of_two_le`,
  `Papers.arxiv_2210_05823.isDiskCarlesonMeasure_of_integral_le_of_two_le`: repaired Carleson
  necessity for $\ell^p_A \to L^p(\mu)$ embeddings in the sharp range $2 \le p < \infty$.
* `Papers.arxiv_2210_05823.exists_not_isDiskCarlesonMeasure_of_lt_two`: counterexample showing
  Carleson necessity fails for every $1 < p < 2$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 7 (`\label{cheeseboogie}`, Proposition 7.4, lines
  1540--1623): `isDiskCarlesonMeasure_of_lintegral_le_of_two_le`,
  `isDiskCarlesonMeasure_of_integral_le_of_two_le`, `exists_not_isDiskCarlesonMeasure_of_lt_two`.

## Formalization Notes

* **Proposition 7.4 (`\label{cheeseboogie}`, `arXiv:2210.05823v1`, lines 1540--1623)**: Proposition
  7.4 states for $1 < p < \infty$ that if $\int_{\mathbb{D}} |f(z)|^p \, d\mu \le C \|f\|_p^p$ for
  all $f \in \ell^p_A$, then $\mu$ is a Carleson measure on $\mathbb{D}$. In the $1 < p < 2$ branch
  of the argument (lines 1540--1560), with $c = 1 - h$ and $a = h^{1/p} c \to 0$ as $h \to 0^+$, the
  ratio $|1 - a^2|^p / (1 - |a|^p)$ in line 1557 tends to $1$ rather than $O(h)$. In fact, the
  statement fails for every $1 < p < 2$: `exists_not_isDiskCarlesonMeasure_of_lt_two` constructs a
  finite Borel measure $\mu = \sum_{n=1}^\infty 2^{-(p/2) n} \delta_{1 - 2^{-n}}$ supported on
  $\mathbb{D}$ that satisfies the $\ell^p_A \to L^p(\mu)$ embedding inequality for all $f \in
  \ell^p_A$ while failing the Carleson-window bound as $h = 2^{-n} \to 0$. For $2 \le p < \infty$,
  the evaluation-kernel argument of lines 1577--1615 is valid and yields the sharp repaired
  statement (`isDiskCarlesonMeasure_of_lintegral_le_of_two_le` and
  `isDiskCarlesonMeasure_of_integral_le_of_two_le`).
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Proposition 7.4: $2 \le p < \infty$ and Counterexample for
$1 < p < 2$ -/

section CarlesonNecessityAndCounterexample

private lemma norm_one_sub_exp_ofReal_mul_I_le (t : ℝ) :
    ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |t| := by
  rw [norm_sub_rev]
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcos := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos
    have hsin := Real.abs_sin_le_abs (x := t / 2)
    have hsin2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (t / 2)]
      nlinarith [abs_nonneg (Real.sin (t / 2))]
    nlinarith [Real.cos_sq_add_sin_sq t, Real.cos_sq_add_sin_sq (t / 2), hcos]
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

/-- **Repaired Carleson necessity for $2 \le p < \infty$**: if $2 \le p$
and $\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le C \|f\|_p^p$ for all $f \in \ell^p_A$ ($C \ge 0$), then
$\mu$ is a Carleson measure on $B(0, 1)$. -/
theorem isDiskCarlesonMeasure_of_lintegral_le_of_two_le {p : ℝ} (hp : 2 ≤ p) {μ : Measure ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p)) :
    IsDiskCarlesonMeasure μ := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hball_le : μ (ball (0 : ℂ) 1) ≤ ENNReal.ofReal C :=
    measure_ball_le_of_forall_lintegral_le hp1 hμ
  refine isDiskCarlesonMeasure_iff.mpr
    ⟨hball_le.trans_lt ENNReal.ofReal_lt_top, max (8 * (C + 1)) ((3 : ℝ) ^ p * C + 1),
      lt_max_of_lt_left (by positivity), fun θ₀ h _ _ hh0 hh1 ↦ ?_⟩
  by_cases hh8 : 1 / 8 ≤ h
  · have hwin_sub : carlesonWindow θ₀ h ⊆ ball (0 : ℂ) 1 :=
      fun _ hz ↦ (mem_carlesonWindow_iff.mp hz).1
    calc μ (carlesonWindow θ₀ h)
        ≤ μ (ball (0 : ℂ) 1) := measure_mono hwin_sub
      _ ≤ ENNReal.ofReal C := hball_le
      _ ≤ ENNReal.ofReal (max (8 * (C + 1)) ((3 : ℝ) ^ p * C + 1) * h) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : C ≤ 8 * (C + 1) * h := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le)
  · push Not at hh8
    have hhp1_le : h ^ (p - 1) ≤ h := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by linarith : 1 ≤ p - 1)
    have hhp1_pos : 0 < h ^ (p - 1) := Real.rpow_pos_of_pos hh0 _
    have h1sub_pos : 0 < 1 - h ^ (p - 1) := by linarith
    let ρ : ℝ := (1 - h ^ (p - 1)) ^ (1 / p)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos h1sub_pos _
    have hρ_lt : ρ < 1 := Real.rpow_lt_one h1sub_pos.le (by linarith) (by positivity)
    have hρ_pow : ρ ^ p = 1 - h ^ (p - 1) := by
      dsimp [ρ]; rw [← Real.rpow_mul h1sub_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1sub_ρ : 1 - ρ ≤ h := by
      have h1h_pos : 0 < 1 - h := by linarith
      have hp_le2 : (1 - h) ^ p ≤ (1 - h) ^ 2 := by
        simpa [Real.rpow_ofNat] using
          Real.rpow_le_rpow_of_exponent_ge h1h_pos (by linarith) hp
      have hle_pow : (1 - h) ^ p ≤ ρ ^ p := by rw [hρ_pow]; nlinarith
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg h1h_pos.le p) hle_pow
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul h1h_pos.le, ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hp0.ne',
        Real.rpow_one, Real.rpow_one] at hle
      linarith
    let θ_star : ℝ := θ₀ + h / 2
    let a : ℂ := (ρ : ℂ) * Complex.exp (((-θ_star : ℝ) : ℂ) * Complex.I)
    have ha_norm : ‖a‖ = ρ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have ha_mem : a ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, ha_norm]; exact hρ_lt
    have hwin_sub : carlesonWindow θ₀ h ⊆
        {z ∈ ball (0 : ℂ) 1 | (3 * h)⁻¹ ≤ 1 / ‖1 - a * z‖} := by
      intro z hz
      rcases mem_carlesonWindow_iff.mp hz with ⟨hz_ball, r, θ, hr_ge, hr_lt, hθ_ge, hθ_le, rfl⟩
      refine ⟨hz_ball, ?_⟩
      have hr_pos : 0 < r := by linarith
      have haz : a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          ((ρ * r : ℝ) : ℂ) * Complex.exp (((θ - θ_star : ℝ) : ℂ) * Complex.I) := by
        dsimp [a]
        rw [show ((ρ : ℂ) * Complex.exp (((-θ_star : ℝ) : ℂ) * Complex.I)) *
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            ((ρ : ℂ) * (r : ℂ)) * (Complex.exp (((-θ_star : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((θ : ℂ) * Complex.I)) by ring,
          ← ofReal_mul, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hdecomp : 1 - a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          ((1 - ρ * r : ℝ) : ℂ) +
            ((ρ * r : ℝ) : ℂ) * (1 - Complex.exp (((θ - θ_star : ℝ) : ℂ) * Complex.I)) := by
        rw [haz]; push_cast; ring
      have hρr_nn : 0 ≤ ρ * r := mul_nonneg hρ_pos.le hr_pos.le
      have hρr_lt : ρ * r < 1 := by nlinarith
      have hnorm_pos : 0 < ‖1 - a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        rw [norm_one, haz, norm_mul, Complex.norm_of_nonneg hρr_nn,
          Complex.norm_exp_ofReal_mul_I, mul_one] at htri
        rw [haz]; linarith
      have hnorm_le : ‖1 - a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 3 * h := by
        have htri := hdecomp ▸ norm_add_le ((1 - ρ * r : ℝ) : ℂ)
          (((ρ * r : ℝ) : ℂ) * (1 - Complex.exp (((θ - θ_star : ℝ) : ℂ) * Complex.I)))
        rw [Complex.norm_of_nonneg (by linarith), norm_mul, Complex.norm_of_nonneg hρr_nn] at htri
        have hexp_le := norm_one_sub_exp_ofReal_mul_I_le (θ - θ_star)
        have habs : |θ - θ_star| ≤ h / 2 := abs_le.mpr ⟨by dsimp [θ_star]; linarith,
          by dsimp [θ_star]; linarith⟩
        have hrad : 1 - ρ * r ≤ 2 * h := by
          have hid : 1 - ρ * r = (1 - ρ) + ρ * (1 - r) := by ring
          nlinarith
        nlinarith [norm_nonneg (1 - Complex.exp (((θ - θ_star : ℝ) : ℂ) * Complex.I))]
      rw [one_div]; exact inv_anti₀ hnorm_pos hnorm_le
    have hlev :=
      evalKernel_levelSet_measure_le hp1 hμ ha_mem (inv_pos.mpr (by positivity : 0 < 3 * h))
    rw [ha_norm, hρ_pow, sub_sub_cancel] at hlev
    have hmul_win : ENNReal.ofReal (((3 * h)⁻¹) ^ p) * μ (carlesonWindow θ₀ h) ≤
        ENNReal.ofReal (C * (1 / h ^ (p - 1))) :=
      (mul_le_mul_right (measure_mono hwin_sub) _).trans hlev
    have hcancel : ENNReal.ofReal ((3 * h) ^ p) * ENNReal.ofReal (((3 * h)⁻¹) ^ p) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
        mul_inv_cancel₀ (by positivity), Real.one_rpow, ENNReal.ofReal_one]
    calc μ (carlesonWindow θ₀ h)
        = (ENNReal.ofReal ((3 * h) ^ p) * ENNReal.ofReal (((3 * h)⁻¹) ^ p)) *
            μ (carlesonWindow θ₀ h) := by rw [hcancel, one_mul]
      _ = ENNReal.ofReal ((3 * h) ^ p) *
            (ENNReal.ofReal (((3 * h)⁻¹) ^ p) * μ (carlesonWindow θ₀ h)) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal ((3 * h) ^ p) * ENNReal.ofReal (C * (1 / h ^ (p - 1))) :=
          mul_le_mul_right hmul_win _
      _ = ENNReal.ofReal ((3 : ℝ) ^ p * C * h) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [Real.mul_rpow (by norm_num) hh0.le]
          have hpow_div : h ^ p / h ^ (p - 1) = h := by
            rw [← Real.rpow_sub hh0, show p - (p - 1) = 1 by ring, Real.rpow_one]
          calc (3 : ℝ) ^ p * h ^ p * (C * (1 / h ^ (p - 1)))
              = (3 : ℝ) ^ p * C * (h ^ p / h ^ (p - 1)) := by ring
            _ = (3 : ℝ) ^ p * C * h := by rw [hpow_div]
      _ ≤ ENNReal.ofReal (max (8 * (C + 1)) ((3 : ℝ) ^ p * C + 1) * h) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (3 : ℝ) ^ p * C * h ≤ ((3 : ℝ) ^ p * C + 1) * h := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh0.le)

/-- Bochner-integral counterpart of `isDiskCarlesonMeasure_of_lintegral_le_of_two_le`. -/
theorem isDiskCarlesonMeasure_of_integral_le_of_two_le {p : ℝ} (hp : 2 ≤ p) {μ : Measure ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ f : LpAnalytic p,
      IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
        ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p) :
    IsDiskCarlesonMeasure μ :=
  isDiskCarlesonMeasure_of_lintegral_le_of_two_le hp hC
    ((forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le
      (by linarith) hC).mpr hμ)

/-- **Counterexample to Carleson necessity for $1 < p < 2$**: for every $1 < p < 2$, the discrete
measure $\mu = \sum_{n=1}^\infty 2^{-(p/2) n} \delta_{1 - 2^{-n}}$ is a finite Borel measure
concentrated on $B(0, 1)$ for which $\ell^p_A$ embeds continuously into $L^p(\mu)$, yet $\mu$ is
not a Carleson measure on $B(0, 1)$. -/
theorem exists_not_isDiskCarlesonMeasure_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ μ : Measure ℂ, μ (ball (0 : ℂ) 1) < ∞ ∧ μ (ball (0 : ℂ) 1)ᶜ = 0 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ f : LpAnalytic p,
        IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
          ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p ∧
          ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p)) ∧
      ¬ IsDiskCarlesonMeasure μ := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q : ℝ := Real.conjExponent p
  let _ : Fact (1 ≤ q) := ⟨hpq.symm.lt.le⟩
  let r : ℕ → ℝ := fun n ↦ 1 - (2 : ℝ)⁻¹ ^ (n + 1)
  let α : ℝ := (2 : ℝ)⁻¹ ^ (p / 2)
  let w : ℕ → ℝ := fun n ↦ α ^ (n + 1)
  let μ : Measure ℂ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp [r]
    have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos n)
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 1)]
  have hzn_mem : ∀ n : ℕ, (r n : ℂ) ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hr_pos n).le]; exact hr_lt n
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_lt : α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hw_sum : Summable w := (summable_geometric_of_lt_one hα_pos.le hα_lt).comp_injective
    Nat.succ_injective
  have hμ_compl : μ (ball (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.sum_apply _ measurableSet_ball.compl]
    have h0 : ∀ n : ℕ,
        (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) (ball (0 : ℂ) 1)ᶜ = 0 := fun n ↦ by
      simp [Measure.dirac_apply' _ measurableSet_ball.compl, hzn_mem n]
    simp_rw [h0, tsum_zero]
  have hμ_ball : μ (ball (0 : ℂ) 1) < ∞ := by
    rw [Measure.sum_apply _ measurableSet_ball]
    have heq : (∑' n : ℕ, (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) (ball (0 : ℂ) 1)) =
        ENNReal.ofReal (∑' n : ℕ, w n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hα_pos.le (n + 1)) hw_sum]
      exact tsum_congr fun n ↦ by simp [w, Measure.dirac_apply' _ measurableSet_ball, hzn_mem n]
    rw [heq]; exact ENNReal.ofReal_lt_top
  let β : ℝ := (2 : ℝ)⁻¹ ^ (1 - p / 2)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ_lt : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hβ_sum : Summable (fun n : ℕ ↦ β ^ (n + 1)) :=
    (summable_geometric_of_lt_one hβ_pos.le hβ_lt).comp_injective Nat.succ_injective
  let C : ℝ := ∑' n : ℕ, β ^ (n + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (pow_pos hβ_pos 1)
    (hβ_sum.le_tsum 0 fun k _ ↦ pow_nonneg hβ_pos.le (k + 1))
  have hlin_le : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p) := by
    intro f
    have hmeas_g : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ p)) :=
      ENNReal.measurable_ofReal.comp ((measurable_lpAnalytic f).norm.pow_const p)
    have hrest : μ.restrict (ball (0 : ℂ) 1) = μ :=
      Measure.restrict_eq_self_of_ae_mem ((ae_iff.mpr hμ_compl))
    rw [hrest, lintegral_sum_measure]
    have hterm_le : ∀ n : ℕ,
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p) ∂(ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) ≤
          ENNReal.ofReal (β ^ (n + 1) * ‖f‖ ^ p) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_g, smul_eq_mul,
        ← ENNReal.ofReal_mul (pow_nonneg hα_pos.le (n + 1))]
      apply ENNReal.ofReal_le_ofReal
      have hev := (LpAnalytic.evalCLM p (r n : ℂ) (hzn_mem n)).le_opNorm f
      rw [LpAnalytic.evalCLM_apply, LpAnalytic.norm_evalCLM hpq (r n : ℂ) (hzn_mem n),
        Complex.norm_of_nonneg (hr_pos n).le] at hev
      have hrq_le : r n ^ q ≤ r n := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (hr_pos n) (hr_lt n).le hpq.symm.lt.le
      have h1_sub_rn : 1 - r n = (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [r]; ring
      have h1_pos : 0 < 1 - r n := by rw [h1_sub_rn]; positivity
      have hden_ge : (1 - r n) ^ (1 / q) ≤ (1 - r n ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow h1_pos.le (by linarith) (one_div_nonneg.mpr hpq.symm.pos.le)
      have hfn_le : ‖f (r n : ℂ)‖ ≤ (1 / (1 - r n) ^ (1 / q)) * ‖f‖ :=
        hev.trans (mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1_pos _) hden_ge) (norm_nonneg f))
      have hfnp_le : ‖f (r n : ℂ)‖ ^ p ≤ ((1 - r n) ^ (p - 1))⁻¹ * ‖f‖ ^ p := by
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hfn_le hp0.le
        rw [Real.mul_rpow (by positivity) (norm_nonneg f),
          Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          ← Real.rpow_mul h1_pos.le] at h1
        have hpq_exp : 1 / q * p = p - 1 := by
          have h := hpq.inv_add_inv_eq_one
          field_simp [hpq.ne_zero, hpq.symm.ne_zero] at h ⊢; linarith
        rwa [hpq_exp, one_div] at h1
      have hw_mul : w n * ((1 - r n) ^ (p - 1))⁻¹ = β ^ (n + 1) := by
        dsimp [w, α, β]
        rw [h1_sub_rn, ← Real.rpow_natCast (2 : ℝ)⁻¹ (n + 1),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2⁻¹), mul_comm ((n + 1 : ℕ) : ℝ) (p - 1),
          Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2⁻¹), Real.rpow_natCast, ← inv_pow, ← mul_pow,
          ← div_eq_mul_inv, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2⁻¹),
          show p / 2 - (p - 1) = 1 - p / 2 by ring]
      calc w n * ‖f (r n : ℂ)‖ ^ p
          ≤ w n * (((1 - r n) ^ (p - 1))⁻¹ * ‖f‖ ^ p) :=
            mul_le_mul_of_nonneg_left hfnp_le (pow_nonneg hα_pos.le (n + 1))
        _ = (w n * ((1 - r n) ^ (p - 1))⁻¹) * ‖f‖ ^ p := by ring
        _ = β ^ (n + 1) * ‖f‖ ^ p := by rw [hw_mul]
    calc (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p)
            ∂(ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)))
        ≤ ∑' n : ℕ, ENNReal.ofReal (β ^ (n + 1) * ‖f‖ ^ p) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' n : ℕ, β ^ (n + 1) * ‖f‖ ^ p) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (hβ_sum.mul_right (‖f‖ ^ p))).symm
      _ = ENNReal.ofReal (C * ‖f‖ ^ p) := by rw [tsum_mul_right]
  refine ⟨μ, hμ_ball, hμ_compl, ⟨C, hC_pos, fun f ↦ ?_⟩, fun hcarl ↦ ?_⟩
  · obtain ⟨hint, hint_le⟩ :=
      (lintegral_norm_rpow_le_iff_integrableOn_and_integral_le hp1.le hC_pos.le f).mp (hlin_le f)
    exact ⟨hint, hint_le, hlin_le f⟩
  · rcases isDiskCarlesonMeasure_iff.mp hcarl with ⟨_, K, hK, hwin⟩
    let γ : ℝ := (2 : ℝ) ^ (1 - p / 2)
    have hγ_gt : 1 < γ := Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt).eventually_gt_atTop K).exists
    let h : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
    have hh0 : 0 < h := by positivity
    have hh1 : h < 1 := by
      dsimp [h]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos n)).trans_lt
        (by norm_num)
    have hmem_win : (r n : ℂ) ∈ carlesonWindow 0 h :=
      mem_carlesonWindow_iff.mpr ⟨hzn_mem n, r n, 0, by dsimp [r, h]; linarith, hr_lt n, le_rfl,
        by linarith, by simp⟩
    have hw_le_win : ENNReal.ofReal (w n) ≤ μ (carlesonWindow 0 h) := by
      have hsing : ENNReal.ofReal (w n) ≤ μ {(r n : ℂ)} := by
        rw [Measure.sum_apply _ (measurableSet_singleton _)]
        calc ENNReal.ofReal (w n)
            = (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) {(r n : ℂ)} := by
              simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
          _ ≤ ∑' k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac (r k : ℂ)) {(r n : ℂ)} :=
              le_tsum
                (fun k : ℕ ↦ (ENNReal.ofReal (w k) • Measure.dirac (r k : ℂ)) {(r n : ℂ)}) n
      exact hsing.trans (measure_mono (singleton_subset_iff.mpr hmem_win))
    have hle_Kh : w n ≤ K * h := by
      have h1 : ENNReal.ofReal (w n) ≤ ENNReal.ofReal (K * h) :=
        hw_le_win.trans (hwin 0 h le_rfl (by positivity) hh0 hh1)
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hh0.le)).mp h1
    have hw_eq : w n = γ ^ (n + 1) * h := by
      dsimp [w, h, α, γ]
      have hα_mul : (2 : ℝ)⁻¹ ^ (p / 2) = (2 : ℝ) ^ (1 - p / 2) * (2 : ℝ)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hα_mul, mul_pow]
    have hγn_lt : K < γ ^ (n + 1) := by
      calc K < γ ^ n := hn
        _ ≤ γ ^ (n + 1) := by
            simpa [pow_succ] using le_mul_of_one_le_right (pow_nonneg (by linarith) n) hγ_gt.le
    rw [hw_eq] at hle_Kh
    have hle_K : γ ^ (n + 1) ≤ K := le_of_mul_le_mul_right hle_Kh hh0
    linarith

end CarlesonNecessityAndCounterexample

end Papers.arxiv_2210_05823

end
