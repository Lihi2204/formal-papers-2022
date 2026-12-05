module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.FirstTermLimit
public import Papers.arxiv_2203_02460.ModifiedError

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Associativity
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Section 5: Asymptotic Independence and Characteristic Function Factorization

Formalizes the characteristic-function asymptotic independence machinery of Section 5
(`main.tex:1680–1793`, equations `(5.2)`, `(5.3)`, `(5.4)`, `(5.5)`) in a 3-variable form
`(N^{n,1}_{η_n(t)}, X_t, Y^{n,1}_t)` serving both Proposition 5.1 (`nu = 0`) and Theorem 2.2,
together with counterexamples to the unscaled literal Proposition 5.1 displays at
`main.tex:1689` and `main.tex:1789`.

## Main declarations

* `Papers.arxiv_2203_02460.psi1_sq_etaGrid_le_of_le_sub`: MVT pointwise bound on
  $\psi_{n,1}(s, \eta_n(t))^2$ for $s \le t - \delta$ and $1 / n < \delta / 2$.
* `Papers.arxiv_2203_02460.tendsto_integral_psi1_sq_etaGrid_head`,
  `Papers.arxiv_2203_02460.tendsto_integral_sq_N_n_1_head`,
  `Papers.arxiv_2203_02460.tendsto_integral_Lambda1_zero`: low-time tail convergence.
* `Papers.arxiv_2203_02460.tendsto_integral_psi1_sq_etaGrid_tail`,
  `Papers.arxiv_2203_02460.tendsto_cexp_integral_psi1_sq_etaGrid_tail`: tail variance and
  Gaussian characteristic-factor convergence.
* `Papers.arxiv_2203_02460.exists_integral_sq_sigma_etaLeft_sub_le`,
  `Papers.arxiv_2203_02460.exists_integral_sq_errorRemY1_tail_le`: uniform $L^2$ tail bounds.
* `Papers.arxiv_2203_02460.integral_mul_cexp_itoIntegral_sub_eq`: conditional characteristic
  function factorization for deterministic Brownian Itô integral increments.
* `Papers.arxiv_2203_02460.tendsto_charFun_N_n_1_X_errorRemY1_sub`,
  `Papers.arxiv_2203_02460.tendsto_charFun_N_n_1_errorRemY1_sub`: repaired 3-variable and
  2-variable asymptotic independence factorization theorems.
* `Papers.arxiv_2203_02460.cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half`,
  `Papers.arxiv_2203_02460.cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half_kappa1`,
  `Papers.arxiv_2203_02460.tendsto_charFun_N_n_1_etaGrid`,
  `Papers.arxiv_2203_02460.not_tendsto_charFun_N_n_1_literal_unit`,
  `Papers.arxiv_2203_02460.not_tendsto_charFun_N_n_1_literal_unsquared`,
  `Papers.arxiv_2203_02460.not_section5_prop_literal_unit_variance`: counterexamples to the
  literal unit-variance (`main.tex:1689`) and unsquared-$\kappa_1$ (`main.tex:1789`) displays.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - Proposition 5.1 (`L1684–1793`): tail bounds (`L1727–1742`, `L1760–1769`), conditional
    characteristic function identity (`L1772–1777`), tail variance limit (`L1779–1787`), repaired
    asymptotic factorization (`tendsto_charFun_N_n_1_X_errorRemY1_sub`,
    `tendsto_charFun_N_n_1_errorRemY1_sub`), and counterexamples to `L1689` and `L1789`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 0. Elementary complex-exponential and $L^2$-to-$L^1$ helpers -/

private lemma norm_cexp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1).re =
        Real.cos x - 1 := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1).im = Real.sin x := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
      simpa [two_mul, add_halves] using Real.cos_two_mul' (x / 2)
    have h3 := Real.sin_sq_add_cos_sq (x / 2)
    have hsin : |Real.sin (x / 2)| ≤ |x| / 2 := by
      have h := Real.abs_sin_le_abs (x := x / 2); rwa [abs_div, abs_two] at h
    have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (|x| / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x]

private lemma norm_cexp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I (x : ℂ)]; exact Complex.norm_exp_ofReal_mul_I x

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hint_sq : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hint_abs : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).abs
  have hI_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hae0 : (fun ω ↦ f ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hI0.symm
    have habs0 : (fun ω ↦ |f ω|) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with ω hω
      simp only [Pi.zero_apply] at hω; rw [sq_eq_zero_iff.mp hω, abs_zero]
    rw [integral_congr_ae habs0, integral_zero, ← hI0, Real.sqrt_zero]
  · set r : ℝ := √(∫ ω, f ω ^ 2 ∂P)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hI_pos
    have hpt : ∀ ω, |f ω| ≤ f ω ^ 2 / (2 * r) + r / 2 := fun ω ↦ by
      have hsq : 0 ≤ (|f ω| - r) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq
      calc |f ω| = (2 * r * |f ω|) / (2 * r) := by field_simp [hr_pos.ne']
        _ ≤ (f ω ^ 2 + r ^ 2) / (2 * r) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = f ω ^ 2 / (2 * r) + r / 2 := by field_simp [hr_pos.ne']
    calc ∫ ω, |f ω| ∂P
        ≤ ∫ ω, (f ω ^ 2 / (2 * r) + r / 2) ∂P :=
          integral_mono hint_abs ((hint_sq.div_const _).add (integrable_const _)) hpt
      _ = (∫ ω, f ω ^ 2 ∂P) / (2 * r) + r / 2 := by
          rw [integral_add (hint_sq.div_const _) (integrable_const _), integral_div, integral_const,
            show P.real Set.univ = 1 by simp [Measure.real_def], one_smul]
      _ = r := by
          have hr2 : r ^ 2 = ∫ ω, f ω ^ 2 ∂P := Real.sq_sqrt hI_nn
          rw [← hr2]; field_simp [hr_pos.ne']; ring

private lemma integrable_cexp_I_mul_of_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (f ω : ℂ))) P :=
  Integrable.of_bound
    (Complex.continuous_exp.measurable.comp_aemeasurable
      (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable hf))
    ).aestronglyMeasurable
    1 (.of_forall fun ω ↦ (norm_cexp_I_mul_real (f ω)).le)

private lemma norm_integral_cexp_sub_cexp_le_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B D₁ D₂ : Ω → ℝ} {c₁ c₂ : ℝ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hD₁ : MemLp D₁ 2 P) (hD₂ : MemLp D₂ 2 P)
    (hdiff : ∀ ω, A ω - B ω = c₁ * D₁ ω + c₂ * D₂ ω) :
    ‖(∫ ω, Complex.exp (Complex.I * (A ω : ℂ)) ∂P) -
        (∫ ω, Complex.exp (Complex.I * (B ω : ℂ)) ∂P)‖ ≤
      |c₁| * √(∫ ω, D₁ ω ^ 2 ∂P) + |c₂| * √(∫ ω, D₂ ω ^ 2 ∂P) := by
  rw [← integral_sub (integrable_cexp_I_mul_of_aemeasurable hA)
    (integrable_cexp_I_mul_of_aemeasurable hB)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ ω, ‖Complex.exp (Complex.I * (A ω : ℂ)) -
      Complex.exp (Complex.I * (B ω : ℂ))‖ ≤ |c₁| * |D₁ ω| + |c₂| * |D₂ ω| := fun ω ↦ by
    have hfac : Complex.exp (Complex.I * (A ω : ℂ)) - Complex.exp (Complex.I * (B ω : ℂ)) =
        Complex.exp (Complex.I * (B ω : ℂ)) *
          (Complex.exp (Complex.I * ((A ω - B ω : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfac, norm_mul, norm_cexp_I_mul_real, one_mul]
    refine (norm_cexp_I_mul_sub_one_le _).trans ?_
    rw [hdiff ω]
    simpa only [abs_mul] using abs_add_le (c₁ * D₁ ω) (c₂ * D₂ ω)
  have hi1 : Integrable (fun ω ↦ |c₁| * |D₁ ω|) P := (hD₁.integrable one_le_two).abs.const_mul _
  have hi2 : Integrable (fun ω ↦ |c₂| * |D₂ ω|) P := (hD₂.integrable one_le_two).abs.const_mul _
  calc ∫ ω, ‖Complex.exp (Complex.I * (A ω : ℂ)) - Complex.exp (Complex.I * (B ω : ℂ))‖ ∂P
      ≤ ∫ ω, (|c₁| * |D₁ ω| + |c₂| * |D₂ ω|) ∂P :=
        integral_mono ((integrable_cexp_I_mul_of_aemeasurable hA).sub
          (integrable_cexp_I_mul_of_aemeasurable hB)).norm (hi1.add hi2) hle
    _ = |c₁| * (∫ ω, |D₁ ω| ∂P) + |c₂| * (∫ ω, |D₂ ω| ∂P) := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    _ ≤ |c₁| * √(∫ ω, D₁ ω ^ 2 ∂P) + |c₂| * √(∫ ω, D₂ ω ^ 2 ∂P) :=
        add_le_add (mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hD₁) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hD₂) (abs_nonneg _))

private lemma intervalIntegral_congr_Ioo' {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ s ∈ Ioo a b, f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma psi1_kernel_brownianIntegrable' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (u : ℝ≥0) :
    BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0) := by
  let f : ℝ → ℝ := fun s ↦ if s < (u : ℝ) then psi1 n α s (u : ℝ) else 0
  have hf_meas : Measurable f :=
    (measurable_psi1 n α (u : ℝ)).ite measurableSet_Iio measurable_const
  have hf_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 (u : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le u.coe_nonneg]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le u.coe_nonneg).mp
      (intervalIntegrable_psi1_sq hn hα_lo u.coe_nonneg)).congr_fun
      (fun s hs ↦ by simp [f, hs.2]) measurableSet_Ioo
  have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const
  have h1_le : ∀ (s : ℝ≥0) (_ : s ∈ Ioc 0 u),
      (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * 1 : ℕ) P).toReal ≤ 1 := fun _ _ ↦ by
    rw [show ((2 * 1 : ℕ) : ℝ≥0∞) = 2 by norm_num,
      eLpNorm_const (1 : ℝ) two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  simpa only [mul_one] using brownianIntegrable_kernel_mul_const (ℱ := ℱ) (P := P) (t := u)
    hf_meas (fun s hs ↦ by simp [f, not_lt.mpr hs]) h1_pred (k := 1) le_rfl
    (fun _ _ ↦ memLp_const (1 : ℝ)) (M := 1) h1_le hf_int

/-! ### 1. Equation `\eqref{L1}`: low-time tail bound and convergence -/

/-- Mean-value pointwise bound (`main.tex:1736–1740`): for $0 < \delta < t$, $1 / n < \delta / 2$,
$\alpha \in (-1/2, 1/2)$, and $0 \le s \le t - \delta$,
$\psi_{n,1}(s, \eta_n(t))^2 \le (\delta / 2)^{2\alpha - 2} n^{-2}$. -/
theorem psi1_sq_etaGrid_le_of_le_sub {n : ℕ} (hn : 0 < n) {α t δ s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (hδ_pos : 0 < δ) (hn_inv : (n : ℝ)⁻¹ < δ / 2)
    (hs0 : 0 ≤ s) (hs : s ≤ t - δ) :
    psi1 n α s (etaGrid n t) ^ 2 ≤ (δ / 2) ^ (2 * α - 2) * ((n : ℝ) ^ 2)⁻¹ := by
  have heta_t_ge : t - (n : ℝ)⁻¹ < etaGrid n t := by linarith [self_sub_etaGrid_lt_inv hn t]
  have hs_eta_le : etaGrid n s ≤ s := etaGrid_le hn hs0
  have hu_ge : δ / 2 < etaGrid n t - s := by linarith
  have hv_ge : δ / 2 < etaGrid n t - etaGrid n s := by linarith
  have hmin_ge : δ / 2 ≤ min (etaGrid n t - s) (etaGrid n t - etaGrid n s) :=
    le_min hu_ge.le hv_ge.le
  have hmvt := abs_rpow_sub_rpow_le' (α := α) (by linarith : α ≤ 1)
    (lt_trans (by positivity) hu_ge) (lt_trans (by positivity) hv_ge)
  have habs_α : |α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow_mono :
      (min (etaGrid n t - s) (etaGrid n t - etaGrid n s)) ^ (α - 1) ≤ (δ / 2) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hmin_ge (by linarith)
  have hdiff_le : |(etaGrid n t - etaGrid n s) - (etaGrid n t - s)| ≤ (n : ℝ)⁻¹ := by
    rw [show (etaGrid n t - etaGrid n s) - (etaGrid n t - s) = s - etaGrid n s by ring,
      abs_of_nonneg (sub_nonneg.mpr hs_eta_le)]
    exact (self_sub_etaGrid_lt_inv hn s).le
  have habs_psi : |psi1 n α s (etaGrid n t)| ≤ (δ / 2) ^ (α - 1) * (n : ℝ)⁻¹ := by
    rw [psi1_def]
    have hpow_nn : 0 ≤ (min (etaGrid n t - s) (etaGrid n t - etaGrid n s)) ^ (α - 1) :=
      Real.rpow_nonneg (le_min (by linarith) (by linarith)) _
    calc |(etaGrid n t - etaGrid n s) ^ α - (etaGrid n t - s) ^ α|
        ≤ |α| * (min (etaGrid n t - s) (etaGrid n t - etaGrid n s)) ^ (α - 1) *
            |(etaGrid n t - etaGrid n s) - (etaGrid n t - s)| := hmvt
      _ ≤ 1 * (δ / 2) ^ (α - 1) * (n : ℝ)⁻¹ :=
          mul_le_mul (mul_le_mul habs_α hpow_mono hpow_nn zero_le_one) hdiff_le
            (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
      _ = (δ / 2) ^ (α - 1) * (n : ℝ)⁻¹ := by rw [one_mul]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_psi 2
  rw [sq_abs, mul_pow, inv_pow, ← Real.rpow_natCast ((δ / 2) ^ (α - 1)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ δ / 2)] at hsq
  simpa only [show (α - 1) * ((2 : ℕ) : ℝ) = 2 * α - 2 by push_cast; ring] using hsq

/-- Low-time $L^2$-integral tail vanishes as $n \to \infty$ (`main.tex:1736–1741`):
$n^{2\alpha + 1} \int_0^{t - \delta} \psi_{n,1}(s, \eta_n(t))^2\,ds \to 0$. -/
theorem tendsto_integral_psi1_sq_etaGrid_head {α t δ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < t) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..(t - δ), psi1 n α s (etaGrid n t) ^ 2)
      atTop (𝓝 0) := by
  have htsub_nn : 0 ≤ t - δ := by linarith
  let C : ℝ := (t - δ) * (δ / 2) ^ (2 * α - 2)
  have hC_tendsto : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (2 * α - 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * α - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * α - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
    simpa only [mul_zero] using hr.const_mul C
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (intervalIntegral.integral_nonneg htsub_nn fun _ _ ↦ sq_nonneg _)) ?_ hC_tendsto
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_inv : (n : ℝ)⁻¹ < δ / 2 := by
    have h1 : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    rw [inv_lt_comm₀ hn_real (by positivity)]; linarith [show (δ / 2)⁻¹ = 2 / δ by field_simp]
  have hsub_le_eta : t - δ ≤ etaGrid n t := by linarith [self_sub_etaGrid_lt_inv hn_pos t]
  have hint_head : IntervalIntegrable (fun s ↦ psi1 n α s (etaGrid n t) ^ 2) volume 0 (t - δ) :=
    (intervalIntegrable_psi1_sq hn_pos hα_lo (etaGrid_nonneg n t)).mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨htsub_nn, hsub_le_eta⟩)))
  have hint_le : ∫ s in (0 : ℝ)..(t - δ), psi1 n α s (etaGrid n t) ^ 2 ≤
      (t - δ) * ((δ / 2) ^ (2 * α - 2) * ((n : ℝ) ^ 2)⁻¹) := by
    calc ∫ s in (0 : ℝ)..(t - δ), psi1 n α s (etaGrid n t) ^ 2
        ≤ ∫ _ in (0 : ℝ)..(t - δ), ((δ / 2) ^ (2 * α - 2) * ((n : ℝ) ^ 2)⁻¹) :=
          intervalIntegral.integral_mono_on htsub_nn hint_head intervalIntegrable_const
            fun s hs ↦ psi1_sq_etaGrid_le_of_le_sub hn_pos hα_lo hα_hi hδ_pos hn_inv hs.1 hs.2
      _ = (t - δ) * ((δ / 2) ^ (2 * α - 2) * ((n : ℝ) ^ 2)⁻¹) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpow_comb : (n : ℝ) ^ (2 * α + 1) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_real.le, ← Real.rpow_add hn_real]
    congr 1; push_cast; ring
  calc (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..(t - δ), psi1 n α s (etaGrid n t) ^ 2
      ≤ (n : ℝ) ^ (2 * α + 1) * ((t - δ) * ((δ / 2) ^ (2 * α - 2) * ((n : ℝ) ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hn_real.le _)
    _ = C * ((n : ℝ) ^ (2 * α + 1) * ((n : ℝ) ^ 2)⁻¹) := by dsimp only [C]; ring
    _ = C * (n : ℝ) ^ (2 * α - 1) := by rw [hpow_comb]

/-- $L^2(P)$ convergence of the low-time head of $N^{n,1}_{\eta_n(t)}$ (`main.tex:1732–1741`). -/
theorem tendsto_integral_sq_N_n_1_head {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {t : ℝ≥0} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (t : ℝ)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
          hW.itoIntegral (fun s _ ↦
            if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
            (Real.toNNReal ((t : ℝ) - δ)) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let a : ℝ≥0 := Real.toNNReal ((t : ℝ) - δ)
  have ha_coe : (a : ℝ) = (t : ℝ) - δ := Real.coe_toNNReal _ (by linarith)
  refine (tendsto_integral_psi1_sq_etaGrid_head hα_lo hα_hi hδ_pos hδ_lt).congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have ha_le_eta : (a : ℝ) ≤ (etaGridNN n t : ℝ) := by
    rw [ha_coe, etaGridNN_coe]
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    have hinv : (n : ℝ)⁻¹ < δ := by
      rw [inv_lt_comm₀ hn_real hδ_pos]; simpa only [one_div] using h1
    linarith [self_sub_etaGrid_lt_inv hn_pos (t : ℝ)]
  let K : ℝ≥0 → Ω → ℝ := fun s _ ↦
    if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0
  have hK : BrownianIntegrable ℱ P K := psi1_kernel_brownianIntegrable' hn_pos hα_lo (etaGridNN n t)
  let g : ℝ → ℝ := fun s ↦
    if s < (etaGridNN n t : ℝ) then psi1 n α s (etaGridNN n t : ℝ) ^ 2 else 0
  have hg_meas : Measurable g :=
    ((measurable_psi1 n α _).pow_const 2).ite measurableSet_Iio measurable_const
  have hK_sq : (fun p : ℝ≥0 × Ω ↦ (K p.1 p.2) ^ 2) = fun p ↦ g (p.1 : ℝ) := by
    ext p; dsimp only [K, g]; split_ifs <;> simp
  have hint_g : ∫ p : ℝ≥0 × Ω, g (p.1 : ℝ) ∂((timeMeasure a).prod P) =
      ∫ s in (0 : ℝ)..((t : ℝ) - δ), psi1 n α s (etaGrid n t) ^ 2 := by
    rw [integral_prod _ (hK_sq ▸ (hK.memLp_timeMeasure a).integrable_sq)]
    simp_rw [integral_const, show P.real Set.univ = 1 by simp [Measure.real_def], one_smul,
      timeMeasure_def, ← nnvolume_def, setIntegral_Ioc_nnvolume_eq_interval a hg_meas, ha_coe]
    exact intervalIntegral_congr_Ioo' (by linarith) fun s hs ↦ by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans_le (ha_coe ▸ ha_le_eta)) h, etaGridNN_coe]
  have hpow : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn_real.le]; congr 1; ring
  have hfn : (fun ω ↦ ((n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral K a ω) ^ 2) =
      fun ω ↦ ((n : ℝ) ^ (α + 1 / 2)) ^ 2 * hW.itoIntegral K a ω ^ 2 := by ext ω; ring
  rw [hfn, integral_const_mul, hW.integral_sq_itoIntegral hc hK a, hpow, hK_sq, hint_g]

/-- Equation `\eqref{L1}` (`main.tex:1727–1742`): for any sequence of measurable phases `Φ n`,
`∫ exp(i Φ_n) * (exp(i λ U_{n,δ}) - 1) ∂P → 0` as `n → ∞`, where `U_{n,δ}` is the `[0, t - δ]`
head of `N^{n,1}_{η_n(t)}`. -/
theorem tendsto_integral_Lambda1_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {t : ℝ≥0} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (t : ℝ))
    (lam : ℝ) {Φ : ℕ → Ω → ℝ} (hΦ : ∀ n, AEMeasurable (Φ n) P) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * (Φ n ω : ℂ)) *
          (Complex.exp (Complex.I * ((lam * ((n : ℝ) ^ (α + 1 / 2) *
            hW.itoIntegral (fun s _ ↦
              if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
              (Real.toNNReal ((t : ℝ) - δ)) ω) : ℝ) : ℂ)) - 1) ∂P)
      atTop (𝓝 0) := by
  let a : ℝ≥0 := Real.toNNReal ((t : ℝ) - δ)
  let U : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s _ ↦
      if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0) a ω
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ |lam| * √(∫ ω, U n ω ^ 2 ∂P)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ √(∫ ω, U n ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto).comp
        (tendsto_integral_sq_N_n_1_head hW hc hα_lo hα_hi hδ_pos hδ_lt)
      rw [Real.sqrt_zero] at h
      exact h
    simpa only [mul_zero] using hsqrt.const_mul |lam|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ?_ hnorm_tendsto)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hK := psi1_kernel_brownianIntegrable' (ℱ := ℱ) (P := P) hn hα_lo (etaGridNN n t)
  have hU_lp : MemLp (U n) 2 P := (hW.memLp_itoIntegral hc hK a).const_mul _
  have h_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (Φ n ω : ℂ)) *
      (Complex.exp (Complex.I * ((lam * U n ω : ℝ) : ℂ)) - 1)) P := by
    refine Integrable.of_bound
      ((integrable_cexp_I_mul_of_aemeasurable (hΦ n)).aestronglyMeasurable.mul
        ((integrable_cexp_I_mul_of_aemeasurable
          (hU_lp.aestronglyMeasurable.aemeasurable.const_mul lam)).aestronglyMeasurable.sub
          aestronglyMeasurable_const))
      2 (.of_forall fun ω ↦ by
        rw [norm_mul, norm_cexp_I_mul_real, one_mul]
        exact (norm_sub_le _ _).trans (by rw [norm_cexp_I_mul_real, norm_one]; norm_num))
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ω, ‖Complex.exp (Complex.I * (Φ n ω : ℂ)) *
          (Complex.exp (Complex.I * ((lam * U n ω : ℝ) : ℂ)) - 1)‖ ∂P
      ≤ ∫ ω, |lam| * |U n ω| ∂P :=
        integral_mono h_int.norm ((hU_lp.integrable one_le_two).abs.const_mul _) fun ω ↦ by
          rw [norm_mul, norm_cexp_I_mul_real, one_mul, ← abs_mul]
          exact norm_cexp_I_mul_sub_one_le (lam * U n ω)
    _ = |lam| * ∫ ω, |U n ω| ∂P := integral_const_mul _ _
    _ ≤ |lam| * √(∫ ω, U n ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hU_lp) (abs_nonneg lam)

/-! ### 2. Equation `\eqref{L3}`: tail variance and Gaussian factor convergence -/

/-- Equation `\eqref{L3}` variance limit (`main.tex:1779–1782`): for $0 < \delta < t$,
$n^{2\alpha + 1} \int_{t -
  \delta}^{\eta_n(t)} \psi_{n,1}(s, \eta_n(t))^2\,ds \to \kappa_1^2(\alpha)$. -/
theorem tendsto_integral_psi1_sq_etaGrid_tail {α t δ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < t) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (2 * α + 1) * ∫ s in (t - δ)..(etaGrid n t), psi1 n α s (etaGrid n t) ^ 2)
      atTop (𝓝 (kappa1Sq α)) := by
  have hsub := (tendsto_integral_psi1_sq_etaGrid hα_lo hα_hi (by linarith : 0 < t)).sub
    (tendsto_integral_psi1_sq_etaGrid_head hα_lo hα_hi hδ_pos hδ_lt)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsub_le_eta : t - δ ≤ etaGrid n t := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    have hinv : (n : ℝ)⁻¹ < δ := by
      rw [inv_lt_comm₀ hn_real hδ_pos]; simpa only [one_div] using h1
    linarith [self_sub_etaGrid_lt_inv hn_pos t]
  have hint_all := intervalIntegrable_psi1_sq hn_pos hα_lo (etaGrid_nonneg n t)
  have hmem : t - δ ∈ Set.uIcc 0 (etaGrid n t) :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hsub_le_eta⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem))
    (hint_all.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc)), mul_add]
  ring

/-- Equation `\eqref{L3}` (`main.tex:1779–1782`): convergence of the conditional Gaussian
characteristic factor to $\exp(-\frac{\lambda^2}{2} \kappa_1^2(\alpha))$. -/
theorem tendsto_cexp_integral_psi1_sq_etaGrid_tail {α t δ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < t) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
        Complex.exp (-((lam ^ 2 / 2 : ℝ) : ℂ) *
          (((n : ℝ) ^ (2 * α + 1) *
            ∫ s in (t - δ)..(etaGrid n t), psi1 n α s (etaGrid n t) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)))) := by
  have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_integral_psi1_sq_etaGrid_tail hα_lo hα_hi hδ_pos hδ_lt)).const_mul
    (-((lam ^ 2 / 2 : ℝ) : ℂ))
  rw [show -((lam ^ 2 / 2 : ℝ) : ℂ) * (kappa1Sq α : ℂ) =
    -((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ) by push_cast; ring] at h1
  exact Complex.continuous_exp.continuousAt.tendsto.comp h1

/-! ### 3. Equations `\eqref{L2a}` & `\eqref{L4}`: uniform $L^2$ tail bounds -/

/-- Uniform $L^2(P)$ rate for $\xi^n_s = \sigma(X^n_{\eta_n(s)}) - \sigma(X_s)$
(`main.tex:1769`): $\mathbb{E}[(\xi^n_s)^2] \le C n^{-(2\alpha + 1)}$ uniformly in $n \ge 1$ and
$s \le T$. -/
theorem exists_integral_sq_sigma_etaLeft_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ s ≤ T, ∫ ω, (σ (X_n (etaLeft n s) ω) - σ (X s ω)) ^ 2 ∂P ≤
        C * (n : ℝ) ^ (-(2 * α + 1)) := by
  obtain ⟨C_cr, hC_cr, hcross⟩ :=
    eulerVolterraSolution_cross_increment_moment_le hW hc hα_lo hα_hi (T := T) X₀ hσ (p := 2) le_rfl
  refine ⟨2 * ((L : ℝ) ^ 2 + 1) * C_cr, by positivity,
    fun {n} hn {X_n X} hX_n hX s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heta_T : etaLeft n s ≤ T := (etaLeft_le n s).trans hs
  have hX_n_lp : MemLp (X_n (etaLeft n s)) 2 P := hX_n.memLp_two _ heta_T
  have hX_lp : MemLp (X s) 2 P := hX.memLp_two _ hs
  have hlip : ∀ ω, (σ (X_n (etaLeft n s) ω) - σ (X s ω)) ^ 2 ≤
      (L : ℝ) ^ 2 * |X_n (etaLeft n s) ω - X s ω| ^ 2 := fun ω ↦ by
    have hd : |σ (X_n (etaLeft n s) ω) - σ (X s ω)| ≤
        (L : ℝ) * |X_n (etaLeft n s) ω - X s ω| := by
      simpa only [Real.dist_eq] using hσ.dist_le_mul (X_n (etaLeft n s) ω) (X s ω)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rwa [sq_abs, mul_pow] at hsq
  have hint_r : Integrable (fun ω ↦ (L : ℝ) ^ 2 * |X_n (etaLeft n s) ω - X s ω| ^ 2) P := by
    simp_rw [sq_abs]
    exact (hX_n_lp.sub hX_lp).integrable_sq.const_mul _
  have hint_l : Integrable (fun ω ↦ (σ (X_n (etaLeft n s) ω) - σ (X s ω)) ^ 2) P :=
    hint_r.mono' (((hσ.continuous.comp_aestronglyMeasurable hX_n_lp.aestronglyMeasurable).sub
      (hσ.continuous.comp_aestronglyMeasurable hX_lp.aestronglyMeasurable)).pow 2)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hlip ω)
  have hpow : |(etaLeft n s : ℝ) - (s : ℝ)| ^ (2 * (α + 1 / 2)) ≤ (n : ℝ) ^ (-(2 * α + 1)) := by
    have hdt : |(etaLeft n s : ℝ) - (s : ℝ)| ≤ (n : ℝ)⁻¹ := by
      rw [abs_sub_comm]; exact self_sub_etaLeft_le_inv hn s
    calc |(etaLeft n s : ℝ) - (s : ℝ)| ^ (2 * (α + 1 / 2))
        ≤ ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2)) :=
          Real.rpow_le_rpow (abs_nonneg _) hdt (by linarith)
      _ = (n : ℝ) ^ (-(2 * α + 1)) := by
          rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]; congr 1; ring
  have hcr := hcross hn hX_n hX s hs (etaLeft n s) heta_T
  simp_rw [Real.rpow_two] at hcr
  rw [show -(2 * (α + 1 / 2)) = -(2 * α + 1) by ring] at hcr
  calc ∫ ω, (σ (X_n (etaLeft n s) ω) - σ (X s ω)) ^ 2 ∂P
      ≤ ∫ ω, (L : ℝ) ^ 2 * |X_n (etaLeft n s) ω - X s ω| ^ 2 ∂P :=
        integral_mono hint_l hint_r hlip
    _ = (L : ℝ) ^ 2 * ∫ ω, |X_n (etaLeft n s) ω - X s ω| ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (L : ℝ) ^ 2 * (C_cr * ((n : ℝ) ^ (-(2 * α + 1)) + (n : ℝ) ^ (-(2 * α + 1)))) := by
        have hcr' : ∫ ω, |X_n (etaLeft n s) ω - X s ω| ^ 2 ∂P ≤
            C_cr * ((n : ℝ) ^ (-(2 * α + 1)) + (n : ℝ) ^ (-(2 * α + 1))) :=
          hcr.trans (by gcongr)
        exact mul_le_mul_of_nonneg_left hcr' (sq_nonneg _)
    _ = 2 * (L : ℝ) ^ 2 * C_cr * (n : ℝ) ^ (-(2 * α + 1)) := by ring
    _ ≤ 2 * ((L : ℝ) ^ 2 + 1) * C_cr * (n : ℝ) ^ (-(2 * α + 1)) := by
        have hpos : 0 ≤ C_cr * (n : ℝ) ^ (-(2 * α + 1)) :=
          mul_nonneg hC_cr.le (Real.rpow_nonneg hn_pos.le _)
        nlinarith

private lemma brownianIntegrable_errorRemY1_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    {n : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P (fun s ω ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω) - σ (X s ω))) := by
  obtain ⟨M_E, hM_E⟩ := hX_n.eLpNorm_two_bdd
  obtain ⟨M_X, hM_X⟩ := hX.eLpNorm_two_bdd
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hσ0_le : (eLpNorm (fun _ : Ω ↦ σ 0) (2 * 1 : ℕ) P).toReal ≤ |σ 0| := by
    rw [← h2, eLpNorm_const (σ 0) two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hσ_lip : ∀ (_ : ℝ≥0) (_ : Ω) x y, |σ x - σ y| ≤ (L : ℝ) * |x - y| :=
    fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y
  have hM_σE : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_E := fun s hs ↦ by
    have hmb := memLp_b_of_memLp (fun _ hZ ↦ isStronglyPredictable_comp_of_continuous
      hσ.continuous hZ) hσ_lip (k := 1) le_rfl hZ_E (h2 ▸ memLp_const (σ 0))
      (h2 ▸ hX_n.memLp_two _ ((etaLeft_le n s).trans hs))
    exact ⟨hmb.1, hmb.2.trans (add_le_add hσ0_le (mul_le_mul_of_nonneg_left
      (by simpa only [← h2] using hM_E _ ((etaLeft_le n s).trans hs)) L.coe_nonneg))⟩
  have hM_σX : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_X := fun s hs ↦ by
    have hmb := memLp_b_of_memLp (fun _ hZ ↦ isStronglyPredictable_comp_of_continuous
      hσ.continuous hZ) hσ_lip (k := 1) le_rfl hX.stronglyPredictable (h2 ▸ memLp_const (σ 0))
      (h2 ▸ hX.memLp_two _ hs)
    exact ⟨hmb.1, hmb.2.trans (add_le_add hσ0_le (mul_le_mul_of_nonneg_left
      (by simpa only [← h2] using hM_X _ hs) L.coe_nonneg))⟩
  refine brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
    ((isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E).sub
      (isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable))
    (k := 1) le_rfl
    (fun s hs ↦ (hM_σE s (hs.2.trans ht)).1.sub (hM_σX s (hs.2.trans ht)).1)
    (M := (|σ 0| + (L : ℝ) * M_E) + (|σ 0| + (L : ℝ) * M_X)) (fun s hs ↦ ?_)
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have h1 := hM_σE s (hs.2.trans ht)
  have h2' := hM_σX s (hs.2.trans ht)
  calc (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω) - σ (X s ω)) (2 * 1 : ℕ) P).toReal
      ≤ (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P +
          eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.1.eLpNorm_ne_top, h2'.1.eLpNorm_ne_top⟩)
          (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ (2 * 1 : ℕ)))
    _ = (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal +
          (eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal :=
        ENNReal.toReal_add h1.1.eLpNorm_ne_top h2'.1.eLpNorm_ne_top
    _ ≤ (|σ 0| + (L : ℝ) * M_E) + (|σ 0| + (L : ℝ) * M_X) := add_le_add h1.2 h2'.2

/-- Uniform $L^2(P)$ bound for the `[t - δ, t]` tail of `errorRemY1` (`\eqref{L2a}` &
`\eqref{L4}`, `main.tex:1765–1769`):
$\mathbb{E}[(R_{n,\delta})^2] \le C' \delta^{2\alpha + 1}$ uniformly in $n \ge 1$ and
$0 < \delta < t$. -/
theorem exists_integral_sq_errorRemY1_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ {t : ℝ≥0}, t ≤ T → ∀ {δ : ℝ}, 0 < δ → δ < (t : ℝ) →
        ∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
          (hW.itoIntegral (fun s ω' ↦
              volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) t ω -
            hW.itoIntegral (fun s ω' ↦
              volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω') - σ (X s ω')))
              (Real.toNNReal ((t : ℝ) - δ)) ω)) ^ 2 ∂P ≤
          C * δ ^ (2 * α + 1) := by
  obtain ⟨C_ξ, hC_ξ, hξ_bd⟩ :=
    exists_integral_sq_sigma_etaLeft_sub_le hW hc hα_lo hα_hi (T := T) X₀ hσ
  have h2α1_pos : 0 < 2 * α + 1 := by linarith
  refine ⟨C_ξ / (2 * α + 1), div_pos hC_ξ h2α1_pos,
    fun {n} hn {X_n X} hX_n hX {t} ht {δ} hδ_pos hδ_lt ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ≥0 := Real.toNNReal ((t : ℝ) - δ)
  have ha_coe : (a : ℝ) = (t : ℝ) - δ := Real.coe_toNNReal _ (by linarith)
  have hat : a ≤ t := by exact_mod_cast (show (a : ℝ) ≤ (t : ℝ) by linarith)
  have h0a : (0 : ℝ≥0) ≤ a := bot_le
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω) - σ (X s ω))
  have hH_bi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_errorRemY1_integrand hα_lo hσ hX_n hX ht
  have hpow : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hpull : (fun ω ↦ ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral H t ω - hW.itoIntegral H a ω)) ^ 2) =
      fun ω ↦ (n : ℝ) ^ (2 * α + 1) * (hW.itoIntegral H t ω - hW.itoIntegral H a ω) ^ 2 := by
    ext ω; rw [mul_pow, hpow]
  rw [hpull, integral_const_mul, hW.integral_sq_itoIntegral_sub hc hH_bi hat]
  have htm (u : ℝ≥0) : timeMeasure u = nnvolume.restrict (Ioc 0 u) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have hprod_eq (u : ℝ≥0) : ∫ p : ℝ≥0 × Ω, (H p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) =
      ∫ s in Ioc 0 u, (∫ ω, H s ω ^ 2 ∂P) ∂nnvolume := by
    have hH_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
      (hH_bi.memLp_timeMeasure u).integrable_sq
    rw [integral_prod (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) hH_sq, htm u]
  have hint_s_t : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, H s ω ^ 2 ∂P) (Ioc 0 t) nnvolume := by
    have h := (hH_bi.memLp_timeMeasure t).integrable_sq.integral_prod_left; rwa [htm t] at h
  have hsplit_set : Ioc (0 : ℝ≥0) t = Ioc 0 a ∪ Ioc a t := (Set.Ioc_union_Ioc_eq_Ioc h0a hat).symm
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) a) (Ioc a t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hsub_int : ∫ p : ℝ≥0 × Ω, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
      ∫ p : ℝ≥0 × Ω, (H p.1 p.2) ^ 2 ∂((timeMeasure a).prod P) =
      ∫ s in Ioc a t, (∫ ω, H s ω ^ 2 ∂P) ∂nnvolume := by
    rw [hprod_eq t, hprod_eq a, hsplit_set,
      setIntegral_union hdisj measurableSet_Ioc
        (hint_s_t.mono_set (Set.Ioc_subset_Ioc_right hat))
        (hint_s_t.mono_set (Set.Ioc_subset_Ioc_left h0a))]
    ring
  rw [hsub_int]
  let g : ℝ → ℝ := fun s ↦ volterraKernel α (t : ℝ) s ^ 2 * (C_ξ * (n : ℝ) ^ (-(2 * α + 1)))
  have hg_meas : Measurable g := ((measurable_volterraKernel α (t : ℝ)).pow_const 2).mul
    measurable_const
  have hg_int_0t : IntervalIntegrable g volume 0 (t : ℝ) :=
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).mul_const _
  have hg_int_Ioc : IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Ioc a t) nnvolume :=
    ((integrableOn_Ioc_nnvolume_iff t hg_meas).mpr hg_int_0t).mono_set
      (Set.Ioc_subset_Ioc_left h0a)
  have hmono : ∫ s in Ioc a t, (∫ ω, H s ω ^ 2 ∂P) ∂nnvolume ≤
      ∫ s in Ioc a t, g (s : ℝ) ∂nnvolume := by
    refine integral_mono_ae (hint_s_t.mono_set (Set.Ioc_subset_Ioc_left h0a)) hg_int_Ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq : ∫ ω, H s ω ^ 2 ∂P = volterraKernel α (t : ℝ) (s : ℝ) ^ 2 *
        ∫ ω, (σ (X_n (etaLeft n s) ω) - σ (X s ω)) ^ 2 ∂P := by
      simp_rw [H, mul_pow, integral_const_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hξ_bd hn hX_n hX s (hs.2.trans ht)) (sq_nonneg _)
  have h_nn_to_real : ∫ s in Ioc a t, g (s : ℝ) ∂nnvolume = ∫ s in (a : ℝ)..(t : ℝ), g s := by
    have hsplit : ∫ s in Ioc 0 t, g (s : ℝ) ∂nnvolume =
        (∫ s in Ioc 0 a, g (s : ℝ) ∂nnvolume) + ∫ s in Ioc a t, g (s : ℝ) ∂nnvolume := by
      rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioc
        (((integrableOn_Ioc_nnvolume_iff t hg_meas).mpr hg_int_0t).mono_set
          (Set.Ioc_subset_Ioc_right hat)) hg_int_Ioc]
    have h0t := setIntegral_Ioc_nnvolume_eq_interval t hg_meas
    have h0a_eq := setIntegral_Ioc_nnvolume_eq_interval a hg_meas
    have hmem : (a : ℝ) ∈ Set.uIcc 0 (t : ℝ) :=
      Set.mem_uIcc.mpr (Or.inl ⟨a.coe_nonneg, by exact_mod_cast hat⟩)
    have h_add := intervalIntegral.integral_add_adjacent_intervals
      (hg_int_0t.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem))
      (hg_int_0t.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc))
    linarith
  have hker_int : ∫ s in (a : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
      δ ^ (2 * α + 1) / (2 * α + 1) := by
    have hcongr : ∫ s in (a : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
        ∫ s in (a : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) :=
      intervalIntegral_congr_Ioo' (by exact_mod_cast hat) fun s hs ↦ by
        rw [volterraKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h,
          mul_comm 2 α, Real.rpow_mul (sub_nonneg.mpr hs.2.le), Real.rpow_two]
    rw [hcongr, ha_coe]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * α)) (t : ℝ)
      (a := (t : ℝ) - δ) (b := (t : ℝ))
    rw [sub_self, show (t : ℝ) - ((t : ℝ) - δ) = δ by ring] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * α)),
      Real.zero_rpow h2α1_pos.ne', sub_zero]
  have hcancel : (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  calc (n : ℝ) ^ (2 * α + 1) * ∫ s in Ioc a t, (∫ ω, H s ω ^ 2 ∂P) ∂nnvolume
      ≤ (n : ℝ) ^ (2 * α + 1) * ∫ s in Ioc a t, g (s : ℝ) ∂nnvolume :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (2 * α + 1) *
          ((∫ s in (a : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2) *
            (C_ξ * (n : ℝ) ^ (-(2 * α + 1)))) := by
        rw [h_nn_to_real]; dsimp only [g]; rw [intervalIntegral.integral_mul_const]
    _ = C_ξ / (2 * α + 1) * δ ^ (2 * α + 1) := by
        rw [hker_int]
        calc (n : ℝ) ^ (2 * α + 1) *
              (δ ^ (2 * α + 1) / (2 * α + 1) * (C_ξ * (n : ℝ) ^ (-(2 * α + 1))))
            = ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) *
                (C_ξ / (2 * α + 1) * δ ^ (2 * α + 1)) := by ring
          _ = C_ξ / (2 * α + 1) * δ ^ (2 * α + 1) := by rw [hcancel, one_mul]

/-! ### 4. Conditional characteristic function identity (`main.tex:1772–1777`) -/

private lemma isFilteredIndepPreBrownian_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · exact iIndepFun.of_subsingleton
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    rw [show (fun ω (_ : Unit) ↦ W t ω - W s ω) = (fun r (_ : Unit) ↦ r) ∘ (W t - W s) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le

private lemma brownianIntegrable_indicator_Ioc_mul' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (a b : ℝ≥0) {ξ : Ω → ℝ} {M : ℝ}
    (hξ : StronglyMeasurable[ℱ a] ξ) (hξ_b : ∀ ω, |ξ ω| ≤ M) :
    BrownianIntegrable ℱ P (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) := by
  have hξ_pred : IsStronglyPredictable ℱ (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) := by
    have heq : (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) =
        simpleHolding (fun j ↦ if j = 0 then a else b) 1 (fun _ ↦ ξ) := by
      ext u ω; simp [simpleHolding_def, Set.indicator, Set.mem_Ioc]
    rw [heq]
    exact isStronglyPredictable_simpleHolding fun j hj ↦ by
      obtain rfl := Nat.lt_one_iff.mp hj; simpa using hξ
  have hpred : IsStronglyPredictable ℱ (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) := by
    have heq : (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) =
        fun u ω ↦ (if a < u ∧ u ≤ b then ξ ω else 0) * H u ω := by
      ext u ω; split_ifs <;> simp
    rw [heq]; exact hξ_pred.mul hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  have hM0 : 0 ≤ max 0 M := le_max_left _ _
  refine ((hH.memLp T).const_mul (max 0 M)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨u, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hξ_b ω).trans (le_max_right _ _)) (abs_nonneg _)
  · rw [abs_zero]; positivity

private lemma setIntegral_cexp_itoIntegral_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf_meas : Measurable f) {a u : ℝ≥0} (hau : a ≤ u)
    (hf_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 (u : ℝ))
    (hH : BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)))
    (lam : ℝ) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    ∫ ω in F, Complex.exp (Complex.I *
        ((lam * (hW.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) u ω -
          hW.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) a ω) : ℝ) : ℂ)) ∂P =
      Complex.exp (-((lam ^ 2 / 2 * ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2 : ℝ) : ℂ)) *
        (P.real F : ℂ) := by
  classical
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ f (s : ℝ)
  let V : Ω → ℝ := fun ω ↦ hW.itoIntegral H u ω - hW.itoIntegral H a ω
  let v : ℝ := ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2
  have hv_nn : 0 ≤ v :=
    intervalIntegral.integral_nonneg (by exact_mod_cast hau) fun _ _ ↦ sq_nonneg _
  let indF : Ω → ℝ := fun ω ↦ if ω ∈ F then 1 else 0
  have hindF_m : StronglyMeasurable[ℱ a] indF :=
    stronglyMeasurable_const.ite hF stronglyMeasurable_const
  have hindF_b : ∀ ω, |indF ω| ≤ 1 := fun ω ↦ by dsimp only [indF]; split_ifs <;> norm_num
  let HF : ℝ≥0 → Ω → ℝ := fun s ω ↦ if a < s ∧ s ≤ u then indF ω * H s ω else 0
  have hHF_bi : BrownianIntegrable ℱ P HF :=
    brownianIntegrable_indicator_Ioc_mul' hH a u hindF_m hindF_b
  have hI_eq : hW.itoIntegral HF u =ᵐ[P] fun ω ↦ indF ω * V ω := by
    have h := (hW.itoIntegral_mul_indicator_Ioc_indist hc hH hau hindF_m hindF_b).ae_eq_eval u
    simpa only [Set.mem_Ioc, min_self, min_eq_right hau] using h
  have hQ_eq (ω : Ω) : itoQuadVar HF u ω = if ω ∈ F then v else 0 := by
    rw [itoQuadVar_apply]
    by_cases hω : ω ∈ F
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h]
      let g : ℝ → ℝ := fun s ↦ if (a : ℝ) < s ∧ s ≤ (u : ℝ) then f s ^ 2 else 0
      have hg_meas : Measurable g :=
        (hf_meas.pow_const 2).ite (measurableSet_Ioc : MeasurableSet (Ioc (a : ℝ) (u : ℝ)))
          measurable_const
      have hfn : (fun s : ℝ≥0 ↦ HF s ω ^ 2) = fun s : ℝ≥0 ↦ g (s : ℝ) := by
        ext s; dsimp only [HF, indF, H, g]
        simp only [hω, ↓reduceIte, one_mul, NNReal.coe_lt_coe, NNReal.coe_le_coe]
        split_ifs <;> simp
      rw [hfn, setIntegral_Ioc_nnvolume_eq_interval u hg_meas]
      have h1 : IntervalIntegrable g volume 0 (a : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le a.coe_nonneg).mpr
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le a.coe_nonneg).mp
            (intervalIntegrable_const (c := (0 : ℝ)))).congr_fun
            (fun s hs ↦ by simp [g, not_lt.mpr hs.2.le]) measurableSet_Ioo)
      have h2 : IntervalIntegrable g volume (a : ℝ) (u : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hau)).mpr
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hau)).mp
            (hf_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc.mpr
              (Or.inl ⟨a.coe_nonneg, by exact_mod_cast hau⟩)) Set.right_mem_uIcc))).congr_fun
            (fun s hs ↦ by simp [g, hs.1, hs.2.le]) measurableSet_Ioo)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hhead : ∫ s in (0 : ℝ)..(a : ℝ), g s = 0 := by
        rw [intervalIntegral_congr_Ioo' a.coe_nonneg (g := fun _ ↦ 0)
          fun s hs ↦ by simp [g, not_lt.mpr hs.2.le], intervalIntegral.integral_zero]
      have htail : ∫ s in (a : ℝ)..(u : ℝ), g s = v :=
        intervalIntegral_congr_Ioo' (by exact_mod_cast hau) fun s hs ↦ by
          simp [g, hs.1, hs.2.le]
      rw [hhead, zero_add, htail]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω]
      have hfn : (fun s : ℝ≥0 ↦ HF s ω ^ 2) = fun _ ↦ 0 := by ext s; simp [HF, indF, hω]
      rw [hfn, integral_zero]
  let hB := isFilteredIndepPreBrownian_unit hW
  have hQ_multi (ω : Ω) : multiItoQuadVar (fun _ : Unit ↦ HF) u ω = if ω ∈ F then v else 0 := by
    rw [multiItoQuadVar_apply, Fintype.sum_unique]; exact hQ_eq ω
  have hdd := (hB.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
    (fun _ ↦ hc) (fun _ ↦ hHF_bi.locallyBrownianIntegrable) u
    (.of_forall fun ω ↦ by rw [hQ_multi ω]; split_ifs <;> linarith) lam).2
  have hM_eq : multiLocalItoIntegral hB (fun _ : Unit ↦ HF) u =ᵐ[P] fun ω ↦ indF ω * V ω := by
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hHF_bi).ae_eq_eval u,
      hI_eq] with ω h1 h2
    rw [multiLocalItoIntegral_apply, Fintype.sum_unique]; exact h1.trans h2
  have h_one : ∫ ω, Complex.exp (Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) +
      ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ)) ∂P = 1 := by
    rw [← hdd]; refine integral_congr_ae ?_
    filter_upwards [hM_eq] with ω hω; rw [hω, hQ_multi ω]
  have hF_amb : MeasurableSet F := ℱ.le a _ hF
  have hV_aem : AEMeasurable V P :=
    ((hW.memLp_itoIntegral hc hH u).sub (hW.memLp_itoIntegral hc hH a)
      ).aestronglyMeasurable.aemeasurable
  have hint_full : Integrable (fun ω ↦ Complex.exp
      (Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) +
        ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ))) P := by
    refine Integrable.of_bound ?_ (Real.exp (lam ^ 2 / 2 * v)) (.of_forall fun ω ↦ ?_)
    · exact (Complex.continuous_exp.measurable.comp_aemeasurable
        ((aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (((hindF_m.mono (ℱ.le a)).aestronglyMeasurable.aemeasurable).mul hV_aem))).add
          (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
            (measurable_const.ite hF_amb measurable_const).aemeasurable)))).aestronglyMeasurable
    · rw [Complex.exp_add, norm_mul,
        show Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) =
          Complex.I * ((lam * (indF ω * V ω) : ℝ) : ℂ) by push_cast; ring,
        norm_cexp_I_mul_real, one_mul,
        show ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ) =
          (((lam ^ 2 / 2 * (if ω ∈ F then v else 0) : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (by
        split_ifs
        · exact le_rfl
        · simp only [mul_zero]; exact mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hv_nn)
  rw [← integral_add_compl hF_amb hint_full] at h_one
  have h_on_F : ∫ ω in F, Complex.exp (Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) +
      ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ)) ∂P =
      Complex.exp (((lam ^ 2 / 2 * v : ℝ) : ℂ)) *
        ∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hF_amb fun ω hω ↦ ?_
    simp only [indF, hω, ↓reduceIte, one_mul]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h_on_Fc : ∫ ω in Fᶜ, Complex.exp (Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) +
      ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ)) ∂P =
      (1 : ℂ) - (P.real F : ℂ) := by
    have hcongr : ∫ ω in Fᶜ, Complex.exp (Complex.I * (lam : ℂ) * ((indF ω * V ω : ℝ) : ℂ) +
        ((lam : ℂ) ^ 2 / 2) * ((if ω ∈ F then v else 0 : ℝ) : ℂ)) ∂P =
        ∫ _ in Fᶜ, (1 : ℂ) ∂P :=
      setIntegral_congr_fun hF_amb.compl fun ω hω ↦ by
        simp only [Set.mem_compl_iff] at hω; simp [indF, hω]
    rw [hcongr, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def, measure_compl hF_amb (measure_ne_top P F), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    push_cast; rfl
  rw [h_on_F, h_on_Fc] at h_one
  have h_eq : Complex.exp (((lam ^ 2 / 2 * v : ℝ) : ℂ)) *
      ∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P = (P.real F : ℂ) := by
    linear_combination h_one
  calc ∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P
      = Complex.exp (-((lam ^ 2 / 2 * v : ℝ) : ℂ)) *
          (Complex.exp (((lam ^ 2 / 2 * v : ℝ) : ℂ)) *
            ∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (-((lam ^ 2 / 2 * v : ℝ) : ℂ)) * (P.real F : ℂ) := by rw [h_eq]

private lemma integral_mul_of_condExp_const {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {g h : Ω → ℝ} {c M : ℝ} (hg_m : StronglyMeasurable[m] g) (hg_b : ∀ ω, |g ω| ≤ M)
    (hh_int : Integrable h P) (hh_b : ∀ ω, |h ω| ≤ 1)
    (hcond : (fun _ : Ω ↦ c) =ᵐ[P] P[h | m]) :
    ∫ ω, g ω * h ω ∂P = c * ∫ ω, g ω ∂P := by
  have hprod_int : Integrable (g * h) P :=
    Integrable.of_bound ((hg_m.mono hm).aestronglyMeasurable.mul hh_int.aestronglyMeasurable) M
      (.of_forall fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hh_b ω) (abs_nonneg _)).trans
          (by simpa only [mul_one] using hg_b ω))
  calc ∫ ω, g ω * h ω ∂P
      = ∫ ω, P[g * h | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, g ω * c ∂P := integral_congr_ae (by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_m hprod_int hh_int,
          hcond] with ω h1 h2
        rw [h1, Pi.mul_apply, ← h2])
    _ = c * ∫ ω, g ω ∂P := by
        have hmul : (fun ω ↦ g ω * c) = fun ω ↦ c * g ω := funext fun ω ↦ mul_comm _ _
        rw [hmul, integral_const_mul]

/-- Conditional characteristic function factorization (`main.tex:1772–1777`): for a deterministic
$L^2$-integrable integrand `f`, `a ≤ u`, and any bounded `ℱ a`-measurable `ξ : Ω → ℂ`,
$\mathbb{E}[\xi \exp(i\lambda \int_a^u f(s)\,dW_s)] = \exp(-\frac{\lambda^2}{2}\int_a^u
f(s)^2\,ds)\,
\mathbb{E}[\xi]$. -/
theorem integral_mul_cexp_itoIntegral_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf_meas : Measurable f) {a u : ℝ≥0} (hau : a ≤ u)
    (hf_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 (u : ℝ))
    (hH : BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)))
    (lam : ℝ) {ξ : Ω → ℂ} {M : ℝ} (hξ_m : StronglyMeasurable[ℱ a] ξ)
    (hξ_b : ∀ ω, ‖ξ ω‖ ≤ M) :
    ∫ ω, ξ ω * Complex.exp (Complex.I *
        ((lam * (hW.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) u ω -
          hW.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) a ω) : ℝ) : ℂ)) ∂P =
      Complex.exp (-((lam ^ 2 / 2 * ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2 : ℝ) : ℂ)) *
        ∫ ω, ξ ω ∂P := by
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ f (s : ℝ)
  let V : Ω → ℝ := fun ω ↦ hW.itoIntegral H u ω - hW.itoIntegral H a ω
  let c : ℝ := Real.exp (-(lam ^ 2 / 2 * ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2))
  have hc_eq : (c : ℂ) =
      Complex.exp (-((lam ^ 2 / 2 * ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hV_aem : AEMeasurable V P :=
    ((hW.memLp_itoIntegral hc hH u).sub (hW.memLp_itoIntegral hc hH a)
      ).aestronglyMeasurable.aemeasurable
  have hcos_int : Integrable (fun ω ↦ Real.cos (lam * V ω)) P :=
    Integrable.of_bound
      (Real.continuous_cos.measurable.comp_aemeasurable (hV_aem.const_mul lam)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ω ↦ Real.sin (lam * V ω)) P :=
    Integrable.of_bound
      (Real.continuous_sin.measurable.comp_aemeasurable (hV_aem.const_mul lam)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcond_cos : (fun _ : Ω ↦ c) =ᵐ[P] P[fun ω ↦ Real.cos (lam * V ω) | ℱ a] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hcos_int
      (fun _ _ _ ↦ integrableOn_const) (fun F hF _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    have hre : (∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P).re =
        c * P.real F := by
      have h := congrArg Complex.re (setIntegral_cexp_itoIntegral_sub_eq hW hc hf_meas hau hf_int
        hH lam hF)
      simpa only [← hc_eq, ← Complex.ofReal_mul, Complex.ofReal_re] using h
    have hl := integral_re (μ := P.restrict F)
      (integrable_cexp_I_mul_of_aemeasurable (hV_aem.const_mul lam)).integrableOn
    simp only [RCLike.re_to_complex] at hl
    have hl_fn : (fun ω ↦ (Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ))).re) =
        fun ω ↦ Real.cos (lam * V ω) := by
      ext ω; rw [mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_re _
    rw [setIntegral_const, smul_eq_mul, mul_comm, ← hre, ← hl, hl_fn]
  have hcond_sin : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[P] P[fun ω ↦ Real.sin (lam * V ω) | ℱ a] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hsin_int
      (fun _ _ _ ↦ integrableOn_const) (fun F hF _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    have him : (∫ ω in F, Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P).im = 0 := by
      have h := congrArg Complex.im (setIntegral_cexp_itoIntegral_sub_eq hW hc hf_meas hau hf_int
        hH lam hF)
      simpa only [← hc_eq, ← Complex.ofReal_mul, Complex.ofReal_im] using h
    have hl := integral_im (μ := P.restrict F)
      (integrable_cexp_I_mul_of_aemeasurable (hV_aem.const_mul lam)).integrableOn
    simp only [RCLike.im_to_complex] at hl
    have hl_fn : (fun ω ↦ (Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ))).im) =
        fun ω ↦ Real.sin (lam * V ω) := by
      ext ω; rw [mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_im _
    rw [setIntegral_const, smul_zero, ← him, ← hl, hl_fn]
  have hre_m : StronglyMeasurable[ℱ a] (fun ω ↦ (ξ ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hξ_m
  have him_m : StronglyMeasurable[ℱ a] (fun ω ↦ (ξ ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hξ_m
  have hre_b : ∀ ω, |(ξ ω).re| ≤ M := fun ω ↦ (Complex.abs_re_le_norm (ξ ω)).trans (hξ_b ω)
  have him_b : ∀ ω, |(ξ ω).im| ≤ M := fun ω ↦ (Complex.abs_im_le_norm (ξ ω)).trans (hξ_b ω)
  have hξ_int : Integrable ξ P :=
    Integrable.of_bound (hξ_m.mono (ℱ.le a)).aestronglyMeasurable M (.of_forall hξ_b)
  have hprod_c_int : Integrable (fun ω ↦ ξ ω * Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ))) P :=
    Integrable.of_bound
      ((hξ_m.mono (ℱ.le a)).aestronglyMeasurable.mul
        (integrable_cexp_I_mul_of_aemeasurable (hV_aem.const_mul lam)).aestronglyMeasurable)
      M (.of_forall fun ω ↦ by rw [norm_mul, norm_cexp_I_mul_real, mul_one]; exact hξ_b ω)
  have hprod_r (g h : Ω → ℝ) (hg_m : StronglyMeasurable[ℱ a] g) (hg_b : ∀ ω, |g ω| ≤ M)
      (hh_int : Integrable h P) (hh_b : ∀ ω, |h ω| ≤ 1) :
      Integrable (fun ω ↦ g ω * h ω) P :=
    Integrable.of_bound ((hg_m.mono (ℱ.le a)).aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
      M (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hh_b ω) (abs_nonneg _)).trans
          (by simpa only [mul_one] using hg_b ω))
  apply Complex.ext
  · rw [← hc_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hl := integral_re hprod_c_int; have hr := integral_re hξ_int
    simp only [RCLike.re_to_complex] at hl hr
    rw [← hl, ← hr, show (fun ω ↦ (ξ ω * Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ))).re) =
        fun ω ↦ (ξ ω).re * Real.cos (lam * V ω) - (ξ ω).im * Real.sin (lam * V ω) by
      ext ω; rw [Complex.mul_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im],
      integral_sub (hprod_r _ _ hre_m hre_b hcos_int fun _ ↦ Real.abs_cos_le_one _)
        (hprod_r _ _ him_m him_b hsin_int fun _ ↦ Real.abs_sin_le_one _),
      integral_mul_of_condExp_const (ℱ.le a) hre_m hre_b hcos_int
        (fun _ ↦ Real.abs_cos_le_one _) hcond_cos,
      integral_mul_of_condExp_const (ℱ.le a) him_m him_b hsin_int
        (fun _ ↦ Real.abs_sin_le_one _) hcond_sin,
      zero_mul, sub_zero]
  · rw [← hc_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hl := integral_im hprod_c_int; have hr := integral_im hξ_int
    simp only [RCLike.im_to_complex] at hl hr
    rw [← hl, ← hr, show (fun ω ↦ (ξ ω * Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ))).im) =
        fun ω ↦ (ξ ω).re * Real.sin (lam * V ω) + (ξ ω).im * Real.cos (lam * V ω) by
      ext ω; rw [Complex.mul_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im],
      integral_add (hprod_r _ _ hre_m hre_b hsin_int fun _ ↦ Real.abs_sin_le_one _)
        (hprod_r _ _ him_m him_b hcos_int fun _ ↦ Real.abs_cos_le_one _),
      integral_mul_of_condExp_const (ℱ.le a) hre_m hre_b hsin_int
        (fun _ ↦ Real.abs_sin_le_one _) hcond_sin,
      integral_mul_of_condExp_const (ℱ.le a) him_m him_b hcos_int
        (fun _ ↦ Real.abs_cos_le_one _) hcond_cos,
      zero_mul, zero_add]

private lemma integral_mul_cexp_N_n_1_tail_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t a : ℝ≥0} (ha_le : a ≤ etaGridNN n t) (lam : ℝ)
    {ξ : Ω → ℂ} {M : ℝ} (hξ_m : StronglyMeasurable[ℱ a] ξ) (hξ_b : ∀ ω, ‖ξ ω‖ ≤ M) :
    ∫ ω, ξ ω * Complex.exp (Complex.I * ((lam * ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral (fun s _ ↦
          if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
          (etaGridNN n t) ω -
        hW.itoIntegral (fun s _ ↦
          if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
          a ω)) : ℝ) : ℂ)) ∂P =
      Complex.exp (-((lam ^ 2 / 2 : ℝ) : ℂ) * (((n : ℝ) ^ (2 * α + 1) *
        ∫ s in (a : ℝ)..(etaGrid n (t : ℝ)), psi1 n α s (etaGrid n (t : ℝ)) ^ 2 : ℝ) : ℂ)) *
        ∫ ω, ξ ω ∂P := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u := etaGridNN n t
  let H_psi : ℝ≥0 → Ω → ℝ := fun s _ ↦
    if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0
  have hK : BrownianIntegrable ℱ P H_psi := psi1_kernel_brownianIntegrable' hn hα_lo u
  let f : ℝ → ℝ := fun s ↦
    if s < (u : ℝ) then (n : ℝ) ^ (α + 1 / 2) * psi1 n α s (u : ℝ) else 0
  have hf_meas : Measurable f :=
    (measurable_const.mul (measurable_psi1 n α _)).ite measurableSet_Iio measurable_const
  have hf_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 (u : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le u.coe_nonneg]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le u.coe_nonneg).mp
      ((intervalIntegrable_psi1_sq hn hα_lo u.coe_nonneg).const_mul
        (((n : ℝ) ^ (α + 1 / 2)) ^ 2))).congr_fun
      (fun s hs ↦ by simp [f, hs.2, mul_pow]) measurableSet_Ioo
  have hH_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) =
      fun s ω ↦ (n : ℝ) ^ (α + 1 / 2) * H_psi s ω := by
    ext s _; dsimp only [f, H_psi]; split_ifs <;> simp
  have hH_f : BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) :=
    hH_eq ▸ hK.const_mul _
  have hV_ae : (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
      (hW.itoIntegral H_psi u ω - hW.itoIntegral H_psi a ω)) =ᵐ[P]
      fun ω ↦ hW.itoIntegral (fun s _ ↦ f (s : ℝ)) u ω -
        hW.itoIntegral (fun s _ ↦ f (s : ℝ)) a ω := by
    have h1 := (hW.itoIntegral_const_mul_indist hc hK ((n : ℝ) ^ (α + 1 / 2))).ae_eq_eval u
    have h2 := (hW.itoIntegral_const_mul_indist hc hK ((n : ℝ) ^ (α + 1 / 2))).ae_eq_eval a
    rw [← hH_eq] at h1 h2
    filter_upwards [h1, h2] with ω h1ω h2ω; rw [h1ω, h2ω]; ring
  have hfact := integral_mul_cexp_itoIntegral_sub_eq hW hc hf_meas ha_le hf_int hH_f lam hξ_m hξ_b
  have hcongr : ∫ ω, ξ ω * Complex.exp (Complex.I * ((lam * ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral H_psi u ω - hW.itoIntegral H_psi a ω)) : ℝ) : ℂ)) ∂P =
      ∫ ω, ξ ω * Complex.exp (Complex.I * ((lam * (hW.itoIntegral (fun s _ ↦ f (s : ℝ)) u ω -
        hW.itoIntegral (fun s _ ↦ f (s : ℝ)) a ω) : ℝ) : ℂ)) ∂P :=
    integral_congr_ae (hV_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hv_eq : ∫ s in (a : ℝ)..(u : ℝ), f s ^ 2 =
      (n : ℝ) ^ (2 * α + 1) *
        ∫ s in (a : ℝ)..(etaGrid n (t : ℝ)), psi1 n α s (etaGrid n (t : ℝ)) ^ 2 := by
    have hau_r : (a : ℝ) ≤ etaGrid n (t : ℝ) := by
      have h : (a : ℝ) ≤ (etaGridNN n t : ℝ) := by exact_mod_cast ha_le
      rwa [etaGridNN_coe] at h
    have hu_coe : (u : ℝ) = etaGrid n (t : ℝ) := etaGridNN_coe n t
    rw [hu_coe, ← intervalIntegral.integral_const_mul]
    have hpow : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_real.le]; congr 1; ring
    refine intervalIntegral_congr_Ioo' hau_r fun s hs ↦ ?_
    dsimp only [f]; rw [hu_coe, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, mul_pow, hpow]
  rw [hcongr, hfact, hv_eq]; congr 2; push_cast; ring

/-! ### 5. Main 3-variable and 2-variable asymptotic factorization theorems -/

/-- Repaired 3-variable asymptotic independence factorization (`Section 5 Proposition` &
`Theorem thmjoint`, `main.tex:1684–1793`): for $t \in (0, T]$ and
$\lambda, \nu, \mu \in \mathbb{R}$,
$\mathbb{E}[\exp(i(\lambda N^{n,1}_{\eta_n(t)} + \nu X_t + \mu Y^{n,1}_t))] -
\exp(-\frac{\lambda^2}{2}\kappa_1^2(\alpha))\,\mathbb{E}[\exp(i(\nu X_t +
  \mu Y^{n,1}_t))] \to 0$. -/
theorem tendsto_charFun_N_n_1_X_errorRemY1_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T) (lam nu mu : ℝ) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α (etaGridNN n t) ω +
            nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P) -
        Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)) *
          (∫ ω, Complex.exp (Complex.I * ((nu * X t ω +
            mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P))
      atTop (𝓝 0) := by
  obtain ⟨C_R, hC_R, hR_bd⟩ :=
    exists_integral_sq_errorRemY1_tail_le hW hc hα_lo hα_hi (T := T) X₀ hσ
  obtain ⟨C_X, hC_X, hX_inc⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 2) le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K_δ : ℝ := |nu| * √C_X + |mu| * √C_R
  have hα_half_pos : 0 < α + 1 / 2 := by linarith
  have hδ_lim : Tendsto (fun δ : ℝ ↦ 2 * K_δ * δ ^ (α + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun δ : ℝ ↦ δ ^ (α + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα_half_pos.le).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow hα_half_pos.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hr.const_mul (2 * K_δ)
  obtain ⟨δ, hδ_small, hδ_pos, hδ_lt⟩ :=
    ((hδ_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).and
      (Ioo_mem_nhdsGT (by exact_mod_cast ht_pos : (0 : ℝ) < (t : ℝ)))).exists
  let a : ℝ≥0 := Real.toNNReal ((t : ℝ) - δ)
  have ha_coe : (a : ℝ) = (t : ℝ) - δ := Real.coe_toNNReal _ (by linarith)
  have hat : a ≤ t := by exact_mod_cast (show (a : ℝ) ≤ (t : ℝ) by linarith)
  have ha_le_T : a ≤ T := hat.trans ht_le
  have h_head_ev : ∀ᶠ n : ℕ in atTop,
      |lam| * √(∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦
          if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
          a ω) ^ 2 ∂P) < ε / 3 := by
    have hsq : Tendsto (fun n : ℕ ↦ √(∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦
          if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
          a ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto).comp
        (tendsto_integral_sq_N_n_1_head hW hc hα_lo hα_hi hδ_pos hδ_lt)
      rw [Real.sqrt_zero] at h; exact h
    have hmul : Tendsto (fun n : ℕ ↦ |lam| * √(∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦
          if (s : ℝ) < (etaGridNN n t : ℝ) then psi1 n α (s : ℝ) (etaGridNN n t : ℝ) else 0)
          a ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsq.const_mul |lam|
    exact hmul.eventually (Iio_mem_nhds (by linarith))
  have h_L3_ev : ∀ᶠ n : ℕ in atTop,
      ‖Complex.exp (-((lam ^ 2 / 2 : ℝ) : ℂ) *
          (((n : ℝ) ^ (2 * α + 1) *
            ∫ s in ((t : ℝ) - δ)..(etaGrid n (t : ℝ)),
              psi1 n α s (etaGrid n (t : ℝ)) ^ 2 : ℝ) : ℂ)) -
        Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ))‖ < ε / 3 :=
    (Metric.tendsto_nhds.mp (tendsto_cexp_integral_psi1_sq_etaGrid_tail hα_lo hα_hi hδ_pos hδ_lt
      lam)) (ε / 3) (by linarith) |>.mono fun _ hn ↦ by simpa only [dist_eq_norm] using hn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  filter_upwards [h_head_ev, h_L3_ev, eventually_ge_atTop (max N₀ 1)] with n h_head h_L3 hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have ha_le_eta : a ≤ etaGridNN n t := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN₀
      (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
    have hinv : (n : ℝ)⁻¹ < δ := by
      rw [inv_lt_comm₀ hn_real hδ_pos]; simpa only [one_div] using h1
    exact_mod_cast (show (a : ℝ) ≤ (etaGridNN n t : ℝ) by
      rw [ha_coe, etaGridNN_coe]; linarith [self_sub_etaGrid_lt_inv hn_pos (t : ℝ)])
  let u := etaGridNN n t
  let H_psi : ℝ≥0 → Ω → ℝ := fun s _ ↦
    if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0
  have hK : BrownianIntegrable ℱ P H_psi := psi1_kernel_brownianIntegrable' hn_pos hα_lo u
  let H_ξ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n n (etaLeft n s) ω) - σ (X s ω))
  have hH_ξ : BrownianIntegrable ℱ P H_ξ :=
    brownianIntegrable_errorRemY1_integrand hα_lo hσ (hX_n hn_pos) hX ht_le
  let N_head : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral H_psi a ω
  let V : Ω → ℝ := fun ω ↦
    (n : ℝ) ^ (α + 1 / 2) * (hW.itoIntegral H_psi u ω - hW.itoIntegral H_psi a ω)
  let U : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral H_ξ a ω
  let R : Ω → ℝ := fun ω ↦
    (n : ℝ) ^ (α + 1 / 2) * (hW.itoIntegral H_ξ t ω - hW.itoIntegral H_ξ a ω)
  have hN_lp : MemLp (N_n_1 hW n α u) 2 P :=
    (show N_n_1 hW n α u = fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral H_psi u ω from
      funext fun ω ↦ N_n_1_apply _ _ _ _ _) ▸ (hW.memLp_itoIntegral hc hK u).const_mul _
  have hNhead_lp : MemLp N_head 2 P := (hW.memLp_itoIntegral hc hK a).const_mul _
  have hV_lp : MemLp V 2 P :=
    ((hW.memLp_itoIntegral hc hK u).sub (hW.memLp_itoIntegral hc hK a)).const_mul _
  have hY_lp : MemLp (errorRemY1 hW n α σ (X_n n) X t) 2 P :=
    (show errorRemY1 hW n α σ (X_n n) X t = fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral H_ξ t ω
      from funext fun ω ↦ errorRemY1_def _ _ _ _ _ _ _ _) ▸
      (hW.memLp_itoIntegral hc hH_ξ t).const_mul _
  have hU_lp : MemLp U 2 P := (hW.memLp_itoIntegral hc hH_ξ a).const_mul _
  have hR_lp : MemLp R 2 P :=
    ((hW.memLp_itoIntegral hc hH_ξ t).sub (hW.memLp_itoIntegral hc hH_ξ a)).const_mul _
  have hXt_lp : MemLp (X t) 2 P := hX.memLp_two t ht_le
  have hXa_lp : MemLp (X a) 2 P := hX.memLp_two a ha_le_T
  let c_n : ℂ := Complex.exp (-((lam ^ 2 / 2 : ℝ) : ℂ) *
    (((n : ℝ) ^ (2 * α + 1) *
      ∫ s in ((t : ℝ) - δ)..(etaGrid n (t : ℝ)), psi1 n α s (etaGrid n (t : ℝ)) ^ 2 : ℝ) : ℂ))
  let c_lim : ℂ := Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ))
  let E_full : ℂ := ∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α u ω +
      nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P
  let E_1 : ℂ := ∫ ω, Complex.exp (Complex.I * ((lam * V ω +
      nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P
  let E_2 : ℂ := ∫ ω, Complex.exp (Complex.I * ((lam * V ω + nu * X a ω + mu * U ω : ℝ) : ℂ)) ∂P
  let E_Y : ℂ := ∫ ω, Complex.exp (Complex.I *
      ((nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P
  let E_U : ℂ := ∫ ω, Complex.exp (Complex.I * ((nu * X a ω + mu * U ω : ℝ) : ℂ)) ∂P
  have hA_full : AEMeasurable (fun ω ↦ lam * N_n_1 hW n α u ω + nu * X t ω +
      mu * errorRemY1 hW n α σ (X_n n) X t ω) P :=
    (((hN_lp.aestronglyMeasurable.aemeasurable.const_mul lam).add
      (hXt_lp.aestronglyMeasurable.aemeasurable.const_mul nu)).add
      (hY_lp.aestronglyMeasurable.aemeasurable.const_mul mu))
  have hA_1 : AEMeasurable (fun ω ↦ lam * V ω + nu * X t ω +
      mu * errorRemY1 hW n α σ (X_n n) X t ω) P :=
    (((hV_lp.aestronglyMeasurable.aemeasurable.const_mul lam).add
      (hXt_lp.aestronglyMeasurable.aemeasurable.const_mul nu)).add
      (hY_lp.aestronglyMeasurable.aemeasurable.const_mul mu))
  have hA_2 : AEMeasurable (fun ω ↦ lam * V ω + nu * X a ω + mu * U ω) P :=
    (((hV_lp.aestronglyMeasurable.aemeasurable.const_mul lam).add
      (hXa_lp.aestronglyMeasurable.aemeasurable.const_mul nu)).add
      (hU_lp.aestronglyMeasurable.aemeasurable.const_mul mu))
  have hA_Y : AEMeasurable (fun ω ↦ nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω) P :=
    ((hXt_lp.aestronglyMeasurable.aemeasurable.const_mul nu).add
      (hY_lp.aestronglyMeasurable.aemeasurable.const_mul mu))
  have hA_U : AEMeasurable (fun ω ↦ nu * X a ω + mu * U ω) P :=
    ((hXa_lp.aestronglyMeasurable.aemeasurable.const_mul nu).add
      (hU_lp.aestronglyMeasurable.aemeasurable.const_mul mu))
  have hB1 : ‖E_full - E_1‖ < ε / 3 := by
    have hle := norm_integral_cexp_sub_cexp_le_two hA_full hA_1 hNhead_lp (memLp_const (0 : ℝ))
      (c₁ := lam) (c₂ := 0) fun ω ↦ by simp only [N_n_1_apply, V, N_head, H_psi]; ring
    simp only [abs_zero, zero_mul, add_zero] at hle
    exact hle.trans_lt h_head
  have hpow_sqrt : √(δ ^ (2 * α + 1)) = δ ^ (α + 1 / 2) := by
    rw [show 2 * α + 1 = (α + 1 / 2) + (α + 1 / 2) by ring, Real.rpow_add hδ_pos,
      Real.sqrt_mul_self (Real.rpow_nonneg hδ_pos.le _)]
  have hX_sqrt : √(∫ ω, (X t ω - X a ω) ^ 2 ∂P) ≤ √C_X * δ ^ (α + 1 / 2) := by
    have h1 := hX_inc a ha_le_T t ht_le
    simp_rw [Real.rpow_two, sq_abs] at h1
    rw [ha_coe, show (t : ℝ) - ((t : ℝ) - δ) = δ by ring, abs_of_pos hδ_pos,
      show 2 * (α + 1 / 2) = 2 * α + 1 by ring] at h1
    calc √(∫ ω, (X t ω - X a ω) ^ 2 ∂P) ≤ √(C_X * δ ^ (2 * α + 1)) := Real.sqrt_le_sqrt h1
      _ = √C_X * δ ^ (α + 1 / 2) := by rw [Real.sqrt_mul hC_X.le, hpow_sqrt]
  have hR_sqrt : √(∫ ω, R ω ^ 2 ∂P) ≤ √C_R * δ ^ (α + 1 / 2) := by
    calc √(∫ ω, R ω ^ 2 ∂P) ≤ √(C_R * δ ^ (2 * α + 1)) :=
          Real.sqrt_le_sqrt (hR_bd hn_pos (hX_n hn_pos) hX ht_le hδ_pos hδ_lt)
      _ = √C_R * δ ^ (α + 1 / 2) := by rw [Real.sqrt_mul hC_R.le, hpow_sqrt]
  have hXR_le : |nu| * √(∫ ω, (X t ω - X a ω) ^ 2 ∂P) + |mu| * √(∫ ω, R ω ^ 2 ∂P) ≤
      K_δ * δ ^ (α + 1 / 2) := by
    calc |nu| * √(∫ ω, (X t ω - X a ω) ^ 2 ∂P) + |mu| * √(∫ ω, R ω ^ 2 ∂P)
        ≤ |nu| * (√C_X * δ ^ (α + 1 / 2)) + |mu| * (√C_R * δ ^ (α + 1 / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX_sqrt (abs_nonneg nu))
            (mul_le_mul_of_nonneg_left hR_sqrt (abs_nonneg mu))
      _ = K_δ * δ ^ (α + 1 / 2) := by dsimp only [K_δ]; ring
  have hB2 : ‖E_1 - E_2‖ ≤ K_δ * δ ^ (α + 1 / 2) :=
    (norm_integral_cexp_sub_cexp_le_two hA_1 hA_2 (hXt_lp.sub hXa_lp) hR_lp fun ω ↦ by
      simp only [errorRemY1_def, Pi.sub_apply, U, R, H_ξ]; ring).trans hXR_le
  have hB4 : ‖E_U - E_Y‖ ≤ K_δ * δ ^ (α + 1 / 2) := by
    rw [norm_sub_rev]
    exact (norm_integral_cexp_sub_cexp_le_two hA_Y hA_U (hXt_lp.sub hXa_lp) hR_lp fun ω ↦ by
      simp only [errorRemY1_def, Pi.sub_apply, U, R, H_ξ]; ring).trans hXR_le
  have hE2_eq : E_2 = c_n * E_U := by
    let ξ : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((nu * X a ω + mu * U ω : ℝ) : ℂ))
    have hξ_m : StronglyMeasurable[ℱ a] ξ :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        ).comp_stronglyMeasurable (((hX.stronglyPredictable.stronglyAdapted a).const_mul nu).add
          (((hW.isStronglyPredictable_itoIntegral hc hH_ξ).stronglyAdapted a).const_mul _
            |>.const_mul mu))
    have hfact := integral_mul_cexp_N_n_1_tail_eq hW hc hn_pos hα_lo ha_le_eta lam hξ_m
      (fun _ ↦ (norm_cexp_I_mul_real _).le)
    rw [ha_coe] at hfact
    have hE2_congr : E_2 = ∫ ω, ξ ω * Complex.exp (Complex.I * ((lam * V ω : ℝ) : ℂ)) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [ξ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    exact hE2_congr.trans hfact
  have hEU_le : ‖E_U‖ ≤ 1 := (norm_integral_le_integral_norm _).trans (by
    simp_rw [norm_cexp_I_mul_real, integral_const, show P.real Set.univ =
      1 by simp [Measure.real_def],
      smul_eq_mul, mul_one, le_refl])
  have hclim_le : ‖c_lim‖ ≤ 1 := by
    dsimp only [c_lim]
    rw [show -((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ) = ((-(lam ^ 2 / 2 * kappa1Sq α) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by
      have hk := kappa1Sq_nonneg α
      have : 0 ≤ lam ^ 2 / 2 * kappa1Sq α := by positivity
      linarith)
  have hB3 : ‖(c_n - c_lim) * E_U‖ < ε / 3 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hEU_le (norm_nonneg _)).trans_lt
      (by simpa only [mul_one] using h_L3)
  have hB4' : ‖c_lim * (E_U - E_Y)‖ ≤ K_δ * δ ^ (α + 1 / 2) := by
    rw [norm_mul]
    exact (mul_le_mul hclim_le hB4 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [dist_zero_right]
  change ‖E_full - c_lim * E_Y‖ < ε
  rw [show E_full - c_lim * E_Y =
      (E_full - E_1) + (E_1 - E_2) + (c_n - c_lim) * E_U + c_lim * (E_U - E_Y) by
    rw [hE2_eq]; ring]
  have t1 := norm_add_le ((E_full - E_1) + (E_1 - E_2) + (c_n - c_lim) * E_U) (c_lim * (E_U - E_Y))
  have t2 := norm_add_le ((E_full - E_1) + (E_1 - E_2)) ((c_n - c_lim) * E_U)
  have t3 := norm_add_le (E_full - E_1) (E_1 - E_2)
  linarith [hδ_small]

/-- Repaired Section 5 Proposition (`main.tex:1684–1692`, specializing `nu = 0` with `kappa1Sq α`):
$\mathbb{E}[\exp(i\lambda N^{n,1}_{\eta_n(t)} + i\mu Y^{n,1}_t)] -
\exp(-\frac{\lambda^2}{2}\kappa_1^2(\alpha))\,\mathbb{E}[\exp(i\mu Y^{n,1}_t)] \to 0$. -/
theorem tendsto_charFun_N_n_1_errorRemY1_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T) (lam mu : ℝ) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α (etaGridNN n t) ω +
            mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P) -
        Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)) *
          (∫ ω, Complex.exp (Complex.I *
            ((mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P))
      atTop (𝓝 0) := by
  simpa only [zero_mul, add_zero, zero_add] using
    tendsto_charFun_N_n_1_X_errorRemY1_sub hW hc hα_lo hα_hi hσ hX_n hX ht_pos ht_le lam 0 mu

/-! ### 6. Counterexamples to Literal Section 5 Proposition (`main.tex:1689` and `main.tex:1789`) -/

/-- The true limiting characteristic value $\exp(-\kappa_1^2(1/4)/2)$ differs from the literal
unit-variance value $\exp(-1/2)$ in `main.tex:1689`. -/
theorem cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half :
    Complex.exp (-((kappa1Sq (1 / 4) / 2 : ℝ) : ℂ)) ≠ Complex.exp (-(1 / 2 : ℂ)) := by
  intro h
  have hre := congrArg Complex.re h
  rw [show -((kappa1Sq (1 / 4) / 2 : ℝ) : ℂ) = ((-(kappa1Sq (1 / 4) / 2) : ℝ) : ℂ) by
      push_cast; ring,
    show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
  linarith [Real.exp_injective hre, kappa1Sq_quarter_lt_one]

/-- The true limiting characteristic value $\exp(-\kappa_1^2(1/4)/2)$ differs from the literal
unsquared-$\kappa_1$ value $\exp(-\kappa_1(1/4)/2)$ in `main.tex:1789`. -/
theorem cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half_kappa1 :
    Complex.exp (-((kappa1Sq (1 / 4) / 2 : ℝ) : ℂ)) ≠
      Complex.exp (-((kappa1 (1 / 4) / 2 : ℝ) : ℂ)) := by
  intro h
  have hre := congrArg Complex.re h
  rw [show -((kappa1Sq (1 / 4) / 2 : ℝ) : ℂ) = ((-(kappa1Sq (1 / 4) / 2) : ℝ) : ℂ) by
      push_cast; ring,
    show -((kappa1 (1 / 4) / 2 : ℝ) : ℂ) = ((-(kappa1 (1 / 4) / 2) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
  have heq : kappa1Sq (1 / 4) = kappa1 (1 / 4) := by linarith [Real.exp_injective hre]
  have hpos : 0 < kappa1Sq (1 / 4) := kappa1Sq_pos (by norm_num) (by norm_num) (by norm_num)
  have hlt1 : kappa1Sq (1 / 4) < 1 := kappa1Sq_quarter_lt_one
  have hsq : kappa1Sq (1 / 4) ^ 2 = kappa1Sq (1 / 4) := by
    calc kappa1Sq (1 / 4) ^ 2 = kappa1 (1 / 4) ^ 2 := by rw [heq]
      _ = kappa1Sq (1 / 4) := by rw [kappa1_def, Real.sq_sqrt hpos.le]
  nlinarith

/-- Characteristic function limit of $N^{n,1}_{\eta_n(t)}$ for $t > 0$:
$\mathbb{E}[\exp(i\lambda N^{n,1}_{\eta_n(t)})] \to$
$\exp(-\frac{\lambda^2}{2}\kappa_1^2(\alpha))$. -/
theorem tendsto_charFun_N_n_1_etaGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {t : ℝ≥0} (ht_pos : 0 < t) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α (etaGridNN n t) ω : ℝ) : ℂ)) ∂P)
      atTop (𝓝 (Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)))) := by
  have hlim : Tendsto (fun n : ℕ ↦
      Complex.exp (-((lam ^ 2 / 2 : ℝ) : ℂ) *
        (((n : ℝ) ^ (2 * α + 1) *
          ∫ s in (0 : ℝ)..(etaGrid n (t : ℝ)), psi1 n α s (etaGrid n (t : ℝ)) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)))) := by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_psi1_sq_etaGrid hα_lo hα_hi (by exact_mod_cast ht_pos))).const_mul
      (-((lam ^ 2 / 2 : ℝ) : ℂ))
    rw [show -((lam ^ 2 / 2 : ℝ) : ℂ) * (kappa1Sq α : ℂ) =
      -((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ) by push_cast; ring] at h1
    exact Complex.continuous_exp.continuousAt.tendsto.comp h1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfact := integral_mul_cexp_N_n_1_tail_eq hW hc hn hα_lo (t := t) (a := 0) bot_le lam
    (ξ := fun _ ↦ (1 : ℂ)) (M := 1) stronglyMeasurable_const (fun _ ↦ by simp)
  simp only [one_mul, integral_const, show P.real Set.univ = 1 by simp [Measure.real_def],
    Complex.real_smul, Complex.ofReal_one, mul_one, NNReal.coe_zero] at hfact
  have h0 := hW.itoIntegral_zero_ae_eq hc (psi1_kernel_brownianIntegrable' hn hα_lo (etaGridNN n t))
  rw [← hfact]
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω h0ω
  rw [N_n_1_apply, h0ω, Pi.zero_apply, sub_zero]

/-- **Counterexample to the literal unit-variance display (`main.tex:1689`)**: on any probability
space carrying a continuous filtered Brownian motion, $\mathbb{E}[\exp(i N^{n,1}_{\eta_n(1)})]$ at
$\alpha = 1/4$ does not converge to $\exp(-1/2) = \mathbb{E}[\exp(i Z_1)]$. -/
theorem not_tendsto_charFun_N_n_1_literal_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ¬ Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * (N_n_1 hW n (1 / 4) (etaGridNN n 1) ω : ℂ)) ∂P)
      atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ)))) := by
  intro h
  have htrue := tendsto_charFun_N_n_1_etaGrid hW hc (α := 1 / 4) (by norm_num) (by norm_num)
    (t := 1) zero_lt_one 1
  simp only [one_mul, one_pow] at htrue
  have heq := tendsto_nhds_unique htrue h
  rw [show (1 / 2 * kappa1Sq (1 / 4) : ℝ) = kappa1Sq (1 / 4) / 2 by ring] at heq
  exact cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half heq

/-- **Counterexample to the literal unsquared-$\kappa_1$ display (`main.tex:1789`)**: on any
probability space carrying a continuous filtered Brownian motion,
$\mathbb{E}[\exp(i N^{n,1}_{\eta_n(1)})]$ at $\alpha = 1/4$ does not converge to
$\exp(-\kappa_1(1/4)/2)$. -/
theorem not_tendsto_charFun_N_n_1_literal_unsquared {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ¬ Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * (N_n_1 hW n (1 / 4) (etaGridNN n 1) ω : ℂ)) ∂P)
      atTop (𝓝 (Complex.exp (-((kappa1 (1 / 4) / 2 : ℝ) : ℂ)))) := by
  intro h
  have htrue := tendsto_charFun_N_n_1_etaGrid hW hc (α := 1 / 4) (by norm_num) (by norm_num)
    (t := 1) zero_lt_one 1
  simp only [one_mul, one_pow] at htrue
  have heq := tendsto_nhds_unique htrue h
  rw [show (1 / 2 * kappa1Sq (1 / 4) : ℝ) = kappa1Sq (1 / 4) / 2 by ring] at heq
  exact cexp_neg_half_kappa1Sq_quarter_ne_cexp_neg_half_kappa1 heq

/-- **Unconditional canonical-Wiener-space counterexample to the literal Section 5 Proposition**
(`main.tex:1689` and `main.tex:1789`): for $\alpha = 1/4$, $T = 1$, $X_0 = 1$, $\sigma \equiv 1$,
$t = 1$, $\lambda = 1$, $\mu = 0$, there exist genuine Volterra and Euler–Volterra solutions
`X`, `X_n` on `SingleWienerSpace` for which the characteristic function of
$N^{n,1}_{\eta_n(1)} + 0 \cdot Y^{n,1}_1$ converges to $\exp(-\kappa_1^2(1/4)/2)$ and therefore
converges neither to $\exp(-1/2)$ (`main.tex:1689`) nor to $\exp(-\kappa_1(1/4)/2)$
(`main.tex:1789`). -/
theorem not_section5_prop_literal_unit_variance :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      ¬ Tendsto (fun n : ℕ ↦
          ∫ ω, Complex.exp (Complex.I * ((1 * N_n_1 isFilteredPreBrownianReal_singleGluedWiener
              n (1 / 4) (etaGridNN n 1) ω +
            0 * errorRemY1 isFilteredPreBrownianReal_singleGluedWiener
              n (1 / 4) (fun _ ↦ 1) (X_n n) X 1 ω : ℝ) : ℂ)) ∂stdWienerInfinitePi)
        atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ)))) ∧
      ¬ Tendsto (fun n : ℕ ↦
          ∫ ω, Complex.exp (Complex.I * ((1 * N_n_1 isFilteredPreBrownianReal_singleGluedWiener
              n (1 / 4) (etaGridNN n 1) ω +
            0 * errorRemY1 isFilteredPreBrownianReal_singleGluedWiener
              n (1 / 4) (fun _ ↦ 1) (X_n n) X 1 ω : ℝ) : ℂ)) ∂stdWienerInfinitePi)
        atTop (𝓝 (Complex.exp (-((kappa1 (1 / 4) / 2 : ℝ) : ℂ)))) := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, hX, -⟩ := exists_isVolterraSolution
    isFilteredPreBrownianReal_singleGluedWiener hc (α := 1 / 4) (by norm_num) (by norm_num) 1 1
    (LipschitzWith.const (1 : ℝ))
  have hE_ex : ∀ n : ℕ, 0 < n → ∃ Y : ℝ≥0 → SingleWienerSpace → ℝ,
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) Y := fun n hn ↦ by
    obtain ⟨Y, hY, -, -⟩ := exists_isEulerVolterraSolution
      isFilteredPreBrownianReal_singleGluedWiener hc hn (α := 1 / 4) (by norm_num) (by norm_num)
      1 1 (LipschitzWith.const (1 : ℝ))
    exact ⟨Y, hY⟩
  let X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ := fun n ↦
    if hn : 0 < n then (hE_ex n hn).choose else 0
  refine ⟨X, X_n, hX, fun {n} hn ↦ ?_, ?_, ?_⟩
  · dsimp only [X_n]; split_ifs; exact (hE_ex n hn).choose_spec
  · simpa only [one_mul, zero_mul, add_zero] using
      not_tendsto_charFun_N_n_1_literal_unit isFilteredPreBrownianReal_singleGluedWiener hc
  · simpa only [one_mul, zero_mul, add_zero] using
      not_tendsto_charFun_N_n_1_literal_unsquared isFilteredPreBrownianReal_singleGluedWiener hc

end

end

end Papers.arxiv_2203_02460
