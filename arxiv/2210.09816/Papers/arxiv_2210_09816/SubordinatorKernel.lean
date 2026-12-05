module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
public import TauCeti.Probability.Distributions.Gamma.CharFun

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# Gamma Subordinators, Tail Kernels, and Complex Frullani Factorizations

Formalization of the subordinator, Lévy-tail, $E_1$, and complex-logarithmic foundations of
Fausto Colantoni, *Variance Gamma (non-local) equations* (`arXiv:2210.09816v1`):

- **Lévy tail and Bernstein Laplace identity**: $\overline{\Pi}(z) = \Pi((z, \infty))$ and
  $\Phi(\lambda) / \lambda = \int_0^\infty e^{-\lambda z} \overline{\Pi}(z)\,dz$.
- **Rate-$b$ Gamma Lévy measure and $E_1$ tail**: $\Phi(\lambda) = a \ln(1 + \lambda / b)$,
  infinite activity, $\overline{\Pi}_{a,b}(x) = a E_1(b x)$,
  $\int_0^\infty \overline{\Pi}_{a,b} = a/b$, and $L^p$ integrability of $E_1(b x)^p$ for $p > 0$.
- **Complex Frullani and drifted factorizations**: $\int_0^\infty (1 - e^{-w y}) e^{-b y} y^{-1}\,dy
  = \mathrm{Log}(1 + w / b)$ ($\mathrm{Re}\,w \ge 0$), improper $\gamma \to 0^+$ limit, tail Fourier
  transform, and principal complex-log/power factorizations.
- **Gamma subordinator, marginal density, and time derivative**: $H_t$, increment laws,
  Laplace/characteristic transforms, density $h(t, x)$, normalization, convolution, continuity
  threshold `Continuous (gammaSubordinatorDensity a b t) ↔ 1 < a * t`, and dominated
  $\partial_\tau h(\tau, s)$ bounds for all $t > 0$.

## Main declarations

- **Sec. 1**: `levyMeasureTail`, `measure_Ioi_lt_top_of_isSubordinatorLevyMeasure`,
  `integrableOn_exp_neg_mul_levyMeasureTail`, `div_eq_integral_exp_neg_mul_levyMeasureTail`.
- **Sec. 2**: `gammaLaplaceSymbol`, `isBernsteinFunction_gammaLaplaceSymbol`,
  `gammaRateLevyMeasure`, `isSubordinatorLevyMeasure_gammaRateLevyMeasure`,
  `gammaRateLevyMeasure_Ioi_zero_eq_top`, `gammaLaplaceSymbol_eq_integral_gammaRateLevyMeasure`,
  `gammaLaplaceSymbol_eq_integral_Ioi`, `levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1`,
  `integrableOn_rpow_expIntegralE1`, `integrableOn_pow_expIntegralE1`,
  `integrableOn_rpow_levyMeasureTail_gammaRateLevyMeasure`,
  `integrableOn_levyMeasureTail_gammaRateLevyMeasure`,
  `integral_levyMeasureTail_gammaRateLevyMeasure`.
- **Sec. 3**: `integrableOn_one_sub_cexp_mul_exp_div_Ioi`, `integral_one_sub_cexp_mul_exp_div_Ioi`,
  `tendsto_setIntegral_Ioi_cexp_sub_one_gammaKernel`,
  `neg_I_mul_integral_cexp_mul_levyMeasureTail_gammaRateLevyMeasure`,
  `I_mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure`,
  `clog_one_sub_div_add_clog_one_add_div`, `clog_one_sub_div_sqrt_add_clog_one_add_div_sqrt`,
  `cpow_one_add_sq_div_eq_mul_cpow`, `driftedGammaRatePos`, `driftedGammaRateNeg`,
  `mul_one_sub_div_driftedGammaRatePos_one_add_div_driftedGammaRateNeg`,
  `clog_driftedGammaRate`, `cpow_driftedGammaRate`.
- **Sec. 4**: `gammaRateSubordinator`, `gammaRateSubordinatorLaw`, `gammaSubordinatorDensity`,
  `withDensity_gammaSubordinatorDensity_eq_gammaMeasure`, `isSubordinator_gammaRateSubordinator`,
  `hasLaw_gammaRateSubordinator`, `gammaRateSubordinator_zero`,
  `hasIndepIncrements_gammaRateSubordinator`, `map_sub_gammaRateSubordinator`,
  `hasLaw_sub_gammaRateSubordinator`, `laplace_gammaRateSubordinator`,
  `HasLaw.integral_exp_neg_mul_gammaMeasure`, `integrableOn_gammaSubordinatorDensity`,
  `integral_gammaSubordinatorDensity`, `gammaSubordinatorDensity_convolution`,
  `integral_exp_neg_mul_gammaSubordinatorDensity`,
  `integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp`, `continuous_gammaSubordinatorDensity_iff`.
- **Sec. 5**: `continuousOn_deriv_realGamma_Ioi`, `gammaDensityNormConst`,
  `gammaDensityNormConstDeriv`, `hasDerivAt_gammaDensityNormConst`,
  `continuousOn_gammaDensityNormConst_Icc`, `continuousOn_gammaDensityNormConstDeriv_Icc`,
  `gammaSubordinatorTimeDeriv`, `measurable_gammaSubordinatorTimeDeriv`,
  `hasDerivAt_gammaSubordinatorDensity_time_at`, `differentiableAt_gammaSubordinatorDensity_time`,
  `exists_gammaSubordinatorTimeDeriv_dominator_Icc_rpow`,
  `exists_gammaSubordinatorTimeDeriv_dominator_Icc`, `exists_Ioo_sub_gt_one`,
  `integrableOn_gammaSubordinatorTimeDeriv`.

## Source correspondence

- `main.tex` (`arXiv:2210.09816v1`):
  - `\label{lapTailLm}` (ll. 64–73): `levyMeasureTail`,
    `div_eq_integral_exp_neg_mul_levyMeasureTail`.
  - `\label{symbGamma}`, l. 87 (ll. 64–88): `gammaLaplaceSymbol`,
    `isBernsteinFunction_gammaLaplaceSymbol`, `gammaRateLevyMeasure`,
    `gammaRateLevyMeasure_Ioi_zero_eq_top`, `gammaLaplaceSymbol_eq_integral_gammaRateLevyMeasure`,
    `gammaLaplaceSymbol_eq_integral_Ioi`.
  - `\label{LapH}`, `\label{repHsing}`, `\label{laph}`, Rem. 2.1 (ll. 81–107, 171–173):
    `gammaRateSubordinator`, `gammaSubordinatorDensity`, `laplace_gammaRateSubordinator`,
    `integral_exp_neg_mul_gammaSubordinatorDensity`, `gammaSubordinatorDensity_convolution`,
    `continuous_gammaSubordinatorDensity_iff`, `gammaSubordinatorTimeDeriv`.
  - `\label{expint}`, `\label{charD+}`, `\label{charD-}`, Rem. 3.1, Secs. 3.1/3.3
    (ll. 177–179, 220–226, 241–250, 313–316, 326–328, 398–402):
    `levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1`,
    `integral_one_sub_cexp_mul_exp_div_Ioi`, `tendsto_setIntegral_Ioi_cexp_sub_one_gammaKernel`,
    `neg_I_mul_integral_cexp_mul_levyMeasureTail_gammaRateLevyMeasure`,
    `I_mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure`,
    `cpow_one_add_sq_div_eq_mul_cpow`, `driftedGammaRatePos`, `driftedGammaRateNeg`,
    `cpow_driftedGammaRate`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace ProbabilityTheory
  PaperLib.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Lévy Measure Tail and Bernstein Tail-Laplace Identity -/

section LevyMeasureTail

/-- Real-valued upper tail $\overline{Q}(z) = Q((z, \infty))$ of a measure $Q$ on $\mathbb{R}$. -/
def levyMeasureTail (Q : Measure ℝ) (z : ℝ) : ℝ := (Q (Ioi z)).toReal

theorem levyMeasureTail_def (Q : Measure ℝ) (z : ℝ) :
    levyMeasureTail Q z = (Q (Ioi z)).toReal := rfl
@[simp, grind =] theorem levyMeasureTail_apply (Q : Measure ℝ) (z : ℝ) :
    levyMeasureTail Q z = (Q (Ioi z)).toReal := rfl

/-- Nonnegativity of `levyMeasureTail Q z` for every measure `Q` and threshold `z`. -/
theorem levyMeasureTail_nonneg (Q : Measure ℝ) (z : ℝ) : 0 ≤ levyMeasureTail Q z :=
  ENNReal.toReal_nonneg

/-- Measurability of `levyMeasureTail Q` for every measure `Q` on `ℝ`. -/
@[fun_prop] theorem measurable_levyMeasureTail (Q : Measure ℝ) : Measurable (levyMeasureTail Q) :=
  (Antitone.measurable fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)).ennreal_toReal

/-- Global antitonicity of `levyMeasureTail Q` for any finite measure `Q`. -/
theorem antitone_levyMeasureTail (Q : Measure ℝ) [IsFiniteMeasure Q] :
    Antitone (levyMeasureTail Q) :=
  fun _ _ hab ↦ ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono (Ioi_subset_Ioi hab))

/-- Every subordinator Lévy measure assigns finite mass to `(z, ∞)` for every `z > 0`. -/
theorem measure_Ioi_lt_top_of_isSubordinatorLevyMeasure {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {z : ℝ} (hz : 0 < z) : Q (Ioi z) < ∞ :=
  (measure_mono fun _ hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (hz.trans hx)]; exact hx.le).trans_lt
    (hQ.1.1.measure_norm_ge_lt_top hz)

/-- Antitonicity of `levyMeasureTail Q` on `(0, ∞)` for any subordinator Lévy measure `Q`. -/
theorem antitoneOn_levyMeasureTail {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q) :
    AntitoneOn (levyMeasureTail Q) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ ENNReal.toReal_mono (measure_Ioi_lt_top_of_isSubordinatorLevyMeasure hQ hx).ne
    (measure_mono (Ioi_subset_Ioi hxy))

/-- For any subordinator Lévy measure `Q` and `lam ≥ 0`, `z ↦ 1 - exp (-lam * z)` is integrable on
`(0, ∞)` with respect to `Q`. -/
theorem integrableOn_one_sub_exp_neg_mul_Ioi_of_isSubordinatorLevyMeasure {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun z : ℝ ↦ 1 - Real.exp (-lam * z)) (Ioi 0) Q := by
  have hmin : IntegrableOn (fun z : ℝ ↦ min z 1) (Ioi 0) Q := ⟨by fun_prop,
    (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal (le_min hx.le zero_le_one), Real.norm_eq_abs, abs_of_pos hx])
    |>.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2.2)⟩
  refine (hmin.const_mul (max lam 1)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have h1 : 1 - Real.exp (-lam * z) ≤ min (lam * z) 1 :=
    le_min (by linarith [Real.add_one_le_exp (-lam * z)]) (by linarith [Real.exp_pos (-lam * z)])
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hz.le])))]
  rcases le_total z 1 with hz1 | hz1
  · rw [min_eq_left hz1]
    exact h1.trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le))
  · rw [min_eq_right hz1, mul_one]; exact h1.trans ((min_le_right _ _).trans (le_max_right _ _))

private lemma setLIntegral_Ioi_ite_lt (y : ℝ) (c : ℝ≥0∞) :
    ∫⁻ z in Ioi (0 : ℝ), (if z < y then c else 0) = c * ENNReal.ofReal y := by
  rw [← lintegral_indicator measurableSet_Ioi, show (Ioi (0 : ℝ)).indicator
      (fun z ↦ if z < y then c else 0) = (Ioo (0 : ℝ) y).indicator (fun _ ↦ c) from funext fun z ↦
        by by_cases h0 : 0 < z <;> by_cases hy : z < y <;> simp [h0, hy],
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero]

private lemma lintegral_exp_neg_mul_levyMeasureTail_eq {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * z) * levyMeasureTail Q z) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * y)) / lam) ∂Q := by
  have : SigmaFinite Q := sigmaFinite_of_isLevyMeasure hQ.1.1
  let F : ℝ → ℝ → ℝ≥0∞ := fun z y ↦ if z < y then ENNReal.ofReal (Real.exp (-lam * z)) else 0
  let μ := volume.restrict (Ioi (0 : ℝ)); let ν := Q.restrict (Ioi (0 : ℝ))
  have hlhs : ∫⁻ z, ENNReal.ofReal (Real.exp (-lam * z) * levyMeasureTail Q z) ∂μ =
      ∫⁻ z, ∫⁻ y, F z y ∂ν ∂μ := setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), levyMeasureTail_apply,
      ENNReal.ofReal_toReal (measure_Ioi_lt_top_of_isSubordinatorLevyMeasure hQ hz).ne,
      show (fun y : ℝ ↦ F z y) = (Ioi z).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-lam * z))) from funext fun y ↦ by
          by_cases hzy : z < y <;> simp [F, hzy],
      lintegral_indicator measurableSet_Ioi, setLIntegral_const, Measure.restrict_apply
      measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi hz.le)]
  have hrhs : ∫⁻ y, ENNReal.ofReal ((1 - Real.exp (-lam * y)) / lam) ∂ν =
      ∫⁻ y, ∫⁻ z, F z y ∂μ ∂ν := setLIntegral_congr_fun (μ := Q) measurableSet_Ioi fun y hy ↦ by
    rw [show ∫⁻ z, F z y ∂μ = ∫⁻ z in Ioo (0 : ℝ) y, ENNReal.ofReal (Real.exp (-lam * z)) from by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun z ↦ by
          by_cases h0 : 0 < z <;> by_cases hzy : z < y <;> simp [F, h0, hzy],
      ← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-lam * z)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -Real.exp (-lam * u) / lam)
        (fun z _ ↦ by
          convert (((hasDerivAt_id' z).const_mul (-lam)).exp.neg.div_const lam) using 1
          field_simp [hlam.ne'])
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-lam * z)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; congr 1; ring
  exact hlhs.trans ((lintegral_lintegral_swap (Measurable.ite
    (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
    measurable_const).aemeasurable).trans hrhs.symm)

/-- For any subordinator Lévy measure `Q` and `lam > 0`, `z ↦ exp (-lam * z) * levyMeasureTail Q z`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_levyMeasureTail {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-lam * z) * levyMeasureTail Q z) (Ioi 0) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) (levyMeasureTail_nonneg Q z)),
    lintegral_exp_neg_mul_levyMeasureTail_eq hQ hlam]
  refine (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y (hy : 0 < y) ↦ ?_)).trans_lt
    ((integrableOn_one_sub_exp_neg_mul_Ioi_of_isSubordinatorLevyMeasure hQ hlam.le).div_const lam).2
  rw [Real.eNorm_eq_ofReal
    (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.le]))) hlam.le)]

/-- **Bernstein tail-Laplace identity**: for any subordinator Lévy measure `Q` and `lam > 0`,
`(∫_{z > 0} (1 - exp (-lam * z)) dQ) / lam = ∫_{z > 0} exp (-lam * z) * levyMeasureTail Q z`. -/
theorem div_eq_integral_exp_neg_mul_levyMeasureTail {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {lam : ℝ} (hlam : 0 < lam) :
    (∫ z in Ioi (0 : ℝ), (1 - Real.exp (-lam * z)) ∂Q) / lam =
      ∫ z in Ioi (0 : ℝ), Real.exp (-lam * z) * levyMeasureTail Q z := by
  rw [← integral_div, integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun y hy ↦ div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.le])))
        hlam.le) ((integrableOn_one_sub_exp_neg_mul_Ioi_of_isSubordinatorLevyMeasure hQ
        hlam.le).div_const lam).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ mul_nonneg (Real.exp_nonneg _)
      (levyMeasureTail_nonneg Q z)) (integrableOn_exp_neg_mul_levyMeasureTail hQ hlam).1,
    lintegral_exp_neg_mul_levyMeasureTail_eq hQ hlam]

end LevyMeasureTail

/-! ### 2. Rate-$b$ Gamma Subordinator Symbol, Lévy Measure, and $E_1$ Tail Kernel -/

section GammaRateLevyMeasure

/-- Laplace (Bernstein) symbol $\Phi(\lambda) = a \ln(1 + \lambda / b)$ of the Gamma subordinator
with shape rate $a$ and exponential decay rate $b$. -/
def gammaLaplaceSymbol (a b lam : ℝ) : ℝ := a * Real.log (1 + lam / b)
theorem gammaLaplaceSymbol_def (a b lam : ℝ) :
    gammaLaplaceSymbol a b lam = a * Real.log (1 + lam / b) := rfl
@[simp, grind =] theorem gammaLaplaceSymbol_apply (a b lam : ℝ) :
    gammaLaplaceSymbol a b lam = a * Real.log (1 + lam / b) := rfl
/-- The Gamma Laplace symbol vanishes at frequency zero. -/
@[grind =] theorem gammaLaplaceSymbol_zero_right (a b : ℝ) : gammaLaplaceSymbol a b 0 = 0 := by simp

/-- For `0 < a` and `0 < b`, `gammaLaplaceSymbol a b` is a Bernstein function
(`TauCeti.IsBernsteinFunction`), matching Section 2 (lines 64–80) of `main.tex`. -/
theorem isBernsteinFunction_gammaLaplaceSymbol {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsBernsteinFunction (gammaLaplaceSymbol a b) := by
  rw [TauCeti.isBernsteinFunction_iff]
  have hpos : ∀ {t : ℝ}, 0 ≤ t → 0 < 1 + t / b := fun ht ↦ by positivity
  refine ⟨continuousOn_const.mul ((continuousOn_const.add (continuousOn_id.div_const b)).log
      fun _ ht ↦ (hpos ht).ne'),
    contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_id.div_const b)).log
      fun _ (ht : 0 < _) ↦ (hpos ht.le).ne'),
    fun _ ht ↦ mul_nonneg ha.le (Real.log_nonneg (by linarith [div_nonneg ht hb.le])),
    ((TauCeti.isCompletelyMonotoneOnIoi_one_div.isCompletelyMonotone_comp_add_const
        hb).isCompletelyMonotoneOnIoi.smul ha.le).congr fun t (ht : 0 < t) ↦ by
      have hd : HasDerivAt (gammaLaplaceSymbol a b) (a * ((1 / b) / (1 + t / b))) t :=
        ((((hasDerivAt_id' t).div_const b).const_add 1).log (hpos ht.le).ne').const_mul a
      rw [hd.deriv]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hb.ne', show t + b ≠ 0 by linarith]; ring⟩

/-- Lévy measure $\Pi_{a,b}(dy) = a e^{-b y} y^{-1} \mathbf{1}_{y > 0}\,dy$ of the Gamma
subordinator with shape rate $a$ and decay rate $b$ (corresponding to scale $b^{-1}$). -/
def gammaRateLevyMeasure (a b : ℝ) : Measure ℝ := gammaLevyMeasure a b⁻¹
theorem gammaRateLevyMeasure_def (a b : ℝ) : gammaRateLevyMeasure a b = gammaLevyMeasure a b⁻¹ :=
    rfl

/-- Every rate-parametrized Gamma Lévy measure is `σ`-finite. -/
instance instSigmaFiniteGammaRateLevyMeasure (a b : ℝ) : SigmaFinite (gammaRateLevyMeasure a b) :=
  gammaRateLevyMeasure_def a b ▸ inferInstance

/-- For `a > 0` and `b > 0`, `gammaRateLevyMeasure a b` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_gammaRateLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSubordinatorLevyMeasure (gammaRateLevyMeasure a b) :=
  gammaRateLevyMeasure_def a b ▸ isSubordinatorLevyMeasure_gammaLevyMeasure ha (inv_pos.mpr hb)

/-- Infinite activity of the Gamma subordinator Lévy measure: for `a > 0` and `b > 0`,
`gammaRateLevyMeasure a b (Ioi 0) = ∞`. -/
theorem gammaRateLevyMeasure_Ioi_zero_eq_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaRateLevyMeasure a b (Ioi 0) = ∞ := by
  rw [gammaRateLevyMeasure_def, gammaLevyMeasure_def, withDensity_apply _ measurableSet_Ioi]
  by_contra hne
  have hint : IntegrableOn (fun y : ℝ ↦ (a * Real.exp (-b)) * y ^ (-1 : ℝ)) (Ioo 0 1) :=
    ⟨by fun_prop, (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ Real.eNorm_eq_ofReal
      (mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _))).trans_lt <|
      (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ by
        rw [gammaLevyDensity_of_pos ha (inv_pos.mpr hb) hy.1, div_inv_eq_mul, Real.rpow_neg_one]
        exact ENNReal.ofReal_le_ofReal ((by ring : (a * Real.exp (-b)) * y⁻¹ =
            a / y * Real.exp (-b)).trans_le (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hy.2, hb])) (div_nonneg ha.le hy.1.le))))).trans_lt
        ((lintegral_mono_set Ioo_subset_Ioi_self).trans_lt (lt_top_iff_ne_top.mpr hne))⟩
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp
    (IntegrableOn.congr_fun (hint.const_mul (a * Real.exp (-b))⁻¹) (fun y _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]) measurableSet_Ioo)]

/-- Representation of `gammaLaplaceSymbol a b lam` as the Bernstein integral against
`gammaRateLevyMeasure a b` for `a > 0`, `b > 0`, and `lam ≥ 0`. -/
theorem gammaLaplaceSymbol_eq_integral_gammaRateLevyMeasure {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    gammaLaplaceSymbol a b lam =
      ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-lam * y)) ∂gammaRateLevyMeasure a b := by
  rw [gammaRateLevyMeasure_def, integral_Ioi_one_sub_exp_gammaLevyMeasure ha (inv_pos.mpr hb) hlam,
    gammaLaplaceSymbol_apply, inv_mul_eq_div]

/-- Lebesgue integrability of `y ↦ (1 - exp (-lam * y)) * (exp (-b * y) / y)` on `(0, ∞)` for
`b > 0` and `lam ≥ 0`. -/
theorem integrableOn_one_sub_exp_mul_exp_div_Ioi {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-lam * y)) * (Real.exp (-b * y) / y)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul lam).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by nlinarith [hy.le]))) (div_nonneg (Real.exp_nonneg _) hy.le))]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-lam * y)] :
    1 - Real.exp (-lam * y) ≤ lam * y) (div_nonneg (Real.exp_nonneg _) hy.le)).trans_eq
    (by field_simp [hy.ne'])

/-- Explicit Frullani representation
`gammaLaplaceSymbol a b lam = a * ∫_{y > 0} (1 - exp (-lam * y)) * (exp (-b * y) / y) dy`
for `a > 0`, `b > 0`, and `lam ≥ 0`. -/
theorem gammaLaplaceSymbol_eq_integral_Ioi {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    gammaLaplaceSymbol a b lam =
      a * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-lam * y)) * (Real.exp (-b * y) / y) := by
  rw [gammaLaplaceSymbol_eq_integral_gammaRateLevyMeasure ha hb hlam, gammaRateLevyMeasure_def,
    gammaLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaLevyDensity a b⁻¹).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gammaLevyDensity_nonneg a b⁻¹ y),
    gammaLevyDensity_of_pos ha (inv_pos.mpr hb) hy, div_inv_eq_mul,
    show -(y * b) = -b * y by ring]; ring

private lemma integral_exp_neg_mul_div_Ioi {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ∫ y in Ioi x, Real.exp (-b * y) / y = Real.expIntegralE1 (b * x) := by
  have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ)) (g := (b * ·))
    (f := fun t : ℝ ↦ Real.exp (-t) / t) (s := Ioi (b * x)) measurableSet_Ioi
    (Measurable.aestronglyMeasurable (by fun_prop)) (measurable_const_mul b).aemeasurable
  rw [Real.map_volume_mul_left hb.ne', Measure.restrict_smul, integral_smul_measure,
    abs_of_pos (inv_pos.mpr hb), ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le), smul_eq_mul,
    show ((b * ·) ⁻¹' Ioi (b * x) : Set ℝ) = Ioi x by ext y; simp [mul_lt_mul_iff_right₀ hb],
    ← Real.expIntegralE1_apply, show ∫ y in Ioi x, Real.exp (-(b * y)) / (b * y) =
      b⁻¹ * ∫ y in Ioi x, Real.exp (-b * y) / y by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [neg_mul]; field_simp [hb.ne']] at hmap
  exact mul_left_cancel₀ (inv_ne_zero hb.ne') hmap.symm

/-- Exponential-integral closed form of the Gamma Lévy measure tail: for `a > 0`, `b > 0`, and
`x > 0`, `levyMeasureTail (gammaRateLevyMeasure a b) x = a * Real.expIntegralE1 (b * x)`. -/
theorem levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    levyMeasureTail (gammaRateLevyMeasure a b) x = a * Real.expIntegralE1 (b * x) := by
  have hnn : ∀ y, x < y → 0 ≤ a * (Real.exp (-b * y) / y) := fun y hy ↦
    mul_nonneg ha.le (div_nonneg (Real.exp_nonneg _) (hx.trans hy).le)
  rw [levyMeasureTail_apply, gammaRateLevyMeasure_def, gammaLevyMeasure_def,
    withDensity_apply _ measurableSet_Ioi, setLIntegral_congr_fun measurableSet_Ioi
      (fun y (hy : x < y) ↦ by
        rw [gammaLevyDensity_of_pos ha (inv_pos.mpr hb) (hx.trans hy), div_inv_eq_mul,
          show a / y * Real.exp (-(y * b)) = a * (Real.exp (-b * y) / y) by
            rw [neg_mul, mul_comm y b]; ring] :
        EqOn _ (fun y ↦ ENNReal.ofReal (a * (Real.exp (-b * y) / y))) (Ioi x)),
    ← ofReal_integral_eq_lintegral_ofReal ((((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb)
      x).div_const x).const_mul a).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : x < y) ↦ by
        rw [Real.norm_of_nonneg (hnn y hy)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_nonneg _) hx hy.le)
          ha.le)) ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hnn),
    integral_const_mul, integral_exp_neg_mul_div_Ioi hb x]

private lemma neg_log_le_inv_rpow {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    -Real.log u ≤ δ⁻¹ * u ^ (-δ) := by
  have h1 : Real.log ((u⁻¹) ^ δ) ≤ (u⁻¹) ^ δ := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hu) δ)]
  rw [Real.log_rpow (inv_pos.mpr hu), Real.log_inv, Real.inv_rpow hu.le,
    ← Real.rpow_neg hu.le] at h1
  exact ((le_div_iff₀' hδ).mpr h1).trans_eq (div_eq_inv_mul _ _)

private lemma one_le_rpow_neg {u δ : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hδ : 0 < δ) :
    1 ≤ u ^ (-δ) := by
  rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
  exact Real.one_le_rpow ((one_le_inv₀ hu0).mpr hu1) hδ.le

private lemma expIntegralE1_le_neg_log_add_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.expIntegralE1 u ≤ -Real.log u + Real.expIntegralE1 1 := by
  have hsplit : Real.expIntegralE1 u =
      (∫ t in Ioc u 1, Real.exp (-t) / t) + Real.expIntegralE1 1 := by
    rw [Real.expIntegralE1_apply, Real.expIntegralE1_apply, ← Ioc_union_Ioi_eq_Ioi hu1,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((Real.integrableOn_exp_neg_div_Ioi hu0).mono_set Ioc_subset_Ioi_self)
        (Real.integrableOn_exp_neg_div_Ioi zero_lt_one)]
  have hle := setIntegral_mono_on
    ((Real.integrableOn_exp_neg_div_Ioi hu0).mono_set Ioc_subset_Ioi_self)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu1).mp <| ContinuousOn.intervalIntegrable
      (continuousOn_inv₀.mono fun t ht ↦ (hu0.trans_le (uIcc_of_le hu1 ▸ ht).1).ne'))
    measurableSet_Ioc fun t ht ↦ (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by linarith [ht.1])) (hu0.trans ht.1).le).trans_eq (one_div t)
  have hlog : ∫ t in Ioc u 1, t⁻¹ = -Real.log u := by
    rw [← intervalIntegral.integral_of_le hu1, integral_inv_of_pos hu0 zero_lt_one]; simp
  linarith

/-- For `b > 0` and any positive real exponent `p > 0`, `x ↦ (Real.expIntegralE1 (b * x)) ^ p`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_expIntegralE1 {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun x : ℝ ↦ (Real.expIntegralE1 (b * x)) ^ p) (Ioi 0) := by
  have hcontE : ContinuousOn Real.expIntegralE1 (Ioi 0) :=
    fun _ hu ↦ (Real.hasDerivAt_expIntegralE1 hu).continuousAt.continuousWithinAt
  have hmul : ContinuousOn (fun x : ℝ ↦ b * x) (Ioi 0) := continuousOn_const.mul continuousOn_id
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.expIntegralE1 (b * x)) ^ p) (Ioi 0) :=
    (hcontE.comp hmul fun _ (hx : 0 < _) ↦ mul_pos hb hx).rpow_const
      fun _ (hx : 0 < _) ↦ Or.inl (Real.expIntegralE1_pos (mul_pos hb hx)).ne'
  rw [(Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hb.le)).symm]; refine IntegrableOn.union ?_ ?_
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    let δ := (2 * p)⁻¹; have hδ : 0 < δ := by positivity
    let C := (δ⁻¹ + Real.expIntegralE1 1) ^ p * b ^ (-(1 / 2 : ℝ))
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2 : ℝ))
        (inv_pos.mpr hb)).mpr (by norm_num)).const_mul C).mono'
      ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hu0 : 0 < b * x := mul_pos hb hx.1; have hE_nn := (Real.expIntegralE1_pos hu0).le
    have hu1 : b * x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx.2.le hb.le).trans_eq (mul_inv_cancel₀ hb.ne')
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hE_nn p)]
    exact (Real.rpow_le_rpow hE_nn ((expIntegralE1_le_neg_log_add_one hu0 hu1).trans
      ((add_le_add (neg_log_le_inv_rpow hu0 hδ) (le_mul_of_one_le_right
        (Real.expIntegralE1_pos zero_lt_one).le (one_le_rpow_neg hu0 hu1 hδ))).trans_eq
        (by rw [← add_mul]))) hp.le).trans_eq (by
      rw [Real.mul_rpow (add_nonneg (inv_nonneg.mpr hδ.le)
          (Real.expIntegralE1_pos zero_lt_one).le) (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul hu0.le, show -δ * p = -(1 / 2 : ℝ) by dsimp [δ]; field_simp [hp.ne'],
        Real.mul_rpow hb.le hx.1.le]; dsimp [C]; ring)
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hp hb)) b⁻¹).mono'
      ((hcont.mono (Ioi_subset_Ioi (inv_nonneg.mpr hb.le))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : b⁻¹ < x)
    have hu1 : 1 < b * x := (mul_inv_cancel₀ hb.ne').symm.trans_lt (mul_lt_mul_of_pos_left hx hb)
    have hu0 : 0 < b * x := zero_lt_one.trans hu1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.expIntegralE1_pos hu0).le p)]
    exact (Real.rpow_le_rpow (Real.expIntegralE1_pos hu0).le
      ((Real.expIntegralE1_le_exp_neg_div hu0).trans (div_le_self (Real.exp_nonneg _) hu1.le))
      hp.le).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)

/-- Natural-power integrability on `(0, ∞)` of `x ↦ (Real.expIntegralE1 (b * x)) ^ k` for `b > 0`
and `k ≥ 1`. -/
theorem integrableOn_pow_expIntegralE1 {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ (Real.expIntegralE1 (b * x)) ^ k) (Ioi 0) :=
  (integrableOn_rpow_expIntegralE1 hb
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)))).congr_fun
    (fun _ _ ↦ Real.rpow_natCast _ k) measurableSet_Ioi

/-- For `a > 0`, `b > 0`, and `p > 0`, `x ↦ (levyMeasureTail (gammaRateLevyMeasure a b) x) ^ p`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_levyMeasureTail_gammaRateLevyMeasure {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun x : ℝ ↦ (levyMeasureTail (gammaRateLevyMeasure a b) x) ^ p) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_expIntegralE1 hb hp).const_mul (a ^ p))
    (fun x hx ↦ by rw [levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 ha hb hx,
      Real.mul_rpow ha.le (Real.expIntegralE1_pos (mul_pos hb hx)).le]) measurableSet_Ioi

/-- Lebesgue integrability of the Gamma Lévy measure tail on `(0, ∞)` for `a > 0` and `b > 0`. -/
theorem integrableOn_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (levyMeasureTail (gammaRateLevyMeasure a b)) (Ioi 0) :=
  (integrableOn_rpow_levyMeasureTail_gammaRateLevyMeasure ha hb one_pos).congr_fun
    (fun _ _ ↦ Real.rpow_one _) measurableSet_Ioi

/-- Exact $L^1(0, \infty)$ mass of the Gamma Lévy measure tail:
`∫_{x > 0} levyMeasureTail (gammaRateLevyMeasure a b) x dx = a / b` for `a > 0` and `b > 0`. -/
theorem integral_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), levyMeasureTail (gammaRateLevyMeasure a b) x = a / b := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (levyMeasureTail_nonneg _))
    (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).aestronglyMeasurable]
  let G : ℝ → ℝ → ℝ≥0∞ :=
    fun x t ↦ if x < t then ENNReal.ofReal (a * (Real.exp (-b * t) / t)) else 0
  have hlhs : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (levyMeasureTail (gammaRateLevyMeasure a b) x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G x t :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [levyMeasureTail_apply, ENNReal.ofReal_toReal
          (measure_Ioi_lt_top_of_isSubordinatorLevyMeasure
            (isSubordinatorLevyMeasure_gammaRateLevyMeasure ha hb) hx).ne,
        gammaRateLevyMeasure_def, gammaLevyMeasure_def, withDensity_apply _ measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases hxt : x < t
      · rw [indicator_of_mem (hxt : t ∈ Ioi x), indicator_of_mem ((hx.trans hxt) : t ∈ Ioi 0)]
        dsimp only [G]; rw [ite_eq_left hxt, gammaLevyDensity_of_pos ha (inv_pos.mpr hb)
          (hx.trans hxt), div_inv_eq_mul, neg_mul, mul_comm t b]; congr 1; ring
      · by_cases ht0 : 0 < t <;> simp [G, hxt, ht0]
  rw [hlhs, lintegral_lintegral_swap (Measurable.ite
      (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ by
      rw [setLIntegral_Ioi_ite_lt, mul_comm, ← ENNReal.ofReal_mul ht.le,
        show t * (a * (Real.exp (-b * t) / t)) = a * Real.exp (-b * t) by field_simp [ht.ne']] :
      EqOn _ (fun t ↦ ENNReal.ofReal (a * Real.exp (-b * t))) (Ioi 0)),
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi
      (neg_lt_zero.mpr hb) 0).const_mul a) (ae_of_all _ fun _ ↦ mul_nonneg ha.le
      (Real.exp_nonneg _)), integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0,
    show a * (-Real.exp (-b * 0) / -b) = a / b by simp [div_eq_mul_inv],
    ENNReal.toReal_ofReal (div_nonneg ha.le hb.le)]

end GammaRateLevyMeasure

/-! ### 3. Complex Frullani, Tail Fourier Transform, and Complex Log Factorizations -/

section ComplexFrullaniAndFactorizations

private lemma re_neg_mul_ofReal_nonpos {w : ℂ} (hw : 0 ≤ w.re) {s : ℝ} (hs : 0 ≤ s) :
    (-w * (s : ℂ)).re ≤ 0 := by simp [Complex.mul_re]; nlinarith

private lemma norm_one_sub_cexp_le_of_re_le {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : z.re ≤ M) :
    ‖1 - Complex.exp z‖ ≤ ‖z‖ * Real.exp M := by
  have hbound : ∀ s ∈ uIoc (0 : ℝ) 1, ‖z * Complex.exp ((s : ℂ) * z)‖ ≤ ‖z‖ * Real.exp M := by
    intro s hs; rw [uIoc_of_le zero_le_one] at hs; rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (le_or_gt z.re 0).elim (fun h ↦ (mul_nonpos_of_nonneg_of_nonpos hs.1.le h).trans hM)
      fun h ↦ (mul_le_of_le_one_left h.le hs.2).trans hz
  rw [norm_sub_rev, show Complex.exp z - 1 = ∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z) by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
        simpa [mul_comm z] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z).cexp)
      ((by fun_prop : Continuous fun s : ℝ ↦
        z * Complex.exp ((s : ℂ) * z)).intervalIntegrable _ _)]; simp]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Complex Frullani integrability on the closed right half-plane: for `b > 0` and `w : ℂ` with
`0 ≤ w.re`, `y ↦ (1 - Complex.exp (-w * y)) * (Real.exp (-b * y) / y)` is integrable on `(0, ∞)`.
-/
theorem integrableOn_one_sub_cexp_mul_exp_div_Ioi {b : ℝ} {w : ℂ} (hb : 0 < b) (hw : 0 ≤ w.re) :
    IntegrableOn (fun y : ℝ ↦ (1 - Complex.exp (-w * y)) * ((Real.exp (-b * y) / y : ℝ) : ℂ))
      (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul ‖w‖).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have h1 := norm_one_sub_cexp_le_of_re_le le_rfl (re_neg_mul_ofReal_nonpos hw hy.le)
  rw [Real.exp_zero, mul_one, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hy.le] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hy.le)]
  exact (mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.exp_nonneg _) hy.le)).trans_eq
    (by field_simp [hy.ne'])

/-- **Complex Frullani formula on the closed right half-plane**: for `b > 0` and `w : ℂ` with
`0 ≤ w.re`,
`∫_{y > 0} (1 - Complex.exp (-w * y)) * (Real.exp (-b * y) / y) dy = Complex.log (1 + w / b)`. -/
theorem integral_one_sub_cexp_mul_exp_div_Ioi {b : ℝ} {w : ℂ} (hb : 0 < b) (hw : 0 ≤ w.re) :
    ∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-w * y)) * ((Real.exp (-b * y) / y : ℝ) : ℂ) =
      Complex.log (1 + w / b) := by
  let δ := b / (2 * (‖w‖ + 1)); have hδ : 0 < δ := by positivity
  let U : Set ℝ := Ioo (-δ) 2
  let K : ℝ → ℝ → ℂ := fun s y ↦
    (1 - Complex.exp (-(s : ℂ) * w * y)) * ((Real.exp (-b * y) / y : ℝ) : ℂ)
  let K' : ℝ → ℝ → ℂ := fun s y ↦ w * Complex.exp (-((b : ℂ) + s * w) * y)
  let F : ℝ → ℂ := fun s ↦ ∫ y in Ioi (0 : ℝ), K s y
  let G : ℝ → ℂ := fun s ↦ Complex.log (1 + (s : ℂ) * w / b)
  have hrate : ∀ s ∈ U, b / 2 < b + s * w.re := fun s hs ↦ (le_or_gt 0 s).elim
    (fun hs0 ↦ by linarith [mul_nonneg hs0 hw]) fun _ ↦ by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm w))
        (by linarith : 0 ≤ -s)
      have : δ * (‖w‖ + 1) = b / 2 := by dsimp [δ]; field_simp [show ‖w‖ + 1 ≠ 0 by positivity]
      linarith [show (-s) * ‖w‖ < δ * (‖w‖ + 1) by nlinarith [hs.1, norm_nonneg w]]
  have hF_deriv : ∀ s ∈ U, HasDerivAt F (w / ((b : ℂ) + s * w)) s := fun s₀ hs₀ ↦ by
    have hK_int : IntegrableOn (K s₀) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 0).const_mul
        (|s₀| * ‖w‖)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h1 := norm_one_sub_cexp_le_of_re_le (mul_nonneg (half_pos hb).le hy.le)
        (by simp [Complex.mul_re]; nlinarith [hrate s₀ hs₀, hy.le] :
          (-(s₀ : ℂ) * w * (y : ℂ)).re ≤ (b / 2) * y)
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] at h1
      dsimp only [K]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hy.le)]
      refine (mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.exp_nonneg _) hy.le)).trans_eq ?_
      rw [show -(b / 2) * y = b / 2 * y + -b * y by ring, Real.exp_add]; field_simp [hy.ne']
    have hd_pt : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ U,
        HasDerivAt (fun u : ℝ ↦ K u y) (K' s y) s :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * w * y) (-w * y) s := by simpa [neg_mul]
          using ((Complex.ofRealCLM.hasDerivAt (x := s)).neg.mul_const w).mul_const (y : ℂ)
        refine (((hlin.cexp).const_sub 1).mul_const
          ((Real.exp (-b * y) / y : ℝ) : ℂ)).congr_deriv ?_
        dsimp only [K']; push_cast
        rw [show -(Complex.exp (-(s : ℂ) * w * y) * (-w * y)) * (Complex.exp (-(b : ℂ) * y) / y) =
            w * ((y : ℂ) / y) * (Complex.exp (-(s : ℂ) * w * y) * Complex.exp (-(b : ℂ) * y))
            by ring, div_self (Complex.ofReal_ne_zero.mpr hy.ne'), mul_one, ← Complex.exp_add]
        congr 2; ring
    have hbound : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ U,
        ‖K' s y‖ ≤ ‖w‖ * Real.exp (-(b / 2) * y) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) s hs ↦ by
        dsimp only [K']; rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by simp [Complex.mul_re]; nlinarith [hrate s hs, hy.le])) (norm_nonneg w)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs₀)
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) hK_int
      (Measurable.aestronglyMeasurable (by fun_prop)) hbound
      ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ‖w‖) hd_pt).2.congr_deriv ?_
    dsimp only [K']; rw [integral_const_mul, integral_exp_mul_complex_Ioi
      (by simp [Complex.mul_re]; linarith [hrate s₀ hs₀] : (-((b : ℂ) + s₀ * w)).re < 0) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]; ring
  have hG_deriv : ∀ s ∈ U, HasDerivAt G (w / ((b : ℂ) + s * w)) s := fun s hs ↦ by
    have hslit : 1 + (s : ℂ) * w / b ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr <|
      Or.inl (by
        simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [show 1 + s * w.re / b = (b + s * w.re) / b by field_simp [hb.ne']]
        exact div_pos (by linarith [hrate s hs]) hb)
    refine ((by simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w).div_const
      (b : ℂ)).const_add 1 :
      HasDerivAt (fun u : ℝ ↦ 1 + (u : ℂ) * w / b) (w / b) s).clog_real hslit).congr_deriv ?_
    have hden0 : (b : ℂ) + (s : ℂ) * w ≠ 0 := fun h0 ↦ by
      have hre0 := congrArg Complex.re h0; simp at hre0; linarith [hrate s hs]
    field_simp [Complex.ofReal_ne_zero.mpr hb.ne', hden0]
  have hdiff0 : ∀ s ∈ U, HasDerivAt (fun u ↦ F u - G u) 0 s :=
    fun s hs ↦ ((hF_deriv s hs).sub (hG_deriv s hs)).congr_deriv (sub_self _)
  have hconst : F 1 - G 1 = F 0 - G 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo (-δ) 2).isPreconnected
    (fun s hs ↦ (hdiff0 s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdiff0 s hs).deriv) ⟨by linarith, by norm_num⟩ ⟨by linarith, by norm_num⟩
  rw [show F 0 = 0 by simp [F, K], show G 0 = 0 by simp [G], sub_zero, sub_eq_zero] at hconst
  simpa [F, G, K] using hconst

/-- Improper $\gamma \to 0^+$ limit of the truncated complex Frullani integral for `b > 0` and
`0 ≤ w.re`. -/
theorem tendsto_setIntegral_Ioi_one_sub_cexp_mul_exp_div {b : ℝ} {w : ℂ}
    (hb : 0 < b) (hw : 0 ≤ w.re) :
    Tendsto (fun γ : ℝ ↦ ∫ y in Ioi γ,
        (1 - Complex.exp (-w * y)) * ((Real.exp (-b * y) / y : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.log (1 + w / b))) := by
  let f : ℝ → ℂ := fun y ↦ (1 - Complex.exp (-w * y)) * ((Real.exp (-b * y) / y : ℝ) : ℂ)
  have hint : IntegrableOn f (Ioi 0) := integrableOn_one_sub_cexp_mul_exp_div_Ioi hb hw
  rw [← integral_one_sub_cexp_mul_exp_div_Ioi hb hw]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun γ ↦ (Ioi γ).indicator f) (fun y ↦ ‖f y‖)
    (Eventually.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
    hint.norm ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦
      tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hy) fun γ hγ ↦
        (indicator_of_mem hγ.2 f).symm))).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun γ (hγ : 0 < γ) ↦ by
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hγ.le)])

/-- Improper $\gamma \to 0^+$ limit of the truncated oscillatory Gamma kernel integral: for `b > 0`
and `ξ : ℝ`,
`∫_{y > γ} (exp (I * ξ * y) - 1) * (exp (-b * y) / y) dy → -Complex.log (1 - I * ξ / b)`. -/
theorem tendsto_setIntegral_Ioi_cexp_sub_one_gammaKernel {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    Tendsto
      (fun γ : ℝ ↦ ∫ y in Ioi γ,
        (Complex.exp (Complex.I * ξ * y) - 1) * ((Real.exp (-b * y) / y : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.log (1 - Complex.I * ξ / b))) := by
  have h := (tendsto_setIntegral_Ioi_one_sub_cexp_mul_exp_div (w := -Complex.I * ξ) hb
    (by simp)).neg
  rw [show 1 + (-Complex.I * (ξ : ℂ)) / b = 1 - Complex.I * ξ / b by ring] at h
  refine h.congr fun γ ↦ ?_
  rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
    rw [show -(-Complex.I * (ξ : ℂ)) * (y : ℂ) = Complex.I * ξ * y by ring]; ring

/-- Integrability of `s ↦ Complex.exp (-w * s) * levyMeasureTail (gammaRateLevyMeasure a b) s` on
`(0, ∞)` for `a > 0`, `b > 0`, and `0 ≤ w.re`. -/
theorem integrableOn_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ} {w : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w.re) :
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-w * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ))
      (Ioi 0) := by
  refine (integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hb).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (levyMeasureTail_nonneg _ s)]
  exact mul_le_of_le_one_left (levyMeasureTail_nonneg _ s)
    (Real.exp_le_one_iff.mpr (re_neg_mul_ofReal_nonpos hw hs.le))

/-- Integrability of the oscillatory tail integrand
`s ↦ Complex.exp (I * ξ * s) * levyMeasureTail (gammaRateLevyMeasure a b) s` on `(0, ∞)`. -/
theorem integrableOn_cexp_mul_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ξ : ℝ) : IntegrableOn (fun s : ℝ ↦
      Complex.exp (Complex.I * ξ * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ))
    (Ioi 0) := by
  simpa [neg_neg, mul_assoc] using integrableOn_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure
    (w := -Complex.I * ξ) ha hb (by simp)

/-- Complex tail-Laplace identity for `gammaRateLevyMeasure a b` on the closed right half-plane
`0 ≤ w.re`:
`w * ∫_{s > 0} exp (-w * s) * levyMeasureTail (gammaRateLevyMeasure a b) s ds = a * log (1 + w/b)`.
-/
theorem mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ} {w : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w.re) :
    w * ∫ s in Ioi (0 : ℝ),
        Complex.exp (-w * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ) =
      (a : ℂ) * Complex.log (1 + w / b) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ → ℂ := fun p ↦
    if p.1 < p.2 then w * Complex.exp (-w * p.1) * ((a * (Real.exp (-b * p.2) / p.2) : ℝ) : ℂ)
    else 0
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  have hHint : Integrable H (μ.prod μ) := ⟨hHm.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_prod_symm _ hHm.eNorm.aemeasurable]
    refine (setLIntegral_mono_ae (s := Ioi (0 : ℝ)) (μ := volume) (by fun_prop)
      (ae_of_all _ fun y (hy : 0 < y) ↦ ?_)).trans_lt
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul (‖w‖ * a)).2
    calc ∫⁻ s in Ioi (0 : ℝ), ‖H (s, y)‖ₑ
        ≤ ∫⁻ s in Ioi (0 : ℝ),
            (if s < y then ENNReal.ofReal (‖w‖ * (a * (Real.exp (-b * y) / y))) else 0) :=
          setLIntegral_mono_ae (Measurable.ite measurableSet_Iio measurable_const
            measurable_const).aemeasurable (ae_of_all _ fun s (hs : 0 < s) ↦ by
              by_cases hsy : s < y
              · simp only [H, hsy, ite_true]
                have hnn : 0 ≤ a * (Real.exp (-b * y) / y) := by positivity
                refine (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
                rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
                  Real.norm_of_nonneg hnn]
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg w)
                  (Real.exp_le_one_iff.mpr (re_neg_mul_ofReal_nonpos hw hs.le))) hnn
              · simp [H, hsy])
      _ = ‖(‖w‖ * a) * Real.exp (-b * y)‖ₑ := by
          rw [setLIntegral_Ioi_ite_lt, mul_comm, ← ENNReal.ofReal_mul hy.le,
            Real.eNorm_eq_ofReal (by positivity)]; congr 1; field_simp [hy.ne']⟩
  have hlhs : ∫ s, ∫ y, H (s, y) ∂μ ∂μ = w * ∫ s in Ioi (0 : ℝ),
      Complex.exp (-w * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ by
        by_cases hsy : s < y <;> simp [H, hsy] :
        EqOn (fun y ↦ H (s, y)) ((Ioi s).indicator fun y ↦
          w * Complex.exp (-w * s) * ((a * (Real.exp (-b * y) / y) : ℝ) : ℂ)) (Ioi 0)),
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hs.le),
      integral_const_mul, integral_complex_ofReal, integral_const_mul,
      integral_exp_neg_mul_div_Ioi hb s,
      ← levyMeasureTail_gammaRateLevyMeasure_eq_expIntegralE1 ha hb hs, mul_assoc]
  have hrhs : ∫ y, ∫ s, H (s, y) ∂μ ∂μ = (a : ℂ) * Complex.log (1 + w / b) := by
    rw [← integral_one_sub_cexp_mul_exp_div_Ioi hb hw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -Complex.exp (-w * u))
        (w * Complex.exp (-w * s)) s :=
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w)).cexp.neg).congr_deriv
        (by simp [neg_mul, mul_comm])
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) ↦ by
        by_cases hsy : s < y <;> simp [H, hs, hsy] :
        EqOn (fun s ↦ H (s, y)) ((Ioo 0 y).indicator fun s ↦
          w * Complex.exp (-w * s) * ((a * (Real.exp (-b * y) / y) : ℝ) : ℂ)) (Ioi 0)),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((by fun_prop : Continuous fun s : ℝ ↦ w * Complex.exp (-w * s)).intervalIntegrable _ _)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring
  exact hlhs.symm.trans
    (((integral_prod H hHint).symm.trans (integral_prod_symm H hHint)).trans hrhs)

/-- Fourier-symbol identity for the positive generalized Weyl derivative kernel: for `a > 0`,
`b > 0`, and `ξ : ℝ`,
`(-I * ξ) * ∫_{s > 0} exp (I * ξ * s) * levyMeasureTail (gammaRateLevyMeasure a b) s ds =
a * log (1 - I * ξ / b)`. -/
theorem neg_I_mul_integral_cexp_mul_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ξ : ℝ) :
    (-Complex.I * ξ) * ∫ s in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ξ * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ) =
      (a : ℂ) * Complex.log (1 - Complex.I * ξ / b) := by
  have h := mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure
    (w := -Complex.I * ξ) ha hb (by simp)
  rw [show 1 + (-Complex.I * (ξ : ℂ)) / b = 1 - Complex.I * ξ / b by ring] at h
  exact (congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [show -(-Complex.I * (ξ : ℂ)) * (s : ℂ) = Complex.I * ξ * s by ring])).symm.trans h

/-- Fourier-symbol identity for the negative generalized Weyl derivative kernel: for `a > 0`,
`b > 0`, and `ξ : ℝ`,
`(I * ξ) * ∫_{s > 0} exp (-I * ξ * s) * levyMeasureTail (gammaRateLevyMeasure a b) s ds =
a * log (1 + I * ξ / b)`. -/
theorem I_mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ξ : ℝ) :
    (Complex.I * ξ) * ∫ s in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * ξ * s) * (levyMeasureTail (gammaRateLevyMeasure a b) s : ℂ) =
      (a : ℂ) * Complex.log (1 + Complex.I * ξ / b) := by
  have h := mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure
    (w := Complex.I * ξ) ha hb (by simp)
  exact (congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [show -(Complex.I * (ξ : ℂ)) * (s : ℂ) = -Complex.I * ξ * s by ring])).symm.trans h

private lemma clog_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z * w) = Complex.log z + Complex.log w :=
  let harg {u : ℂ} (hu : 0 < u.re) := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  Complex.log_mul (fun h ↦ by simp [h] at hz) (fun h ↦ by simp [h] at hw)
    ⟨by linarith [harg hz, harg hw], by linarith [harg hz, harg hw]⟩

private lemma mul_cpow_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (p : ℂ) :
    (z * w) ^ p = z ^ p * w ^ p := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (fun h ↦ by simp [h] at hz)
      (fun h ↦ by simp [h] at hw)), Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hz),
    Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hw), clog_mul_of_re_pos hz hw, add_mul,
    Complex.exp_add]

private lemma re_one_sub_I_mul_div_ofReal (β ξ : ℝ) :
    (1 - Complex.I * (ξ : ℂ) / β).re = 1 := by simp [Complex.div_ofReal_re]
private lemma re_one_add_I_mul_div_ofReal (β ξ : ℝ) :
    (1 + Complex.I * (ξ : ℂ) / β).re = 1 := by simp [Complex.div_ofReal_re]

/-- Principal-branch complex-logarithm addition formula for right-half-plane linear factors
`1 - I * ξ / β₁` and `1 + I * ξ / β₂`. -/
theorem clog_one_sub_div_add_clog_one_add_div (β₁ β₂ ξ : ℝ) :
    Complex.log (1 - Complex.I * ξ / β₁) + Complex.log (1 + Complex.I * ξ / β₂) =
      Complex.log ((1 - Complex.I * ξ / β₁) * (1 + Complex.I * ξ / β₂)) :=
  (clog_mul_of_re_pos (re_one_sub_I_mul_div_ofReal β₁ ξ ▸ zero_lt_one)
    (re_one_add_I_mul_div_ofReal β₂ ξ ▸ zero_lt_one)).symm

private lemma mul_one_sub_I_div_sqrt_one_add {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    (1 - Complex.I * (ξ : ℂ) / Real.sqrt b) * (1 + Complex.I * (ξ : ℂ) / Real.sqrt b) =
      1 + (ξ : ℂ) ^ 2 / b := by
  have hsb0 : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
  rw [show (1 - Complex.I * (ξ : ℂ) / Real.sqrt b) * (1 + Complex.I * (ξ : ℂ) / Real.sqrt b) =
      1 - Complex.I ^ 2 * (ξ : ℂ) ^ 2 / (Real.sqrt b : ℂ) ^ 2 by field_simp [hsb0]; ring,
    Complex.I_sq, ← Complex.ofReal_pow (Real.sqrt b) 2, Real.sq_sqrt hb.le]; ring

/-- Symmetric complex-logarithm factorization: for `b > 0` and `ξ : ℝ`,
`log (1 - I * ξ / √b) + log (1 + I * ξ / √b) = Real.log (1 + ξ ^ 2 / b)`. -/
theorem clog_one_sub_div_sqrt_add_clog_one_add_div_sqrt {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    Complex.log (1 - Complex.I * ξ / Real.sqrt b) + Complex.log (1 + Complex.I * ξ / Real.sqrt b) =
      (Real.log (1 + ξ ^ 2 / b) : ℂ) := by
  rw [clog_one_sub_div_add_clog_one_add_div, mul_one_sub_I_div_sqrt_one_add hb ξ,
    show 1 + (ξ : ℂ) ^ 2 / b = ((1 + ξ ^ 2 / b : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity)]

/-- Identification of `exp (-(a * t) * log (1 + ξ ^ 2 / b))` with the principal complex power
`(1 + ξ ^ 2 / b) ^ (-(a * t))` for `b > 0`. -/
theorem cexp_neg_mul_log_one_add_sq_div_eq_cpow {b : ℝ} (hb : 0 < b) (a t ξ : ℝ) :
    Complex.exp (-(a * t : ℂ) * (Real.log (1 + ξ ^ 2 / b) : ℂ)) =
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  have hpos : 0 < 1 + ξ ^ 2 / b := by positivity
  rw [show (1 + (ξ : ℂ) ^ 2 / b) = ((1 + ξ ^ 2 / b : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm]

/-- Symmetric Variance Gamma characteristic-symbol factorization into rate-`√b` Gamma factors:
for `b > 0` and all `a, t, ξ : ℝ`,
`(1 + ξ ^ 2 / b) ^ (-(a * t)) = (1 - I * ξ / √b) ^ (-(a * t)) * (1 + I * ξ / √b) ^ (-(a * t))`.
-/
theorem cpow_one_add_sq_div_eq_mul_cpow {b : ℝ} (hb : 0 < b) (a t ξ : ℝ) :
    (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) =
      (1 - Complex.I * ξ / Real.sqrt b) ^ (-(a * t : ℂ)) *
        (1 + Complex.I * ξ / Real.sqrt b) ^ (-(a * t : ℂ)) := by
  rw [← mul_one_sub_I_div_sqrt_one_add hb ξ]
  exact mul_cpow_of_re_pos (re_one_sub_I_mul_div_ofReal _ _ ▸ zero_lt_one)
    (re_one_add_I_mul_div_ofReal _ _ ▸ zero_lt_one) _

/-- Positive-jump Gamma rate $\sqrt{\theta^2 / 4 + b} - \theta / 2$ appearing in the difference
decomposition of the drifted Variance Gamma process. -/
def driftedGammaRatePos (b θ : ℝ) : ℝ := Real.sqrt (θ ^ 2 / 4 + b) - θ / 2
theorem driftedGammaRatePos_def (b θ : ℝ) :
    driftedGammaRatePos b θ = Real.sqrt (θ ^ 2 / 4 + b) - θ / 2 := rfl
@[simp, grind =] theorem driftedGammaRatePos_apply (b θ : ℝ) :
    driftedGammaRatePos b θ = Real.sqrt (θ ^ 2 / 4 + b) - θ / 2 := rfl
/-- At zero drift, the positive-jump Gamma rate reduces to `√b`. -/
@[grind =] theorem driftedGammaRatePos_zero (b : ℝ) : driftedGammaRatePos b 0 = Real.sqrt b := by
  simp

/-- Negative-jump Gamma rate $\sqrt{\theta^2 / 4 + b} + \theta / 2$ appearing in the difference
decomposition of the drifted Variance Gamma process. -/
def driftedGammaRateNeg (b θ : ℝ) : ℝ := Real.sqrt (θ ^ 2 / 4 + b) + θ / 2
theorem driftedGammaRateNeg_def (b θ : ℝ) :
    driftedGammaRateNeg b θ = Real.sqrt (θ ^ 2 / 4 + b) + θ / 2 := rfl
@[simp, grind =] theorem driftedGammaRateNeg_apply (b θ : ℝ) :
    driftedGammaRateNeg b θ = Real.sqrt (θ ^ 2 / 4 + b) + θ / 2 := rfl
/-- At zero drift, the negative-jump Gamma rate reduces to `√b`. -/
@[grind =] theorem driftedGammaRateNeg_zero (b : ℝ) : driftedGammaRateNeg b 0 = Real.sqrt b := by
  simp

private lemma abs_half_lt_sqrt_sq_div_four_add {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    |θ / 2| < Real.sqrt (θ ^ 2 / 4 + b) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Strict positivity of `driftedGammaRatePos b θ` for `b > 0` and every drift `θ : ℝ`. -/
theorem driftedGammaRatePos_pos {b : ℝ} (hb : 0 < b) (θ : ℝ) : 0 < driftedGammaRatePos b θ := by
  rw [driftedGammaRatePos_apply]; linarith [abs_half_lt_sqrt_sq_div_four_add hb θ,
    le_abs_self (θ / 2)]

/-- Strict positivity of `driftedGammaRateNeg b θ` for `b > 0` and every drift `θ : ℝ`. -/
theorem driftedGammaRateNeg_pos {b : ℝ} (hb : 0 < b) (θ : ℝ) : 0 < driftedGammaRateNeg b θ := by
  rw [driftedGammaRateNeg_apply]; linarith [abs_half_lt_sqrt_sq_div_four_add hb θ,
    neg_abs_le (θ / 2)]

/-- Product relation `driftedGammaRatePos b θ * driftedGammaRateNeg b θ = b` for `b > 0`. -/
theorem driftedGammaRatePos_mul_driftedGammaRateNeg {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    driftedGammaRatePos b θ * driftedGammaRateNeg b θ = b := by
  rw [driftedGammaRatePos_apply, driftedGammaRateNeg_apply]
  linarith [Real.mul_self_sqrt (by positivity : 0 ≤ θ ^ 2 / 4 + b),
    show (Real.sqrt (θ ^ 2 / 4 + b) - θ / 2) * (Real.sqrt (θ ^ 2 / 4 + b) + θ / 2) =
      Real.sqrt (θ ^ 2 / 4 + b) * Real.sqrt (θ ^ 2 / 4 + b) - θ ^ 2 / 4 by ring]

/-- Difference relation `driftedGammaRateNeg b θ - driftedGammaRatePos b θ = θ`. -/
theorem driftedGammaRateNeg_sub_driftedGammaRatePos (b θ : ℝ) :
    driftedGammaRateNeg b θ - driftedGammaRatePos b θ = θ := by
  simp only [driftedGammaRateNeg_apply, driftedGammaRatePos_apply]; ring

/-- Polynomial factorization of the drifted Variance Gamma quadratic symbol: for `b > 0` and all
`θ, ξ : ℝ`,
`(1 - I * ξ / driftedGammaRatePos b θ) * (1 + I * ξ / driftedGammaRateNeg b θ) =
1 - I * ξ * (θ / b) + ξ ^ 2 / b`. -/
theorem mul_one_sub_div_driftedGammaRatePos_one_add_div_driftedGammaRateNeg {b : ℝ}
    (hb : 0 < b) (θ ξ : ℝ) :
    (1 - Complex.I * ξ / driftedGammaRatePos b θ) *
        (1 + Complex.I * ξ / driftedGammaRateNeg b θ) =
      1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b := by
  let r₁ := driftedGammaRatePos b θ; let r₂ := driftedGammaRateNeg b θ
  have hr₁ : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (driftedGammaRatePos_pos hb θ).ne'
  have hr₂ : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (driftedGammaRateNeg_pos hb θ).ne'
  have hprod : (b : ℂ) = r₁ * r₂ := by
    exact_mod_cast (driftedGammaRatePos_mul_driftedGammaRateNeg hb θ).symm
  have hdiff : (θ : ℂ) = r₂ - r₁ := by
    exact_mod_cast (driftedGammaRateNeg_sub_driftedGammaRatePos b θ).symm
  change (1 - Complex.I * (ξ : ℂ) / r₁) * (1 + Complex.I * (ξ : ℂ) / r₂) = _
  field_simp [hr₁, hr₂, Complex.ofReal_ne_zero.mpr hb.ne']
  rw [hprod, hdiff]; ring_nf; simp [Complex.I_sq]

/-- Principal-branch complex-logarithm factorization for the drifted Variance Gamma symbol
(`b > 0`). -/
theorem clog_driftedGammaRate {b : ℝ} (hb : 0 < b) (θ ξ : ℝ) :
    Complex.log (1 - Complex.I * ξ / driftedGammaRatePos b θ) +
        Complex.log (1 + Complex.I * ξ / driftedGammaRateNeg b θ) =
      Complex.log (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) := by
  rw [clog_one_sub_div_add_clog_one_add_div,
    mul_one_sub_div_driftedGammaRatePos_one_add_div_driftedGammaRateNeg hb θ ξ]

/-- Principal complex-power factorization of the drifted Variance Gamma characteristic function
into independent Gamma subordinator factors (`b > 0`). -/
theorem cpow_driftedGammaRate {b : ℝ} (hb : 0 < b) (a t θ ξ : ℝ) :
    (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) =
      (1 - Complex.I * ξ / driftedGammaRatePos b θ) ^ (-(a * t : ℂ)) *
        (1 + Complex.I * ξ / driftedGammaRateNeg b θ) ^ (-(a * t : ℂ)) := by
  rw [← mul_one_sub_div_driftedGammaRatePos_one_add_div_driftedGammaRateNeg hb θ ξ]
  exact mul_cpow_of_re_pos (re_one_sub_I_mul_div_ofReal _ _ ▸ zero_lt_one)
    (re_one_add_I_mul_div_ofReal _ _ ▸ zero_lt_one) _

end ComplexFrullaniAndFactorizations

/-! ### 4. Gamma Subordinator Process, Marginal Density, and Continuity Threshold -/

section GammaSubordinatorProcessAndDensity

/-- Canonical Gamma subordinator $H = \{H_t\}_{t \ge 0}$ with shape rate $a$ and exponential decay
rate $b$ (scale $b^{-1}$). -/
def gammaRateSubordinator (a b : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ := gammaProcess a b⁻¹
theorem gammaRateSubordinator_def (a b : ℝ) : gammaRateSubordinator a b = gammaProcess a b⁻¹ := rfl

/-- Canonical Poisson-random-measure probability law governing `gammaRateSubordinator a b`. -/
def gammaRateSubordinatorLaw (a b : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (gammaRateLevyMeasure a b)).poissonLaw
theorem gammaRateSubordinatorLaw_def (a b : ℝ) : gammaRateSubordinatorLaw a b =
    ((volume.restrict (Ioi (0 : ℝ))).prod (gammaRateLevyMeasure a b)).poissonLaw := rfl

/-- `gammaRateSubordinatorLaw a b` is a probability measure for all parameters `a, b : ℝ`. -/
instance instIsProbabilityMeasureGammaRateSubordinatorLaw (a b : ℝ) :
    IsProbabilityMeasure (gammaRateSubordinatorLaw a b) :=
  gammaRateSubordinatorLaw_def a b ▸ inferInstance

/-- Marginal probability density function
$h(t, x) = \frac{b^{at}}{\Gamma(at)} x^{at - 1} e^{-b x} \mathbf{1}_{x > 0}$
of the rate-$b$ Gamma subordinator at time $t > 0$. -/
def gammaSubordinatorDensity (a b t x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < t ∧ 0 < x then
    b ^ (a * t) / Real.Gamma (a * t) * x ^ (a * t - 1) * Real.exp (-b * x) else 0
theorem gammaSubordinatorDensity_def (a b t x : ℝ) : gammaSubordinatorDensity a b t x =
    if 0 < a ∧ 0 < b ∧ 0 < t ∧ 0 < x then
      b ^ (a * t) / Real.Gamma (a * t) * x ^ (a * t - 1) * Real.exp (-b * x) else 0 := rfl
@[simp, grind =] theorem gammaSubordinatorDensity_of_pos {a b t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hx : 0 < x) : gammaSubordinatorDensity a b t x =
    b ^ (a * t) / Real.Gamma (a * t) * x ^ (a * t - 1) * Real.exp (-b * x) :=
  ite_eq_left ⟨ha, hb, ht, hx⟩
@[simp, grind =] theorem gammaSubordinatorDensity_of_nonpos {a b t x : ℝ} (hx : x ≤ 0) :
    gammaSubordinatorDensity a b t x = 0 := ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2

/-- Nonnegativity of `gammaSubordinatorDensity a b t x` for all parameters and points. -/
theorem gammaSubordinatorDensity_nonneg (a b t x : ℝ) : 0 ≤ gammaSubordinatorDensity a b t x := by
  rw [gammaSubordinatorDensity_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg h.2.1.le _)
      (Real.Gamma_pos_of_pos (mul_pos h.1 h.2.2.1)).le) (Real.rpow_nonneg h.2.2.2.le _))
      (Real.exp_nonneg _)
  · exact le_rfl

/-- Measurability of `gammaSubordinatorDensity a b t`. -/
@[fun_prop] theorem measurable_gammaSubordinatorDensity (a b t : ℝ) :
    Measurable (gammaSubordinatorDensity a b t) :=
  Measurable.ite ((by by_cases h : 0 < a <;> simp [h] : MeasurableSet {x : ℝ | 0 < a}).inter
    ((by by_cases h : 0 < b <;> simp [h] : MeasurableSet {x : ℝ | 0 < b}).inter
    ((by by_cases h : 0 < t <;> simp [h] : MeasurableSet {x : ℝ | 0 < t}).inter
      measurableSet_Ioi))) (by fun_prop) measurable_const

/-- Pointwise agreement of `gammaSubordinatorDensity a b t x` with `gammaPDFReal (a * t) b x`
for every `x ≠ 0` when `a, b, t > 0`. -/
theorem gammaSubordinatorDensity_eq_gammaPDFReal {a b t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hx : x ≠ 0) :
    gammaSubordinatorDensity a b t x = gammaPDFReal (a * t) b x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [gammaSubordinatorDensity_of_nonpos hneg.le, gammaPDFReal, ite_eq_right (not_le.mpr hneg)]
  · rw [gammaSubordinatorDensity_of_pos ha hb ht hpos,
      TauCeti.Probability.gammaPDFReal_of_nonneg hpos.le, neg_mul]

/-- Almost-everywhere equality `gammaSubordinatorDensity a b t =ᵐ[volume] gammaPDFReal (a * t) b`
for `a, b, t > 0`. -/
theorem gammaSubordinatorDensity_ae_eq_gammaPDFReal {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    gammaSubordinatorDensity a b t =ᵐ[volume] gammaPDFReal (a * t) b :=
  (volume : Measure ℝ).ae_ne 0 |>.mono fun _ hx ↦
    gammaSubordinatorDensity_eq_gammaPDFReal ha hb ht hx

/-- `volume.withDensity` of `gammaSubordinatorDensity a b t` equals `gammaMeasure (a * t) b` for
`a, b, t > 0`. -/
theorem withDensity_gammaSubordinatorDensity_eq_gammaMeasure {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (gammaSubordinatorDensity a b t x)) =
      gammaMeasure (a * t) b := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  exact withDensity_congr_ae
    ((gammaSubordinatorDensity_ae_eq_gammaPDFReal ha hb ht).fun_comp ENNReal.ofReal)

/-- `gammaRateSubordinator a b` has zero-drift subordinator law with Lévy measure
`gammaRateLevyMeasure a b` when `a > 0` and `b > 0`. -/
theorem hasZeroDriftSubordinatorLaw_gammaRateSubordinator {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasZeroDriftSubordinatorLaw (gammaRateSubordinatorLaw a b) (gammaRateSubordinator a b)
      (gammaRateLevyMeasure a b) := hasZeroDriftSubordinatorLaw_gammaProcess ha (inv_pos.mpr hb)

/-- For `a > 0` and `b > 0`, `gammaRateSubordinator a b` is a subordinator. -/
theorem isSubordinator_gammaRateSubordinator {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSubordinator (gammaRateSubordinatorLaw a b) (gammaRateSubordinator a b) :=
  (hasZeroDriftSubordinatorLaw_gammaRateSubordinator ha hb).1

/-- Marginal Gamma law of the rate-`b` Gamma subordinator: for `a, b, t > 0`,
`gammaRateSubordinator a b t` has distribution `gammaMeasure (a * t) b` under
`gammaRateSubordinatorLaw a b`. -/
theorem hasLaw_gammaRateSubordinator {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    HasLaw (gammaRateSubordinator a b t) (gammaMeasure (a * t) b) (gammaRateSubordinatorLaw a b) :=
  by have h := hasLaw_gammaProcess ha (inv_pos.mpr hb) ht; rwa [inv_inv] at h

/-- The canonical rate-`b` Gamma subordinator starts at `0`. -/
theorem gammaRateSubordinator_zero (a b : ℝ) (ω : Measure (ℝ × ℝ)) :
    gammaRateSubordinator a b 0 ω = 0 := by
  rw [gammaRateSubordinator_def, gammaProcess_def, prmSubordinator_def]
  classical
  split_ifs <;> simp [empty_prod]

/-- Independent increments of `gammaRateSubordinator a b` under `gammaRateSubordinatorLaw a b`. -/
theorem hasIndepIncrements_gammaRateSubordinator {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ gammaRateSubordinator a b t) (gammaRateSubordinatorLaw a b) :=
  (isSubordinator_gammaRateSubordinator ha hb).isLevyProcess.hasIndepIncrements

/-- Stationary increments of `gammaRateSubordinator a b`: the pushforward of `H_t - H_s` equals
that of `H_{t - s}` for `0 ≤ s ≤ t`. -/
theorem map_sub_gammaRateSubordinator {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hst : s ≤ t) : (gammaRateSubordinatorLaw a b).map
      (fun ω ↦ gammaRateSubordinator a b t ω - gammaRateSubordinator a b s ω) =
    (gammaRateSubordinatorLaw a b).map (gammaRateSubordinator a b (t - s)) :=
  (isSubordinator_gammaRateSubordinator ha hb).isLevyProcess.map_sub_eq hs hst

/-- Gamma marginal law of the increment `H_t - H_s` for `0 ≤ s < t`. -/
theorem hasLaw_sub_gammaRateSubordinator {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω ↦ gammaRateSubordinator a b t ω - gammaRateSubordinator a b s ω)
      (gammaMeasure (a * (t - s)) b) (gammaRateSubordinatorLaw a b) :=
  ⟨(((isSubordinator_gammaRateSubordinator ha hb).isLevyProcess.measurable_eval
      (hs.trans hst.le)).sub
    ((isSubordinator_gammaRateSubordinator ha hb).isLevyProcess.measurable_eval hs)).aemeasurable,
    (map_sub_gammaRateSubordinator ha hb hs hst.le).trans
      (hasLaw_gammaRateSubordinator ha hb (sub_pos.mpr hst)).map_eq⟩

/-- Characteristic function of the marginal law of `gammaRateSubordinator a b t` for `a, b, t > 0`:
`charFun (map (H_t) P) ξ = (1 - I * ξ / b) ^ (-(a * t))`. -/
theorem charFun_map_gammaRateSubordinator {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (ξ : ℝ) :
    charFun ((gammaRateSubordinatorLaw a b).map (gammaRateSubordinator a b t)) ξ =
      (1 - Complex.I * ξ / b) ^ (-(a * t : ℂ)) := by
  rw [(hasLaw_gammaRateSubordinator ha hb ht).map_eq,
    TauCeti.Probability.charFun_gammaMeasure (mul_pos ha ht) hb ξ]; push_cast; rfl

/-- Laplace transform $\mathbf{E}[e^{-\lambda H_t}] = e^{-t \Phi(\lambda)}$ of the canonical
rate-$b$ Gamma subordinator for `a > 0`, `b > 0`, `t ≥ 0`, and `lam ≥ 0`. -/
theorem laplace_gammaRateSubordinator {a b t lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * gammaRateSubordinator a b t ω) ∂gammaRateSubordinatorLaw a b =
      Real.exp (-t * gammaLaplaceSymbol a b lam) := by
  rw [(hasZeroDriftSubordinatorLaw_gammaRateSubordinator ha hb).2.2 ht hlam,
    ← gammaLaplaceSymbol_eq_integral_gammaRateLevyMeasure ha hb hlam]

/-- General `HasLaw` Laplace transform of any random variable distributed as
`gammaMeasure (a * t) b` (`a, b, t > 0`, `lam ≥ 0`). -/
theorem HasLaw.integral_exp_neg_mul_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ℝ} {a b t lam : ℝ} (hH : HasLaw H (gammaMeasure (a * t) b) P)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * H ω) ∂P = Real.exp (-t * gammaLaplaceSymbol a b lam) := by
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (mul_pos ha ht) hb (t := -lam) (by linarith)
  simp only [mgf, id_eq] at hmgf
  rw [← integral_map hH.aemeasurable (f := fun x : ℝ ↦ Real.exp (-lam * x)) (by fun_prop),
    hH.map_eq, hmgf, show 1 - -lam / b = 1 + lam / b by ring,
    Real.rpow_def_of_pos (by positivity), gammaLaplaceSymbol_apply]; congr 1; ring

/-- Integrability of `x ↦ exp (-lam * x) * gammaSubordinatorDensity a b t x` on `(0, ∞)` for
`a, b, t > 0` and `lam ≥ 0`. -/
theorem integrableOn_exp_neg_mul_gammaSubordinatorDensity {a b t lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hlam : 0 ≤ lam) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-lam * x) * gammaSubordinatorDensity a b t x) (Ioi 0) :=
  ((TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi (mul_pos ha ht) hb
    (fun x : ℝ ↦ Real.exp (-lam * x))).mp (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure
      (mul_pos ha ht) hb (t := -lam) (by linarith))).congr_fun
    (fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, gammaSubordinatorDensity_of_pos ha hb ht hx, ← neg_mul]; ring)
    measurableSet_Ioi

/-- Rational-power Laplace transform of the Gamma subordinator density `h(t, x)`: for `a, b, t > 0`
and `lam ≥ 0`, `∫_{x > 0} exp (-lam * x) * gammaSubordinatorDensity a b t x dx =
b ^ (a * t) / (lam + b) ^ (a * t)`. -/
theorem integral_exp_neg_mul_gammaSubordinatorDensity {a b t lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-lam * x) * gammaSubordinatorDensity a b t x =
      b ^ (a * t) / (lam + b) ^ (a * t) := by
  have hat : 0 < a * t := mul_pos ha ht; have hlb : 0 < lam + b := by linarith
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hat hb (t := -lam) (by linarith)
  simp only [mgf, id_eq] at hmgf
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hat hb] at hmgf
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
      dsimp only; rw [gammaSubordinatorDensity_of_pos ha hb ht hx, ← neg_mul, smul_eq_mul]; ring :
      EqOn (fun x ↦ Real.exp (-lam * x) * gammaSubordinatorDensity a b t x)
        (fun x ↦ (b ^ (a * t) / Real.Gamma (a * t) * x ^ (a * t - 1) *
          Real.exp (-(b * x))) • Real.exp (-lam * x)) (Ioi 0)),
    hmgf, show 1 - -lam / b = (lam + b) / b by field_simp [hb.ne']; ring,
    Real.rpow_neg (div_nonneg hlb.le hb.le), Real.div_rpow hlb.le hb.le, inv_div]

/-- Exponential-logarithm Laplace transform of `gammaSubordinatorDensity a b t`: for `a, b, t > 0`
and `lam ≥ 0`, `∫_{x > 0} exp (-lam * x) * gammaSubordinatorDensity a b t x dx =
exp (-t * a * log (1 + lam / b))`. -/
theorem integral_exp_neg_mul_gammaSubordinatorDensity_eq_exp {a b t lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-lam * x) * gammaSubordinatorDensity a b t x =
      Real.exp (-t * a * Real.log (1 + lam / b)) := by
  have hlb : 0 < lam + b := by linarith
  rw [integral_exp_neg_mul_gammaSubordinatorDensity ha hb ht hlam, ← Real.div_rpow hb.le hlb.le,
    show b / (lam + b) = (1 + lam / b)⁻¹ by field_simp [hb.ne', hlb.ne']; ring,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.rpow_def_of_pos (by positivity)]; congr 1; ring

/-- **Time-dependent continuity threshold of the Gamma subordinator density**: for `a > 0`,
`b > 0`, and `t > 0`, `x ↦ gammaSubordinatorDensity a b t x` is continuous on `ℝ` if and only if
`1 < a * t`. -/
theorem continuous_gammaSubordinatorDensity_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Continuous (gammaSubordinatorDensity a b t) ↔ 1 < a * t := by
  let s : ℝ := a * t; let C : ℝ := b ^ s / Real.Gamma s
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos hb s) (Real.Gamma_pos_of_pos (mul_pos ha ht))
  constructor
  · intro hcont; by_contra hle; have hs1 : s - 1 ≤ 0 := by linarith [not_lt.mp hle]
    have hge : ∀ᶠ x in 𝓝[>] (0 : ℝ), C * Real.exp (-1) ≤ gammaSubordinatorDensity a b t x := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hb))] with x hx
      have hrpow : 1 ≤ x ^ (s - 1) := by
        simpa [Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le] using Real.one_le_rpow
          ((one_le_inv₀ hx.1).mpr (hx.2.le.trans (min_le_left _ _))) (neg_nonneg.mpr hs1)
      rw [gammaSubordinatorDensity_of_pos ha hb ht hx.1]
      exact (by ring : C * Real.exp (-1) = C * 1 * Real.exp (-1)).trans_le (mul_le_mul
        (mul_le_mul_of_nonneg_left hrpow hC_pos.le) (Real.exp_le_exp.mpr (by
          linarith [(mul_le_mul_of_nonneg_left (hx.2.le.trans (min_le_right _ _))
            hb.le).trans_eq (mul_inv_cancel₀ hb.ne')]))
        (Real.exp_nonneg _) (mul_nonneg hC_pos.le (Real.rpow_nonneg hx.1.le _)))
    linarith [ge_of_tendsto (by simpa [gammaSubordinatorDensity_of_nonpos le_rfl] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) hge,
      mul_pos hC_pos (Real.exp_pos (-1))]
  · refine fun hs1 ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    let g : ℝ → ℝ := fun x ↦ C * x ^ (s - 1) * Real.exp (-b * x)
    have hg (x : ℝ) (hx : x ≠ 0 ∨ 0 ≤ s - 1) : ContinuousAt g x :=
      (continuousAt_const.mul (continuousAt_id.rpow_const hx)).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
    rcases lt_trichotomy x₀ 0 with hxneg | rfl | hxpos
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x₀).congr
        (Filter.Eventually.mono (Iio_mem_nhds hxneg) fun _ hx ↦
          (gammaSubordinatorDensity_of_nonpos hx.le).symm)
    · have hg0 : g 0 = 0 := by dsimp [g]; rw [Real.zero_rpow (sub_pos.mpr hs1).ne']; ring
      refine continuousAt_iff_continuous_left_right.mpr
        ⟨(continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) 0).congr
          (fun _ (hx : _ ≤ 0) ↦ gammaSubordinatorDensity_of_nonpos hx)
          (gammaSubordinatorDensity_of_nonpos le_rfl),
        (hg 0 (Or.inr (sub_pos.mpr hs1).le)).continuousWithinAt.congr (fun x (hx : 0 ≤ x) ↦
          hx.eq_or_lt.elim (fun h ↦ by rw [← h, gammaSubordinatorDensity_of_nonpos le_rfl, hg0])
            fun h ↦ gammaSubordinatorDensity_of_pos ha hb ht h)
          (by rw [gammaSubordinatorDensity_of_nonpos le_rfl, hg0])⟩
    · exact (hg x₀ (Or.inl hxpos.ne')).congr (Filter.Eventually.mono (Ioi_mem_nhds hxpos)
        fun _ hx ↦ (gammaSubordinatorDensity_of_pos ha hb ht hx).symm)

/-- Lebesgue integrability of `gammaSubordinatorDensity a b t` on `(0, ∞)` for `a, b, t > 0`. -/
theorem integrableOn_gammaSubordinatorDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (gammaSubordinatorDensity a b t) (Ioi 0) := by
  simpa using integrableOn_exp_neg_mul_gammaSubordinatorDensity ha hb ht le_rfl

/-- Total mass `∫_{x > 0} gammaSubordinatorDensity a b t x dx = 1` for `a, b, t > 0`. -/
theorem integral_gammaSubordinatorDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), gammaSubordinatorDensity a b t x = 1 := by
  simpa [div_self (Real.rpow_pos_of_pos hb (a * t)).ne'] using
    integral_exp_neg_mul_gammaSubordinatorDensity ha hb ht le_rfl

/-- Chapman–Kolmogorov semigroup convolution of the Gamma subordinator density: for
`a, b, s, t > 0` and `x : ℝ`, `∫_{y > 0} h(s, y) h(t, x - y) dy = h(s + t, x)`. -/
theorem gammaSubordinatorDensity_convolution {a b s t x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), gammaSubordinatorDensity a b s y * gammaSubordinatorDensity a b t (x - y) =
      gammaSubordinatorDensity a b (s + t) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gammaSubordinatorDensity_of_nonpos hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [gammaSubordinatorDensity_of_nonpos (sub_nonpos.mpr (by linarith [mem_Ioi.mp hy])),
        mul_zero]
  · have has : 0 < a * s := mul_pos ha hs; have hat : 0 < a * t := mul_pos ha ht
    have hind : EqOn (fun y ↦ gammaSubordinatorDensity a b s y *
          gammaSubordinatorDensity a b t (x - y))
        ((Ioo 0 x).indicator fun y ↦ (b ^ (a * (s + t)) / (Real.Gamma (a * s) * Real.Gamma (a * t))
          * Real.exp (-b * x)) * (y ^ (a * s - 1) * (x - y) ^ (a * t - 1))) (Ioi 0) :=
      fun y (hy : 0 < y) ↦ by
        dsimp only; by_cases hyx : y < x
        · rw [indicator_of_mem (⟨hy, hyx⟩ : y ∈ Ioo 0 x),
            gammaSubordinatorDensity_of_pos ha hb hs hy,
            gammaSubordinatorDensity_of_pos ha hb ht (sub_pos.mpr hyx),
            show a * (s + t) = a * s + a * t by ring, Real.rpow_add hb,
            show -b * x = -b * y + -b * (x - y) by ring, Real.exp_add]; ring
        · rw [indicator_of_notMem (fun (h : y ∈ Ioo 0 x) ↦ hyx h.2),
            gammaSubordinatorDensity_of_nonpos (sub_nonpos.mpr (not_lt.mp hyx)), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.le]
    have hbeta : ∫ y in (0 : ℝ)..x, y ^ (a * s - 1) * (x - y) ^ (a * t - 1) =
        x ^ (a * (s + t) - 1) *
          (Real.Gamma (a * s) * Real.Gamma (a * t) / Real.Gamma (a * (s + t))) := by
      apply Complex.ofReal_injective
      have hb0 := Complex.betaIntegral_scaled ((a * s : ℝ) : ℂ) ((a * t : ℝ) : ℂ) hx
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
        ← intervalIntegral.integral_congr
          (f := fun y ↦ ((y ^ (a * s - 1) * (x - y) ^ (a * t - 1) : ℝ) : ℂ)) fun y hy ↦ by
            rw [uIcc_of_le hx.le] at hy; dsimp only; rw [Complex.ofReal_mul,
              Complex.ofReal_cpow hy.1, Complex.ofReal_cpow (sub_nonneg.mpr hy.2)]; push_cast; rfl,
        intervalIntegral.integral_ofReal] at hb0
      rw [hb0, show ((a * s : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) = ((a * (s + t) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.le,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]; push_cast; rfl
    rw [hbeta, gammaSubordinatorDensity_of_pos ha hb (add_pos hs ht) hx]
    field_simp [(Real.Gamma_pos_of_pos has).ne', (Real.Gamma_pos_of_pos hat).ne',
      (Real.Gamma_pos_of_pos (mul_pos ha (add_pos hs ht))).ne']

end GammaSubordinatorProcessAndDensity

/-! ### 5. Gamma Subordinator Density Time Derivative and Dominated Bounds -/

section GammaSubordinatorTimeDerivative

/-- Continuity of `deriv Real.Gamma` on `(0, ∞)`. -/
theorem continuousOn_deriv_realGamma_Ioi : ContinuousOn (deriv Real.Gamma) (Ioi 0) := by
  have hne : ∀ {z : ℂ}, 0 < z.re → ∀ m : ℕ, z ≠ -m := fun hz m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Complex.continuous_re.comp_continuousOn (((DifferentiableOn.deriv (fun z hz ↦
    (Complex.differentiableAt_Gamma z (hne hz)).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)).continuousOn).comp
    Complex.continuous_ofReal.continuousOn fun _ hu ↦ by simpa [mem_Ioi] using hu)).congr
    fun u (hu : 0 < u) ↦ by
      have hrd := (Complex.differentiableAt_Gamma (u : ℂ)
        (hne (by simpa using hu))).hasDerivAt.real_of_complex
      rw [show (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) = Real.Gamma from
        funext fun x ↦ by rw [Complex.Gamma_ofReal, Complex.ofReal_re]] at hrd; exact hrd.deriv

/-- Normalizing constant `b ^ (a * τ) / Real.Gamma (a * τ)` of `gammaSubordinatorDensity`. -/
def gammaDensityNormConst (a b τ : ℝ) : ℝ := b ^ (a * τ) / Real.Gamma (a * τ)
theorem gammaDensityNormConst_def (a b τ : ℝ) :
    gammaDensityNormConst a b τ = b ^ (a * τ) / Real.Gamma (a * τ) := rfl

/-- Time derivative of `τ ↦ gammaDensityNormConst a b τ`. -/
def gammaDensityNormConstDeriv (a b τ : ℝ) : ℝ :=
  (a * Real.log b * b ^ (a * τ) * Real.Gamma (a * τ) -
    b ^ (a * τ) * (a * deriv Real.Gamma (a * τ))) / Real.Gamma (a * τ) ^ 2
theorem gammaDensityNormConstDeriv_def (a b τ : ℝ) :
    gammaDensityNormConstDeriv a b τ = (a * Real.log b * b ^ (a * τ) * Real.Gamma (a * τ) -
      b ^ (a * τ) * (a * deriv Real.Gamma (a * τ))) / Real.Gamma (a * τ) ^ 2 := rfl

/-- `HasDerivAt` for `gammaDensityNormConst a b` on `(0, ∞)` when `a, b > 0`. -/
theorem hasDerivAt_gammaDensityNormConst {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    HasDerivAt (gammaDensityNormConst a b) (gammaDensityNormConstDeriv a b τ) τ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a τ := by simpa using (hasDerivAt_id τ).const_mul a
  exact ((hlin.const_rpow hb).congr_deriv (by ring)).div (by
      simpa [mul_comm, Function.comp_def] using (Real.differentiableAt_Gamma (s := a * τ)
        fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, mul_pos ha hτ]).hasDerivAt.comp
        τ hlin) (Real.Gamma_pos_of_pos (mul_pos ha hτ)).ne'

/-- Continuity of `gammaDensityNormConst a b` on `[t₁, t₂]` for `a, b, t₁ > 0`. -/
theorem continuousOn_gammaDensityNormConst_Icc {a b t₁ t₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 < t₁) :
    ContinuousOn (gammaDensityNormConst a b) (Icc t₁ t₂) := fun _ hτ ↦
  (hasDerivAt_gammaDensityNormConst ha hb (ht₁.trans_le hτ.1)).continuousAt.continuousWithinAt

/-- Continuity of `gammaDensityNormConstDeriv a b` on `[t₁, t₂]` for `a, b, t₁ > 0`. -/
theorem continuousOn_gammaDensityNormConstDeriv_Icc {a b t₁ t₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 < t₁) :
    ContinuousOn (gammaDensityNormConstDeriv a b) (Icc t₁ t₂) := by
  have hlin : Continuous (fun u : ℝ ↦ a * u) := continuous_const.mul continuous_id
  have hG : ContinuousOn (fun u : ℝ ↦ Real.Gamma (a * u)) (Icc t₁ t₂) := fun u hu ↦
    ((Real.differentiableAt_Gamma fun m hm ↦ by
      have : 0 < a * u := mul_pos ha (ht₁.trans_le hu.1); linarith [Nat.cast_nonneg (α := ℝ) m])
      |>.continuousAt.continuousWithinAt.comp hlin.continuousWithinAt (fun _ _ ↦ mem_univ _))
  have hpow : ContinuousOn (fun u : ℝ ↦ b ^ (a * u)) (Icc t₁ t₂) :=
    (continuous_const.rpow hlin (fun _ ↦ Or.inl hb.ne')).continuousOn
  exact ((((continuousOn_const.mul hpow).mul hG).sub (hpow.mul (continuousOn_const.mul
    (continuousOn_deriv_realGamma_Ioi.comp hlin.continuousOn fun _ hu ↦
      mul_pos ha (ht₁.trans_le hu.1))))).div (hG.pow 2)) fun _ hu ↦
    pow_ne_zero 2 (Real.Gamma_pos_of_pos (mul_pos ha (ht₁.trans_le hu.1))).ne'

/-- Pointwise time derivative $\partial_\tau h(\tau, s)$ of `gammaSubordinatorDensity`. -/
def gammaSubordinatorTimeDeriv (a b τ s : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < τ ∧ 0 < s then
    (gammaDensityNormConstDeriv a b τ + gammaDensityNormConst a b τ * (a * Real.log s)) *
      s ^ (a * τ - 1) * Real.exp (-b * s)
  else 0
theorem gammaSubordinatorTimeDeriv_def (a b τ s : ℝ) : gammaSubordinatorTimeDeriv a b τ s =
    if 0 < a ∧ 0 < b ∧ 0 < τ ∧ 0 < s then
      (gammaDensityNormConstDeriv a b τ + gammaDensityNormConst a b τ * (a * Real.log s)) *
        s ^ (a * τ - 1) * Real.exp (-b * s) else 0 := rfl
@[simp, grind =] theorem gammaSubordinatorTimeDeriv_of_pos {a b τ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hs : 0 < s) : gammaSubordinatorTimeDeriv a b τ s =
    (gammaDensityNormConstDeriv a b τ + gammaDensityNormConst a b τ * (a * Real.log s)) *
      s ^ (a * τ - 1) * Real.exp (-b * s) := ite_eq_left ⟨ha, hb, hτ, hs⟩
@[simp, grind =] theorem gammaSubordinatorTimeDeriv_of_nonpos {a b τ s : ℝ} (hs : s ≤ 0) :
    gammaSubordinatorTimeDeriv a b τ s = 0 := ite_eq_right fun h ↦ not_lt_of_ge hs h.2.2.2

/-- Explicit log-digamma product form of `gammaSubordinatorTimeDeriv a b τ s` for positive
arguments. -/
theorem gammaSubordinatorTimeDeriv_eq_mul_density {a b τ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hs : 0 < s) :
    gammaSubordinatorTimeDeriv a b τ s =
      (a * Real.log b - a * deriv Real.Gamma (a * τ) / Real.Gamma (a * τ) + a * Real.log s) *
        gammaSubordinatorDensity a b τ s := by
  rw [gammaSubordinatorTimeDeriv_of_pos ha hb hτ hs, gammaSubordinatorDensity_of_pos ha hb hτ hs,
    gammaDensityNormConstDeriv_def, gammaDensityNormConst_def]
  field_simp [(Real.Gamma_pos_of_pos (mul_pos ha hτ)).ne']

/-- Measurability of `gammaSubordinatorTimeDeriv a b τ`. -/
@[fun_prop] theorem measurable_gammaSubordinatorTimeDeriv (a b τ : ℝ) :
    Measurable (gammaSubordinatorTimeDeriv a b τ) :=
  Measurable.ite ((by by_cases h : 0 < a <;> simp [h] : MeasurableSet {x : ℝ | 0 < a}).inter
    ((by by_cases h : 0 < b <;> simp [h] : MeasurableSet {x : ℝ | 0 < b}).inter
    ((by by_cases h : 0 < τ <;> simp [h] : MeasurableSet {x : ℝ | 0 < τ}).inter
      measurableSet_Ioi))) (by fun_prop) measurable_const

/-- `HasDerivAt` for `τ ↦ gammaSubordinatorDensity a b τ s` at every `τ > 0` and `s > 0`. -/
theorem hasDerivAt_gammaSubordinatorDensity_time_at {a b τ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ gammaSubordinatorDensity a b u s)
      (gammaSubordinatorTimeDeriv a b τ s) τ := by
  have hev : (fun u : ℝ ↦ gammaSubordinatorDensity a b u s) =ᶠ[𝓝 τ]
      fun u : ℝ ↦ gammaDensityNormConst a b u * s ^ (a * u - 1) * Real.exp (-b * s) :=
    (eventually_gt_nhds hτ).mono fun u hu ↦ by
      dsimp only; rw [gammaSubordinatorDensity_of_pos ha hb hu hs, gammaDensityNormConst_def]
  have hpow : HasDerivAt (fun u : ℝ ↦ s ^ (a * u - 1)) (s ^ (a * τ - 1) * Real.log s * a) τ :=
    ((((hasDerivAt_id' τ).const_mul a).sub_const 1).const_rpow hs).congr_deriv (by ring)
  refine ((((hasDerivAt_gammaDensityNormConst ha hb hτ).mul hpow).mul_const
    (Real.exp (-b * s))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [gammaSubordinatorTimeDeriv_of_pos ha hb hτ hs]; ring

/-- Time differentiability of `τ ↦ gammaSubordinatorDensity a b τ s` for all `a, b, t, s > 0`. -/
theorem differentiableAt_gammaSubordinatorDensity_time {a b t s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : 0 < s) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ gammaSubordinatorDensity a b τ s) t :=
  (hasDerivAt_gammaSubordinatorDensity_time_at ha hb ht hs).differentiableAt

private lemma integrableOn_ite_rpow_exp_neg {b : ℝ} (K₁ p₁ K₂ p₂ : ℝ)
    (hb : 0 < b) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    IntegrableOn (fun s : ℝ ↦ if s ≤ 1 then K₁ * s ^ (p₁ - 1) * Real.exp (-b * s)
      else K₂ * s ^ (p₂ - 1) * Real.exp (-b * s)) (Ioi 0) := by
  have single (K p : ℝ) (hp : 0 < p) :
      IntegrableOn (fun s : ℝ ↦ K * s ^ (p - 1) * Real.exp (-b * s)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_gammaSubordinatorDensity hp hb one_pos
      le_rfl).const_mul (K / (b ^ p / Real.Gamma p))) (fun s (hs : 0 < s) ↦ by
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul,
          gammaSubordinatorDensity_of_pos hp hb one_pos hs, mul_one]
        field_simp [(Real.rpow_pos_of_pos hb p).ne', (Real.Gamma_pos_of_pos hp).ne'])
      measurableSet_Ioi
  refine ((single K₁ p₁ hp₁).add (single K₂ p₂ hp₂)).mono'
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ by
      dsimp only [Pi.add_apply]; split_ifs <;> rw [Real.norm_of_nonneg (by positivity)]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity))

/-- Uniform integrable dominator for `gammaSubordinatorTimeDeriv a b τ` on `[t₁, t₂]` together
with `s ^ q * B s` integrability for every `q > -(a * t₁)` (all `0 < t₁ < t₂`). -/
theorem exists_gammaSubordinatorTimeDeriv_dominator_Icc_rpow {a b t₁ t₂ q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hq : -(a * t₁) < q) :
    ∃ B : ℝ → ℝ, Measurable B ∧ (∀ s > 0, 0 ≤ B s) ∧
      (∀ τ ∈ Icc t₁ t₂, ∀ s > 0, |gammaSubordinatorTimeDeriv a b τ s| ≤ B s) ∧
      IntegrableOn B (Ioi 0) ∧ IntegrableOn (fun s : ℝ ↦ s ^ q * B s) (Ioi 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_gammaDensityNormConst_Icc (t₂ := t₂) ha hb ht₁)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_gammaDensityNormConstDeriv_Icc (t₂ := t₂) ha hb ht₁)
  let C₀ := max M₀ 0; let C₁ := max M₁ 0; let δ := min (a * t₁) (a * t₁ + q) / 2
  have hC₀ : 0 ≤ C₀ := le_max_right _ _; have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hδ : 0 < δ := half_pos (lt_min (mul_pos ha ht₁) (by linarith))
  let K₁ := C₁ + C₀ * a * δ⁻¹; let K₂ := C₁ + C₀ * a
  let B : ℝ → ℝ := fun s ↦ if s ≤ 1 then K₁ * s ^ (a * t₁ - 1 - δ) * Real.exp (-b * s)
    else K₂ * s ^ (a * t₂) * Real.exp (-b * s)
  refine ⟨B, Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop),
    fun s _ ↦ by dsimp [B]; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · intro τ hτ s hs
    have hc₀ : |gammaDensityNormConst a b τ| ≤ C₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₀ τ hτ) (le_max_left _ _)
    have hc₁ : |gammaDensityNormConstDeriv a b τ| ≤ C₁ :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₁ τ hτ) (le_max_left _ _)
    have hcoeff : |gammaDensityNormConstDeriv a b τ +
        gammaDensityNormConst a b τ * (a * Real.log s)| ≤ C₁ + C₀ * (a * |Real.log s|) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos ha]
      exact add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₀ (by positivity))
    rw [gammaSubordinatorTimeDeriv_of_pos ha hb (ht₁.trans_le hτ.1) hs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.exp_pos _)]
    dsimp [B]; split_ifs with hs1 <;> refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    · rw [abs_of_nonpos (Real.log_nonpos hs.le hs1)] at hcoeff
      exact (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs.le _)).trans <|
        (mul_le_mul (add_le_add (le_mul_of_one_le_right hC₁ (one_le_rpow_neg hs hs1 hδ))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_log_le_inv_rpow hs hδ)
            ha.le) hC₀)) (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by nlinarith [hτ.1, ha]) :
            s ^ (a * τ - 1) ≤ s ^ (a * t₁ - 1)) (Real.rpow_nonneg hs.le _)
          (by positivity)).trans_eq (by
          rw [show (C₁ * s ^ (-δ) + C₀ * (a * (δ⁻¹ * s ^ (-δ)))) * s ^ (a * t₁ - 1) =
            K₁ * (s ^ (a * t₁ - 1) * s ^ (-δ)) by dsimp [K₁]; ring,
            ← Real.rpow_add hs, ← sub_eq_add_neg])
    · push Not at hs1; rw [abs_of_pos (Real.log_pos hs1)] at hcoeff
      exact (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs.le _)).trans <|
        (mul_le_mul (add_le_add (le_mul_of_one_le_right hC₁ hs1.le)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos hs] : Real.log s ≤ s) ha.le) hC₀))
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by nlinarith [hτ.2, ha]) :
            s ^ (a * τ - 1) ≤ s ^ (a * t₂ - 1)) (Real.rpow_nonneg hs.le _)
          (by positivity)).trans_eq (by
          rw [show (C₁ * s + C₀ * (a * s)) * s ^ (a * t₂ - 1) =
            K₂ * (s ^ (a * t₂ - 1) * s) by dsimp [K₂]; ring]
          conv_rhs => rw [show a * t₂ = (a * t₂ - 1) + 1 by ring, Real.rpow_add hs, Real.rpow_one])
  · exact (integrableOn_ite_rpow_exp_neg K₁ (a * t₁ - δ) K₂ (a * t₂ + 1) hb
      (sub_pos.mpr (by dsimp [δ]; linarith [min_le_left (a * t₁) (a * t₁ + q), mul_pos ha ht₁]))
      (by have := ht₁.trans ht₁₂; positivity) (by positivity) (by positivity)).congr_fun
      (fun s _ ↦ by dsimp [B]; split_ifs <;> · congr 2; congr 1; ring) measurableSet_Ioi
  · refine (integrableOn_ite_rpow_exp_neg K₁ (a * t₁ + q - δ) K₂ (a * t₂ + 1 + q) hb
      (sub_pos.mpr (by dsimp [δ]; linarith [min_le_right (a * t₁) (a * t₁ + q)]))
      (by have := mul_lt_mul_of_pos_left ht₁₂ ha; linarith) (by positivity)
      (by positivity)).congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp [B]; split_ifs <;>
    · rw [show ∀ K p : ℝ, s ^ q * (K * s ^ p * Real.exp (-b * s)) =
          K * (s ^ q * s ^ p) * Real.exp (-b * s) by intros; ring, ← Real.rpow_add hs]
      congr 2; congr 1; ring

/-- Uniform integrable dominator for `gammaSubordinatorTimeDeriv a b τ` on `[t₁, t₂]` for all
`0 < t₁ < t₂`. -/
theorem exists_gammaSubordinatorTimeDeriv_dominator_Icc {a b t₁ t₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    ∃ B : ℝ → ℝ, Measurable B ∧ (∀ s > 0, 0 ≤ B s) ∧
      (∀ τ ∈ Icc t₁ t₂, ∀ s > 0, |gammaSubordinatorTimeDeriv a b τ s| ≤ B s) ∧
      IntegrableOn B (Ioi 0) :=
  let ⟨B, hBm, hBnn, hBbd, hBint, _⟩ := exists_gammaSubordinatorTimeDeriv_dominator_Icc_rpow
    ha hb ht₁ ht₁₂ (q := 0) (neg_lt_zero.mpr (mul_pos ha ht₁))
  ⟨B, hBm, hBnn, hBbd, hBint⟩

/-- Existence of an open interval `(t₁, t₂) ∋ t` with `0 < t₁` and `1 < a * t₁` when `1 < a * t`. -/
theorem exists_Ioo_sub_gt_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : 1 < a * t) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t ∧ t < t₂ ∧ 1 < a * t₁ :=
  ⟨(t + 1 / a) / 2, t + 1, by positivity,
    by linarith [(div_lt_iff₀ ha).mpr (by linarith : 1 < t * a)], by linarith,
    by linarith [show a * ((t + 1 / a) / 2) = (a * t + 1) / 2 by field_simp [ha.ne']]⟩

/-- Lebesgue integrability of `gammaSubordinatorTimeDeriv a b t` on `(0, ∞)` for all
`a, b, t > 0`. -/
theorem integrableOn_gammaSubordinatorTimeDeriv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (gammaSubordinatorTimeDeriv a b t) (Ioi 0) :=
  let ⟨B, _, _, hBbd, hBint⟩ := exists_gammaSubordinatorTimeDeriv_dominator_Icc ha hb
    (half_pos ht) (by linarith : t / 2 < t + 1)
  hBint.mono' (measurable_gammaSubordinatorTimeDeriv a b t).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hBbd t ⟨(half_lt_self ht).le, by linarith⟩ s hs)

end GammaSubordinatorTimeDerivative

end Papers.arxiv_2210_09816
