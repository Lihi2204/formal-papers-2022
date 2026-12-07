module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v3), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
public import Papers.arxiv_2204_05825.ErgodicRates

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.NumericalAnalysis.Quadrature.LaguerreUspensky
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CR-RSMA Ergodic Rate Analysis and Theorem 1

Formalizes Section III-A (, `eq. (11)–(19)`) of Yue, Tegos, Diamantoulakis, Ma,
and Karagiannidis (`arXiv:2204.05825v3`):

* Reusable improper-integral identities reducing shifted rational-exponential and
  logarithmic-exponential integrals on `(a, ∞)` to `Real.expIntegralE1` and
  `Real.cauchyExpIntegral` (`Gradshteyn & Ryzhik`).
* Exact cumulative distribution `rsmaJ1CDF` and density `phiZExact` of `z = γS / (1 + γP)` on
  `{γP < θP}`, its differentiation identity (`eq. (15)`), positivity on `[0, ∞)`, and the 1D
  integral representation of `crRsmaJ1` (, `eq. (14)`), alongside verbatim
  `phiZPaper` (, `eq. (12)`).
* Exact closed forms `crRsmaJ3Exact`, `cItemExact`, and `crRsmaJ2Exact` for `crRsmaJ3` and
  `crRsmaJ2` (`eq. (13)`, `(18)`–`(19)`), proving exact boundary-term cancellation in
  `crRsmaJ2 + crRsmaJ3`, alongside verbatim `crRsmaJ3Paper`, `cItemPaper`, `crRsmaJ2Paper`, and
  `crRsmaPaperApprox`.
* **Theorem 1**: `n`-point standard (`crRsmaJ1Quad`, `crRsmaApprox`) and rate-scaled
  (`crRsmaJ1ScaledQuad`, `crRsmaScaledApprox`) Gauss–Laguerre approximations (`eq. (11)`, `(16)`)
  and their unconditional (`0 < rS`, `0 < rP`) `n → ∞` convergence to `ergodicRateRSMA` (via
  `Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le` in `LaguerreUspensky`).

## Main declarations

* `Papers.arxiv_2204_05825.integrableOn_exp_neg_mul_div_Ioi`,
  `Papers.arxiv_2204_05825.integral_Ioi_exp_neg_mul_div`,
  `Papers.arxiv_2204_05825.integrableOn_log_add_mul_exp_neg_Ioi`,
  `Papers.arxiv_2204_05825.integral_Ioi_log_add_mul_exp_neg`.
* `Papers.arxiv_2204_05825.rsmaJ1CDF`, `Papers.arxiv_2204_05825.rsmaJ1CDF_eq`,
  `Papers.arxiv_2204_05825.phiZExact`, `Papers.arxiv_2204_05825.phiZExact_eq_factored`,
  `Papers.arxiv_2204_05825.phiZExact_pos`, `Papers.arxiv_2204_05825.phiZPaper`,
  `Papers.arxiv_2204_05825.hasDerivAt_rsmaJ1CDF`,
  `Papers.arxiv_2204_05825.crRsmaJ1_eq_integral_phiZExact`.
* `Papers.arxiv_2204_05825.crRsmaJ3Exact`, `Papers.arxiv_2204_05825.crRsmaJ3Paper`,
  `Papers.arxiv_2204_05825.crRsmaJ3_eq_exact`.
* `Papers.arxiv_2204_05825.cItemExact`, `Papers.arxiv_2204_05825.crRsmaJ2Exact`,
  `Papers.arxiv_2204_05825.cItemPaper`, `Papers.arxiv_2204_05825.crRsmaJ2Paper`,
  `Papers.arxiv_2204_05825.crRsmaJ2_eq_exact`,
  `Papers.arxiv_2204_05825.crRsmaJ2_add_crRsmaJ3_eq`.
* `Papers.arxiv_2204_05825.crRsmaJ1Quad`,
  `Papers.arxiv_2204_05825.crRsmaJ1Quad_eq_abramowitz_sum`,
  `Papers.arxiv_2204_05825.crRsmaJ1ScaledQuad`, `Papers.arxiv_2204_05825.crRsmaApprox`,
  `Papers.arxiv_2204_05825.crRsmaScaledApprox`, `Papers.arxiv_2204_05825.crRsmaPaperApprox`,
  `Papers.arxiv_2204_05825.tendsto_crRsmaApprox`,
  `Papers.arxiv_2204_05825.tendsto_crRsmaApprox_nat`,
  `Papers.arxiv_2204_05825.tendsto_crRsmaScaledApprox`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v3`), Section III-A:
  - Theorem 1 (, , , ,
    `eq. (11)–(13)`): `phiZExact`, `phiZPaper`, `cItemExact`, `cItemPaper`, `crRsmaApprox`,
    `crRsmaScaledApprox`, `crRsmaPaperApprox`, `tendsto_crRsmaApprox`,
    `tendsto_crRsmaApprox_nat`, `tendsto_crRsmaScaledApprox`.
  - Proof of Theorem 1 (, ,
    , , `eq. (14)–(19)`): `rsmaJ1CDF`, `rsmaJ1CDF_eq`,
    `hasDerivAt_rsmaJ1CDF`, `crRsmaJ1_eq_integral_phiZExact`, `crRsmaJ1Quad_eq_sum`,
    `crRsmaJ1Quad_eq_abramowitz_sum`, `crRsmaJ2Exact`, `crRsmaJ2Paper`, `crRsmaJ2_eq_exact`,
    `crRsmaJ3Exact`, `crRsmaJ3Paper`, `crRsmaJ3_eq_exact`, `integral_Ioi_exp_neg_mul_div`.

## Formalization notes

Closed-form algebraic sign/exponent slips in `eq. (11)–(13)` and `eq. (18)–(19)` are preserved
verbatim in `phiZPaper`, `cItemPaper`, `crRsmaJ2Paper`, `crRsmaJ3Paper`, and `crRsmaPaperApprox`,
while the mathematically exact counterparts `phiZExact`, `cItemExact`, `crRsmaJ2Exact`,
`crRsmaJ3Exact`, `crRsmaApprox`, and `crRsmaScaledApprox` are proved from first principles; see
`Papers/arxiv_2204_05825/SourceDiscrepancies.lean` and `Papers/arxiv_2204_05825/README.md`
(`## Formalization Notes`) for concrete counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section ImproperIntegrals

private lemma hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-c * Real.exp (-(c * x))) x := by
  simp_rw [← neg_mul]
  exact (((hasDerivAt_id' x).const_mul (-c)).exp).congr_deriv (by ring)

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * x))) (Set.Ioi a) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a).congr_fun
    (fun x _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x in Set.Ioi a, Real.exp (-(c * x)) = Real.exp (-(c * a)) / c := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) a
  have hcongr : ∫ x in Set.Ioi a, Real.exp (-(c * x)) = ∫ x in Set.Ioi a, Real.exp (-c * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_mul]
  rw [hcongr, h, neg_mul, neg_div_neg_eq]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.exp (-(c * x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcomp := (h1.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)).const_mul c⁻¹
  rw [mul_zero] at hcomp
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  field_simp [hc.ne']

private lemma tendsto_exp_mul_expIntegralE1_atTop {k α b : ℝ} (hα : 0 < α) (hk : k < α) :
    Tendsto (fun x : ℝ ↦ Real.exp (k * x) * Real.expIntegralE1 (α * x + b)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun x : ℝ ↦ Real.exp (-b) * Real.exp (-((α - k) * x))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (sub_pos.mpr hk)).const_mul (Real.exp (-b))
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop ((1 - b) / α)] with x hx
    have hpos : 0 < α * x + b := by linarith [(div_le_iff₀' hα).mp hx]
    exact mul_nonneg (Real.exp_nonneg _) (Real.expIntegralE1_pos hpos).le
  · filter_upwards [eventually_ge_atTop ((1 - b) / α)] with x hx
    have hge1 : 1 ≤ α * x + b := by linarith [(div_le_iff₀' hα).mp hx]
    have hpos : 0 < α * x + b := zero_lt_one.trans_le hge1
    calc Real.exp (k * x) * Real.expIntegralE1 (α * x + b)
        ≤ Real.exp (k * x) * (Real.exp (-(α * x + b)) / (α * x + b)) :=
          mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hpos) (Real.exp_nonneg _)
      _ ≤ Real.exp (k * x) * (Real.exp (-(α * x + b)) / 1) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hge1) (Real.exp_nonneg _)
      _ = Real.exp (-b) * Real.exp (-((α - k) * x)) := by
          rw [div_one, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma hasDerivAt_neg_exp_mul_expIntegralE1 {μ β x : ℝ} (hμ : 0 < μ) (hxβ : 0 < x + β) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (μ * β) * Real.expIntegralE1 (μ * (t + β)))
      (Real.exp (-(μ * x)) / (x + β)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * (t + β)) μ x := by
    simpa using ((hasDerivAt_id' x).add_const β).const_mul μ
  have hd := ((Real.hasDerivAt_expIntegralE1 (mul_pos hμ hxβ)).comp x hlin).const_mul
    (-Real.exp (μ * β))
  refine hd.congr_deriv ?_
  have hexp : Real.exp (μ * β) * Real.exp (-(μ * (x + β))) = Real.exp (-(μ * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -Real.exp (μ * β) * (-Real.exp (-(μ * (x + β))) / (μ * (x + β)) * μ)
      = (Real.exp (μ * β) * Real.exp (-(μ * (x + β)))) * μ / (μ * (x + β)) := by ring
    _ = Real.exp (-(μ * x)) / (x + β) := by rw [hexp]; field_simp [hμ.ne', hxβ.ne']

/-- Integrability of `x ↦ exp (-(μ * x)) / (x + β)` on `(0, ∞)` for `0 < μ` and `0 < β`. -/
theorem integrableOn_exp_neg_mul_div_Ioi {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(μ * x)) / (x + β)) (Set.Ioi 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (μ * β) * Real.expIntegralE1 (μ * (t + β)))
      atTop (𝓝 0) := by
    have hmul := (tendsto_exp_mul_expIntegralE1_atTop (k := 0) (b := μ * β) hμ hμ).const_mul
      (-Real.exp (μ * β))
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by simp [mul_add]
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x (hx : 0 ≤ x) ↦ hasDerivAt_neg_exp_mul_expIntegralE1 hμ (by linarith))
    (fun x (hx : 0 < x) ↦ div_nonneg (Real.exp_nonneg _) (by linarith)) hlim

/-- **Shifted rational-exponential integral** (`Gradshteyn & Ryzhik 3.352.4`): for `0 < μ` and
`0 < β`, `∫ x in Ioi 0, exp (-(μ * x)) / (x + β) = exp (μ * β) * E₁(μ * β)`. -/
theorem integral_Ioi_exp_neg_mul_div {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(μ * x)) / (x + β) =
      Real.exp (μ * β) * Real.expIntegralE1 (μ * β) := by
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (μ * β) * Real.expIntegralE1 (μ * (t + β)))
      atTop (𝓝 0) := by
    have hmul := (tendsto_exp_mul_expIntegralE1_atTop (k := 0) (b := μ * β) hμ hμ).const_mul
      (-Real.exp (μ * β))
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by simp [mul_add]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun x (hx : 0 ≤ x) ↦ hasDerivAt_neg_exp_mul_expIntegralE1 hμ (by linarith))
    (fun x (hx : 0 < x) ↦ div_nonneg (Real.exp_nonneg _) (by linarith)) hlim, zero_add]
  ring

/-- Bridge form of `integral_Ioi_exp_neg_mul_div` in terms of `Real.cauchyExpIntegral`
(`∫_0^∞ e^{-μ x} / (x + β) dx = -e^{μ β} Ei(-μ β)`). -/
theorem integral_Ioi_exp_neg_mul_div_eq_cauchyExpIntegral {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(μ * x)) / (x + β) =
      -Real.exp (μ * β) * Real.cauchyExpIntegral (-(μ * β)) := by
  rw [integral_Ioi_exp_neg_mul_div hμ hβ,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (mul_pos hμ hβ)]
  ring

/-- Integrability of `x ↦ log (x + b) * exp (-(c * x))` on `(a, ∞)` for `0 ≤ a`, `0 < a + b`,
and `0 < c`. -/
theorem integrableOn_log_add_mul_exp_neg_Ioi {a b c : ℝ} (ha : 0 ≤ a) (hab : 0 < a + b)
    (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.log (x + b) * Real.exp (-(c * x))) (Set.Ioi a) := by
  have hint0 := integrableOn_exp_neg_mul_Ioi hc a
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(c * x))) (Set.Ioi a) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (by norm_num) hc ha).congr_fun
      (fun x _ ↦ by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
      measurableSet_Ioi
  let C0 : ℝ := |Real.log (a + b)| + |b|
  refine ((hint0.const_mul C0).add hint1).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : a < x)
  have hlo : Real.log (a + b) ≤ Real.log (x + b) := Real.log_le_log hab (by linarith)
  have hhi : Real.log (x + b) ≤ x + |b| := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x + b), le_abs_self b]
  have habs : |Real.log (x + b)| ≤ C0 + x := abs_le.mpr
    ⟨by dsimp only [C0]; linarith [neg_abs_le (Real.log (a + b)), abs_nonneg b],
      by dsimp only [C0]; linarith [abs_nonneg (Real.log (a + b))]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)).trans_eq (add_mul C0 x _)

/-- **Shifted logarithmic-exponential integral**: for `0 ≤ a`, `0 < a + b`, and `0 < c`,
`∫ x in Ioi a, log (x + b) * exp (-(c * x)) =
  (1 / c) * (log (a + b) * exp (-(c * a)) + exp (c * b) * E₁(c * (a + b)))`. -/
theorem integral_Ioi_log_add_mul_exp_neg {a b c : ℝ} (ha : 0 ≤ a) (hab : 0 < a + b)
    (hc : 0 < c) :
    ∫ x in Set.Ioi a, Real.log (x + b) * Real.exp (-(c * x)) =
      (1 / c) * (Real.log (a + b) * Real.exp (-(c * a)) +
        Real.exp (c * b) * Real.expIntegralE1 (c * (a + b))) := by
  let F : ℝ → ℝ := fun x ↦
    -(1 / c) * (Real.log (x + b) * Real.exp (-(c * x))) -
      (1 / c) * (Real.exp (c * b) * Real.expIntegralE1 (c * (x + b)))
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt F (Real.log (x + b) * Real.exp (-(c * x))) x := by
    intro x (hx : a ≤ x)
    have hxb : 0 < x + b := by linarith
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (t + b)) (1 / (x + b)) x :=
      ((hasDerivAt_id' x).add_const b).log hxb.ne'
    have hd1 := (hd_log.fun_mul (hasDerivAt_exp_neg_mul c x)).const_mul (-(1 / c))
    have hd2 := (hasDerivAt_neg_exp_mul_expIntegralE1 hc hxb).const_mul (1 / c)
    convert hd1.fun_add hd2 using 1
    · ext t; dsimp only [F]; ring
    · field_simp [hc.ne', hxb.ne']; ring
  have hlim_log : Tendsto (fun x : ℝ ↦ Real.log (x + b) * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun x : ℝ ↦ x * Real.exp (-(c * x)) + |b| * Real.exp (-(c * x)))
        atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_mul_atTop hc).add
        ((tendsto_exp_neg_mul_atTop hc).const_mul |b|)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop (1 - b)] with x hx
      exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 - b)] with x hx
      have hle : Real.log (x + b) ≤ x + |b| := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x + b), le_abs_self b]
      exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq (add_mul x |b| _)
  have hlim_E1 : Tendsto (fun x : ℝ ↦ Real.expIntegralE1 (c * (x + b))) atTop (𝓝 0) :=
    (tendsto_exp_mul_expIntegralE1_atTop (k := 0) (b := c * b) hc hc).congr fun x ↦ by
      simp [mul_add]
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (hlim_log.const_mul (-(1 / c))).sub
      ((hlim_E1.const_mul (Real.exp (c * b))).const_mul (1 / c))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_log_add_mul_exp_neg_Ioi ha hab hc) hlim]
  dsimp only [F]; ring

end ImproperIntegrals

section RSMAFirstIntegralPDF

/-- Cumulative distribution function `Pr{γS < z * (1 + γP), γP < θP}` on the first CR-RSMA
regime. -/
@[nolint defsWithUnderscore]
def rsmaJ1CDF (θP rS rP z : ℝ) : ℝ :=
  (jointSnrMeasure rS rP {p : ℝ × ℝ | p.1 < z * (1 + p.2) ∧ p.2 < θP}).toReal

/-- Definitional unfolding lemma for `rsmaJ1CDF`. -/
lemma rsmaJ1CDF_def (θP rS rP z : ℝ) :
    rsmaJ1CDF θP rS rP z =
      (jointSnrMeasure rS rP {p : ℝ × ℝ | p.1 < z * (1 + p.2) ∧ p.2 < θP}).toReal :=
  rsmaJ1CDF.eq_1 θP rS rP z

/-- For `z ≤ 0` and positive rates `0 < rS`, `0 < rP`, `rsmaJ1CDF θP rS rP z = 0`. -/
@[simp, grind =]
lemma rsmaJ1CDF_of_nonpos {θP rS rP z : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) (hz : z ≤ 0) :
    rsmaJ1CDF θP rS rP z = 0 := by
  rw [rsmaJ1CDF_def]
  have hzero : jointSnrMeasure rS rP {p : ℝ × ℝ | p.1 < z * (1 + p.2) ∧ p.2 < θP} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ae_pos_jointSnrMeasure hrS hrP))
    intro p hp hp_pos
    have h1 : z * (1 + p.2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz (by linarith [hp_pos.2])
    linarith [hp.1, hp_pos.1]
  rw [hzero, ENNReal.toReal_zero]

/-- Closed-form evaluation of `rsmaJ1CDF` for `0 < θP`, `0 < rS`, `0 < rP`, and `0 ≤ z`. -/
theorem rsmaJ1CDF_eq {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : 0 ≤ z) :
    rsmaJ1CDF θP rS rP z =
      (1 - Real.exp (-(rP * θP))) -
        (rP / (rP + rS * z)) * Real.exp (-(rS * z)) *
          (1 - Real.exp (-((rP + rS * z) * θP))) := by
  have _ : IsProbabilityMeasure (jointSnrMeasure rS rP) :=
    isProbabilityMeasure_jointSnrMeasure hrS hrP
  let E : Set (ℝ × ℝ) := {p | p.1 < z * (1 + p.2) ∧ p.2 < θP}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_fst
      (measurable_const.mul (measurable_const.add measurable_snd))).inter
      (measurableSet_lt measurable_snd measurable_const)
  rw [rsmaJ1CDF_def, ← mul_one (jointSnrMeasure rS rP E).toReal, ← smul_eq_mul,
    ← Measure.real_def, ← setIntegral_const, ← integral_indicator hE]
  rw [integral_jointSnrMeasure_eq_Ioi_yx hrS hrP
    (f := fun x y ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, y))
    ((integrable_const (1 : ℝ)).indicator hE), ← integral_indicator measurableSet_Ioi]
  have houter_eq : (Set.Ioi (0 : ℝ)).indicator
        (fun y ↦ ∫ x in Set.Ioi (0 : ℝ),
          E.indicator (fun _ ↦ (1 : ℝ)) (x, y) * jointSnrDensity rS rP x y) =
      (Set.Ioo (0 : ℝ) θP).indicator
        (fun y ↦ rP * Real.exp (-(rP * y)) -
          rP * Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * y))) := by
    ext y
    by_cases hy0 : 0 < y
    · by_cases hyθ : y < θP
      · have hym : y ∈ Set.Ioo (0 : ℝ) θP := ⟨hy0, hyθ⟩
        rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hym]
        have hzy : 0 ≤ z * (1 + y) := mul_nonneg hz (by linarith)
        have hinner_ind : ∫ x in Set.Ioi (0 : ℝ),
              E.indicator (fun _ ↦ (1 : ℝ)) (x, y) * jointSnrDensity rS rP x y =
            ∫ x in Set.Ioo (0 : ℝ) (z * (1 + y)), jointSnrDensity rS rP x y := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          congr 1; ext x
          simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioo, E, Set.mem_ofPred, hyθ,
            and_true]
          by_cases hx0 : 0 < x <;> by_cases hxz : x < z * (1 + y) <;> simp [hx0, hxz]
        rw [hinner_ind, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hzy]
        have hftc : ∫ x in (0 : ℝ)..(z * (1 + y)), jointSnrDensity rS rP x y =
            (-rP * Real.exp (-(rP * y)) * Real.exp (-(rS * (z * (1 + y))))) -
              (-rP * Real.exp (-(rP * y)) * Real.exp (-(rS * 0))) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ -rP * Real.exp (-(rP * y)) * Real.exp (-(rS * t)))
            (fun x _ ↦ ?_) (Continuous.intervalIntegrable
              (by simp_rw [jointSnrDensity_def]; fun_prop) _ _)
          refine ((hasDerivAt_exp_neg_mul rS x).const_mul
            (-rP * Real.exp (-(rP * y)))).congr_deriv ?_
          rw [jointSnrDensity_def]; ring
        rw [hftc, mul_zero, neg_zero, Real.exp_zero]
        have hexp_split : Real.exp (-(rP * y)) * Real.exp (-(rS * (z * (1 + y)))) =
            Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * y)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination -rP * hexp_split
      · have hynm : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hyθ h.2
        rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hynm]
        trans ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)
        · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          have hEnm : (x, y) ∉ E := fun h ↦ hyθ h.2
          rw [Set.indicator_of_notMem hEnm, zero_mul]
        · simp
    · have hynm : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hy0 h.1
      rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hynm]
  rw [houter_eq, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hθP.le]
  have hlam : 0 < rP + rS * z := by positivity
  let G : ℝ → ℝ := fun y ↦
    -Real.exp (-(rP * y)) +
      (rP / (rP + rS * z)) * Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * y))
  have hftc_y : ∫ y in (0 : ℝ)..θP,
        (rP * Real.exp (-(rP * y)) -
          rP * Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * y))) =
      G θP - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) 0 θP)
    have hd1 := (hasDerivAt_exp_neg_mul rP y).const_mul (-1)
    have hd2 := (hasDerivAt_exp_neg_mul (rP + rS * z) y).const_mul
      ((rP / (rP + rS * z)) * Real.exp (-(rS * z)))
    convert hd1.fun_add hd2 using 1
    · ext t; dsimp only [G]; ring
    · field_simp [hlam.ne']; ring
  rw [hftc_y]; dsimp only [G]; simp only [mul_zero, neg_zero, Real.exp_zero]; ring

/-- Exact derivative `Φ_z(z)` of `rsmaJ1CDF` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
def phiZExact (θP rS rP z : ℝ) : ℝ :=
  rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) -
    rP * rS * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) / (rP + rS * z) ^ 2 +
    rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) ^ 2 -
    rP * rS * (1 + θP) * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) / (rP + rS * z)

/-- Definitional unfolding lemma for `phiZExact`. -/
lemma phiZExact_def (θP rS rP z : ℝ) :
    phiZExact θP rS rP z =
      rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) -
        rP * rS * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) / (rP + rS * z) ^ 2 +
        rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) ^ 2 -
        rP * rS * (1 + θP) * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) /
          (rP + rS * z) :=
  phiZExact.eq_1 θP rS rP z

/-- Factored single-fraction representation of `phiZExact` whenever `rP + rS * z ≠ 0`. -/
theorem phiZExact_eq_factored {θP rS rP z : ℝ} (hden : rP + rS * z ≠ 0) :
    phiZExact θP rS rP z =
      rS * rP * Real.exp (-(rS * z)) *
        ((1 + (rP + rS * z) -
            (1 + (1 + θP) * (rP + rS * z)) * Real.exp (-((rP + rS * z) * θP))) /
          (rP + rS * z) ^ 2) := by
  rw [phiZExact_def]
  have hexp : Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) =
      Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * θP)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hterm2 : rP * rS * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) =
      rS * rP * Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * θP)) := by
    linear_combination rP * rS * hexp
  have hterm4 : rP * rS * (1 + θP) * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) =
      rS * rP * (1 + θP) * Real.exp (-(rS * z)) * Real.exp (-((rP + rS * z) * θP)) := by
    linear_combination rP * rS * (1 + θP) * hexp
  rw [hterm2, hterm4]; field_simp [hden]; ring

/-- Strict positivity `0 < phiZExact θP rS rP z` for all `0 < θP`, `0 < rS`, `0 < rP`, `0 ≤ z`. -/
theorem phiZExact_pos {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : 0 ≤ z) :
    0 < phiZExact θP rS rP z := by
  set lam : ℝ := rP + rS * z
  have hlam : 0 < lam := by positivity
  rw [phiZExact_eq_factored hlam.ne']
  set u : ℝ := lam * θP
  have hu : 0 < u := mul_pos hlam hθP
  have hnum_exp : 0 < (1 + lam) * Real.exp u - (1 + (1 + θP) * lam) := by
    have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h2 : (1 + lam) * Real.exp u - (1 + (1 + θP) * lam) =
        (1 + lam) * (Real.exp u - (u + 1)) + lam * u := by dsimp only [u]; ring
    rw [h2]; nlinarith [mul_pos hlam hu]
  have hnum : 0 < 1 + lam - (1 + (1 + θP) * lam) * Real.exp (-u) := by
    have hprod := mul_pos hnum_exp (Real.exp_pos (-u))
    have hexp_cancel : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have heq : ((1 + lam) * Real.exp u - (1 + (1 + θP) * lam)) * Real.exp (-u) =
        1 + lam - (1 + (1 + θP) * lam) * Real.exp (-u) := by
      linear_combination (1 + lam) * hexp_cancel
    rwa [heq] at hprod
  exact mul_pos (mul_pos (mul_pos hrS hrP) (Real.exp_pos _)) (div_pos hnum (pow_pos hlam 2))

/-- Integral representation of `phiZExact` as the marginal Jacobian integral
`∫ y in Ioo 0 θP, (1 + y) * jointSnrDensity rS rP (z * (1 + y)) y`. -/
theorem phiZExact_eq_integral_Ioo {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : 0 ≤ z) :
    phiZExact θP rS rP z =
      ∫ y in Set.Ioo (0 : ℝ) θP, (1 + y) * jointSnrDensity rS rP (z * (1 + y)) y := by
  set lam : ℝ := rP + rS * z
  have hlam : 0 < lam := by positivity
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hθP.le]
  let H : ℝ → ℝ := fun y ↦
    -(rS * rP * Real.exp (-(rS * z))) * (((1 + lam * (1 + y)) / lam ^ 2) * Real.exp (-(lam * y)))
  have hftc : ∫ y in (0 : ℝ)..θP, (1 + y) * jointSnrDensity rS rP (z * (1 + y)) y = H θP - H 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (by simp_rw [jointSnrDensity_def]; fun_prop) 0 θP)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + lam * (1 + t)) / lam ^ 2) (1 / lam) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + lam * (1 + t)) lam y := by
        simpa using (((hasDerivAt_id' y).const_add 1).const_mul lam).const_add 1
      exact (hlin.div_const (lam ^ 2)).congr_deriv (by field_simp [hlam.ne'])
    have hd := (hd1.fun_mul (hasDerivAt_exp_neg_mul lam y)).const_mul
      (-(rS * rP * Real.exp (-(rS * z))))
    refine hd.congr_deriv ?_
    rw [jointSnrDensity_def]
    have hexp : Real.exp (-(rS * z)) * Real.exp (-(lam * y)) =
        Real.exp (-(rS * (z * (1 + y)))) * Real.exp (-(rP * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [lam]; ring
    have hprod : -(rS * rP * Real.exp (-(rS * z))) *
          (1 / lam * Real.exp (-(lam * y)) +
            (1 + lam * (1 + y)) / lam ^ 2 * (-lam * Real.exp (-(lam * y)))) =
        (1 + y) * rS * rP * (Real.exp (-(rS * z)) * Real.exp (-(lam * y))) := by
      field_simp [hlam.ne']; ring
    rw [hprod, hexp]; ring
  rw [hftc, phiZExact_eq_factored hlam.ne']
  dsimp only [H, lam]; simp only [add_zero, mul_one, mul_zero, neg_zero, Real.exp_zero]; ring

/-- Verbatim printed expression for `Φ_z(z)`, preserving the swapped exponents
`exp (-(rS * θP)) * exp (-(rP * (1 + θP) * z))` in the second summand. -/
@[nolint defsWithUnderscore]
def phiZPaper (θP rS rP z : ℝ) : ℝ :=
  rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) -
    rP * rS * Real.exp (-(rS * θP)) * Real.exp (-(rP * (1 + θP) * z)) / (rP + rS * z) ^ 2 +
    rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) ^ 2 -
    rP * rS * (1 + θP) * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) / (rP + rS * z)

/-- Definitional unfolding lemma for `phiZPaper`. -/
lemma phiZPaper_def (θP rS rP z : ℝ) :
    phiZPaper θP rS rP z =
      rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) -
        rP * rS * Real.exp (-(rS * θP)) * Real.exp (-(rP * (1 + θP) * z)) / (rP + rS * z) ^ 2 +
        rS * rP * Real.exp (-(rS * z)) / (rP + rS * z) ^ 2 -
        rP * rS * (1 + θP) * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)) /
          (rP + rS * z) :=
  phiZPaper.eq_1 θP rS rP z

/-- When `rS = rP`, `phiZPaper` coincides with `phiZExact`. -/
lemma phiZPaper_eq_phiZExact_of_eq (θP rP z : ℝ) :
    phiZPaper θP rP rP z = phiZExact θP rP rP z := by
  rw [phiZPaper_def, phiZExact_def]

private lemma hasDerivAt_rsmaJ1CDF_closedForm {θP rS rP z : ℝ} (hden : rP + rS * z ≠ 0) :
    HasDerivAt
      (fun w : ℝ ↦ (1 - Real.exp (-(rP * θP))) -
        (rP / (rP + rS * w)) * Real.exp (-(rS * w)) * (1 - Real.exp (-((rP + rS * w) * θP))))
      (phiZExact θP rS rP z) z := by
  let g : ℝ → ℝ := fun w ↦
    (1 - Real.exp (-(rP * θP))) - rP * Real.exp (-(rS * w)) / (rP + rS * w) +
      rP * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * w)) / (rP + rS * w)
  have hg_eq : (fun w : ℝ ↦ (1 - Real.exp (-(rP * θP))) -
        (rP / (rP + rS * w)) * Real.exp (-(rS * w)) * (1 - Real.exp (-((rP + rS * w) * θP)))) =
      g := by
    ext w; dsimp only [g]
    have hexp : Real.exp (-(rS * w)) * Real.exp (-((rP + rS * w) * θP)) =
        Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * w)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (rP / (rP + rS * w)) * hexp
  rw [hg_eq]
  have hd_den : HasDerivAt (fun w : ℝ ↦ rP + rS * w) rS z := by
    simpa using ((hasDerivAt_id' z).const_mul rS).const_add rP
  have hd_num1 := (hasDerivAt_exp_neg_mul rS z).const_mul rP
  have hd_num2 := (hasDerivAt_exp_neg_mul (rS * (1 + θP)) z).const_mul
    (rP * Real.exp (-(rP * θP)))
  refine ((((hasDerivAt_const z (1 - Real.exp (-(rP * θP)))).fun_sub
    (hd_num1.fun_div hd_den hden)).fun_add (hd_num2.fun_div hd_den hden))).congr_deriv ?_
  rw [phiZExact_def]; field_simp [hden]; ring

/-- Right-hand derivative of `rsmaJ1CDF` within `[0, ∞)` at any `z ≥ 0`. -/
theorem hasDerivWithinAt_rsmaJ1CDF_Ici {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) (hz : 0 ≤ z) :
    HasDerivWithinAt (rsmaJ1CDF θP rS rP) (phiZExact θP rS rP z) (Set.Ici 0) z :=
  (hasDerivAt_rsmaJ1CDF_closedForm (by positivity : 0 < rP + rS * z).ne').hasDerivWithinAt.congr
    (fun _ (hw : 0 ≤ _) ↦ rsmaJ1CDF_eq hθP hrS hrP hw) (rsmaJ1CDF_eq hθP hrS hrP hz)

/-- **Differentiation of `rsmaJ1CDF`**: for `0 < θP`, `0 < rS`, `0 < rP`, and `0 < z`,
`d/dz Pr{γS < z (1 + γP), γP < θP} = phiZExact θP rS rP z`. -/
theorem hasDerivAt_rsmaJ1CDF {θP rS rP z : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hz : 0 < z) :
    HasDerivAt (rsmaJ1CDF θP rS rP) (phiZExact θP rS rP z) z := by
  refine (hasDerivAt_rsmaJ1CDF_closedForm
    (by positivity : 0 < rP + rS * z).ne').congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with w (hw : 0 < w)
  exact rsmaJ1CDF_eq hθP hrS hrP hw.le

private lemma continuousOn_mul_logb_phiZExact_Ici {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    (B θP : ℝ) :
    ContinuousOn (fun z : ℝ ↦ B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) (Set.Ici 0) := by
  have hlog : ContinuousOn (fun z : ℝ ↦ B * Real.logb 2 (1 + z)) (Set.Ici 0) := by
    rw [show (fun z : ℝ ↦ B * Real.logb 2 (1 + z)) =
      fun z : ℝ ↦ B * (Real.log (1 + z) / Real.log 2) by ext z; rw [Real.logb]]
    exact continuousOn_const.mul (((continuousOn_const.add continuousOn_id).log
      fun z (hz : 0 ≤ z) ↦ (by linarith : 1 + z ≠ 0)).div_const _)
  have hphi : ContinuousOn (phiZExact θP rS rP) (Set.Ici 0) := by
    rw [funext (phiZExact_def θP rS rP)]
    have hden : ∀ z ∈ Set.Ici (0 : ℝ), rP + rS * z ≠ 0 := fun z (hz : 0 ≤ z) ↦
      (by positivity : 0 < rP + rS * z).ne'
    have hden2 : ∀ z ∈ Set.Ici (0 : ℝ), (rP + rS * z) ^ 2 ≠ 0 := fun z hz ↦
      pow_ne_zero 2 (hden z hz)
    have hc_den : ContinuousOn (fun z : ℝ ↦ rP + rS * z) (Set.Ici 0) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hc1 : ContinuousOn (fun z : ℝ ↦ rS * rP * Real.exp (-(rS * z))) (Set.Ici 0) :=
      (by fun_prop : Continuous _).continuousOn
    have hc2 : ContinuousOn
        (fun z : ℝ ↦ rP * rS * Real.exp (-(rP * θP)) * Real.exp (-(rS * (1 + θP) * z)))
        (Set.Ici 0) := (by fun_prop : Continuous _).continuousOn
    have hc4 : ContinuousOn
        (fun z : ℝ ↦ rP * rS * (1 + θP) * Real.exp (-(rP * θP)) *
          Real.exp (-(rS * (1 + θP) * z))) (Set.Ici 0) := (by fun_prop : Continuous _).continuousOn
    exact (((hc1.div hc_den hden).sub (hc2.div (hc_den.pow 2) hden2)).add
      (hc1.div (hc_den.pow 2) hden2)).sub (hc4.div hc_den hden)
  exact hlog.mul hphi

/-- Exponentially weighted uniform bound on `B * log₂(1 + z) * phiZExact θP rS rP z` over
`z ∈ [0, ∞)` (`0 < B`, `0 < θP`, `0 < rS`, `0 < rP`). -/
theorem exp_mul_logb_phiZExact_le {B θP rS rP z : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) (hz : 0 ≤ z) :
    0 ≤ Real.exp (rS * z) * (B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) ∧
      Real.exp (rS * z) * (B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) ≤
        B * (1 + rP) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_nonneg : 0 ≤ B * Real.logb 2 (1 + z) :=
    mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
  have hphi_pos : 0 < phiZExact θP rS rP z := phiZExact_pos hθP hrS hrP hz
  refine ⟨mul_nonneg (Real.exp_nonneg _) (mul_nonneg hlogb_nonneg hphi_pos.le), ?_⟩
  set lam : ℝ := rP + rS * z
  have hlam : 0 < lam := by positivity
  have hphi_le : Real.exp (rS * z) * phiZExact θP rS rP z ≤ rS * rP * ((1 + lam) / lam ^ 2) := by
    rw [phiZExact_eq_factored hlam.ne']
    have hexp_cancel : Real.exp (rS * z) * Real.exp (-(rS * z)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod_eq : Real.exp (rS * z) * (rS * rP * Real.exp (-(rS * z)) *
          ((1 + lam - (1 + (1 + θP) * lam) * Real.exp (-(lam * θP))) / lam ^ 2)) =
        rS * rP * ((1 + lam - (1 + (1 + θP) * lam) * Real.exp (-(lam * θP))) / lam ^ 2) := by
      linear_combination
        rS * rP * ((1 + lam - (1 + (1 + θP) * lam) * Real.exp (-(lam * θP))) / lam ^ 2) *
          hexp_cancel
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg lam))
      (mul_nonneg hrS.le hrP.le)
    linarith [show 0 ≤ (1 + (1 + θP) * lam) * Real.exp (-(lam * θP)) by positivity]
  have hrat_le : rS * rP * z * (1 + lam) / lam ^ 2 ≤ 1 + rP := by
    rw [div_le_iff₀ (pow_pos hlam 2)]
    have hdiff : (1 + rP) * lam ^ 2 - rS * rP * z * (1 + lam) =
        rP ^ 2 + rP * (rS * z) + (rS * z) ^ 2 + rP ^ 2 * (rP + rS * z) := by
      dsimp only [lam]; ring
    nlinarith [sq_nonneg rP, sq_nonneg (rS * z), mul_nonneg hrP.le (mul_nonneg hrS.le hz),
      mul_nonneg (sq_nonneg rP) hlam.le]
  calc Real.exp (rS * z) * (B * Real.logb 2 (1 + z) * phiZExact θP rS rP z)
      = (B * Real.logb 2 (1 + z)) * (Real.exp (rS * z) * phiZExact θP rS rP z) := by ring
    _ ≤ ((B / Real.log 2) * z) * (rS * rP * ((1 + lam) / lam ^ 2)) :=
        mul_le_mul (mul_logb_one_add_le hB.le hz) hphi_le
          (mul_nonneg (Real.exp_nonneg _) hphi_pos.le)
          (mul_nonneg (div_nonneg hB.le hlog2.le) hz)
    _ = (B / Real.log 2) * (rS * rP * z * (1 + lam) / lam ^ 2) := by ring
    _ ≤ (B / Real.log 2) * (1 + rP) :=
        mul_le_mul_of_nonneg_left hrat_le (div_nonneg hB.le hlog2.le)
    _ = B * (1 + rP) / Real.log 2 := by ring

/-- Integrability of `z ↦ B * log₂(1 + z) * phiZExact θP rS rP z` on `(0, ∞)`. -/
theorem integrableOn_mul_logb_phiZExact_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    IntegrableOn (fun z : ℝ ↦ B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) (Set.Ioi 0) := by
  have hcont := continuousOn_mul_logb_phiZExact_Ici hrS hrP B θP
  refine ((integrableOn_exp_neg_mul_Ioi hrS 0).const_mul (B * (1 + rP) / Real.log 2)).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hbd := exp_mul_logb_phiZExact_le hB hθP hrS hrP hz.le
  have hnonneg : 0 ≤ B * Real.logb 2 (1 + z) * phiZExact θP rS rP z :=
    mul_nonneg (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith)))
      (phiZExact_pos hθP hrS hrP hz.le).le
  rw [Real.norm_of_nonneg hnonneg]
  have hmul := mul_le_mul_of_nonneg_right hbd.2 (Real.exp_nonneg (-(rS * z)))
  have hexp1 : Real.exp (rS * z) * Real.exp (-(rS * z)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel : Real.exp (rS * z) * (B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) *
      Real.exp (-(rS * z)) = B * Real.logb 2 (1 + z) * phiZExact θP rS rP z := by
    linear_combination (B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) * hexp1
  rwa [hcancel] at hmul

/-- **One-dimensional integral representation of `crRsmaJ1`**: for `0 < B`, `0 < θP`, `0 < rS`,
and `0 < rP`,
`crRsmaJ1 B θP rS rP = ∫ z in Ioi 0, B * log₂(1 + z) * phiZExact θP rS rP z`. -/
theorem crRsmaJ1_eq_integral_phiZExact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ1 B θP rS rP =
      ∫ z in Set.Ioi (0 : ℝ), B * Real.logb 2 (1 + z) * phiZExact θP rS rP z := by
  rw [crRsmaJ1_eq_Ioi_yx hB hrS hrP]
  let F : ℝ → ℝ → ℝ := fun y z ↦
    B * Real.logb 2 (1 + z) * ((1 + y) * jointSnrDensity rS rP (z * (1 + y)) y)
  have hsub : ∫ y in Set.Ioo (0 : ℝ) θP, ∫ x in Set.Ioi (0 : ℝ),
        B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y =
      ∫ y in Set.Ioo (0 : ℝ) θP, ∫ z in Set.Ioi (0 : ℝ), F y z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    rw [(Quadrature.integral_Ioi_comp_div (inv_pos.mpr hy1)
      (fun x ↦ B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y)).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp only [F]
    rw [div_inv_eq_mul, one_mul, div_inv_eq_mul, mul_div_cancel_right₀ z hy1.ne']
    ring
  rw [hsub]
  let μY : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) θP)
  let μZ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_prod : Integrable (Function.uncurry F) (μY.prod μZ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let C : ℝ := (B / Real.log 2) * (1 + θP) * rS * rP
    have hintY : Integrable (fun _ : ℝ ↦ C) μY :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hintZ : Integrable (fun z : ℝ ↦ z * Real.exp (-(rS * z))) μZ :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (by norm_num) hrS le_rfl)
        |>.congr_fun (fun z _ ↦ by
          dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]) measurableSet_Ioi
    have hmeasF : Measurable (Function.uncurry F) := by
      rw [show Function.uncurry F = fun p : ℝ × ℝ ↦
        B * (Real.log (1 + p.2) / Real.log 2) *
          ((1 + p.1) * (rS * rP * Real.exp (-(rS * (p.2 * (1 + p.1)))) *
            Real.exp (-(rP * p.1)))) by
        ext ⟨y, z⟩; simp only [Function.uncurry_apply_pair, F, Real.logb, jointSnrDensity_def]]
      fun_prop
    refine (hintY.mul_prod hintZ).mono' hmeasF.aestronglyMeasurable ?_
    have haeYZ : ∀ᵐ p : ℝ × ℝ ∂(μY.prod μZ),
        p.1 ∈ Set.Ioo (0 : ℝ) θP ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioi)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using ⟨hy, hz⟩
    filter_upwards [haeYZ] with ⟨y, z⟩ hp
    have hy0 : 0 < y := hp.1.1
    have hyθ : y < θP := hp.1.2
    have hz : 0 < z := hp.2
    dsimp only [Function.uncurry_apply_pair, F]
    have hnonneg : 0 ≤ B * Real.logb 2 (1 + z) *
        ((1 + y) * jointSnrDensity rS rP (z * (1 + y)) y) :=
      mul_nonneg (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith)))
        (mul_nonneg (by linarith) (jointSnrDensity_nonneg hrS hrP _ _))
    rw [Real.norm_of_nonneg hnonneg]
    have hdens_le : (1 + y) * jointSnrDensity rS rP (z * (1 + y)) y ≤
        (1 + θP) * (rS * rP * Real.exp (-(rS * z))) := by
      rw [jointSnrDensity_def]
      have hexp1 : Real.exp (-(rS * (z * (1 + y)))) ≤ Real.exp (-(rS * z)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos (mul_pos hrS hz) hy0])
      have hexp2 : Real.exp (-(rP * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hrP hy0])
      calc (1 + y) * (rS * rP * Real.exp (-(rS * (z * (1 + y)))) * Real.exp (-(rP * y)))
          ≤ (1 + θP) * (rS * rP * Real.exp (-(rS * z)) * 1) := by
            refine mul_le_mul (by linarith [hyθ] : 1 + y ≤ 1 + θP) ?_ (by positivity) (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hexp2
              (Real.exp_nonneg _) (by positivity)
        _ = (1 + θP) * (rS * rP * Real.exp (-(rS * z))) := by ring
    calc B * Real.logb 2 (1 + z) * ((1 + y) * jointSnrDensity rS rP (z * (1 + y)) y)
        ≤ ((B / Real.log 2) * z) * ((1 + θP) * (rS * rP * Real.exp (-(rS * z)))) :=
          mul_le_mul (mul_logb_one_add_le hB.le hz.le) hdens_le
            (mul_nonneg (by linarith) (jointSnrDensity_nonneg hrS hrP _ _))
            (mul_nonneg (div_nonneg hB.le hlog2.le) hz.le)
      _ = C * (z * Real.exp (-(rS * z))) := by dsimp only [C]; ring
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  dsimp only [F]; rw [integral_const_mul, ← phiZExact_eq_integral_Ioo hθP hrS hrP hz.le]

end RSMAFirstIntegralPDF

section RSMAThirdIntegral

/-- Exact closed form of the third CR-RSMA integral `C̄_{R,J3}`. -/
@[nolint defsWithUnderscore]
def crRsmaJ3Exact (B θP rS rP : ℝ) : ℝ :=
  (B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
    Real.exp (rP * θP + rS) * Real.expIntegralE1 (rS + rP * θP)

/-- Definitional unfolding lemma for `crRsmaJ3Exact`. -/
lemma crRsmaJ3Exact_def (B θP rS rP : ℝ) :
    crRsmaJ3Exact B θP rS rP =
      (B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
        Real.exp (rP * θP + rS) * Real.expIntegralE1 (rS + rP * θP) :=
  crRsmaJ3Exact.eq_1 B θP rS rP

/-- Simplified form of `crRsmaJ3Exact` cancelling `exp (-(rP * θP)) * exp (rP * θP + rS) = exp rS`.
-/
lemma crRsmaJ3Exact_eq_simplified (B θP rS rP : ℝ) :
    crRsmaJ3Exact B θP rS rP =
      (B * rS / (Real.log 2 * (rP * θP + rS))) * Real.exp rS *
        Real.expIntegralE1 (rS + rP * θP) := by
  rw [crRsmaJ3Exact_def]
  have hexp : Real.exp (-(rP * θP)) * Real.exp (rP * θP + rS) = Real.exp rS := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    (B * rS / (Real.log 2 * (rP * θP + rS))) * Real.expIntegralE1 (rS + rP * θP) * hexp

/-- Representation of `crRsmaJ3Exact` in terms of `Real.cauchyExpIntegral` (`Ei(-(rS + rP * θP))`)
for `0 < θP`, `0 < rS`, `0 < rP`. -/
lemma crRsmaJ3Exact_eq_cauchyExpIntegral {B θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    crRsmaJ3Exact B θP rS rP =
      -(B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
        Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) := by
  rw [crRsmaJ3Exact_def,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS + rP * θP)]
  ring

/-- Verbatim printed expression for `C̄_{R,J3}`, preserving the extra minus sign in
`exp (-(rP * θP) + rS)`. -/
@[nolint defsWithUnderscore]
def crRsmaJ3Paper (B θP rS rP : ℝ) : ℝ :=
  (-B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
    Real.exp (-(rP * θP) + rS) * Real.cauchyExpIntegral (-(rS + rP * θP))

/-- Definitional unfolding lemma for `crRsmaJ3Paper`. -/
lemma crRsmaJ3Paper_def (B θP rS rP : ℝ) :
    crRsmaJ3Paper B θP rS rP =
      (-B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
        Real.exp (-(rP * θP) + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) :=
  crRsmaJ3Paper.eq_1 B θP rS rP

/-- **Exact evaluation of `crRsmaJ3`**: for `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`,
`crRsmaJ3 B θP rS rP = crRsmaJ3Exact B θP rS rP`. -/
theorem crRsmaJ3_eq_exact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    crRsmaJ3 B θP rS rP = crRsmaJ3Exact B θP rS rP := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < rP * θP + rS := by positivity
  rw [crRsmaJ3_eq_Ioi hB hθP hrS hrP]
  have hinner : ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (θP * (1 + x)),
        B * Real.logb 2 (1 + x) * jointSnrDensity rS rP x y =
      (B * rS * Real.exp (-(rP * θP)) / Real.log 2) *
        ∫ x in Set.Ioi (0 : ℝ), Real.log (x + 1) * Real.exp (-((rP * θP + rS) * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have heq_y : (fun y : ℝ ↦ B * Real.logb 2 (1 + x) * jointSnrDensity rS rP x y) =
        fun y : ℝ ↦ (B * Real.logb 2 (1 + x) * rS * rP * Real.exp (-(rS * x))) *
          Real.exp (-(rP * y)) := by ext y; rw [jointSnrDensity_def]; ring
    rw [heq_y, integral_const_mul, integral_Ioi_exp_neg_mul hrP (θP * (1 + x)), Real.logb,
      show 1 + x = x + 1 by ring]
    have hexp : Real.exp (-(rS * x)) * Real.exp (-(rP * (θP * (x + 1)))) =
        Real.exp (-(rP * θP)) * Real.exp (-((rP * θP + rS) * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hprod : B * (Real.log (x + 1) / Real.log 2) * rS * rP * Real.exp (-(rS * x)) *
          (Real.exp (-(rP * (θP * (x + 1)))) / rP) =
        (B * rS / Real.log 2) * Real.log (x + 1) *
          (Real.exp (-(rS * x)) * Real.exp (-(rP * (θP * (x + 1))))) := by
      field_simp [hrP.ne', hlog2.ne']
    rw [hprod, hexp]; ring
  rw [hinner, integral_Ioi_log_add_mul_exp_neg (a := 0) (b := 1) (c := rP * θP + rS)
    le_rfl (by norm_num) hden]
  rw [zero_add, Real.log_one, zero_mul, zero_add, mul_one, crRsmaJ3Exact_def,
    show Real.expIntegralE1 (rP * θP + rS) = Real.expIntegralE1 (rS + rP * θP) by congr 1; ring]
  field_simp [hlog2.ne', hden.ne']

end RSMAThirdIntegral

section RSMASecondIntegralAndCancellation

/-- Exact auxiliary closed-form term `𝒞` in both the equal-rate (`rS = rP`) and distinct-rate
(`rS ≠ rP`) regimes. -/
@[nolint defsWithUnderscore]
def cItemExact (B θP rS rP : ℝ) : ℝ :=
  if rS = rP then
    -(B * rP * θP / Real.log 2) * Real.exp rP * Real.expIntegralE1 (rP * (θP + 1)) +
      B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP))
  else
    -(B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
      (Real.expIntegralE1 (rS + rP * θP) -
        Real.exp (θP * (rS - rP)) * Real.expIntegralE1 (rS + rS * θP))

/-- Definitional unfolding lemma for `cItemExact`. -/
lemma cItemExact_def (B θP rS rP : ℝ) :
    cItemExact B θP rS rP =
      if rS = rP then
        -(B * rP * θP / Real.log 2) * Real.exp rP * Real.expIntegralE1 (rP * (θP + 1)) +
          B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP))
      else
        -(B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
          (Real.expIntegralE1 (rS + rP * θP) -
            Real.exp (θP * (rS - rP)) * Real.expIntegralE1 (rS + rS * θP)) :=
  cItemExact.eq_1 B θP rS rP

/-- Equal-rate evaluation of `cItemExact` (`rS = rP`). -/
@[simp, grind =]
lemma cItemExact_of_eq (B θP rP : ℝ) :
    cItemExact B θP rP rP =
      -(B * rP * θP / Real.log 2) * Real.exp rP * Real.expIntegralE1 (rP * (θP + 1)) +
        B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP)) := by
  simp [cItemExact_def]

/-- Distinct-rate evaluation of `cItemExact` (`rS ≠ rP`). -/
@[simp, grind =]
lemma cItemExact_of_ne {rS rP : ℝ} (hne : rS ≠ rP) (B θP : ℝ) :
    cItemExact B θP rS rP =
      -(B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
        (Real.expIntegralE1 (rS + rP * θP) -
          Real.exp (θP * (rS - rP)) * Real.expIntegralE1 (rS + rS * θP)) := by
  simp [cItemExact_def, hne]

/-- Representation of `cItemExact` in terms of `Real.cauchyExpIntegral` (`Ei(-·)`) for `0 < θP`,
`0 < rS`, `0 < rP`. -/
lemma cItemExact_eq_cauchyExpIntegral {B θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    cItemExact B θP rS rP =
      if rS = rP then
        (B * rP * θP / Real.log 2) * Real.exp rP *
            Real.cauchyExpIntegral (-(rP * (θP + 1))) +
          B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP))
      else
        (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
          (Real.cauchyExpIntegral (-(rS + rP * θP)) -
            Real.exp (θP * (rS - rP)) * Real.cauchyExpIntegral (-(rS + rS * θP))) := by
  rw [cItemExact_def]
  split_ifs with heq
  · rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rP * (θP + 1))]; ring
  · rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS + rP * θP),
      Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS + rS * θP)]; ring

/-- Exact closed form of the second CR-RSMA integral `C̄_{R,J2}`. -/
@[nolint defsWithUnderscore]
def crRsmaJ2Exact (B θP rS rP : ℝ) : ℝ :=
  -(B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
      Real.exp (rP * θP + rS) * Real.expIntegralE1 (rS + rP * θP) +
    B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
    cItemExact B θP rS rP

/-- Definitional unfolding lemma for `crRsmaJ2Exact`. -/
lemma crRsmaJ2Exact_def (B θP rS rP : ℝ) :
    crRsmaJ2Exact B θP rS rP =
      -(B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
          Real.exp (rP * θP + rS) * Real.expIntegralE1 (rS + rP * θP) +
        B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP :=
  crRsmaJ2Exact.eq_1 B θP rS rP

/-- Representation of `crRsmaJ2Exact` in terms of `Real.cauchyExpIntegral` (`Ei(-·)`) for
`0 < θP`, `0 < rS`, `0 < rP`. -/
lemma crRsmaJ2Exact_eq_cauchyExpIntegral {B θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    crRsmaJ2Exact B θP rS rP =
      (B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
          Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) -
        B * Real.exp (θP * (rS - rP) + rS) *
          Real.cauchyExpIntegral (-(rS * (θP + 1))) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [crRsmaJ2Exact_def,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS + rP * θP),
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < rS * (θP + 1))]; ring

/-- Verbatim printed expression for the auxiliary term `𝒞`. -/
@[nolint defsWithUnderscore]
def cItemPaper (B θP rS rP : ℝ) : ℝ :=
  if rS = rP then
    (B * rS * θP / Real.log 2 +
        rS * θP * (rP * θP + 1) / (Real.log 2 * (1 + θP) * rP)) *
      Real.exp rP * Real.cauchyExpIntegral (-(rP * (θP + 1))) +
      B * rP * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP) * rP)
  else
    (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
      (Real.cauchyExpIntegral (-(rS + rP * θP)) -
        Real.exp (θP * (rP - rS)) * Real.cauchyExpIntegral (-(rS + rS * θP)))

/-- Definitional unfolding lemma for `cItemPaper`. -/
lemma cItemPaper_def (B θP rS rP : ℝ) :
    cItemPaper B θP rS rP =
      if rS = rP then
        (B * rS * θP / Real.log 2 +
            rS * θP * (rP * θP + 1) / (Real.log 2 * (1 + θP) * rP)) *
          Real.exp rP * Real.cauchyExpIntegral (-(rP * (θP + 1))) +
          B * rP * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP) * rP)
      else
        (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
          (Real.cauchyExpIntegral (-(rS + rP * θP)) -
            Real.exp (θP * (rP - rS)) * Real.cauchyExpIntegral (-(rS + rS * θP))) :=
  cItemPaper.eq_1 B θP rS rP

/-- Equal-rate evaluation of `cItemPaper` (`rS = rP`). -/
@[simp, grind =]
lemma cItemPaper_of_eq (B θP rP : ℝ) :
    cItemPaper B θP rP rP =
      (B * rP * θP / Real.log 2 +
          rP * θP * (rP * θP + 1) / (Real.log 2 * (1 + θP) * rP)) *
        Real.exp rP * Real.cauchyExpIntegral (-(rP * (θP + 1))) +
        B * rP * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP) * rP) := by
  simp [cItemPaper_def]

/-- Distinct-rate evaluation of `cItemPaper` (`rS ≠ rP`). -/
@[simp, grind =]
lemma cItemPaper_of_ne {rS rP : ℝ} (hne : rS ≠ rP) (B θP : ℝ) :
    cItemPaper B θP rS rP =
      (B * rS * Real.exp rS / ((rP - rS) * Real.log 2)) *
        (Real.cauchyExpIntegral (-(rS + rP * θP)) -
          Real.exp (θP * (rP - rS)) * Real.cauchyExpIntegral (-(rS + rS * θP))) := by
  simp [cItemPaper_def, hne]

/-- Verbatim printed expression for `C̄_{R,J2}`, preserving `exp (rP * θP)` in the first summand
and `cItemPaper`. -/
@[nolint defsWithUnderscore]
def crRsmaJ2Paper (B θP rS rP : ℝ) : ℝ :=
  (B * rS * Real.exp (rP * θP) / (Real.log 2 * (rP * θP + rS))) *
      Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) -
    B * Real.exp (θP * (rS - rP) + rS) *
      Real.cauchyExpIntegral (-(rS * (θP + 1))) / Real.log 2 +
    cItemPaper B θP rS rP

/-- Definitional unfolding lemma for `crRsmaJ2Paper`. -/
lemma crRsmaJ2Paper_def (B θP rS rP : ℝ) :
    crRsmaJ2Paper B θP rS rP =
      (B * rS * Real.exp (rP * θP) / (Real.log 2 * (rP * θP + rS))) *
          Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) -
        B * Real.exp (θP * (rS - rP) + rS) *
          Real.cauchyExpIntegral (-(rS * (θP + 1))) / Real.log 2 +
        cItemPaper B θP rS rP :=
  crRsmaJ2Paper.eq_1 B θP rS rP

private lemma hasDerivAt_expIntegralE1_mul {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (α * t)) (-Real.exp (-(α * y)) / y) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α y := by simpa using (hasDerivAt_id' y).const_mul α
  exact ((Real.hasDerivAt_expIntegralE1 (mul_pos hα hy)).comp y hlin).congr_deriv
    (by field_simp [hα.ne', hy.ne'])

private lemma crRsmaJ2_inner_integral {B θP rS rP y : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hy : θP < y) :
    ∫ x in Set.Ioi (y / θP - 1),
        B * Real.logb 2 ((1 + x + y) / (1 + θP)) * jointSnrDensity rS rP x y =
      (B * rP * Real.exp rS / Real.log 2) *
        (Real.log (y / θP) * Real.exp (-((rP + rS / θP) * y)) +
          Real.exp ((rS - rP) * y) * Real.expIntegralE1 (rS * (1 + θP) / θP * y)) := by
  set a : ℝ := y / θP - 1
  set b : ℝ := 1 + y
  have ha_pos : 0 < a := sub_pos.mpr ((one_lt_div hθP).mpr hy)
  have hab_eq : a + b = y * (1 + θP) / θP := by dsimp only [a, b]; field_simp [hθP.ne']; ring
  have hab_pos : 0 < a + b := by dsimp only [b]; linarith [hθP.trans hy, ha_pos]
  have h1θ : 0 < 1 + θP := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcongr : ∫ x in Set.Ioi a,
        B * Real.logb 2 ((1 + x + y) / (1 + θP)) * jointSnrDensity rS rP x y =
      (B * rS * rP * Real.exp (-(rP * y)) / Real.log 2) *
        ∫ x in Set.Ioi a,
          (Real.log (x + b) * Real.exp (-(rS * x)) -
            Real.log (1 + θP) * Real.exp (-(rS * x))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) ↦ ?_
    have hxb_pos : 0 < x + b := hab_pos.trans (by linarith)
    rw [show 1 + x + y = x + b by dsimp only [b]; ring, Real.logb,
      Real.log_div hxb_pos.ne' h1θ.ne', jointSnrDensity_def]
    field_simp [hlog2.ne']
  rw [hcongr, integral_sub (integrableOn_log_add_mul_exp_neg_Ioi ha_pos.le hab_pos hrS)
    ((integrableOn_exp_neg_mul_Ioi hrS a).const_mul (Real.log (1 + θP))),
    integral_const_mul, integral_Ioi_log_add_mul_exp_neg ha_pos.le hab_pos hrS,
    integral_Ioi_exp_neg_mul hrS a]
  have hlog_sub : Real.log (a + b) - Real.log (1 + θP) = Real.log (y / θP) := by
    rw [← Real.log_div hab_pos.ne' h1θ.ne', hab_eq]; congr 1; field_simp [hθP.ne', h1θ.ne']
  have hexp1 : Real.exp (-(rP * y)) * Real.exp (-(rS * a)) =
      Real.exp rS * Real.exp (-((rP + rS / θP) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [a]; ring
  have hexp2 : Real.exp (-(rP * y)) * Real.exp (rS * b) =
      Real.exp rS * Real.exp ((rS - rP) * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [b]; ring
  rw [show rS * (a + b) = rS * (1 + θP) / θP * y by rw [hab_eq]; ring]
  calc (B * rS * rP * Real.exp (-(rP * y)) / Real.log 2) *
        ((1 / rS) * (Real.log (a + b) * Real.exp (-(rS * a)) +
          Real.exp (rS * b) * Real.expIntegralE1 (rS * (1 + θP) / θP * y)) -
          Real.log (1 + θP) * (Real.exp (-(rS * a)) / rS))
      = (B * rP / Real.log 2) * (rS * (1 / rS)) *
          ((Real.log (a + b) - Real.log (1 + θP)) *
            (Real.exp (-(rP * y)) * Real.exp (-(rS * a))) +
            (Real.exp (-(rP * y)) * Real.exp (rS * b)) *
              Real.expIntegralE1 (rS * (1 + θP) / θP * y)) := by ring
    _ = (B * rP * Real.exp rS / Real.log 2) *
          (Real.log (y / θP) * Real.exp (-((rP + rS / θP) * y)) +
            Real.exp ((rS - rP) * y) * Real.expIntegralE1 (rS * (1 + θP) / θP * y)) := by
        rw [mul_one_div_cancel hrS.ne', mul_one, hlog_sub, hexp1, hexp2]; ring

private lemma crRsmaJ2_outer_term1 {θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) :
    IntegrableOn (fun y : ℝ ↦ Real.log (y / θP) * Real.exp (-((rP + rS / θP) * y)))
        (Set.Ioi θP) ∧
      ∫ y in Set.Ioi θP, Real.log (y / θP) * Real.exp (-((rP + rS / θP) * y)) =
        (θP / (rP * θP + rS)) * Real.expIntegralE1 (rS + rP * θP) := by
  set β : ℝ := rP + rS / θP
  have hβ : 0 < β := by positivity
  have hint_log := integrableOn_log_add_mul_exp_neg_Ioi (a := θP) (b := 0) (c := β)
    hθP.le (by linarith) hβ
  have hint_const := (integrableOn_exp_neg_mul_Ioi hβ θP).const_mul (Real.log θP)
  have hcongr_fun : ∀ y ∈ Set.Ioi θP,
      Real.log (y + 0) * Real.exp (-(β * y)) - Real.log θP * Real.exp (-(β * y)) =
        Real.log (y / θP) * Real.exp (-(β * y)) := fun y (hy : θP < y) ↦ by
    rw [add_zero, Real.log_div (hθP.trans hy).ne' hθP.ne']; ring
  refine ⟨(hint_log.sub hint_const).congr_fun hcongr_fun measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_fun, integral_sub hint_log hint_const,
    integral_Ioi_log_add_mul_exp_neg hθP.le (by linarith) hβ, integral_const_mul,
    integral_Ioi_exp_neg_mul hβ θP, add_zero, mul_zero, Real.exp_zero, one_mul,
    show β * θP = rS + rP * θP by dsimp only [β]; field_simp [hθP.ne']; ring]
  have h1β : 1 / β = θP / (rP * θP + rS) := by
    dsimp only [β]; field_simp [hθP.ne', (by positivity : 0 < rP * θP + rS).ne']
  have hdiv : Real.exp (-(rS + rP * θP)) / β = (1 / β) * Real.exp (-(rS + rP * θP)) := by ring
  rw [hdiv, h1β]; ring

private lemma crRsmaJ2_outer_term2_eq {θP rP : ℝ} (hθP : 0 < θP) (hrP : 0 < rP) :
    IntegrableOn (fun y : ℝ ↦ Real.exp ((rP - rP) * y) *
        Real.expIntegralE1 (rP * (1 + θP) / θP * y)) (Set.Ioi θP) ∧
      ∫ y in Set.Ioi θP,
          Real.exp ((rP - rP) * y) * Real.expIntegralE1 (rP * (1 + θP) / θP * y) =
        (θP / (rP * (1 + θP))) * Real.exp (-(rP * (1 + θP))) -
          θP * Real.expIntegralE1 (rP * (1 + θP)) := by
  set α : ℝ := rP * (1 + θP) / θP
  have hα : 0 < α := by positivity
  let G2 : ℝ → ℝ := fun y ↦ y * Real.expIntegralE1 (α * y) - (1 / α) * Real.exp (-(α * y))
  have hderiv : ∀ y ∈ Set.Ici θP,
      HasDerivAt G2 (Real.exp ((rP - rP) * y) * Real.expIntegralE1 (α * y)) y := by
    intro y (hy : θP ≤ y)
    have hy_pos : 0 < y := hθP.trans_le hy
    refine (((hasDerivAt_id' y).fun_mul (hasDerivAt_expIntegralE1_mul hα hy_pos)).fun_sub
      ((hasDerivAt_exp_neg_mul α y).const_mul (1 / α))).congr_deriv ?_
    rw [sub_self, zero_mul, Real.exp_zero, one_mul]; field_simp [hα.ne', hy_pos.ne']; ring
  have hnonneg : ∀ y ∈ Set.Ioi θP,
      0 ≤ Real.exp ((rP - rP) * y) * Real.expIntegralE1 (α * y) := fun y (hy : θP < y) ↦
    mul_nonneg (Real.exp_nonneg _) (Real.expIntegralE1_pos (mul_pos hα (hθP.trans hy))).le
  have hlim1 : Tendsto (fun y : ℝ ↦ y * Real.expIntegralE1 (α * y)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun y : ℝ ↦ (1 / α) * Real.exp (-(α * y))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hα).const_mul (1 / α)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact mul_nonneg hy.le (Real.expIntegralE1_pos (mul_pos hα hy)).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div (mul_pos hα hy))
        hy.le).trans_eq (by field_simp [hα.ne', hy.ne'])
  have hlim2 : Tendsto (fun y : ℝ ↦ (1 / α) * Real.exp (-(α * y))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hα).const_mul (1 / α)
  have hlim : Tendsto G2 atTop (𝓝 0) := by simpa [G2] using hlim1.sub hlim2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
  dsimp only [G2]
  rw [show α * θP = rP * (1 + θP) by dsimp only [α]; field_simp [hθP.ne'],
    show 1 / α = θP / (rP * (1 + θP)) by
      dsimp only [α]; field_simp [hθP.ne', hrP.ne', (by linarith : 0 < 1 + θP).ne']]
  ring

private lemma crRsmaJ2_outer_term2_ne {θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hne : rS ≠ rP) :
    IntegrableOn (fun y : ℝ ↦ Real.exp ((rS - rP) * y) *
        Real.expIntegralE1 (rS * (1 + θP) / θP * y)) (Set.Ioi θP) ∧
      ∫ y in Set.Ioi θP,
          Real.exp ((rS - rP) * y) * Real.expIntegralE1 (rS * (1 + θP) / θP * y) =
        (1 / (rS - rP)) *
          (Real.expIntegralE1 (rS + rP * θP) -
            Real.exp ((rS - rP) * θP) * Real.expIntegralE1 (rS * (1 + θP))) := by
  set α : ℝ := rS * (1 + θP) / θP
  set β : ℝ := (rS + rP * θP) / θP
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hsub_ne : rS - rP ≠ 0 := sub_ne_zero.mpr hne
  have hα_sub : α - (rS - rP) = β := by dsimp only [α, β]; field_simp [hθP.ne']; ring
  let G2 : ℝ → ℝ := fun y ↦
    (1 / (rS - rP)) *
      (Real.exp ((rS - rP) * y) * Real.expIntegralE1 (α * y) - Real.expIntegralE1 (β * y))
  have hderiv : ∀ y ∈ Set.Ici θP,
      HasDerivAt G2 (Real.exp ((rS - rP) * y) * Real.expIntegralE1 (α * y)) y := by
    intro y (hy : θP ≤ y)
    have hy_pos : 0 < y := hθP.trans_le hy
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp ((rS - rP) * t))
        ((rS - rP) * Real.exp ((rS - rP) * y)) y :=
      (((hasDerivAt_id' y).const_mul (rS - rP)).exp).congr_deriv (by ring)
    refine (((hd_exp.fun_mul (hasDerivAt_expIntegralE1_mul hα hy_pos)).fun_sub
      (hasDerivAt_expIntegralE1_mul hβ hy_pos)).const_mul (1 / (rS - rP))).congr_deriv ?_
    have hexp_β : Real.exp ((rS - rP) * y) * Real.exp (-(α * y)) = Real.exp (-(β * y)) := by
      rw [← Real.exp_add]; congr 1; linear_combination -y * hα_sub
    have hmul_cancel : Real.exp ((rS - rP) * y) * (-Real.exp (-(α * y)) / y) -
        -Real.exp (-(β * y)) / y = 0 := by
      calc Real.exp ((rS - rP) * y) * (-Real.exp (-(α * y)) / y) - -Real.exp (-(β * y)) / y
          = -(Real.exp ((rS - rP) * y) * Real.exp (-(α * y))) / y +
              Real.exp (-(β * y)) / y := by ring
        _ = 0 := by rw [hexp_β]; ring
    rw [add_sub_assoc, hmul_cancel, add_zero]; field_simp [hsub_ne]
  have hnonneg : ∀ y ∈ Set.Ioi θP,
      0 ≤ Real.exp ((rS - rP) * y) * Real.expIntegralE1 (α * y) := fun y (hy : θP < y) ↦
    mul_nonneg (Real.exp_nonneg _) (Real.expIntegralE1_pos (mul_pos hα (hθP.trans hy))).le
  have hlim1 : Tendsto (fun y : ℝ ↦ Real.exp ((rS - rP) * y) * Real.expIntegralE1 (α * y))
      atTop (𝓝 0) := by
    simpa using tendsto_exp_mul_expIntegralE1_atTop (k := rS - rP) (b := 0) hα (by linarith)
  have hlim2 : Tendsto (fun y : ℝ ↦ Real.expIntegralE1 (β * y)) atTop (𝓝 0) := by
    simpa using tendsto_exp_mul_expIntegralE1_atTop (k := 0) (b := 0) hβ hβ
  have hlim : Tendsto G2 atTop (𝓝 0) := by
    simpa [G2] using (hlim1.sub hlim2).const_mul (1 / (rS - rP))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
  dsimp only [G2]
  rw [show α * θP = rS * (1 + θP) by dsimp only [α]; field_simp [hθP.ne'],
    show β * θP = rS + rP * θP by dsimp only [β]; field_simp [hθP.ne']]
  ring

/-- **Exact evaluation of `crRsmaJ2` (`eq. (18)`)**: for `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`,
`crRsmaJ2 B θP rS rP = crRsmaJ2Exact B θP rS rP`. -/
theorem crRsmaJ2_eq_exact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    crRsmaJ2 B θP rS rP = crRsmaJ2Exact B θP rS rP := by
  rw [crRsmaJ2_eq_Ioi_yx hB hθP hrS hrP]
  have hcongr : ∫ y in Set.Ioi θP, ∫ x in Set.Ioi (y / θP - 1),
        B * Real.logb 2 ((1 + x + y) / (1 + θP)) * jointSnrDensity rS rP x y =
      (B * rP * Real.exp rS / Real.log 2) *
        ∫ y in Set.Ioi θP,
          (Real.log (y / θP) * Real.exp (-((rP + rS / θP) * y)) +
            Real.exp ((rS - rP) * y) * Real.expIntegralE1 (rS * (1 + θP) / θP * y)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y (hy : θP < y) ↦
      crRsmaJ2_inner_integral hθP hrS hy
  rw [hcongr]
  have h1 := crRsmaJ2_outer_term1 hθP hrS hrP
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hden_ne : rP * θP + rS ≠ 0 := (by positivity : 0 < rP * θP + rS).ne'
  have h1θ_ne : 1 + θP ≠ 0 := (by linarith : 0 < 1 + θP).ne'
  rcases eq_or_ne rS rP with rfl | hne
  · have h2 := crRsmaJ2_outer_term2_eq hθP hrS
    rw [integral_add h1.1 h2.1, h1.2, h2.2, crRsmaJ2Exact_def, cItemExact_of_eq]
    rw [show θP * (rS - rS) + rS = rS by ring,
      show rS + rS * θP = rS * (1 + θP) by ring,
      show rS * (θP + 1) = rS * (1 + θP) by ring,
      show rS * θP + rS = rS * (1 + θP) by ring]
    have hexp_J3 : Real.exp (-(rS * θP)) * Real.exp (rS * (1 + θP)) = Real.exp rS := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_diff : Real.exp rS * Real.exp (-(rS * (1 + θP))) = Real.exp (-(rS * θP)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlhs : B * rS * Real.exp rS / Real.log 2 *
          (θP / (rS * (1 + θP)) * Real.expIntegralE1 (rS * (1 + θP)) +
            (θP / (rS * (1 + θP)) * Real.exp (-(rS * (1 + θP))) -
              θP * Real.expIntegralE1 (rS * (1 + θP)))) =
        B * rS / Real.log 2 * (θP / (rS * (1 + θP))) *
            (Real.exp rS * Real.exp (-(rS * (1 + θP)))) +
          (B * rS / Real.log 2 * (θP / (rS * (1 + θP)) - θP)) * Real.exp rS *
            Real.expIntegralE1 (rS * (1 + θP)) := by ring
    have hrhs1 : -(B * rS * Real.exp (-(rS * θP)) / (Real.log 2 * (rS * (1 + θP)))) *
          Real.exp (rS * (1 + θP)) * Real.expIntegralE1 (rS * (1 + θP)) =
        -(B * rS / (Real.log 2 * (rS * (1 + θP)))) *
          (Real.exp (-(rS * θP)) * Real.exp (rS * (1 + θP))) *
          Real.expIntegralE1 (rS * (1 + θP)) := by ring
    rw [hlhs, hexp_diff, hrhs1, hexp_J3]
    field_simp [hlog2_ne, hrS.ne', h1θ_ne]; ring
  · have h2 := crRsmaJ2_outer_term2_ne hθP hrS hrP hne
    have hsub1 : rS - rP ≠ 0 := sub_ne_zero.mpr hne
    have hsub2 : rP - rS ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [integral_add h1.1 h2.1, h1.2, h2.2, crRsmaJ2Exact_def, cItemExact_of_ne hne]
    have hexp_J3 : Real.exp (-(rP * θP)) * Real.exp (rP * θP + rS) = Real.exp rS := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_mid : Real.exp (θP * (rS - rP) + rS) =
        Real.exp rS * Real.exp (θP * (rS - rP)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp_mid, show (rS - rP) * θP = θP * (rS - rP) by ring,
      show rS * (θP + 1) = rS * (1 + θP) by ring,
      show rS + rS * θP = rS * (1 + θP) by ring]
    have hrhs1 : -(B * rS * Real.exp (-(rP * θP)) / (Real.log 2 * (rP * θP + rS))) *
          Real.exp (rP * θP + rS) * Real.expIntegralE1 (rS + rP * θP) =
        -(B * rS / (Real.log 2 * (rP * θP + rS))) *
          (Real.exp (-(rP * θP)) * Real.exp (rP * θP + rS)) *
          Real.expIntegralE1 (rS + rP * θP) := by ring
    rw [hrhs1, hexp_J3]; field_simp [hlog2_ne, hden_ne, hsub1, hsub2]; ring

/-- Algebraic cancellation of the `E₁(rS + rP * θP)` boundary term in
`crRsmaJ2Exact + crRsmaJ3Exact`. -/
lemma crRsmaJ2Exact_add_crRsmaJ3Exact (B θP rS rP : ℝ) :
    crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP =
      B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [crRsmaJ2Exact_def, crRsmaJ3Exact_def]; ring

/-- **Simplified sum `crRsmaJ2 + crRsmaJ3`**: for `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`, the
`(rP * θP + rS)⁻¹` boundary terms of `crRsmaJ2` and `crRsmaJ3` cancel identically. -/
theorem crRsmaJ2_add_crRsmaJ3_eq {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    crRsmaJ2 B θP rS rP + crRsmaJ3 B θP rS rP =
      B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [crRsmaJ2_eq_exact hB hθP hrS hrP, crRsmaJ3_eq_exact hB hθP hrS hrP,
    crRsmaJ2Exact_add_crRsmaJ3Exact]

/-- Fully simplified piecewise closed form of `crRsmaJ2 + crRsmaJ3` in both `rS = rP` and
`rS ≠ rP` regimes. -/
theorem crRsmaJ2_add_crRsmaJ3_eq_piecewise {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ2 B θP rS rP + crRsmaJ3 B θP rS rP =
      if rS = rP then
        B * θP * Real.exp (-(rP * θP)) / (Real.log 2 * (1 + θP)) +
          (B * (1 - rP * θP) / Real.log 2) * Real.exp rP * Real.expIntegralE1 (rP * (1 + θP))
      else
        (B / Real.log 2) * Real.exp rS *
          (-(rS / (rP - rS)) * Real.expIntegralE1 (rS + rP * θP) +
            (rP / (rP - rS)) * Real.exp (θP * (rS - rP)) *
              Real.expIntegralE1 (rS * (1 + θP))) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [crRsmaJ2_add_crRsmaJ3_eq hB hθP hrS hrP]
  split_ifs with heq
  · subst heq
    rw [cItemExact_of_eq, show θP * (rS - rS) + rS = rS by ring,
      show rS * (θP + 1) = rS * (1 + θP) by ring]; ring
  · have hsub2 : rP - rS ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    rw [cItemExact_of_ne heq,
      show Real.exp (θP * (rS - rP) + rS) = Real.exp rS * Real.exp (θP * (rS - rP)) by
        rw [← Real.exp_add]; congr 1; ring,
      show rS * (θP + 1) = rS * (1 + θP) by ring,
      show rS + rS * θP = rS * (1 + θP) by ring]
    field_simp [hlog2_ne, hsub2]; ring

end RSMASecondIntegralAndCancellation

section Theorem1QuadratureConvergence

/-- **Exact integral-plus-closed-form identity for `ergodicRateRSMA`**: for `0 < B`, `0 < θP`,
`0 < rS`, and `0 < rP`, `ergodicRateRSMA` equals the 1D `phiZExact` integral plus
`crRsmaJ2Exact + crRsmaJ3Exact`. -/
theorem ergodicRateRSMA_eq_integral_add_exact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateRSMA B θP rS rP =
      (∫ z in Set.Ioi (0 : ℝ), B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) +
        crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP := by
  rw [ergodicRateRSMA_eq_add hB hθP hrS hrP, crRsmaJ1_eq_integral_phiZExact hB hθP hrS hrP,
    crRsmaJ2_eq_exact hB hθP hrS hrP, crRsmaJ3_eq_exact hB hθP hrS hrP]

/-- **Simplified exact identity for `ergodicRateRSMA`** after cancelling the
`crRsmaJ2`/`crRsmaJ3` boundary term. -/
theorem ergodicRateRSMA_eq_integral_add_cItemExact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateRSMA B θP rS rP =
      (∫ z in Set.Ioi (0 : ℝ), B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) +
        B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [ergodicRateRSMA_eq_integral_add_exact hB hθP hrS hrP, add_assoc,
    crRsmaJ2Exact_add_crRsmaJ3Exact, ← add_assoc]

/-- Standard `n`-point exponentially scaled Gauss–Laguerre quadrature approximation to
`crRsmaJ1`. -/
@[nolint defsWithUnderscore]
def crRsmaJ1Quad (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
    (fun z ↦ B * Real.logb 2 (1 + z) * phiZExact θP rS rP z)

/-- Definitional unfolding lemma for `crRsmaJ1Quad`. -/
lemma crRsmaJ1Quad_def (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaJ1Quad n B θP rS rP =
      Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
        (fun z ↦ B * Real.logb 2 (1 + z) * phiZExact θP rS rP z) :=
  crRsmaJ1Quad.eq_1 n B θP rS rP

/-- Zero-node evaluation `crRsmaJ1Quad 0 B θP rS rP = 0`. -/
@[simp, grind =]
lemma crRsmaJ1Quad_zero (B θP rS rP : ℝ) : crRsmaJ1Quad 0 B θP rS rP = 0 := by
  simp [crRsmaJ1Quad_def, Quadrature.gaussLaguerreExpQuad_def]

/-- Explicit finite-sum expansion of `crRsmaJ1Quad`
(`∑ i, 𝒜_i * B * log₂(1 + μ_i) * Φ_z(μ_i)`). -/
theorem crRsmaJ1Quad_eq_sum (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaJ1Quad n B θP rS rP =
      ∑ i : Fin n,
        Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
          B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
          phiZExact θP rS rP (Quadrature.gaussLaguerreNode 0 n i) := by
  rw [crRsmaJ1Quad_def, Quadrature.gaussLaguerreExpQuad_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit Abramowitz & Stegun (`25.4.45`) finite-sum expansion of `crRsmaJ1Quad` (`eq. (11)`),
expressing the Gauss–Laguerre weight via `(n + 1) * L_{n+1}(μ_i)`. -/
theorem crRsmaJ1Quad_eq_abramowitz_sum (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaJ1Quad n B θP rS rP =
      ∑ i : Fin n,
        (Quadrature.gaussLaguerreNode 0 n i /
            (((n : ℝ) + 1) *
              (Polynomial.genLaguerre ℝ 0 (n + 1)).eval
                (Quadrature.gaussLaguerreNode 0 n i)) ^ 2) *
          Real.exp (Quadrature.gaussLaguerreNode 0 n i) * B *
          Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
          phiZExact θP rS rP (Quadrature.gaussLaguerreNode 0 n i) := by
  rw [crRsmaJ1Quad_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Quadrature.gaussLaguerreExpWeight_zero, Quadrature.gaussLaguerreWeight_zero_eq_div_sq]

/-- Rate-scaled `n`-point Gauss–Laguerre quadrature approximation to `crRsmaJ1` (`u = rS * z`),
convergent for every `0 < rS`. -/
@[nolint defsWithUnderscore]
def crRsmaJ1ScaledQuad (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
    (fun u ↦ (1 / rS) * (B * Real.logb 2 (1 + u / rS) * phiZExact θP rS rP (u / rS)))

/-- Definitional unfolding lemma for `crRsmaJ1ScaledQuad`. -/
lemma crRsmaJ1ScaledQuad_def (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaJ1ScaledQuad n B θP rS rP =
      Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
        (fun u ↦ (1 / rS) * (B * Real.logb 2 (1 + u / rS) * phiZExact θP rS rP (u / rS))) :=
  crRsmaJ1ScaledQuad.eq_1 n B θP rS rP

/-- Zero-node evaluation `crRsmaJ1ScaledQuad 0 B θP rS rP = 0`. -/
@[simp, grind =]
lemma crRsmaJ1ScaledQuad_zero (B θP rS rP : ℝ) : crRsmaJ1ScaledQuad 0 B θP rS rP = 0 := by
  simp [crRsmaJ1ScaledQuad_def, Quadrature.gaussLaguerreExpQuad_def]

/-- Explicit finite-sum expansion of `crRsmaJ1ScaledQuad`. -/
theorem crRsmaJ1ScaledQuad_eq_sum (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaJ1ScaledQuad n B θP rS rP =
      ∑ i : Fin n,
        (Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i / rS) *
          B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i / rS) *
          phiZExact θP rS rP (Quadrature.gaussLaguerreNode 0 n i / rS) := by
  rw [crRsmaJ1ScaledQuad_def, Quadrature.gaussLaguerreExpQuad_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unconditional convergence of `(n + 1)`-point `crRsmaJ1Quad` to `crRsmaJ1` for all
`0 < B`, `0 < θP`, `0 < rS`, and `0 < rP`. -/
theorem tendsto_crRsmaJ1Quad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    Tendsto (fun n : ℕ ↦ crRsmaJ1Quad (n + 1) B θP rS rP) atTop (𝓝 (crRsmaJ1 B θP rS rP)) := by
  rw [crRsmaJ1_eq_integral_phiZExact hB hθP hrS hrP]; simp_rw [crRsmaJ1Quad_def]
  exact Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le hrS
    (continuousOn_mul_logb_phiZExact_Ici hrS hrP B θP)
    ⟨B * (1 + rP) / Real.log 2, fun z hz ↦ by
      have hbd := exp_mul_logb_phiZExact_le hB hθP hrS hrP hz
      rw [abs_of_nonneg hbd.1]; exact hbd.2⟩

/-- Convergence of rate-scaled `(n + 1)`-point `crRsmaJ1ScaledQuad` to `crRsmaJ1` for all
`0 < rS`, `0 < rP`, `0 < B`, `0 < θP`. -/
theorem tendsto_crRsmaJ1ScaledQuad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    Tendsto (fun n : ℕ ↦ crRsmaJ1ScaledQuad (n + 1) B θP rS rP)
      atTop (𝓝 (crRsmaJ1 B θP rS rP)) := by
  rw [crRsmaJ1_eq_integral_phiZExact hB hθP hrS hrP]; simp_rw [crRsmaJ1ScaledQuad_def]
  refine Quadrature.tendsto_gaussLaguerreExpQuad_scaled_of_continuousOn hrS
    (continuousOn_mul_logb_phiZExact_Ici hrS hrP B θP) ⟨B * (1 + rP) / Real.log 2, ?_⟩
  intro z (hz : 0 ≤ z)
  have hbd := exp_mul_logb_phiZExact_le hB hθP hrS hrP hz
  rw [abs_of_nonneg hbd.1]; exact hbd.2

/-- Exact `n`-point Gauss–Laguerre quadrature approximation to `ergodicRateRSMA`. -/
@[nolint defsWithUnderscore]
def crRsmaApprox (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  crRsmaJ1Quad n B θP rS rP + crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP

/-- Definitional unfolding lemma for `crRsmaApprox`. -/
lemma crRsmaApprox_def (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaApprox n B θP rS rP =
      crRsmaJ1Quad n B θP rS rP + crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP :=
  crRsmaApprox.eq_1 n B θP rS rP

/-- Simplified expression for `crRsmaApprox` cancelling the `crRsmaJ2Exact`/`crRsmaJ3Exact`
boundary term. -/
lemma crRsmaApprox_eq_cItemExact (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaApprox n B θP rS rP =
      crRsmaJ1Quad n B θP rS rP +
        B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [crRsmaApprox_def, add_assoc, crRsmaJ2Exact_add_crRsmaJ3Exact, ← add_assoc]

/-- Rate-scaled `n`-point Gauss–Laguerre quadrature approximation to `ergodicRateRSMA`, convergent
for every `0 < rS`. -/
@[nolint defsWithUnderscore]
def crRsmaScaledApprox (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  crRsmaJ1ScaledQuad n B θP rS rP + crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP

/-- Definitional unfolding lemma for `crRsmaScaledApprox`. -/
lemma crRsmaScaledApprox_def (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaScaledApprox n B θP rS rP =
      crRsmaJ1ScaledQuad n B θP rS rP + crRsmaJ2Exact B θP rS rP + crRsmaJ3Exact B θP rS rP :=
  crRsmaScaledApprox.eq_1 n B θP rS rP

/-- Simplified expression for `crRsmaScaledApprox` cancelling the `crRsmaJ2Exact`/`crRsmaJ3Exact`
boundary term. -/
lemma crRsmaScaledApprox_eq_cItemExact (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaScaledApprox n B θP rS rP =
      crRsmaJ1ScaledQuad n B θP rS rP +
        B * Real.exp (θP * (rS - rP) + rS) * Real.expIntegralE1 (rS * (θP + 1)) / Real.log 2 +
        cItemExact B θP rS rP := by
  rw [crRsmaScaledApprox_def, add_assoc, crRsmaJ2Exact_add_crRsmaJ3Exact, ← add_assoc]

/-- Verbatim printed expression for the Gauss–Laguerre approximation to `ergodicRateRSMA`,
preserving `phiZPaper`, the printed exponential signs, and `cItemPaper`. -/
@[nolint defsWithUnderscore]
def crRsmaPaperApprox (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  (∑ i : Fin n,
      Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
        B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
        phiZPaper θP rS rP (Quadrature.gaussLaguerreNode 0 n i)) +
    (B * rS * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
        (Real.log 2 * (rP * θP + rS))) *
      Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) -
    B * Real.exp (θP * (rS - rP) + rS) *
      Real.cauchyExpIntegral (-(rS * (θP + 1))) / Real.log 2 +
    cItemPaper B θP rS rP

/-- Definitional unfolding lemma for `crRsmaPaperApprox`. -/
lemma crRsmaPaperApprox_def (n : ℕ) (B θP rS rP : ℝ) :
    crRsmaPaperApprox n B θP rS rP =
      (∑ i : Fin n,
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
            B * Real.logb 2 (1 + Quadrature.gaussLaguerreNode 0 n i) *
            phiZPaper θP rS rP (Quadrature.gaussLaguerreNode 0 n i)) +
        (B * rS * (Real.exp (rP * θP) - Real.exp (-(rP * θP))) /
            (Real.log 2 * (rP * θP + rS))) *
          Real.exp (rP * θP + rS) * Real.cauchyExpIntegral (-(rS + rP * θP)) -
        B * Real.exp (θP * (rS - rP) + rS) *
          Real.cauchyExpIntegral (-(rS * (θP + 1))) / Real.log 2 +
        cItemPaper B θP rS rP :=
  crRsmaPaperApprox.eq_1 n B θP rS rP

/-- **Unscaled Gauss–Laguerre convergence to `ergodicRateRSMA`**: for all `0 < B`, `0 < θP`,
`0 < rS`, and `0 < rP`, the `(n + 1)`-point approximation `crRsmaApprox (n + 1) B θP rS rP`
converges to `ergodicRateRSMA B θP rS rP` as `n → ∞`. -/
theorem tendsto_crRsmaApprox {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    Tendsto (fun n : ℕ ↦ crRsmaApprox (n + 1) B θP rS rP)
      atTop (𝓝 (ergodicRateRSMA B θP rS rP)) := by
  rw [ergodicRateRSMA_eq_add hB hθP hrS hrP, crRsmaJ2_eq_exact hB hθP hrS hrP,
    crRsmaJ3_eq_exact hB hθP hrS hrP]; simp_rw [crRsmaApprox_def]
  exact ((tendsto_crRsmaJ1Quad hB hθP hrS hrP).add tendsto_const_nhds).add tendsto_const_nhds

/-- **Unscaled Gauss–Laguerre convergence to `ergodicRateRSMA` along unshifted `n : ℕ`**: for all
`0 < B`, `0 < θP`, `0 < rS`, and `0 < rP`, `crRsmaApprox n B θP rS rP` converges to
`ergodicRateRSMA B θP rS rP` as `n → ∞`. -/
theorem tendsto_crRsmaApprox_nat {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    Tendsto (fun n : ℕ ↦ crRsmaApprox n B θP rS rP) atTop (𝓝 (ergodicRateRSMA B θP rS rP)) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_crRsmaApprox hB hθP hrS hrP)

/-- **Rate-scaled Gauss–Laguerre convergence to `ergodicRateRSMA`**: for all `0 < B`, `0 < θP`,
`0 < rS`, and `0 < rP`, the `(n + 1)`-point rate-scaled approximation
`crRsmaScaledApprox (n + 1) B θP rS rP` converges to `ergodicRateRSMA B θP rS rP` as `n → ∞`. -/
theorem tendsto_crRsmaScaledApprox {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) :
    Tendsto (fun n : ℕ ↦ crRsmaScaledApprox (n + 1) B θP rS rP)
      atTop (𝓝 (ergodicRateRSMA B θP rS rP)) := by
  rw [ergodicRateRSMA_eq_add hB hθP hrS hrP, crRsmaJ2_eq_exact hB hθP hrS hrP,
    crRsmaJ3_eq_exact hB hθP hrS hrP]; simp_rw [crRsmaScaledApprox_def]
  exact ((tendsto_crRsmaJ1ScaledQuad hB hθP hrS hrP).add tendsto_const_nhds).add tendsto_const_nhds

end Theorem1QuadratureConvergence

end Papers.arxiv_2204_05825
