module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_03630.CauchyDensityAndKL
public import Papers.arxiv_2208_03630.GeneralizedEstimators
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Sample Median Score, Regularity, and Fisher Information

Supporting module for Section 7.3 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and
Fisher Information Bounds*, establishing the regularity and $\Lambda$-optimality of the score and
standardized score of the Cauchy sample median for all odd sample sizes $n = 2k + 1$:

- `Papers.arxiv_2208_03630.cauchySampleMedian`: the sample median $\tilde{\theta}(y) = y_{(k+1)}$
  for $y \in \mathbb{R}^{2k+1}$, defined via `ProbabilityTheory.centralSampleMedian`.
- `Papers.arxiv_2208_03630.cauchyMedianScore`: the log-density score
  $\ell'_{\mathrm{med}}(\theta, z) = \partial_\theta \log f_{\mathrm{med}}(z; \theta)$.
- `Papers.arxiv_2208_03630.cauchyMedianStdScore`: the standardized median score
  $\tilde{s} = \ell'_{\mathrm{med}} / \sqrt{V(\ell'_{\mathrm{med}})}$, defined via
  `stdGenEstimator (cauchyMedianMeasure k) (cauchyMedianScore k)`.
- `Papers.arxiv_2208_03630.hasDerivAt_log_cauchyMedianPDFReal`: exact parameter derivative of
  $\log f_{\mathrm{med}}(z; \theta)$.
- `Papers.arxiv_2208_03630.hasScoreAt_cauchyMedianMeasure`: quadratic-mean score regularity
  `HasScoreAt` for `cauchyMedianMeasure k`.
- `Papers.arxiv_2208_03630.fisherInfo_cauchyMedianMeasure_pos`,
  `Papers.arxiv_2208_03630.variance_cauchyMedianScore_eq_zero`, and
  `Papers.arxiv_2208_03630.variance_cauchyMedianScore_pos`: translation invariance and strict
  positivity $0 < I_{\mathrm{med}}(\theta) = \mathrm{Var}(\ell'_{\mathrm{med}})$ for all
  $k \in \mathbb{N}$ and $\theta \in \mathbb{R}$.
- `Papers.arxiv_2208_03630.cauchyMedianScore_isGenEstimator`,
  `Papers.arxiv_2208_03630.cauchyMedianStdScore_mem_genEquiv`,
  `Papers.arxiv_2208_03630.cauchyMedianStdScore_isGenEstimator`,
  `Papers.arxiv_2208_03630.genEstimatorLambda_cauchyMedianScore`, and
  `Papers.arxiv_2208_03630.genEstimatorLambda_cauchyMedianStdScore`: membership in $\mathcal{G}$,
  equivalence $\tilde{s} \sim \ell'_{\mathrm{med}}$, and exact attainment of the median Fisher
  information $\Lambda(\tilde{s})(\theta) = I_{\mathrm{med}}(\theta)$.

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630, Section 7.3, lines 804–855).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- Sample median $\tilde{\theta}(y) = y_{(k+1)}$ (0-indexed order statistic `k`) of an odd-size
sample $y \in \mathbb{R}^{2k+1}$, defined via `ProbabilityTheory.centralSampleMedian`. -/
@[expose] noncomputable def cauchySampleMedian (k : ℕ) (y : Fin (2 * k + 1) → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian y

/-- Definitional unfolding of `cauchySampleMedian`. -/
lemma cauchySampleMedian_def (k : ℕ) :
    cauchySampleMedian k = fun y ↦ TauCeti.orderStatistic ⟨k, by omega⟩ y :=
  funext fun y ↦ ProbabilityTheory.centralSampleMedian_two_mul_add_one k y

/-- Pointwise evaluation of `cauchySampleMedian`. -/
@[simp, grind =]
theorem cauchySampleMedian_apply (k : ℕ) (y : Fin (2 * k + 1) → ℝ) :
    cauchySampleMedian k y = TauCeti.orderStatistic ⟨k, by omega⟩ y :=
  ProbabilityTheory.centralSampleMedian_two_mul_add_one k y

/-- Identification of `cauchySampleMedian` with `ProbabilityTheory.centralSampleMedian`. -/
theorem cauchySampleMedian_eq_centralSampleMedian (k : ℕ) (y : Fin (2 * k + 1) → ℝ) :
    cauchySampleMedian k y = ProbabilityTheory.centralSampleMedian y := rfl

/-- Measurability of `cauchySampleMedian k`. -/
@[fun_prop]
theorem measurable_cauchySampleMedian (k : ℕ) : Measurable (cauchySampleMedian k) :=
  ProbabilityTheory.measurable_centralSampleMedian

/-- Score function $\tilde{s}(\theta, z) = \partial_\theta \log f_{\mathrm{med}}(z; \theta)$ of
the Cauchy sample median distribution for sample size $2k + 1$. -/
noncomputable def cauchyMedianScore (k : ℕ) (θ z : ℝ) : ℝ :=
  2 * (z - θ) / (1 + (z - θ) ^ 2) +
    (2 * (k : ℝ)) * Real.arctan (z - θ) /
      (Real.pi ^ 2 * (1 + (z - θ) ^ 2) * (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2))

/-- Definitional unfolding of `cauchyMedianScore`. -/
lemma cauchyMedianScore_def (k : ℕ) :
    cauchyMedianScore k = fun θ z ↦ 2 * (z - θ) / (1 + (z - θ) ^ 2) +
      (2 * (k : ℝ)) * Real.arctan (z - θ) /
        (Real.pi ^ 2 * (1 + (z - θ) ^ 2) * (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2)) := by
  rfl

/-- Pointwise evaluation of `cauchyMedianScore`. -/
@[simp, grind =]
theorem cauchyMedianScore_apply (k : ℕ) (θ z : ℝ) :
    cauchyMedianScore k θ z = 2 * (z - θ) / (1 + (z - θ) ^ 2) +
      (2 * (k : ℝ)) * Real.arctan (z - θ) /
        (Real.pi ^ 2 * (1 + (z - θ) ^ 2) * (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2)) := by
  rfl

private lemma abs_arctan_lt_pi_div_two' (y : ℝ) : |Real.arctan y| < Real.pi / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩

private lemma quarter_sub_arctan_sq_div_pi_sq_pos' (y : ℝ) :
    0 < 1 / 4 - Real.arctan y ^ 2 / Real.pi ^ 2 := by
  have habs : |Real.arctan y| < Real.pi / 2 := abs_arctan_lt_pi_div_two' y
  have hsq : Real.arctan y ^ 2 < (Real.pi / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq' (by linarith [Real.pi_pos, abs_nonneg (Real.arctan y)]) habs
  have hdiv : Real.arctan y ^ 2 / Real.pi ^ 2 < 1 / 4 := by
    rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith
  linarith

/-- Continuity of `cauchyMedianScore k θ`. -/
@[fun_prop]
theorem continuous_cauchyMedianScore (k : ℕ) (θ : ℝ) : Continuous (cauchyMedianScore k θ) := by
  rw [cauchyMedianScore_def]
  refine (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity).add
    (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by positivity))
    (quarter_sub_arctan_sq_div_pi_sq_pos' (z - θ)).ne'

/-- Measurability of `cauchyMedianScore k θ`. -/
@[fun_prop]
theorem measurable_cauchyMedianScore (k : ℕ) (θ : ℝ) : Measurable (cauchyMedianScore k θ) :=
  (continuous_cauchyMedianScore k θ).measurable

/-- Parameter derivative of the log-density $\theta \mapsto \log f_{\mathrm{med}}(z; \theta)$
equals `cauchyMedianScore k θ z`. -/
theorem hasDerivAt_log_cauchyMedianPDFReal (k : ℕ) (θ z : ℝ) :
    HasDerivAt (fun s ↦ Real.log (cauchyMedianPDFReal k s z)) (cauchyMedianScore k θ z) θ := by
  let C : ℝ := (Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)
  let Q : ℝ → ℝ := fun s ↦ 1 / 4 - Real.arctan (z - s) ^ 2 / Real.pi ^ 2
  let D : ℝ → ℝ := fun s ↦ 1 + (z - s) ^ 2
  have hC : 0 < C := by positivity
  have hQ : ∀ s, 0 < Q s := fun s ↦ quarter_sub_arctan_sq_div_pi_sq_pos' (z - s)
  have hD : ∀ s, 0 < D s := fun s ↦ by dsimp only [D]; positivity
  have hlog_eq : ∀ s, Real.log (cauchyMedianPDFReal k s z) =
      Real.log C + (k : ℝ) * Real.log (Q s) - Real.log (D s) := fun s ↦ by
    rw [cauchyMedianPDFReal_apply]
    change Real.log (C * Q s ^ k * (D s)⁻¹) = _
    rw [Real.log_mul (mul_pos hC (pow_pos (hQ s) k)).ne' (inv_pos.mpr (hD s)).ne',
      Real.log_mul hC.ne' (pow_pos (hQ s) k).ne', Real.log_pow, Real.log_inv]
    ring
  have hsub : HasDerivAt (fun s : ℝ ↦ z - s) (-1) θ := (hasDerivAt_id' θ).const_sub z
  have hD_deriv : HasDerivAt D (-2 * (z - θ)) θ :=
    ((hsub.pow 2).const_add 1).congr_deriv (by ring)
  have hlogD : HasDerivAt (fun s ↦ Real.log (D s)) (-2 * (z - θ) / D θ) θ :=
    hD_deriv.log (hD θ).ne'
  have harc : HasDerivAt (fun s ↦ Real.arctan (z - s)) ((1 + (z - θ) ^ 2)⁻¹ * (-1)) θ := by
    have h := (Real.hasDerivAt_arctan (z - θ)).comp θ hsub
    exact h.congr_deriv (by simp [one_div])
  have harc2 : HasDerivAt (fun s ↦ Real.arctan (z - s) ^ 2)
      (2 * Real.arctan (z - θ) ^ 1 * ((1 + (z - θ) ^ 2)⁻¹ * (-1))) θ :=
    harc.pow 2
  have hQ_deriv : HasDerivAt Q (2 * Real.arctan (z - θ) / (Real.pi ^ 2 * D θ)) θ := by
    refine ((hasDerivAt_const θ (1 / 4 : ℝ)).sub (harc2.div_const (Real.pi ^ 2))).congr_deriv ?_
    dsimp only [D]
    have hd : 1 + (z - θ) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd]
    ring
  have hlogQ : HasDerivAt (fun s ↦ Real.log (Q s))
      ((2 * Real.arctan (z - θ) / (Real.pi ^ 2 * D θ)) / Q θ) θ :=
    hQ_deriv.log (hQ θ).ne'
  have hall := ((hasDerivAt_const θ (Real.log C)).add (hlogQ.const_mul (k : ℝ))).sub hlogD
  refine hall.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply]
    exact hlog_eq s
  · dsimp only [D, Q]
    rw [cauchyMedianScore_apply]
    have hd1 : 1 + (z - θ) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2 ≠ 0 := (hQ θ).ne'
    field_simp [Real.pi_ne_zero, hd1, hd2]
    ring

private lemma half_mul_le_arctan_nonneg_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  let g : ℝ → ℝ := fun x ↦ Real.arctan x - x / 2
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (Real.continuous_arctan.sub (continuous_id.div_const 2)).continuousOn
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hg_cont
      (f' := fun x ↦ (1 + x ^ 2)⁻¹ - 1 / 2) ?_ ?_
    · intro x _
      exact (((Real.hasDerivAt_arctan x).congr_deriv (one_div _)).sub
        (((hasDerivAt_id' x).div_const 2).congr_deriv (by simp))).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx1 : x ^ 2 ≤ 1 := by nlinarith [hx'.1, hx'.2]
      have hinv : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      linarith
  have hle := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [g, Real.arctan_zero, zero_div, sub_zero] at hle
  linarith

private lemma arctan_le_self_of_nonneg' {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun x ↦ (1 + x ^ 2)⁻¹) (C := 1)
    (fun x _ ↦ (Real.hasDerivAt_arctan x).congr_deriv (one_div _) |>.hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x]))
    (mem_univ 0) (mem_univ t)
  simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (Real.arctan_nonneg.mpr ht), abs_of_nonneg ht, one_mul] at hmvt
  exact hmvt

private lemma one_div_four_pi_le_one_sub_mul (u : ℝ) :
    1 / (4 * Real.pi) ≤ (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) * (1 + u ^ 2) := by
  have harc_abs : Real.arctan u ^ 2 = Real.arctan |u| ^ 2 := by
    rcases abs_choice u with h | h <;> simp [h]
  rw [harc_abs, ← sq_abs u]
  set t := |u|
  have ht0 : 0 ≤ t := abs_nonneg u
  by_cases ht1 : t ≤ 1
  · have harc_ub : Real.arctan t ≤ Real.pi / 4 := by
      simpa [Real.arctan_one] using Real.arctan_mono ht1
    have harc_sq : Real.arctan t ^ 2 ≤ Real.pi ^ 2 / 16 := by
      have hnn : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr ht0
      nlinarith [Real.pi_pos]
    have hdiv_le : Real.arctan t ^ 2 / Real.pi ^ 2 ≤ 1 / 16 := by
      have h1 := div_le_div_of_nonneg_right harc_sq (sq_nonneg Real.pi)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : (Real.pi ^ 2 / 16) / Real.pi ^ 2 = 1 / 16 := by field_simp [hpi]
      linarith
    have hQ : 3 / 16 ≤ 1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2 := by linarith
    have hprod : 3 / 16 ≤ (1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2) * (1 + t ^ 2) := by
      calc
        (3 / 16 : ℝ) = (3 / 16) * 1 := by ring
        _ ≤ (1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2) * (1 + t ^ 2) :=
            mul_le_mul hQ (by linarith [sq_nonneg t]) zero_le_one (by linarith)
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h14 : 1 / (4 * Real.pi) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h14.trans hprod
  · push Not at ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hcomp : 1 / 2 - Real.arctan t / Real.pi = Real.arctan t⁻¹ / Real.pi := by
      rw [Real.arctan_inv_of_pos ht_pos]
      field_simp [Real.pi_ne_zero]
    have harc_lb : t⁻¹ / 2 ≤ Real.arctan t⁻¹ :=
      half_mul_le_arctan_nonneg_le_one (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ ht1.le)
    have hsub : t⁻¹ / (2 * Real.pi) ≤ 1 / 2 - Real.arctan t / Real.pi := by
      rw [hcomp]
      have hdiv := div_le_div_of_nonneg_right harc_lb Real.pi_pos.le
      linarith [show t⁻¹ / 2 / Real.pi = t⁻¹ / (2 * Real.pi) by ring]
    have hadd : 1 / 2 ≤ 1 / 2 + Real.arctan t / Real.pi := by
      linarith [div_nonneg (Real.arctan_nonneg.mpr ht_pos.le) Real.pi_pos.le]
    have hQ : 1 / (4 * Real.pi * t) ≤ 1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2 := by
      rw [show 1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2 =
          (1 / 2 + Real.arctan t / Real.pi) * (1 / 2 - Real.arctan t / Real.pi) by ring]
      calc
        1 / (4 * Real.pi * t) = (1 / 2) * (t⁻¹ / (2 * Real.pi)) := by ring
        _ ≤ (1 / 2 + Real.arctan t / Real.pi) * (1 / 2 - Real.arctan t / Real.pi) :=
            mul_le_mul hadd hsub (by positivity) (by positivity)
    have ht_le : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    calc
      1 / (4 * Real.pi) = (1 / (4 * Real.pi * t)) * t := by
        field_simp [Real.pi_ne_zero, ht_pos.ne']
      _ ≤ (1 / 4 - Real.arctan t ^ 2 / Real.pi ^ 2) * (1 + t ^ 2) :=
          mul_le_mul hQ ht_le ht_pos.le (quarter_sub_arctan_sq_div_pi_sq_pos' t).le

/-- Uniform pointwise bound $|\tilde{s}(\theta, z)| \le 1 + 4 k$ for the Cauchy sample median
score. -/
theorem abs_cauchyMedianScore_le (k : ℕ) (θ z : ℝ) :
    |cauchyMedianScore k θ z| ≤ 1 + 4 * (k : ℝ) := by
  rw [cauchyMedianScore_apply]
  set u := z - θ
  have h1 : |2 * u / (1 + u ^ 2)| ≤ 1 := by
    simpa [cauchySingleScore_apply, add_comm] using abs_cauchySingleScore_le_one θ z
  have hnum : |(2 * (k : ℝ)) * Real.arctan u| ≤ (k : ℝ) * Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    calc
      2 * (k : ℝ) * |Real.arctan u| ≤ 2 * (k : ℝ) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (abs_arctan_lt_pi_div_two' u).le (by positivity)
      _ = (k : ℝ) * Real.pi := by ring
  have hden : Real.pi / 4 ≤
      Real.pi ^ 2 * (1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) := by
    rw [show Real.pi ^ 2 * (1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) =
        Real.pi ^ 2 * ((1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) * (1 + u ^ 2)) by ring]
    calc
      Real.pi / 4 = Real.pi ^ 2 * (1 / (4 * Real.pi)) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.pi ^ 2 * ((1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) * (1 + u ^ 2)) :=
          mul_le_mul_of_nonneg_left (one_div_four_pi_le_one_sub_mul u) (sq_nonneg Real.pi)
  have hden_pos : 0 < Real.pi ^ 2 * (1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) :=
    lt_of_lt_of_le (by positivity) hden
  have h2 : |(2 * (k : ℝ)) * Real.arctan u /
      (Real.pi ^ 2 * (1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2))| ≤
      4 * (k : ℝ) := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |(2 * (k : ℝ)) * Real.arctan u| ≤ (k : ℝ) * Real.pi := hnum
      _ = 4 * (k : ℝ) * (Real.pi / 4) := by ring
      _ ≤ 4 * (k : ℝ) *
          (Real.pi ^ 2 * (1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma memLp_cauchyMedianScore (k : ℕ) (θ : ℝ) :
    MemLp (cauchyMedianScore k θ) 2 (cauchyMedianMeasure k θ) :=
  MemLp.of_bound (measurable_cauchyMedianScore k θ).aestronglyMeasurable
    (1 + 4 * (k : ℝ)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_cauchyMedianScore_le k θ z)

private lemma hasDerivAt_cauchyMedianPDFReal (k : ℕ) (z s : ℝ) :
    HasDerivAt (fun t ↦ cauchyMedianPDFReal k t z)
      (cauchyMedianPDFReal k s z * cauchyMedianScore k s z) s := by
  have hp_pos : ∀ t, 0 < cauchyMedianPDFReal k t z := fun t ↦ cauchyMedianPDFReal_pos k t z
  have hexp_eq : (fun t ↦ cauchyMedianPDFReal k t z) =
      fun t ↦ Real.exp (Real.log (cauchyMedianPDFReal k t z)) :=
    funext fun t ↦ (Real.exp_log (hp_pos t)).symm
  rw [show (fun t ↦ cauchyMedianPDFReal k t z) =
      fun t ↦ Real.exp (Real.log (cauchyMedianPDFReal k t z)) from hexp_eq]
  rw [← Real.exp_log (hp_pos s)]
  exact (hasDerivAt_log_cauchyMedianPDFReal k s z).exp

private lemma hasDerivAt_sqrt_cauchyMedianPDFReal (k : ℕ) (z s : ℝ) :
    HasDerivAt (fun t ↦ √(cauchyMedianPDFReal k t z))
      ((1 / 2) * cauchyMedianScore k s z * √(cauchyMedianPDFReal k s z)) s := by
  have hp_pos := cauchyMedianPDFReal_pos k s z
  refine ((hasDerivAt_cauchyMedianPDFReal k z s).sqrt hp_pos.ne').congr_deriv ?_
  have hsq : √(cauchyMedianPDFReal k s z) ^ 2 = cauchyMedianPDFReal k s z :=
    Real.sq_sqrt hp_pos.le
  have hsqrt_ne : √(cauchyMedianPDFReal k s z) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  field_simp [hsqrt_ne]
  rw [hsq]
  ring

private lemma cauchyMedianPDFReal_le_near (k : ℕ) (θ z s : ℝ) (hs : |s - θ| ≤ 1) :
    cauchyMedianPDFReal k s z ≤
      3 * ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi) *
        (1 / 4) ^ k) * ((z - θ) ^ 2 + 1)⁻¹ := by
  have hQ_le : (1 / 4 - Real.arctan (z - s) ^ 2 / Real.pi ^ 2) ^ k ≤ (1 / 4) ^ k :=
    pow_le_pow_left₀ (quarter_sub_arctan_sq_div_pi_sq_pos' (z - s)).le
      (by linarith [div_nonneg (sq_nonneg (Real.arctan (z - s))) (sq_nonneg Real.pi)]) k
  have hquad : (z - θ) ^ 2 + 1 ≤ 3 * ((z - s) ^ 2 + 1) := by
    have hdiff : (z - θ) ^ 2 ≤ 2 * (z - s) ^ 2 + 2 * (s - θ) ^ 2 := by
      have hid : z - θ = (z - s) + (s - θ) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((z - s) - (s - θ))]
    have hs2 : (s - θ) ^ 2 ≤ 1 := by nlinarith [sq_abs (s - θ), abs_nonneg (s - θ)]
    linarith [sq_nonneg (z - s)]
  have hinv : (1 + (z - s) ^ 2)⁻¹ ≤ 3 * ((z - θ) ^ 2 + 1)⁻¹ := by
    have ha : (0 : ℝ) < 1 + (z - s) ^ 2 := by positivity
    have hb : (0 : ℝ) < (z - θ) ^ 2 + 1 := by positivity
    calc
      (1 + (z - s) ^ 2)⁻¹
        = ((z - θ) ^ 2 + 1) * ((1 + (z - s) ^ 2)⁻¹ * ((z - θ) ^ 2 + 1)⁻¹) := by
            field_simp [hb.ne']
      _ ≤ (3 * ((z - s) ^ 2 + 1)) * ((1 + (z - s) ^ 2)⁻¹ * ((z - θ) ^ 2 + 1)⁻¹) := by gcongr
      _ = 3 * ((z - θ) ^ 2 + 1)⁻¹ := by
          rw [add_comm (1 : ℝ) ((z - s) ^ 2)]
          field_simp [ha.ne']
  rw [cauchyMedianPDFReal_apply]
  have hfac_nn : 0 ≤ (Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi) := by
    positivity
  calc
    ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
        (1 / 4 - Real.arctan (z - s) ^ 2 / Real.pi ^ 2) ^ k * (1 + (z - s) ^ 2)⁻¹
      ≤ ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
          (1 / 4) ^ k * (3 * ((z - θ) ^ 2 + 1)⁻¹) := by gcongr
    _ = 3 * ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi) *
          (1 / 4) ^ k) * ((z - θ) ^ 2 + 1)⁻¹ := by ring

/-- Lebesgue measure on $\mathbb{R}$ is absolutely continuous with respect to
`cauchyMedianMeasure k θ`. -/
theorem volume_ac_cauchyMedianMeasure (k : ℕ) (θ : ℝ) :
    volume ≪ cauchyMedianMeasure k θ := by
  rw [cauchyMedianMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_cauchyMedianPDFReal k θ).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (cauchyMedianPDFReal_pos k θ z)).ne')

/-- Quadratic-mean score regularity `HasScoreAt` for the Cauchy sample median family
`cauchyMedianMeasure k` for all `k : ℕ` and `θ : ℝ`. -/
theorem hasScoreAt_cauchyMedianMeasure (k : ℕ) (θ : ℝ) :
    ∃ u : Lp ℝ 2 (cauchyMedianMeasure k θ),
      InformationTheory.HasScoreAt (cauchyMedianMeasure k) θ u ∧
        (u : ℝ → ℝ) =ᵐ[cauchyMedianMeasure k θ] cauchyMedianScore k θ := by
  let u : Lp ℝ 2 (cauchyMedianMeasure k θ) :=
    (memLp_cauchyMedianScore k θ).toLp (cauchyMedianScore k θ)
  refine ⟨u, ?_, MemLp.coeFn_toLp (memLp_cauchyMedianScore k θ)⟩
  rw [InformationTheory.hasScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let g : ℝ → ℝ → ℝ := fun s z ↦ √(cauchyMedianPDFReal k s z)
  let g' : ℝ → ℝ → ℝ := fun s z ↦ (1 / 2) * cauchyMedianScore k s z * g s z
  let F : ℝ → ℝ → ℝ := fun h z ↦ (h⁻¹ * (g (θ + h) z - g θ z) - g' θ z) ^ 2
  let Ak : ℝ := 3 * ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi) *
    (1 / 4) ^ k)
  let Bk : ℝ := (1 + 4 * (k : ℝ)) ^ 2 * Ak * Real.pi
  have hAk_nn : 0 ≤ Ak := by positivity
  have hderiv_bound : ∀ s z : ℝ, |s - θ| ≤ 1 →
      |g' s z| ≤ √((1 / 4) * (1 + 4 * (k : ℝ)) ^ 2 * Ak * ((z - θ) ^ 2 + 1)⁻¹) := by
    intro s z hs
    have hsq_le : g' s z ^ 2 ≤
        (1 / 4) * (1 + 4 * (k : ℝ)) ^ 2 * Ak * ((z - θ) ^ 2 + 1)⁻¹ := by
      dsimp only [g', g]
      rw [mul_pow, mul_pow, Real.sq_sqrt (cauchyMedianPDFReal_pos k s z).le,
        ← sq_abs (cauchyMedianScore k s z)]
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) (abs_cauchyMedianScore_le k s z) 2
      have hp1 := cauchyMedianPDFReal_le_near k θ z s hs
      have hpdf_nn : 0 ≤ cauchyMedianPDFReal k s z := (cauchyMedianPDFReal_pos k s z).le
      calc
        (1 / 2 : ℝ) ^ 2 * |cauchyMedianScore k s z| ^ 2 * cauchyMedianPDFReal k s z
          ≤ (1 / 4) * (1 + 4 * (k : ℝ)) ^ 2 * (Ak * ((z - θ) ^ 2 + 1)⁻¹) := by
              gcongr
              norm_num
        _ = (1 / 4) * (1 + 4 * (k : ℝ)) ^ 2 * Ak * ((z - θ) ^ 2 + 1)⁻¹ := by ring
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hF_meas : ∀ h : ℝ, AEStronglyMeasurable (F h) volume := fun h ↦ by
    have hc1 : Continuous (g (θ + h)) := (continuous_cauchyMedianPDFReal k (θ + h)).sqrt
    have hc2 : Continuous (g θ) := (continuous_cauchyMedianPDFReal k θ).sqrt
    have hc3 : Continuous (g' θ) :=
      (continuous_const.mul (continuous_cauchyMedianScore k θ)).mul hc2
    exact (((hc1.sub hc2).const_mul h⁻¹).sub hc3).pow 2 |>.aestronglyMeasurable
  have hbound_int : Integrable (fun z ↦ Bk * cauchyPDFReal θ 1 z) volume :=
    (integrable_cauchyPDFReal θ).const_mul Bk
  have hF_dom : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∀ᵐ z ∂volume, ‖F h z‖ ≤ Bk * cauchyPDFReal θ 1 z := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with h hh_ball hh_ne
    have hh1 : |h| ≤ 1 := (by simpa [Real.dist_eq] using hh_ball : |h| < 1).le
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set C : ℝ := √((1 / 4) * (1 + 4 * (k : ℝ)) ^ 2 * Ak * ((z - θ) ^ 2 + 1)⁻¹)
    have hmvt : |g (θ + h) z - g θ z| ≤ C * |h| := by
      have hsub : ‖g (θ + h) z - g θ z‖ ≤ C * ‖(θ + h) - θ‖ :=
        (convex_Icc (θ - 1) (θ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s _ ↦ (hasDerivAt_sqrt_cauchyMedianPDFReal k z s).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hderiv_bound s z (abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩))
          ⟨by linarith, by linarith⟩ ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using hsub
    have hterm1 : |h⁻¹ * (g (θ + h) z - g θ z)| ≤ C := by
      rw [abs_mul, abs_inv]
      calc
        |h|⁻¹ * |g (θ + h) z - g θ z| ≤ |h|⁻¹ * (C * |h|) := by gcongr
        _ = C := by field_simp [abs_ne_zero.mpr hh_ne]
    have hterm2 : |g' θ z| ≤ C := hderiv_bound θ z (by simp)
    have hdiff : |h⁻¹ * (g (θ + h) z - g θ z) - g' θ z| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith)
    have hsq1 : F h z ≤ (2 * C) ^ 2 := by
      dsimp only [F]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hC_sq : (2 * C) ^ 2 = Bk * cauchyPDFReal θ 1 z := by
      dsimp only [C, Bk]
      rw [mul_pow, Real.sq_sqrt (by positivity), cauchyPDFReal_def, NNReal.coe_one, one_pow,
        mul_one]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    exact hsq1.trans_eq hC_sq
  have hF_lim : ∀ᵐ z ∂volume, Tendsto (fun h ↦ F h z) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    ae_of_all _ fun z ↦ by
      have hslope := (hasDerivAt_sqrt_cauchyMedianPDFReal k z θ).tendsto_slope_zero
      have hsub : Tendsto (fun h ↦ h⁻¹ * (g (θ + h) z - g θ z) - g' θ z) (𝓝[≠] 0) (𝓝 0) := by
        simpa [g, g', smul_eq_mul, sub_self] using hslope.sub (tendsto_const_nhds (x := g' θ z))
      simpa [F] using hsub.pow 2
  have hint_lim := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ ↦ (0 : ℝ)) (l := 𝓝[≠] (0 : ℝ)) (fun z ↦ Bk * cauchyPDFReal θ 1 z)
    (Eventually.of_forall hF_meas) hF_dom hbound_int hF_lim
  simp only [integral_zero] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh_ne
  have hac : ∀ s, cauchyMedianMeasure k s ≪ volume := fun s ↦ by
    rw [cauchyMedianMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (hac θ) (hac (θ + h)), ← integral_const_mul]
  refine integral_congr_ae ?_
  have hrn : ∀ s, (cauchyMedianMeasure k s).rnDeriv volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (cauchyMedianPDFReal k s z) := fun s ↦ by
    rw [cauchyMedianMeasure_def]
    exact Measure.rnDeriv_withDensity volume (measurable_cauchyMedianPDFReal k s).ennreal_ofReal
  have huae : (u : ℝ → ℝ) =ᵐ[volume] cauchyMedianScore k θ :=
    (volume_ac_cauchyMedianMeasure k θ).ae_le (MemLp.coeFn_toLp (memLp_cauchyMedianScore k θ))
  filter_upwards [hrn θ, hrn (θ + h), huae] with z hz0 hzh hzu
  rw [hz0, hzh, hzu, ENNReal.toReal_ofReal (cauchyMedianPDFReal_pos k θ z).le,
    ENNReal.toReal_ofReal (cauchyMedianPDFReal_pos k (θ + h) z).le]
  change (h⁻¹ * (g (θ + h) z - g θ z) - g' θ z) ^ 2 =
    h⁻¹ ^ 2 * (g (θ + h) z - g θ z - (h / 2) * cauchyMedianScore k θ z * g θ z) ^ 2
  have hh0 : h ≠ 0 := hh_ne
  have hid : h⁻¹ * (g (θ + h) z - g θ z) - g' θ z =
      h⁻¹ * (g (θ + h) z - g θ z - (h / 2) * cauchyMedianScore k θ z * g θ z) := by
    dsimp only [g']
    field_simp [hh0]
  rw [hid, mul_pow]

/-- Strict positivity of Fisher information for the Cauchy sample median family
`cauchyMedianMeasure k` for all `k : ℕ` and `θ : ℝ`. -/
theorem fisherInfo_cauchyMedianMeasure_pos (k : ℕ) (θ : ℝ) :
    0 < (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
  rw [hu.toReal_fisherInfo_eq_integral_sq]
  have hsq_ae : (fun z ↦ (u : ℝ → ℝ) z ^ 2) =ᵐ[cauchyMedianMeasure k θ]
      fun z ↦ cauchyMedianScore k θ z ^ 2 :=
    hu_ae.mono fun z hz ↦ by dsimp only; rw [hz]
  have hrew : ∫ z, u z ^ 2 ∂(cauchyMedianMeasure k θ) =
      ∫ z, cauchyMedianPDFReal k θ z * cauchyMedianScore k θ z ^ 2 ∂volume := by
    rw [integral_congr_ae hsq_ae, cauchyMedianMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_cauchyMedianPDFReal k θ).aemeasurable
        (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)]
    simp_rw [smul_eq_mul]
  rw [hrew]
  let f : ℝ → ℝ := fun z ↦ cauchyMedianPDFReal k θ z * cauchyMedianScore k θ z ^ 2
  have hf_cont : Continuous f :=
    (continuous_cauchyMedianPDFReal k θ).mul ((continuous_cauchyMedianScore k θ).pow 2)
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦
    mul_nonneg (cauchyMedianPDFReal_pos k θ z).le (sq_nonneg _)
  have hf_int : Integrable f volume := by
    have hsq_int : Integrable (fun z ↦ cauchyMedianScore k θ z ^ 2) (cauchyMedianMeasure k θ) :=
      (memLp_cauchyMedianScore k θ).integrable_sq
    rw [cauchyMedianMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_cauchyMedianPDFReal k θ).aemeasurable
        (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)] at hsq_int
    simpa [f, smul_eq_mul] using hsq_int
  have hscore_pos : 0 < cauchyMedianScore k θ (θ + 1) := by
    rw [cauchyMedianScore_apply, add_sub_cancel_left]
    have h1 : (0 : ℝ) < 2 * 1 / (1 + 1 ^ 2) := by norm_num
    have h2 : 0 ≤ (2 * (k : ℝ)) * Real.arctan 1 /
        (Real.pi ^ 2 * (1 + 1 ^ 2) * (1 / 4 - Real.arctan 1 ^ 2 / Real.pi ^ 2)) := by
      have harc : 0 ≤ Real.arctan 1 := Real.arctan_nonneg.mpr zero_le_one
      have hq : 0 < 1 / 4 - Real.arctan 1 ^ 2 / Real.pi ^ 2 :=
        quarter_sub_arctan_sq_div_pi_sq_pos' 1
      positivity
    linarith
  have hf_pos : 0 < f (θ + 1) :=
    mul_pos (cauchyMedianPDFReal_pos k θ (θ + 1)) (sq_pos_of_pos hscore_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f (θ + 1) / 2)
    (half_pos hf_pos)
  let I : Set ℝ := Icc (θ + 1 - δ / 2) (θ + 1 + δ / 2)
  have hle : ∀ z ∈ I, f (θ + 1) / 2 ≤ f z := fun z hz ↦ by
    have hdist : dist z (θ + 1) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hlt := hδ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hset_le : ∫ z in I, (f (θ + 1) / 2) ∂volume ≤ ∫ z in I, f z ∂volume :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf_int.integrableOn
      measurableSet_Icc hle
  have hconst_val : ∫ _ in I, (f (θ + 1) / 2) ∂volume = δ * (f (θ + 1) / 2) := by
    dsimp only [I]
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hfull_ge : ∫ z in I, f z ∂volume ≤ ∫ z, f z ∂volume :=
    setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
  have hpos_prod : 0 < δ * (f (θ + 1) / 2) := mul_pos hδ_pos (half_pos hf_pos)
  linarith

private noncomputable def cauchyMedianScoreDeriv (k : ℕ) (u : ℝ) : ℝ :=
  2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 +
    (2 * (k : ℝ) / Real.pi ^ 2) *
      ((1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) -
        Real.arctan u * (2 * u * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2) -
          2 * Real.arctan u / Real.pi ^ 2)) /
      ((1 + u ^ 2) * (1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2)) ^ 2

private lemma hasDerivAt_cauchyMedianScore (k : ℕ) (z s : ℝ) :
    HasDerivAt (fun t ↦ cauchyMedianScore k t z) (-cauchyMedianScoreDeriv k (z - s)) s := by
  let Q : ℝ → ℝ := fun u ↦ 1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2
  let D : ℝ → ℝ := fun u ↦ (1 + u ^ 2) * Q u
  let D' : ℝ → ℝ := fun u ↦ 2 * u * Q u - 2 * Real.arctan u / Real.pi ^ 2
  have hQ_pos : ∀ u, 0 < Q u := quarter_sub_arctan_sq_div_pi_sq_pos'
  have hD_pos : ∀ u, 0 < D u := fun u ↦ mul_pos (by positivity) (hQ_pos u)
  have hQ_deriv : ∀ u, HasDerivAt Q (-2 * Real.arctan u / (Real.pi ^ 2 * (1 + u ^ 2))) u := by
    intro u
    have ha := (Real.hasDerivAt_arctan u).congr_deriv (one_div _)
    have ha2 := (ha.pow 2).div_const (Real.pi ^ 2)
    refine ((hasDerivAt_const u (1 / 4 : ℝ)).sub ha2).congr_deriv ?_
    have hd : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd]
    ring
  have hD_deriv : ∀ u, HasDerivAt D (D' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id' u).pow 2).const_add 1
    refine (h1.mul (hQ_deriv u)).congr_deriv ?_
    dsimp only [D']
    have hd : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd]
    ring
  have hfn_deriv : ∀ u, HasDerivAt (fun x ↦ cauchyMedianScore k 0 x)
      (cauchyMedianScoreDeriv k u) u := fun u ↦ by
    have ht1_num : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul 2
    have ht1_den : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id' u).pow 2).const_add 1
    have ht1 : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x ^ 2))
        (2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
      refine (ht1_num.div ht1_den (by positivity : 1 + u ^ 2 ≠ 0)).congr_deriv ?_
      have hd : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hd]
      ring
    have harc := (Real.hasDerivAt_arctan u).congr_deriv (one_div _)
    have hq := (harc.div (hD_deriv u) (hD_pos u).ne').const_mul (2 * (k : ℝ) / Real.pi ^ 2)
    refine (ht1.add hq).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.add_apply, Pi.div_apply, cauchyMedianScore_apply, sub_zero, D, Q]
      have hd1 : 1 + x ^ 2 ≠ 0 := by positivity
      have hd2 : 1 / 4 - Real.arctan x ^ 2 / Real.pi ^ 2 ≠ 0 := (hQ_pos x).ne'
      field_simp [Real.pi_ne_zero, hd1, hd2]
    · dsimp only [cauchyMedianScoreDeriv, D, D', Q]
      have hd1 : 1 + u ^ 2 ≠ 0 := by positivity
      have hd2 : 1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2 ≠ 0 := (hQ_pos u).ne'
      field_simp [Real.pi_ne_zero, hd1, hd2]
  have hcomp := (hfn_deriv (z - s)).comp s ((hasDerivAt_id' s).const_sub z)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv (by ring)
  simp [cauchyMedianScore_apply]

private lemma abs_cauchyMedianScoreDeriv_le (k : ℕ) (u : ℝ) :
    |cauchyMedianScoreDeriv k u| ≤
      2 + (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2 := by
  let Q := 1 / 4 - Real.arctan u ^ 2 / Real.pi ^ 2
  have hQ_pos : 0 < Q := quarter_sub_arctan_sq_div_pi_sq_pos' u
  have hQ_le : Q ≤ 1 / 4 := by
    dsimp only [Q]
    linarith [div_nonneg (sq_nonneg (Real.arctan u)) (sq_nonneg Real.pi)]
  have hterm1 : |2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2| ≤ 2 := by
    rw [abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |1 - u ^ 2| ≤ 1 + u ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    have h2 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2 :=
      le_self_pow₀ (by linarith [sq_nonneg u]) two_ne_zero
    nlinarith
  have huQ : |2 * u * Q| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hQ_pos]
    by_cases hu : |u| ≤ 1
    · nlinarith
    · push Not at hu
      have hu_pos : 0 < |u| := zero_lt_one.trans hu
      have harc_abs : Real.arctan u ^ 2 = Real.arctan |u| ^ 2 := by
        rcases abs_choice u with h | h <;> simp [h]
      have hQ_ub : Q ≤ |u|⁻¹ / Real.pi := by
        dsimp only [Q]
        rw [harc_abs, show 1 / 4 - Real.arctan |u| ^ 2 / Real.pi ^ 2 =
            (1 / 2 - Real.arctan |u| / Real.pi) * (1 / 2 + Real.arctan |u| / Real.pi) by ring]
        have hcomp : 1 / 2 - Real.arctan |u| / Real.pi = Real.arctan |u|⁻¹ / Real.pi := by
          rw [Real.arctan_inv_of_pos hu_pos]
          field_simp [Real.pi_ne_zero]
        have hsub : 1 / 2 - Real.arctan |u| / Real.pi ≤ |u|⁻¹ / Real.pi := by
          rw [hcomp]
          exact div_le_div_of_nonneg_right (arctan_le_self_of_nonneg' (inv_nonneg.mpr hu_pos.le))
            Real.pi_pos.le
        have hadd : 1 / 2 + Real.arctan |u| / Real.pi ≤ 1 := by
          have harc := (abs_arctan_lt_pi_div_two' |u|).le
          have hdiv : Real.arctan |u| / Real.pi ≤ 1 / 2 := by
            rw [div_le_iff₀ Real.pi_pos]
            linarith [le_abs_self (Real.arctan |u|)]
          linarith
        calc
          (1 / 2 - Real.arctan |u| / Real.pi) * (1 / 2 + Real.arctan |u| / Real.pi)
            ≤ (|u|⁻¹ / Real.pi) * (1 / 2 + Real.arctan |u| / Real.pi) :=
                mul_le_mul_of_nonneg_right hsub (by positivity)
          _ ≤ (|u|⁻¹ / Real.pi) * 1 := mul_le_mul_of_nonneg_left hadd (by positivity)
          _ = |u|⁻¹ / Real.pi := mul_one _
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      calc
        2 * |u| * Q ≤ 2 * |u| * (|u|⁻¹ / Real.pi) :=
            mul_le_mul_of_nonneg_left hQ_ub (by positivity)
        _ = 2 / Real.pi := by field_simp [hu_pos.ne']
        _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  have hD'_le : |2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2| ≤ 2 := by
    have h2 : |2 * Real.arctan u / Real.pi ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos Real.pi_pos),
        div_le_one (sq_pos_of_pos Real.pi_pos)]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith [(abs_arctan_lt_pi_div_two' u).le]
    exact (abs_sub _ _).trans (by linarith)
  have hnum_le : |Q - Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)| ≤
      1 / 4 + Real.pi := by
    have hprod : |Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)| ≤
        (Real.pi / 2) * 2 := by
      rw [abs_mul]
      exact mul_le_mul (abs_arctan_lt_pi_div_two' u).le hD'_le (abs_nonneg _)
        (by positivity : 0 ≤ Real.pi / 2)
    calc
      |Q - Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)|
        ≤ |Q| + |Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)| := abs_sub _ _
      _ = Q + |Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)| := by
          rw [abs_of_pos hQ_pos]
      _ ≤ 1 / 4 + (Real.pi / 2) * 2 := add_le_add hQ_le hprod
      _ = 1 / 4 + Real.pi := by ring
  have hD_lb : 1 / (4 * Real.pi) ≤ (1 + u ^ 2) * Q := by
    simpa [Q, mul_comm] using one_div_four_pi_le_one_sub_mul u
  have hD_pos : 0 < (1 + u ^ 2) * Q := lt_of_lt_of_le (by positivity) hD_lb
  have hD2_lb : 1 / (4 * Real.pi) ^ 2 ≤ ((1 + u ^ 2) * Q) ^ 2 := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hD_lb) 2
  have hterm2 : |(2 * (k : ℝ) / Real.pi ^ 2) *
      (Q - Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)) /
      ((1 + u ^ 2) * Q) ^ 2| ≤
      (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) / Real.pi ^ 2),
      abs_of_pos (sq_pos_of_pos hD_pos), div_le_iff₀ (sq_pos_of_pos hD_pos)]
    calc
      (2 * (k : ℝ) / Real.pi ^ 2) *
          |Q - Real.arctan u * (2 * u * Q - 2 * Real.arctan u / Real.pi ^ 2)|
        ≤ (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) :=
            mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2 *
            (1 / (4 * Real.pi) ^ 2) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]
      _ ≤ (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2 *
            ((1 + u ^ 2) * Q) ^ 2 :=
            mul_le_mul_of_nonneg_left hD2_lb (by positivity)
  rw [cauchyMedianScoreDeriv]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma continuous_neg_cauchyMedianScoreDeriv (k : ℕ) (θ : ℝ) :
    Continuous fun z ↦ -cauchyMedianScoreDeriv k (z - θ) := by
  dsimp only [cauchyMedianScoreDeriv]
  refine Continuous.neg ((Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity).add
    (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_))
  exact pow_ne_zero 2 (mul_ne_zero (by positivity)
    (quarter_sub_arctan_sq_div_pi_sq_pos' (z - θ)).ne')

private lemma integral_deriv_cauchyMedianScore_eq (k : ℕ) (θ : ℝ) :
    -∫ z, deriv (fun s ↦ cauchyMedianScore k s z) θ ∂(cauchyMedianMeasure k θ) =
      ∫ z, cauchyMedianScore k θ z * cauchyMedianScore k θ z ∂(cauchyMedianMeasure k θ) := by
  let Ak : ℝ := 3 * ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi) *
    (1 / 4) ^ k)
  let C'k : ℝ := 2 + (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2
  let bound : ℝ → ℝ := fun z ↦
    (C'k + (1 + 4 * (k : ℝ)) ^ 2) * Ak * Real.pi * cauchyPDFReal θ 1 z
  have hmean : ∀ s : ℝ, ∫ z, cauchyMedianScore k s z * cauchyMedianPDFReal k s z ∂volume = 0 := by
    intro s
    obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k s
    have hrew : ∫ z, cauchyMedianScore k s z * cauchyMedianPDFReal k s z ∂volume =
        ∫ z, cauchyMedianScore k s z ∂(cauchyMedianMeasure k s) := by
      rw [cauchyMedianMeasure_def,
        TauCeti.Probability.integral_withDensity_ofReal
          (measurable_cauchyMedianPDFReal k s).aemeasurable
          (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k s z).le)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [smul_eq_mul, mul_comm]
    rw [hrew, integral_congr_ae hu_ae.symm, hu.integral_eq_zero]
  have hfund := fundamentalEq_of_density (μ := volume)
    (p := cauchyMedianPDFReal k)
    (p' := fun s z ↦ cauchyMedianPDFReal k s z * cauchyMedianScore k s z)
    (g := cauchyMedianScore k)
    (g' := fun s z ↦ -cauchyMedianScoreDeriv k (z - s))
    (θ₀ := θ) (U := Metric.ball θ 1) (Metric.ball_mem_nhds θ zero_lt_one)
    (cauchyMedianPDFReal_pos k θ)
    (fun z s _ ↦ hasDerivAt_cauchyMedianPDFReal k z s)
    (fun z s _ ↦ hasDerivAt_cauchyMedianScore k z s)
    (Eventually.of_forall fun s ↦
      ((continuous_cauchyMedianScore k s).mul
        (continuous_cauchyMedianPDFReal k s)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
    (bound := bound)
    ((integrable_cauchyPDFReal θ).const_mul ((C'k + (1 + 4 * (k : ℝ)) ^ 2) * Ak * Real.pi))
    ?_ (Eventually.of_forall hmean)
  · have hderiv_pt : ∀ z, deriv (fun s ↦ cauchyMedianScore k s z) θ =
        -cauchyMedianScoreDeriv k (z - θ) :=
      fun z ↦ (hasDerivAt_cauchyMedianScore k z θ).deriv
    have hlog_pt : ∀ z, deriv (fun s ↦ Real.log (cauchyMedianPDFReal k s z)) θ =
        cauchyMedianScore k θ z :=
      fun z ↦ (hasDerivAt_log_cauchyMedianPDFReal k θ z).deriv
    rw [cauchyMedianMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_cauchyMedianPDFReal k θ).aemeasurable
        (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le),
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_cauchyMedianPDFReal k θ).aemeasurable
        (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)]
    simp_rw [smul_eq_mul]
    rw [show (fun z ↦ cauchyMedianPDFReal k θ z * deriv (fun s ↦ cauchyMedianScore k s z) θ) =
        fun z ↦ -cauchyMedianScoreDeriv k (z - θ) * cauchyMedianPDFReal k θ z by
          ext z; rw [hderiv_pt z]; ring,
      show (fun z ↦ cauchyMedianPDFReal k θ z *
          (cauchyMedianScore k θ z * cauchyMedianScore k θ z)) =
        fun z ↦ cauchyMedianScore k θ z * deriv (fun s ↦ Real.log (cauchyMedianPDFReal k s z)) θ *
          cauchyMedianPDFReal k θ z by
          ext z; rw [hlog_pt z]; ring]
    exact hfund
  · refine (integrable_cauchyMedianPDFReal k θ).const_mul (1 + 4 * (k : ℝ)) |>.mono'
      ((continuous_cauchyMedianScore k θ).mul
        (continuous_cauchyMedianPDFReal k θ)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyMedianPDFReal_pos k θ z)]
    exact mul_le_mul_of_nonneg_right (abs_cauchyMedianScore_le k θ z)
      (cauchyMedianPDFReal_pos k θ z).le
  · exact ((continuous_neg_cauchyMedianScoreDeriv k θ).mul
      (continuous_cauchyMedianPDFReal k θ)).aestronglyMeasurable
  · exact ((continuous_cauchyMedianScore k θ).mul
      ((continuous_cauchyMedianPDFReal k θ).mul
        (continuous_cauchyMedianScore k θ))).aestronglyMeasurable
  · refine (integrable_cauchyMedianPDFReal k θ).const_mul C'k |>.mono'
      ((continuous_neg_cauchyMedianScoreDeriv k θ).mul
        (continuous_cauchyMedianPDFReal k θ)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (cauchyMedianPDFReal_pos k θ z)]
    exact mul_le_mul_of_nonneg_right (abs_cauchyMedianScoreDeriv_le k (z - θ))
      (cauchyMedianPDFReal_pos k θ z).le
  · refine ae_of_all _ fun z s hs ↦ ?_
    have hs1 : |s - θ| ≤ 1 := (by simpa [Real.dist_eq] using hs : |s - θ| < 1).le
    have hp_le := cauchyMedianPDFReal_le_near k θ z s hs1
    have hp_nn : 0 ≤ cauchyMedianPDFReal k s z := (cauchyMedianPDFReal_pos k s z).le
    have hg'_le : |-cauchyMedianScoreDeriv k (z - s)| ≤ C'k := by
      rw [abs_neg]
      exact abs_cauchyMedianScoreDeriv_le k (z - s)
    have hg_sq : |cauchyMedianScore k s z| ^ 2 ≤ (1 + 4 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_cauchyMedianScore_le k s z) 2
    calc
      |-cauchyMedianScoreDeriv k (z - s) * cauchyMedianPDFReal k s z +
          cauchyMedianScore k s z * (cauchyMedianPDFReal k s z * cauchyMedianScore k s z)|
        ≤ |-cauchyMedianScoreDeriv k (z - s) * cauchyMedianPDFReal k s z| +
            |cauchyMedianScore k s z * (cauchyMedianPDFReal k s z * cauchyMedianScore k s z)| :=
            abs_add_le _ _
      _ = (|-cauchyMedianScoreDeriv k (z - s)| + |cauchyMedianScore k s z| ^ 2) *
            cauchyMedianPDFReal k s z := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_nn]
            ring
      _ ≤ (C'k + (1 + 4 * (k : ℝ)) ^ 2) * (Ak * ((z - θ) ^ 2 + 1)⁻¹) :=
            mul_le_mul (add_le_add hg'_le hg_sq) hp_le hp_nn (by positivity)
      _ = bound z := by
            dsimp only [bound]
            rw [cauchyPDFReal_def, NNReal.coe_one, one_pow, mul_one]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]

/-- The Cauchy median score `cauchyMedianScore k` belongs to $\mathcal{G}$ on $\mathbb{R}$. -/
theorem cauchyMedianScore_isGenEstimator (k : ℕ) :
    IsGenEstimator (cauchyMedianMeasure k) Set.univ
      (cauchyMedianScore k) (cauchyMedianScore k) := by
  rw [isGenEstimator_iff]
  refine ⟨fun θ _ ↦ measurable_cauchyMedianScore k θ, fun θ _ ↦ ?_,
    fun θ _ ↦ memLp_cauchyMedianScore k θ, fun z θ _ ↦ ?_,
    fun θ _ ↦ integral_deriv_cauchyMedianScore_eq k θ,
    fun θ _ ↦ integral_nonneg fun z ↦ mul_self_nonneg (cauchyMedianScore k θ z)⟩
  · obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
    rw [integral_congr_ae hu_ae.symm, hu.integral_eq_zero]
  · exact (hasDerivAt_cauchyMedianScore k z θ).differentiableAt.differentiableWithinAt

/-- The Cauchy median score attains the median Fisher information:
$\Lambda(\tilde{s})(\theta) = I_{\mathrm{med}}(\theta)$ for all `k : ℕ` and `θ : ℝ`. -/
theorem genEstimatorLambda_cauchyMedianScore (k : ℕ) (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ =
      (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
  have hI_pos : 0 < (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal :=
    fisherInfo_cauchyMedianMeasure_pos k θ
  have hvar_u : variance (u : ℝ → ℝ) (cauchyMedianMeasure k θ) =
      ∫ z, cauchyMedianScore k θ z * cauchyMedianScore k θ z ∂(cauchyMedianMeasure k θ) := by
    rw [variance_eq_integral (Lp.memLp u).aemeasurable, hu.integral_eq_zero]
    simp_rw [sub_zero, sq]
    exact integral_congr_ae (hu_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hscore'_eq : ∫ z, deriv (fun s ↦ cauchyMedianScore k s z) θ ∂(cauchyMedianMeasure k θ) =
      -variance (u : ℝ → ℝ) (cauchyMedianMeasure k θ) := by
    rw [hvar_u]
    linarith [integral_deriv_cauchyMedianScore_eq k θ]
  exact hu.genEstimatorLambda_eq_fisherInfo_of_score hI_pos hu_ae.symm hscore'_eq

/-- Standardized score $\tilde{s} = \ell'_{\mathrm{med}} / \sqrt{V(\ell'_{\mathrm{med}})}$ of
the Cauchy sample median for sample size $2k + 1$. -/
noncomputable def cauchyMedianStdScore (k : ℕ) (θ z : ℝ) : ℝ :=
  stdGenEstimator (cauchyMedianMeasure k) (cauchyMedianScore k) θ z

/-- Definitional unfolding of `cauchyMedianStdScore`. -/
lemma cauchyMedianStdScore_def (k : ℕ) :
    cauchyMedianStdScore k =
      stdGenEstimator (cauchyMedianMeasure k) (cauchyMedianScore k) := by
  rfl

/-- Pointwise evaluation of `cauchyMedianStdScore`. -/
@[simp, grind =]
theorem cauchyMedianStdScore_apply (k : ℕ) (θ z : ℝ) :
    cauchyMedianStdScore k θ z =
      stdGenEstimator (cauchyMedianMeasure k) (cauchyMedianScore k) θ z := by
  rfl

private lemma cauchyMedianMeasure_eq_map_add_const (k : ℕ) (θ : ℝ) :
    cauchyMedianMeasure k θ = (cauchyMedianMeasure k 0).map (fun w : ℝ ↦ w + θ) := by
  ext s hs
  have hm : Measurable (fun w : ℝ ↦ w + θ) := by fun_prop
  rw [Measure.map_apply hm hs, cauchyMedianMeasure_apply k θ hs,
    cauchyMedianMeasure_apply k 0 (hm hs), ← lintegral_indicator hs,
    ← lintegral_indicator (hm hs), ← lintegral_add_right_eq_self
      (s.indicator fun z ↦ ENNReal.ofReal (cauchyMedianPDFReal k θ z)) θ]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w + θ ∈ s <;> simp [hw, cauchyMedianPDFReal_apply]

private lemma cauchyMedianScore_add_right (k : ℕ) (θ w : ℝ) :
    cauchyMedianScore k θ (w + θ) = cauchyMedianScore k 0 w := by
  simp [cauchyMedianScore_apply]

/-- Translation invariance of the variance of the Cauchy sample median score:
$\mathrm{Var}_{P_{\mathrm{med},\theta}}(\ell'_{\mathrm{med}}(\theta)) =
\mathrm{Var}_{P_{\mathrm{med},0}}(\ell'_{\mathrm{med}}(0))$ for all $k \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem variance_cauchyMedianScore_eq_zero (k : ℕ) (θ : ℝ) :
    variance (cauchyMedianScore k θ) (cauchyMedianMeasure k θ) =
      variance (cauchyMedianScore k 0) (cauchyMedianMeasure k 0) := by
  have hm : Measurable (fun w : ℝ ↦ w + θ) := by fun_prop
  rw [cauchyMedianMeasure_eq_map_add_const k θ,
    variance_map (measurable_cauchyMedianScore k θ).aemeasurable hm.aemeasurable]
  congr 1
  ext w
  exact cauchyMedianScore_add_right k θ w

/-- Strict positivity of the variance of the Cauchy sample median score for all $k \in \mathbb{N}$
and $\theta \in \mathbb{R}$. -/
theorem variance_cauchyMedianScore_pos (k : ℕ) (θ : ℝ) :
    0 < variance (cauchyMedianScore k θ) (cauchyMedianMeasure k θ) := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
  rw [variance_congr hu_ae.symm, ← hu.toReal_fisherInfo_eq_variance]
  exact fisherInfo_cauchyMedianMeasure_pos k θ

private lemma integrable_deriv_cauchyMedianScore (k : ℕ) (θ : ℝ) :
    Integrable (fun z ↦ deriv (fun s ↦ cauchyMedianScore k s z) θ)
      (cauchyMedianMeasure k θ) := by
  have hderiv : (fun z ↦ deriv (fun s ↦ cauchyMedianScore k s z) θ) =
      fun z ↦ -cauchyMedianScoreDeriv k (z - θ) :=
    funext fun z ↦ (hasDerivAt_cauchyMedianScore k z θ).deriv
  rw [hderiv]
  refine Integrable.of_bound
    (continuous_neg_cauchyMedianScoreDeriv k θ).aestronglyMeasurable
    (2 + (2 * (k : ℝ) / Real.pi ^ 2) * (1 / 4 + Real.pi) * (4 * Real.pi) ^ 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_neg]
  exact abs_cauchyMedianScoreDeriv_le k (z - θ)

/-- The standardized Cauchy median score `cauchyMedianStdScore k` is equivalent (`GenEquiv`) to
the unstandardized score `cauchyMedianScore k` on $\mathbb{R}$. -/
theorem cauchyMedianStdScore_mem_genEquiv (k : ℕ) :
    GenEquiv Set.univ (cauchyMedianStdScore k) (cauchyMedianScore k) := by
  rw [cauchyMedianStdScore_def]
  refine genEquiv_stdGenEstimator ?_ fun θ _ ↦ variance_cauchyMedianScore_pos k θ
  have hconst : (fun θ : ℝ ↦ variance (cauchyMedianScore k θ) (cauchyMedianMeasure k θ)) =
      fun _ ↦ variance (cauchyMedianScore k 0) (cauchyMedianMeasure k 0) :=
    funext (variance_cauchyMedianScore_eq_zero k)
  rw [hconst]
  exact continuousOn_const

/-- The standardized Cauchy median score `cauchyMedianStdScore k` belongs to $\mathcal{G}$ on
$\mathbb{R}$. -/
theorem cauchyMedianStdScore_isGenEstimator (k : ℕ) :
    IsGenEstimator (cauchyMedianMeasure k) Set.univ (cauchyMedianScore k)
      (cauchyMedianStdScore k) := by
  rw [cauchyMedianStdScore_def]
  refine (cauchyMedianScore_isGenEstimator k).stdGenEstimator isOpen_univ
    (fun θ _ ↦ ?_) (fun θ _ ↦ integrable_deriv_cauchyMedianScore k θ)
    (fun θ _ ↦ variance_cauchyMedianScore_pos k θ) ?_
  · refine Integrable.of_bound (measurable_cauchyMedianScore k θ).aestronglyMeasurable
      (1 + 4 * (k : ℝ)) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_cauchyMedianScore_le k θ z
  · have hconst : (fun s : ℝ ↦ variance (cauchyMedianScore k s) (cauchyMedianMeasure k s)) =
        fun _ ↦ variance (cauchyMedianScore k 0) (cauchyMedianMeasure k 0) :=
      funext (variance_cauchyMedianScore_eq_zero k)
    rw [hconst]
    exact differentiableOn_const _

/-- The standardized Cauchy median score attains the median Fisher information:
$\Lambda(\tilde{s})(\theta) = I_{\mathrm{med}}(\theta)$ for all $k \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem genEstimatorLambda_cauchyMedianStdScore (k : ℕ) (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianStdScore k) θ =
      (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal := by
  have hcongr := genEstimatorLambda_congr_of_genEquiv isOpen_univ
    (cauchyMedianStdScore_mem_genEquiv k) (Set.mem_univ θ)
    ((cauchyMedianScore_isGenEstimator k).integral_eq_zero (Set.mem_univ θ))
    ((memLp_cauchyMedianScore k θ).integrable one_le_two)
    (fun z ↦ ((cauchyMedianStdScore_isGenEstimator k).differentiableOn z).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ θ)))
    (fun z ↦ ((cauchyMedianScore_isGenEstimator k).differentiableOn z).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ θ)))
    (integrable_deriv_cauchyMedianScore k θ)
  exact hcongr.trans (genEstimatorLambda_cauchyMedianScore k θ)

end Papers.arxiv_2208_03630
