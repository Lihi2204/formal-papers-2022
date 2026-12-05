module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Keplerian Anomaly Calculus, Delaunay Variables, Hansen Expansions, and First-Order $J_2$ Theory

This module develops the real-analytic Keplerian anomaly calculus, Delaunay coordinate identities,
convergent Hansen Fourier series, and the first-order Brouwer/Von Zeipel $J_2$ oblateness
perturbation theory (`\mathcal{H}_0, \mathcal{H}_1, \mathcal{K}_1, S_1`) for the artificial
satellite problem without drag.

## Main declarations

* `Papers.arxiv_2212_14243.keplerMap`, `Papers.arxiv_2212_14243.eccentricAnomaly`,
  `Papers.arxiv_2212_14243.bijective_keplerMap`, `Papers.arxiv_2212_14243.kepler_eq`,
  `Papers.arxiv_2212_14243.hasDerivAt_eccentricAnomaly_l`: Kepler's equation and eccentric
  anomaly.
* `Papers.arxiv_2212_14243.meanAnomalyOfTrue`, `Papers.arxiv_2212_14243.trueAnomaly`,
  `Papers.arxiv_2212_14243.meanAnomalyOfTrue_pi`,
  `Papers.arxiv_2212_14243.hasDerivAt_meanAnomalyOfTrue_e`,
  `Papers.arxiv_2212_14243.hasDerivAt_trueAnomaly_l`,
  `Papers.arxiv_2212_14243.hasDerivAt_trueAnomaly_e`,
  `Papers.arxiv_2212_14243.integral_meanAnomaly_eq_trueAnomaly`: mean-to-true anomaly bijection,
  eccentricity derivatives, and change-of-variables formula.
* `Papers.arxiv_2212_14243.delaunayEcc`, `Papers.arxiv_2212_14243.aOverR`,
  `Papers.arxiv_2212_14243.radiusRatio`, `Papers.arxiv_2212_14243.radiusRatio_eq_aOverR`,
  `Papers.arxiv_2212_14243.hasDerivAt_aOverR_e`,
  `Papers.arxiv_2212_14243.hasDerivAt_radiusRatio_L`,
  `Papers.arxiv_2212_14243.hasDerivAt_radiusRatio_G`,
  `Papers.arxiv_2212_14243.hasDerivAt_trueAnomaly_L`,
  `Papers.arxiv_2212_14243.hasDerivAt_trueAnomaly_G`: Delaunay eccentricity, radius ratio
  `a / r`, and partial derivatives with respect to `(L, G, l)`.
* `Papers.arxiv_2212_14243.keplerH0`, `Papers.arxiv_2212_14243.oblateH1`,
  `Papers.arxiv_2212_14243.hansenP`, `Papers.arxiv_2212_14243.hansenQ`,
  `Papers.arxiv_2212_14243.hasSum_aOverR_cube`,
  `Papers.arxiv_2212_14243.hasSum_aOverR_cube_cos`: $J_2$ Hamiltonian and pointwise convergent
  Hansen Fourier expansions.
* `Papers.arxiv_2212_14243.brouwerK1`, `Papers.arxiv_2212_14243.secular_oblateH1_eq_brouwerK1`,
  `Papers.arxiv_2212_14243.doubleAvg_oblateH1_eq_brouwerK1`,
  `Papers.arxiv_2212_14243.brouwerS1`, `Papers.arxiv_2212_14243.hasDerivAt_brouwerS1_l`,
  `Papers.arxiv_2212_14243.brouwerS1_solves_homological`,
  `Papers.arxiv_2212_14243.hasDerivAt_brouwerS1_g`,
  `Papers.arxiv_2212_14243.brouwerS1Paper`,
  `Papers.arxiv_2212_14243.brouwerS1_paper_typo_counterexample`: first-order secular Hamiltonian
  `\mathcal{K}_1`, closed-form generating function `S_1`, and counterexample to the missing factor
  `e` in the printed `\sin(2g + 3\nu)` term.

## Source correspondence

Formalizes Section 4 (lines 686--905) of Niccolò Pilloni and Claudio Saccon,
*On an analytical method for the satellite problem revisited*, `arXiv:2212.14243v1`:
* `\label{eqn:series-espansion-1}`: `hansenP`, `hansenP_zero`, `hansenP_zero_delaunay`,
  `hasSum_aOverR_cube`.
* `\label{eqn:series-espansion-2}`: `hansenQ`, `hansenQ_zero`, `hasSum_aOverR_cube_cos`.
* `\label{eqn:expression-of-K1-I}`: `brouwerK1`, `secular_oblateH1_eq_brouwerK1`,
  `doubleAvg_oblateH1_eq_brouwerK1`.
* `\label{eqn:condition-on-S1-I}`: `hasDerivAt_brouwerS1_l`, `brouwerS1_solves_homological`.
* `\label{eqn:change-of-variable-l-nu}`: `hasDerivAt_meanAnomalyOfTrue`, `radiusRatio_eq_aOverR`,
  `integral_meanAnomaly_eq_trueAnomaly`.

## Formalization Notes

* In `arXiv:2212.14243v1` (line 901), the closed-form expression for `S_1` prints
  `\frac{1}{2}\sin(2g + 3\nu)` instead of `\frac{e}{2}\sin(2g + 3\nu)`. The repaired expression is
  formalized as `brouwerS1` and satisfies `\label{eqn:condition-on-S1-I}`
  (`hasDerivAt_brouwerS1_l`, `brouwerS1_solves_homological`), while
  `brouwerS1_paper_typo_counterexample` exhibits an explicit witness showing that the printed
  formula `brouwerS1Paper` does not satisfy `\label{eqn:condition-on-S1-I}`.
-/

namespace Papers.arxiv_2212_14243

open Filter MeasureTheory Topology
open scoped Real Interval

public section

/-! ### Part 1: Keplerian Anomaly Calculus -/
section KeplerEquation
/-- Kepler's map `E ↦ E - e * sin E` sending eccentric anomaly to mean anomaly. -/
noncomputable def keplerMap (e E : ℝ) : ℝ := E - e * Real.sin E
/-- Definitional equation for `keplerMap`. -/
theorem keplerMap_def (e E : ℝ) : keplerMap e E = E - e * Real.sin E := (rfl)
@[simp, grind =] theorem keplerMap_zero (e : ℝ) : keplerMap e 0 = 0 := by simp [keplerMap]
@[simp, grind =] theorem keplerMap_neg (e E : ℝ) : keplerMap e (-E) = -keplerMap e E := by
  simp [keplerMap]; ring
@[simp, grind =] theorem keplerMap_add_two_pi (e E : ℝ) :
    keplerMap e (E + 2 * Real.pi) = keplerMap e E + 2 * Real.pi := by
  simp [keplerMap, Real.sin_add_two_pi]; ring
@[simp, grind =] theorem keplerMap_two_pi (e : ℝ) : keplerMap e (2 * Real.pi) = 2 * Real.pi := by
  simpa using keplerMap_add_two_pi e 0
/-- Derivative of Kepler's map with respect to eccentric anomaly. -/
theorem hasDerivAt_keplerMap (e E : ℝ) : HasDerivAt (keplerMap e) (1 - e * Real.cos E) E :=
  (hasDerivAt_id E).sub ((Real.hasDerivAt_sin E).const_mul e)
private lemma one_sub_mul_cos_pos {e : ℝ} (he : |e| < 1) (x : ℝ) : 0 < 1 - e * Real.cos x := by
  have h1 := (abs_mul e (Real.cos x)).trans_le
    (mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one x))
  linarith [le_abs_self (e * Real.cos x)]
private lemma one_add_mul_cos_pos {e : ℝ} (he : |e| < 1) (x : ℝ) : 0 < 1 + e * Real.cos x := by
  have h1 := (abs_mul e (Real.cos x)).trans_le
    (mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one x))
  linarith [neg_le_abs (e * Real.cos x)]
private lemma one_sub_sq_pos {e : ℝ} (he : |e| < 1) : 0 < 1 - e ^ 2 := by
  nlinarith [sq_abs e, abs_nonneg e]
/-- For `|e| < 1`, Kepler's map `E ↦ E - e * sin E` is strictly increasing. -/
theorem strictMono_keplerMap {e : ℝ} (he : |e| < 1) : StrictMono (keplerMap e) :=
  strictMono_of_deriv_pos fun E ↦ (hasDerivAt_keplerMap e E).deriv ▸ one_sub_mul_cos_pos he E
/-- Kepler's map `E ↦ E - e * sin E` is surjective onto `ℝ`. -/
theorem surjective_keplerMap (e : ℝ) : Function.Surjective (keplerMap e) := by
  have hcont := continuous_iff_continuousAt.2 fun E ↦ (hasDerivAt_keplerMap e E).continuousAt
  intro l
  have hb : ∀ E : ℝ, |e * Real.sin E| ≤ |e| := fun E ↦
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg e) (Real.abs_sin_le_one E))
  have hle : keplerMap e (l - |e|) ≤ l := by
    simp only [keplerMap]; linarith [neg_le_abs (e * Real.sin (l - |e|)), hb (l - |e|)]
  have hge : l ≤ keplerMap e (l + |e|) := by
    simp only [keplerMap]; linarith [le_abs_self (e * Real.sin (l + |e|)), hb (l + |e|)]
  have hsub := intermediate_value_Icc (by linarith [abs_nonneg e]) hcont.continuousOn ⟨hle, hge⟩
  exact ⟨hsub.choose, hsub.choose_spec.2⟩
/-- For `|e| < 1`, Kepler's map `E ↦ E - e * sin E` is bijective on `ℝ`. -/
theorem bijective_keplerMap {e : ℝ} (he : |e| < 1) : Function.Bijective (keplerMap e) :=
  ⟨(strictMono_keplerMap he).injective, surjective_keplerMap e⟩
/-- Eccentric anomaly `E(e, l)` defined as the functional inverse of Kepler's map. -/
noncomputable def eccentricAnomaly (e l : ℝ) : ℝ := Function.invFun (keplerMap e) l
/-- Definitional equation for `eccentricAnomaly`. -/
theorem eccentricAnomaly_def (e l : ℝ) :
    eccentricAnomaly e l = Function.invFun (keplerMap e) l := (rfl)
/-- Kepler's equation `E(e, l) - e * sin E(e, l) = l`. -/
theorem kepler_eq (e l : ℝ) : eccentricAnomaly e l - e * Real.sin (eccentricAnomaly e l) = l :=
  Function.rightInverse_invFun (surjective_keplerMap e) l
/-- Left inverse identity `E(e, keplerMap e E) = E` for `|e| < 1`. -/
theorem eccentricAnomaly_keplerMap {e : ℝ} (he : |e| < 1) (E : ℝ) :
    eccentricAnomaly e (keplerMap e E) = E :=
  Function.leftInverse_invFun (strictMono_keplerMap he).injective E
@[simp, grind =] theorem eccentricAnomaly_zero {e : ℝ} (he : |e| < 1) : eccentricAnomaly e 0 = 0 :=
  by simpa only [keplerMap_zero] using eccentricAnomaly_keplerMap he 0
@[simp, grind =] theorem eccentricAnomaly_neg {e : ℝ} (he : |e| < 1) (l : ℝ) :
    eccentricAnomaly e (-l) = -eccentricAnomaly e l := by
  apply (strictMono_keplerMap he).injective
  rw [keplerMap_neg, keplerMap_def, keplerMap_def, kepler_eq, kepler_eq]
@[simp, grind =] theorem eccentricAnomaly_add_two_pi {e : ℝ} (he : |e| < 1) (l : ℝ) :
    eccentricAnomaly e (l + 2 * Real.pi) = eccentricAnomaly e l + 2 * Real.pi := by
  apply (strictMono_keplerMap he).injective
  rw [keplerMap_add_two_pi, keplerMap_def, keplerMap_def, kepler_eq, kepler_eq]
/-- For `|e| < 1`, eccentric anomaly is strictly increasing in mean anomaly. -/
theorem strictMono_eccentricAnomaly {e : ℝ} (he : |e| < 1) : StrictMono (eccentricAnomaly e) := by
  intro a b hab; by_contra h
  have := (strictMono_keplerMap he).monotone (le_of_not_gt h)
  rw [keplerMap_def, keplerMap_def, kepler_eq, kepler_eq] at this; linarith
/-- For `|e| < 1`, eccentric anomaly is continuous in mean anomaly. -/
theorem continuous_eccentricAnomaly {e : ℝ} (he : |e| < 1) : Continuous (eccentricAnomaly e) := by
  let iso : ℝ ≃o ℝ := (strictMono_keplerMap he).orderIsoOfSurjective _ (surjective_keplerMap e)
  have heq : eccentricAnomaly e = iso.symm := funext fun l ↦ by
    apply (strictMono_keplerMap he).injective
    change keplerMap e (eccentricAnomaly e l) = iso (iso.symm l)
    rw [iso.apply_symm_apply, keplerMap_def, kepler_eq]
  exact heq ▸ iso.toHomeomorph.symm.continuous
/-- Derivative of eccentric anomaly with respect to mean anomaly `l`. -/
theorem hasDerivAt_eccentricAnomaly_l {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasDerivAt (eccentricAnomaly e) (1 - e * Real.cos (eccentricAnomaly e l))⁻¹ l :=
  (hasDerivAt_keplerMap e (eccentricAnomaly e l)).of_local_left_inverse
    (continuous_eccentricAnomaly he).continuousAt (one_sub_mul_cos_pos he _).ne'
    (Filter.Eventually.of_forall fun y ↦ kepler_eq e y)
end KeplerEquation
section TrueAnomaly
/-- Mean anomaly `l(e, ν)` expressed as the Keplerian area integral of the true anomaly `ν`. -/
noncomputable def meanAnomalyOfTrue (e ν : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ν, Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2
/-- Definitional equation for `meanAnomalyOfTrue`. -/
theorem meanAnomalyOfTrue_def (e ν : ℝ) :
    meanAnomalyOfTrue e ν =
      ∫ t in (0 : ℝ)..ν, Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2 := (rfl)
private lemma continuous_meanAnomalyIntegrand {e : ℝ} (he : |e| < 1) :
    Continuous (fun t : ℝ ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2) :=
  continuous_const.div (by fun_prop) fun t ↦ pow_ne_zero 2 (one_add_mul_cos_pos he t).ne'
/-- Derivative of `meanAnomalyOfTrue e` with respect to true anomaly `ν`. -/
theorem hasDerivAt_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) (ν : ℝ) :
    HasDerivAt (meanAnomalyOfTrue e)
      (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2) ν :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_meanAnomalyIntegrand he).intervalIntegrable 0 ν)
    ((continuous_meanAnomalyIntegrand he).stronglyMeasurableAtFilter volume (𝓝 ν))
    (continuous_meanAnomalyIntegrand he).continuousAt
/-- For `|e| < 1`, `meanAnomalyOfTrue e` is continuous. -/
theorem continuous_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) : Continuous (meanAnomalyOfTrue e) :=
  continuous_iff_continuousAt.2 fun ν ↦ (hasDerivAt_meanAnomalyOfTrue he ν).continuousAt
/-- For `|e| < 1`, `meanAnomalyOfTrue e` is strictly increasing. -/
theorem strictMono_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) : StrictMono (meanAnomalyOfTrue e) :=
  strictMono_of_deriv_pos fun ν ↦ (hasDerivAt_meanAnomalyOfTrue he ν).deriv ▸
    div_pos (pow_pos (Real.sqrt_pos.2 (one_sub_sq_pos he)) 3)
      (pow_pos (one_add_mul_cos_pos he ν) 2)
@[simp, grind =] theorem meanAnomalyOfTrue_zero (e : ℝ) : meanAnomalyOfTrue e 0 = 0 := by
  simp [meanAnomalyOfTrue]
@[simp, grind =] theorem meanAnomalyOfTrue_neg (e ν : ℝ) :
    meanAnomalyOfTrue e (-ν) = -meanAnomalyOfTrue e ν := by
  simp only [meanAnomalyOfTrue]
  have h := intervalIntegral.integral_comp_neg
    (f := fun t ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2) (a := 0) (b := -ν)
  simp only [neg_zero, neg_neg, Real.cos_neg] at h; rw [h, intervalIntegral.integral_symm]
private lemma hasDerivAt_meanAnomalyAntideriv {e : ℝ} (he : |e| < 1) {t : ℝ}
    (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (fun x ↦ 2 * Real.arctan (Real.sqrt ((1 - e) / (1 + e)) * Real.tan (x / 2)) -
      e * Real.sqrt (1 - e ^ 2) * Real.sin x / (1 + e * Real.cos x))
      (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2) t := by
  have he1 : 0 < 1 + e := by linarith [(abs_lt.1 he).1]
  have he2 : 0 < 1 - e := by linarith [(abs_lt.1 he).2]
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  set k := Real.sqrt ((1 - e) / (1 + e))
  have hk_sq : k ^ 2 = (1 - e) / (1 + e) := Real.sq_sqrt (div_nonneg he2.le he1.le)
  have hk_mul : k * (1 + e) = Real.sqrt (1 - e ^ 2) := by
    rw [← (Real.sqrt_sq he1.le), ← Real.sqrt_mul (div_nonneg he2.le he1.le)]
    congr 1; field_simp [he1.ne']; ring
  have htan : HasDerivAt (fun x ↦ Real.tan (x / 2)) (1 / Real.cos (t / 2) ^ 2 * (1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_tan ht) ((hasDerivAt_id t).div_const 2)
  have harc : HasDerivAt (fun x ↦ 2 * Real.arctan (k * Real.tan (x / 2)))
      (2 * (1 / (1 + (k * Real.tan (t / 2)) ^ 2) * (k * (1 / Real.cos (t / 2) ^ 2 * (1 / 2))))) t :=
    ((htan.const_mul k).arctan).const_mul 2
  have hden_pos : 0 < 1 + e * Real.cos t := one_add_mul_cos_pos he t
  have hnum2 : HasDerivAt (fun x ↦ e * Real.sqrt (1 - e ^ 2) * Real.sin x) _ t :=
    ((hasDerivAt_id t).sin).const_mul (e * Real.sqrt (1 - e ^ 2))
  have hden2 : HasDerivAt (fun x ↦ 1 + e * Real.cos x) _ t :=
    (((hasDerivAt_id t).cos).const_mul e).const_add 1
  have hdiff : HasDerivAt (fun x ↦ 2 * Real.arctan (k * Real.tan (x / 2)) -
      e * Real.sqrt (1 - e ^ 2) * Real.sin x / (1 + e * Real.cos x)) _ t :=
    harc.sub (hnum2.div hden2 hden_pos.ne')
  convert hdiff using 1
  have hcos_t : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    simpa [show 2 * (t / 2) = t by ring] using Real.cos_two_mul' (t / 2)
  have hden_eq : (1 + (k * Real.tan (t / 2)) ^ 2) * Real.cos (t / 2) ^ 2 =
      (1 + e * Real.cos t) / (1 + e) := by
    rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq]; field_simp [ht, he1.ne']
    nlinarith [hcos_t, Real.sin_sq_add_cos_sq (t / 2)]
  have hnz : 1 + (k * Real.tan (t / 2)) ^ 2 ≠ 0 := by positivity
  have hterm1 :
      2 * (1 / (1 + (k * Real.tan (t / 2)) ^ 2) * (k * (1 / Real.cos (t / 2) ^ 2 * (1 / 2)))) =
        Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos t) := by
    rw [show 2 * (1 / (1 + (k * Real.tan (t / 2)) ^ 2) *
        (k * (1 / Real.cos (t / 2) ^ 2 * (1 / 2)))) =
        k / ((1 + (k * Real.tan (t / 2)) ^ 2) * Real.cos (t / 2) ^ 2) by field_simp [hnz, ht],
      hden_eq, div_div_eq_mul_div, hk_mul]
  simp only [id_eq]; rw [hterm1, pow_succ (Real.sqrt (1 - e ^ 2)) 2, Real.sq_sqrt h1e2.le]
  field_simp [hden_pos.ne']; nlinarith [Real.sin_sq_add_cos_sq t]
/-- Exact half-period value `meanAnomalyOfTrue e π = π` for `|e| < 1`. -/
theorem meanAnomalyOfTrue_pi {e : ℝ} (he : |e| < 1) : meanAnomalyOfTrue e Real.pi = Real.pi := by
  set k := Real.sqrt ((1 - e) / (1 + e))
  have he1 : 0 < 1 + e := by linarith [(abs_lt.1 he).1]
  have he2 : 0 < 1 - e := by linarith [(abs_lt.1 he).2]
  have hk_pos : 0 < k := Real.sqrt_pos.2 (div_pos he2 he1)
  let F : ℝ → ℝ := fun x ↦ 2 * Real.arctan (k * Real.tan (x / 2)) -
    e * Real.sqrt (1 - e ^ 2) * Real.sin x / (1 + e * Real.cos x)
  have hFeq : ∀ b ∈ Set.Ico (0 : ℝ) Real.pi, meanAnomalyOfTrue e b = F b := fun b hb ↦ by
    rw [meanAnomalyOfTrue_def]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (f := F)
      (f' := fun t ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hb.1] at hx
        exact hasDerivAt_meanAnomalyAntideriv he (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hb.2]⟩).ne')
      ((continuous_meanAnomalyIntegrand he).intervalIntegrable 0 b)
    have hF0 : F 0 = 0 := by simp [F]
    linarith [hftc, hF0]
  have hleft : Tendsto (meanAnomalyOfTrue e) (𝓝[<] Real.pi) (𝓝 (meanAnomalyOfTrue e Real.pi)) :=
    (continuous_meanAnomalyOfTrue he).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_ev : F =ᶠ[𝓝[<] Real.pi] meanAnomalyOfTrue e := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb using (hFeq b ⟨hb.1.le, hb.2⟩).symm
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x / 2 < Real.pi / 2; linarith [show x < Real.pi from hx]
  have htan_top : Tendsto (fun x : ℝ ↦ Real.tan (x / 2)) (𝓝[<] Real.pi) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
          with y hy using Real.cos_pos_of_mem_Ioo hy
    have hdiv : Tendsto (fun y : ℝ ↦ Real.sin y / Real.cos y) (𝓝[<] (Real.pi / 2)) atTop := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)
    exact (funext fun x ↦ Real.tan_eq_sin_div_cos (x / 2)) ▸ hdiv.comp hhalf
  have ha : Tendsto (fun x : ℝ ↦ Real.arctan (k * Real.tan (x / 2)))
      (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.1
      (Real.tendsto_arctan_atTop.comp (Filter.Tendsto.const_mul_atTop hk_pos htan_top))).1
  have harc :
      Tendsto (fun x : ℝ ↦ 2 * Real.arctan (k * Real.tan (x / 2))) (𝓝[<] Real.pi) (𝓝 Real.pi) := by
    simpa [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] using ha.const_mul 2
  have hrem : Tendsto (fun x ↦ e * Real.sqrt (1 - e ^ 2) * Real.sin x / (1 + e * Real.cos x))
      (𝓝[<] Real.pi) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun x : ℝ ↦ e * Real.sqrt (1 - e ^ 2) * Real.sin x / (1 + e * Real.cos x)) Real.pi :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (one_add_mul_cos_pos he Real.pi).ne'
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto F (𝓝[<] Real.pi) (𝓝 Real.pi) := by simpa [sub_zero] using harc.sub hrem
  exact tendsto_nhds_unique hleft (hF_lim.congr' hF_ev)
/-- Exact full-period value `meanAnomalyOfTrue e (2π) = 2π` for `|e| < 1`. -/
@[simp, grind =] theorem meanAnomalyOfTrue_two_pi {e : ℝ} (he : |e| < 1) :
    meanAnomalyOfTrue e (2 * Real.pi) = 2 * Real.pi := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by simp [g, Real.cos_add_two_pi]
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (continuous_meanAnomalyIntegrand he).intervalIntegrable a b
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [meanAnomalyOfTrue_def]; change ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 2 * Real.pi
  rw [hshift,
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi),
    intervalIntegral.integral_symm 0 (-Real.pi)]
  have hneg : -(∫ t in (0 : ℝ)..(-Real.pi), g t) = Real.pi := by
    change -meanAnomalyOfTrue e (-Real.pi) = Real.pi
    rw [meanAnomalyOfTrue_neg, neg_neg, meanAnomalyOfTrue_pi he]
  have hpos : ∫ t in (0 : ℝ)..Real.pi, g t = Real.pi := meanAnomalyOfTrue_pi he
  linarith
/-- Quasi-periodicity `meanAnomalyOfTrue e (ν + 2π) = meanAnomalyOfTrue e ν + 2π` for `|e| < 1`. -/
@[simp, grind =] theorem meanAnomalyOfTrue_add_two_pi {e : ℝ} (he : |e| < 1) (ν : ℝ) :
    meanAnomalyOfTrue e (ν + 2 * Real.pi) = meanAnomalyOfTrue e ν + 2 * Real.pi := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by simp [g, Real.cos_add_two_pi]
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (continuous_meanAnomalyIntegrand he).intervalIntegrable a b
  change ∫ t in (0 : ℝ)..(ν + 2 * Real.pi), g t = (∫ t in (0 : ℝ)..ν, g t) + 2 * Real.pi
  rw [hper.intervalIntegral_add_eq_add 0 ν hint, zero_add]
  exact congrArg _ (meanAnomalyOfTrue_two_pi he)
/-- For `|e| < 1`, `meanAnomalyOfTrue e` is surjective onto `ℝ`. -/
theorem surjective_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) :
    Function.Surjective (meanAnomalyOfTrue e) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos t) ^ 2
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by simp [g, Real.cos_add_two_pi]
  have h2pi : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    change 0 < meanAnomalyOfTrue e (2 * Real.pi); rw [meanAnomalyOfTrue_two_pi he]; positivity
  have htop : Tendsto (meanAnomalyOfTrue e) atTop atTop :=
    hper.tendsto_atTop_intervalIntegral_of_pos h2pi (by positivity)
  have hbot : Tendsto (meanAnomalyOfTrue e) atBot atBot :=
    hper.tendsto_atBot_intervalIntegral_of_pos h2pi (by positivity)
  intro l
  obtain ⟨a, ha⟩ := (htop.eventually_ge_atTop l).exists
  obtain ⟨b, hb⟩ := (hbot.eventually_le_atBot l).exists
  have hba : b ≤ a := by by_contra h; linarith [strictMono_meanAnomalyOfTrue he (lt_of_not_ge h)]
  have hsub := intermediate_value_Icc hba (continuous_meanAnomalyOfTrue he).continuousOn ⟨hb, ha⟩
  exact ⟨hsub.choose, hsub.choose_spec.2⟩
/-- For `|e| < 1`, `meanAnomalyOfTrue e` is bijective on `ℝ`. -/
theorem bijective_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) :
    Function.Bijective (meanAnomalyOfTrue e) :=
  ⟨(strictMono_meanAnomalyOfTrue he).injective, surjective_meanAnomalyOfTrue he⟩
private lemma hasDerivAt_meanAnomalyIntegrand_e {e : ℝ} (he : |e| < 1) (t : ℝ) :
    HasDerivAt (fun e' ↦ Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos t) ^ 2)
      (Real.sqrt (1 - e ^ 2) * (-3 * e - (2 + e ^ 2) * Real.cos t) /
        (1 + e * Real.cos t) ^ 3) e := by
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  have hden : 0 < 1 + e * Real.cos t := one_add_mul_cos_pos he t
  have hsq : HasDerivAt (fun e' ↦ 1 - e' ^ 2) (-(2 * e)) e := by
    simpa using (hasDerivAt_pow 2 e).const_sub (1 : ℝ)
  have hnum : HasDerivAt (fun e' ↦ Real.sqrt (1 - e' ^ 2) ^ 3) _ e := (hsq.sqrt h1e2.ne').pow 3
  have hden2 : HasDerivAt (fun e' ↦ (1 + e' * Real.cos t) ^ 2) _ e :=
    (((hasDerivAt_id e).mul_const (Real.cos t)).const_add (1 : ℝ)).pow 2
  convert hnum.div hden2 (pow_ne_zero 2 hden.ne') using 1
  have hsqrt_pos : Real.sqrt (1 - e ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1e2).ne'
  norm_num; field_simp [hden.ne', hsqrt_pos]; rw [Real.sq_sqrt h1e2.le]; ring
private lemma hasDerivAt_meanAnomalyDerivEAntideriv {e : ℝ} (he : |e| < 1) (t : ℝ) :
    HasDerivAt (fun x ↦ -(2 + e * Real.cos x) * Real.sqrt (1 - e ^ 2) * Real.sin x /
      (1 + e * Real.cos x) ^ 2)
      (Real.sqrt (1 - e ^ 2) * (-3 * e - (2 + e ^ 2) * Real.cos t) /
        (1 + e * Real.cos t) ^ 3) t := by
  have hden : 0 < 1 + e * Real.cos t := one_add_mul_cos_pos he t
  have h1 : HasDerivAt (fun x ↦ -(2 + e * Real.cos x) * Real.sqrt (1 - e ^ 2)) _ t :=
    (((((hasDerivAt_id t).cos).const_mul e).const_add 2).neg).mul_const (Real.sqrt (1 - e ^ 2))
  have hnum : HasDerivAt (fun x ↦ -(2 + e * Real.cos x) * Real.sqrt (1 - e ^ 2) * Real.sin x)
      _ t := h1.mul ((hasDerivAt_id t).sin)
  have hden2 : HasDerivAt (fun x ↦ (1 + e * Real.cos x) ^ 2) _ t :=
    ((((hasDerivAt_id t).cos).const_mul e).const_add 1).pow 2
  convert hnum.div hden2 (pow_ne_zero 2 hden.ne') using 1
  have hsin2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  norm_num; field_simp [hden.ne']; rw [hsin2]; ring
/-- Exact derivative of `meanAnomalyOfTrue` with respect to eccentricity `e`. -/
theorem hasDerivAt_meanAnomalyOfTrue_e {e : ℝ} (he : |e| < 1) (ν : ℝ) :
    HasDerivAt (fun e' ↦ meanAnomalyOfTrue e' ν)
      (-(2 + e * Real.cos ν) * Real.sqrt (1 - e ^ 2) * Real.sin ν /
        (1 + e * Real.cos ν) ^ 2) e := by
  let F : ℝ → ℝ → ℝ := fun e' t ↦ Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos t) ^ 2
  let F' : ℝ → ℝ → ℝ := fun e' t ↦
    Real.sqrt (1 - e' ^ 2) * (-3 * e' - (2 + e' ^ 2) * Real.cos t) / (1 + e' * Real.cos t) ^ 3
  set δ : ℝ := (1 - |e|) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hball_lt : ∀ e' ∈ Metric.ball e δ, |e'| < 1 ∧ δ ≤ 1 - |e'| := fun e' he' ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at he'
    have habs : |e'| ≤ |e| + |e' - e| := by simpa only [add_sub_cancel] using abs_add_le e (e' - e)
    rw [hδ_def] at he' ⊢; constructor <;> linarith
  have hF'_cont : Continuous (F' e) :=
    Continuous.div (by fun_prop) (by fun_prop) fun t ↦ pow_ne_zero 3 (one_add_mul_cos_pos he t).ne'
  have hderiv : HasDerivAt (fun e' ↦ ∫ t in (0 : ℝ)..ν, F e' t) (∫ t in (0 : ℝ)..ν, F' e t) e := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds e hδ) (F := F) (F' := F') (bound := fun _ ↦ 6 / δ ^ 3)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds e hδ] with e' he'
      exact (continuous_meanAnomalyIntegrand (hball_lt e' he').1).aestronglyMeasurable
    · exact (continuous_meanAnomalyIntegrand he).intervalIntegrable 0 ν
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t _ e' he' ↦ ?_
      obtain ⟨he'1, he'δ⟩ := hball_lt e' he'
      have hden_ge : δ ≤ 1 + e' * Real.cos t := by
        have hc := (abs_mul e' (Real.cos t)).trans_le
          (mul_le_of_le_one_right (abs_nonneg e') (Real.abs_cos_le_one t))
        linarith [neg_le_abs (e' * Real.cos t)]
      have hsqrt_le : Real.sqrt (1 - e' ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith [sq_nonneg e'])
      have hnum_le : |Real.sqrt (1 - e' ^ 2) * (-3 * e' - (2 + e' ^ 2) * Real.cos t)| ≤ 6 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : |-3 * e'| ≤ 3 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
        have h2 : |(2 + e' ^ 2) * Real.cos t| ≤ 3 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have he2 : e' ^ 2 ≤ 1 := by nlinarith [sq_abs e', abs_nonneg e']
          nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
        have hmid : |-3 * e' - (2 + e' ^ 2) * Real.cos t| ≤ 6 := (abs_sub _ _).trans (by linarith)
        nlinarith [abs_nonneg (-3 * e' - (2 + e' ^ 2) * Real.cos t)]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (lt_of_lt_of_le hδ hden_ge) 3)]
      exact div_le_div₀ (by norm_num) hnum_le (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le hden_ge 3)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ e' he' ↦
        hasDerivAt_meanAnomalyIntegrand_e (hball_lt e' he').1 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ν)
    (f := fun x ↦ -(2 + e * Real.cos x) * Real.sqrt (1 - e ^ 2) * Real.sin x /
      (1 + e * Real.cos x) ^ 2)
    (f' := F' e) (fun x _ ↦ hasDerivAt_meanAnomalyDerivEAntideriv he x)
    (hF'_cont.intervalIntegrable 0 ν)
  simp only [Real.sin_zero, mul_zero, zero_div, sub_zero] at hftc
  simpa [meanAnomalyOfTrue_def, F, hftc] using hderiv
/-- True anomaly `ν(e, l)` defined as the functional inverse of `meanAnomalyOfTrue e`. -/
noncomputable def trueAnomaly (e l : ℝ) : ℝ := Function.invFun (meanAnomalyOfTrue e) l
/-- Definitional equation for `trueAnomaly`. -/
theorem trueAnomaly_def (e l : ℝ) :
    trueAnomaly e l = Function.invFun (meanAnomalyOfTrue e) l := (rfl)
/-- Right inverse identity `meanAnomalyOfTrue e (trueAnomaly e l) = l` for `|e| < 1`. -/
@[simp, grind =] theorem meanAnomalyOfTrue_trueAnomaly {e : ℝ} (he : |e| < 1) (l : ℝ) :
    meanAnomalyOfTrue e (trueAnomaly e l) = l :=
  Function.rightInverse_invFun (surjective_meanAnomalyOfTrue he) l
/-- Left inverse identity `trueAnomaly e (meanAnomalyOfTrue e ν) = ν` for `|e| < 1`. -/
@[simp, grind =] theorem trueAnomaly_meanAnomalyOfTrue {e : ℝ} (he : |e| < 1) (ν : ℝ) :
    trueAnomaly e (meanAnomalyOfTrue e ν) = ν :=
  Function.leftInverse_invFun (strictMono_meanAnomalyOfTrue he).injective ν
@[simp, grind =] theorem trueAnomaly_zero {e : ℝ} (he : |e| < 1) : trueAnomaly e 0 = 0 := by
  simpa only [meanAnomalyOfTrue_zero] using trueAnomaly_meanAnomalyOfTrue he 0
@[simp, grind =] theorem trueAnomaly_neg {e : ℝ} (he : |e| < 1) (l : ℝ) :
    trueAnomaly e (-l) = -trueAnomaly e l := by
  apply (strictMono_meanAnomalyOfTrue he).injective
  rw [meanAnomalyOfTrue_neg, meanAnomalyOfTrue_trueAnomaly he, meanAnomalyOfTrue_trueAnomaly he]
@[simp, grind =] theorem trueAnomaly_pi {e : ℝ} (he : |e| < 1) :
    trueAnomaly e Real.pi = Real.pi := by
  simpa only [meanAnomalyOfTrue_pi he] using trueAnomaly_meanAnomalyOfTrue he Real.pi
@[simp, grind =] theorem trueAnomaly_add_two_pi {e : ℝ} (he : |e| < 1) (l : ℝ) :
    trueAnomaly e (l + 2 * Real.pi) = trueAnomaly e l + 2 * Real.pi := by
  apply (strictMono_meanAnomalyOfTrue he).injective
  rw [meanAnomalyOfTrue_add_two_pi he, meanAnomalyOfTrue_trueAnomaly he,
    meanAnomalyOfTrue_trueAnomaly he]
@[simp, grind =] theorem trueAnomaly_two_pi {e : ℝ} (he : |e| < 1) :
    trueAnomaly e (2 * Real.pi) = 2 * Real.pi := by
  simpa only [meanAnomalyOfTrue_two_pi he] using trueAnomaly_meanAnomalyOfTrue he (2 * Real.pi)
/-- For `|e| < 1`, true anomaly is strictly increasing in mean anomaly. -/
theorem strictMono_trueAnomaly {e : ℝ} (he : |e| < 1) : StrictMono (trueAnomaly e) := by
  intro a b hab; by_contra h
  have := (strictMono_meanAnomalyOfTrue he).monotone (le_of_not_gt h)
  rw [meanAnomalyOfTrue_trueAnomaly he, meanAnomalyOfTrue_trueAnomaly he] at this; linarith
/-- For `|e| < 1`, true anomaly is continuous in mean anomaly. -/
theorem continuous_trueAnomaly {e : ℝ} (he : |e| < 1) : Continuous (trueAnomaly e) := by
  let iso : ℝ ≃o ℝ :=
    (strictMono_meanAnomalyOfTrue he).orderIsoOfSurjective _ (surjective_meanAnomalyOfTrue he)
  have heq : trueAnomaly e = iso.symm := funext fun l ↦ by
    apply (strictMono_meanAnomalyOfTrue he).injective
    change meanAnomalyOfTrue e (trueAnomaly e l) = iso (iso.symm l)
    rw [iso.apply_symm_apply, meanAnomalyOfTrue_trueAnomaly he]
  exact heq ▸ iso.toHomeomorph.symm.continuous
/-- Derivative of true anomaly with respect to mean anomaly `l`. -/
theorem hasDerivAt_trueAnomaly_l {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasDerivAt (trueAnomaly e)
      ((1 + e * Real.cos (trueAnomaly e l)) ^ 2 / Real.sqrt (1 - e ^ 2) ^ 3) l := by
  have hpos : Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos (trueAnomaly e l)) ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.2 (one_sub_sq_pos he)).ne')
      (pow_ne_zero 2 (one_add_mul_cos_pos he _).ne')
  simpa [inv_div] using
    (hasDerivAt_meanAnomalyOfTrue he (trueAnomaly e l)).of_local_left_inverse
      (continuous_trueAnomaly he).continuousAt hpos
      (Filter.Eventually.of_forall fun y ↦ meanAnomalyOfTrue_trueAnomaly he y)
private lemma continuousAt_trueAnomaly_e {e : ℝ} (he : |e| < 1) (l : ℝ) :
    ContinuousAt (fun e' ↦ trueAnomaly e' l) e := by
  rw [Metric.continuousAt_iff]; intro ε hε; set ν₀ := trueAnomaly e l
  have hlt1 : meanAnomalyOfTrue e (ν₀ - ε) < l := by
    rw [← meanAnomalyOfTrue_trueAnomaly he l]; exact strictMono_meanAnomalyOfTrue he (by linarith)
  have hlt2 : l < meanAnomalyOfTrue e (ν₀ + ε) := by
    rw [← meanAnomalyOfTrue_trueAnomaly he l]; exact strictMono_meanAnomalyOfTrue he (by linarith)
  have hev1 := (hasDerivAt_meanAnomalyOfTrue_e he (ν₀ - ε)).continuousAt.eventually
    (gt_mem_nhds hlt1)
  have hev2 := (hasDerivAt_meanAnomalyOfTrue_e he (ν₀ + ε)).continuousAt.eventually
    (lt_mem_nhds hlt2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hev1.and (hev2.and (continuous_abs.continuousAt.eventually (gt_mem_nhds he))))
  refine ⟨δ, hδ, fun e' he' ↦ ?_⟩; obtain ⟨h1, h2, he'1⟩ := hball he'
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [trueAnomaly_meanAnomalyOfTrue he'1 (ν₀ - ε), strictMono_trueAnomaly he'1 h1],
    by linarith [trueAnomaly_meanAnomalyOfTrue he'1 (ν₀ + ε), strictMono_trueAnomaly he'1 h2]⟩
private lemma exists_mvt_meanAnomalyOfTrue {e' : ℝ} (he' : |e'| < 1) (a b : ℝ) :
    ∃ c ∈ Set.uIcc a b, meanAnomalyOfTrue e' b - meanAnomalyOfTrue e' a =
      (Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos c) ^ 2) * (b - a) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos t) ^ 2
  have hmvt : ∀ {u v : ℝ}, u < v → ∃ c ∈ Set.Ioo u v,
      meanAnomalyOfTrue e' v - meanAnomalyOfTrue e' u = g c * (v - u) := fun {u v} huv ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (meanAnomalyOfTrue e') g huv
      (continuous_meanAnomalyOfTrue he').continuousOn (fun x _ ↦ hasDerivAt_meanAnomalyOfTrue he' x)
    have hne : v - u ≠ 0 := sub_ne_zero.2 huv.ne'
    refine ⟨c, hc, ?_⟩; field_simp [hne] at hslope; linarith
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, hc, h⟩ := hmvt hlt; exact ⟨c, Set.uIcc_of_le hlt.le ▸ ⟨hc.1.le, hc.2.le⟩, h⟩
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, h⟩ := hmvt hgt
    exact ⟨c, Set.uIcc_of_ge hgt.le ▸ ⟨hc.1.le, hc.2.le⟩, by linarith⟩
private noncomputable def mvtPointTrueAnomaly (e l e' : ℝ) : ℝ :=
  if h : |e'| < 1 then (exists_mvt_meanAnomalyOfTrue h (trueAnomaly e l) (trueAnomaly e' l)).choose
  else trueAnomaly e l
private lemma mvtPointTrueAnomaly_spec (e l : ℝ) {e' : ℝ} (he' : |e'| < 1) :
    mvtPointTrueAnomaly e l e' ∈ Set.uIcc (trueAnomaly e l) (trueAnomaly e' l) ∧
      meanAnomalyOfTrue e' (trueAnomaly e' l) - meanAnomalyOfTrue e' (trueAnomaly e l) =
        (Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos (mvtPointTrueAnomaly e l e')) ^ 2) *
          (trueAnomaly e' l - trueAnomaly e l) := by
  simp only [mvtPointTrueAnomaly, he', ↓reduceDIte]
  exact (exists_mvt_meanAnomalyOfTrue he' (trueAnomaly e l) (trueAnomaly e' l)).choose_spec
private lemma tendsto_mvtPointTrueAnomaly {e : ℝ} (he : |e| < 1) (l : ℝ) :
    Tendsto (mvtPointTrueAnomaly e l) (𝓝[≠] e) (𝓝 (trueAnomaly e l)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev_lt : ∀ᶠ e' in 𝓝[≠] e, |e'| < 1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  have hev_ν : ∀ᶠ e' in 𝓝[≠] e, dist (trueAnomaly e' l) (trueAnomaly e l) < ε :=
    (Metric.tendsto_nhds.1
      ((continuousAt_trueAnomaly_e he l).tendsto.mono_left nhdsWithin_le_nhds)) ε hε
  filter_upwards [hev_lt, hev_ν] with e' he' hdist
  have hmem := (mvtPointTrueAnomaly_spec e l he').1
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  rcases Set.mem_uIcc.1 hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
/-- Exact derivative of true anomaly with respect to eccentricity `e`. -/
theorem hasDerivAt_trueAnomaly_e {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasDerivAt (fun e' ↦ trueAnomaly e' l)
      (((2 + e * Real.cos (trueAnomaly e l)) / (1 - e ^ 2)) *
        Real.sin (trueAnomaly e l)) e := by
  set ν₀ := trueAnomaly e l
  have hg_pos : 0 < Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν₀) ^ 2 :=
    div_pos (pow_pos (Real.sqrt_pos.2 (one_sub_sq_pos he)) 3)
      (pow_pos (one_add_mul_cos_pos he ν₀) 2)
  have hg_tendsto : Tendsto
      (fun e' ↦ Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos (mvtPointTrueAnomaly e l e')) ^ 2)
      (𝓝[≠] e) (𝓝 (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν₀) ^ 2)) := by
    have he_lim : Tendsto (fun e' : ℝ ↦ e') (𝓝[≠] e) (𝓝 e) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun e' : ℝ ↦ Real.sqrt (1 - e' ^ 2) ^ 3) (𝓝[≠] e)
        (𝓝 (Real.sqrt (1 - e ^ 2) ^ 3)) :=
      (((tendsto_const_nhds (x := (1 : ℝ)).sub (he_lim.pow 2)).sqrt).pow 3)
    have hden : Tendsto (fun e' : ℝ ↦ (1 + e' * Real.cos (mvtPointTrueAnomaly e l e')) ^ 2)
        (𝓝[≠] e) (𝓝 ((1 + e * Real.cos ν₀) ^ 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ)).add (he_lim.mul
        (Real.continuous_cos.continuousAt.tendsto.comp (tendsto_mvtPointTrueAnomaly he l)))).pow 2
    exact hnum.div hden (pow_ne_zero 2 (one_add_mul_cos_pos he ν₀).ne')
  have hm_deriv := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_meanAnomalyOfTrue_e he ν₀)
  rw [hasDerivAt_iff_tendsto_slope]
  have hprod := (hg_tendsto.inv₀ hg_pos.ne').neg.mul hm_deriv
  have hval : -(Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν₀) ^ 2)⁻¹ *
      (-(2 + e * Real.cos ν₀) * Real.sqrt (1 - e ^ 2) * Real.sin ν₀ / (1 + e * Real.cos ν₀) ^ 2) =
      ((2 + e * Real.cos ν₀) / (1 - e ^ 2)) * Real.sin ν₀ := by
    have h1e2 := one_sub_sq_pos he
    have hden := (one_add_mul_cos_pos he ν₀).ne'; have hsq := (Real.sqrt_pos.2 h1e2).ne'
    rw [inv_div, pow_succ (Real.sqrt (1 - e ^ 2)) 2, Real.sq_sqrt h1e2.le]
    field_simp [hden, hsq, h1e2.ne']
  rw [hval] at hprod; refine hprod.congr' ?_
  have hev_lt : ∀ᶠ e' in 𝓝[≠] e, |e'| < 1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev_lt, self_mem_nhdsWithin] with e' he' hne
  have hmvt := (mvtPointTrueAnomaly_spec e l he').2
  rw [meanAnomalyOfTrue_trueAnomaly he' l] at hmvt
  have hsq_ne := (Real.sqrt_pos.2 (one_sub_sq_pos he')).ne'
  have hcos_ne := (one_add_mul_cos_pos he' (mvtPointTrueAnomaly e l e')).ne'
  have hM0 : meanAnomalyOfTrue e ν₀ = l := meanAnomalyOfTrue_trueAnomaly he l
  simp only [slope_def_field, hM0, ν₀]
  have heq : meanAnomalyOfTrue e' (trueAnomaly e l) - l =
      -((Real.sqrt (1 - e' ^ 2) ^ 3 / (1 + e' * Real.cos (mvtPointTrueAnomaly e l e')) ^ 2) *
        (trueAnomaly e' l - trueAnomaly e l)) := by linarith [hmvt]
  rw [heq]; have hsub_ne : e' - e ≠ 0 := sub_ne_zero.2 hne
  field_simp [hsq_ne, hcos_ne, hsub_ne]
/-- Exact change of variables between mean anomaly `l` and true anomaly `ν` over `[0, 2π]`. -/
theorem integral_meanAnomaly_eq_trueAnomaly {e : ℝ} (he : |e| < 1) {F : ℝ → ℝ}
    (hF : Continuous F) :
    ∫ l in (0 : ℝ)..(2 * Real.pi), F (trueAnomaly e l) =
      ∫ ν in (0 : ℝ)..(2 * Real.pi),
        F ν * (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 2 * Real.pi) (f := meanAnomalyOfTrue e)
    (f' := fun ν ↦ Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2)
    (g := fun l ↦ F (trueAnomaly e l)) (fun ν _ ↦ hasDerivAt_meanAnomalyOfTrue he ν)
    (continuous_meanAnomalyIntegrand he).continuousOn (hF.comp (continuous_trueAnomaly he))
  rw [meanAnomalyOfTrue_zero, meanAnomalyOfTrue_two_pi he] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun ν _ ↦ by
    simp [Function.comp_apply, trueAnomaly_meanAnomalyOfTrue he]
end TrueAnomaly
/-! ### Part 2: Delaunay Variables, Radius Ratio, Hansen Series, and First-Order $J_2$ Theory -/
section DelaunayVariables
/-- Orbital eccentricity expressed in Delaunay variables `(L, G)`: `e = √(1 - (G / L)²)`. -/
noncomputable def delaunayEcc (L G : ℝ) : ℝ := Real.sqrt (1 - (G / L) ^ 2)
/-- Definitional equation for `delaunayEcc`. -/
theorem delaunayEcc_def (L G : ℝ) : delaunayEcc L G = Real.sqrt (1 - (G / L) ^ 2) := (rfl)
/-- Orbit radius ratio `a / r = (1 + e cos ν) / (1 - e²)` as a function of `(e, l)`. -/
noncomputable def aOverR (e l : ℝ) : ℝ := (1 + e * Real.cos (trueAnomaly e l)) / (1 - e ^ 2)
/-- Definitional equation for `aOverR`. -/
theorem aOverR_def (e l : ℝ) :
    aOverR e l = (1 + e * Real.cos (trueAnomaly e l)) / (1 - e ^ 2) := (rfl)
/-- Orbit radius ratio `a / r` directly in Delaunay variables `(L, G, l)`. -/
noncomputable def radiusRatio (L G l : ℝ) : ℝ :=
  (L / G) ^ 2 * (1 + delaunayEcc L G * Real.cos (trueAnomaly (delaunayEcc L G) l))
/-- Definitional equation for `radiusRatio`. -/
theorem radiusRatio_def (L G l : ℝ) : radiusRatio L G l =
    (L / G) ^ 2 * (1 + delaunayEcc L G * Real.cos (trueAnomaly (delaunayEcc L G) l)) := (rfl)
/-- Delaunay eccentricity is always nonnegative. -/
theorem delaunayEcc_nonneg (L G : ℝ) : 0 ≤ delaunayEcc L G := Real.sqrt_nonneg _
/-- For `0 < G < L`, the Delaunay eccentricity is strictly positive. -/
theorem delaunayEcc_pos {L G : ℝ} (hG : 0 < G) (hGL : G < L) : 0 < delaunayEcc L G := by
  have hL : 0 < L := lt_trans hG hGL; have hlt : G / L < 1 := (div_lt_one hL).2 hGL
  rw [delaunayEcc_def]; exact Real.sqrt_pos.2 (by nlinarith [div_nonneg hG.le hL.le])
/-- For `0 < G ≤ L`, the Delaunay eccentricity is strictly less than `1`. -/
theorem delaunayEcc_lt_one {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) : delaunayEcc L G < 1 := by
  have hpos : 0 < (G / L) ^ 2 := pow_pos (div_pos hG (lt_of_lt_of_le hG hGL)) 2
  rw [delaunayEcc_def, Real.sqrt_lt' zero_lt_one]; linarith
/-- For `0 < G ≤ L`, `|delaunayEcc L G| < 1`. -/
theorem abs_delaunayEcc_lt_one {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) : |delaunayEcc L G| < 1 :=
  (abs_of_nonneg (delaunayEcc_nonneg L G)).trans_lt (delaunayEcc_lt_one hG hGL)
/-- For `0 < G ≤ L`, `1 - delaunayEcc L G ^ 2 = (G / L) ^ 2`. -/
theorem one_sub_delaunayEcc_sq {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) :
    1 - delaunayEcc L G ^ 2 = (G / L) ^ 2 := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL; have h1 : G / L ≤ 1 := (div_le_one hL).2 hGL
  rw [delaunayEcc_def, Real.sq_sqrt (by nlinarith [div_nonneg hG.le hL.le])]; ring
/-- For `0 < G ≤ L`, `√(1 - delaunayEcc L G ^ 2) = G / L`. -/
theorem sqrt_one_sub_delaunayEcc_sq {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) :
    Real.sqrt (1 - delaunayEcc L G ^ 2) = G / L := by
  rw [one_sub_delaunayEcc_sq hG hGL, Real.sqrt_sq (div_nonneg hG.le (lt_of_lt_of_le hG hGL).le)]
/-- For `0 < G ≤ L`, `radiusRatio L G l` equals `aOverR (delaunayEcc L G) l`. -/
theorem radiusRatio_eq_aOverR {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (l : ℝ) :
    radiusRatio L G l = aOverR (delaunayEcc L G) l := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  rw [radiusRatio_def, aOverR_def, one_sub_delaunayEcc_sq hG hGL]; field_simp [hG.ne', hL.ne']
@[simp, grind =] theorem aOverR_add_two_pi {e : ℝ} (he : |e| < 1) (l : ℝ) :
    aOverR e (l + 2 * Real.pi) = aOverR e l := by
  simp [aOverR_def, trueAnomaly_add_two_pi he, Real.cos_add_two_pi]
@[simp, grind =] theorem aOverR_neg {e : ℝ} (he : |e| < 1) (l : ℝ) :
    aOverR e (-l) = aOverR e l := by simp [aOverR_def, trueAnomaly_neg he, Real.cos_neg]
@[simp, grind =] theorem radiusRatio_add_two_pi {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (l : ℝ) :
    radiusRatio L G (l + 2 * Real.pi) = radiusRatio L G l := by
  rw [radiusRatio_eq_aOverR hG hGL, radiusRatio_eq_aOverR hG hGL,
    aOverR_add_two_pi (abs_delaunayEcc_lt_one hG hGL)]
/-- For `|e| < 1`, `aOverR e` is continuous in mean anomaly `l`. -/
theorem continuous_aOverR {e : ℝ} (he : |e| < 1) : Continuous (aOverR e) :=
  (funext fun l ↦ aOverR_def e l) ▸ ((continuous_const.add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_trueAnomaly he)))).div_const _)
/-- For `0 < G ≤ L`, `radiusRatio L G` is continuous in mean anomaly `l`. -/
theorem continuous_radiusRatio {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) :
    Continuous (radiusRatio L G) :=
  (funext fun l ↦ radiusRatio_eq_aOverR hG hGL l) ▸
    continuous_aOverR (abs_delaunayEcc_lt_one hG hGL)
/-- Partial derivative of `delaunayEcc` with respect to `L` for `0 < G < L`. -/
theorem hasDerivAt_delaunayEcc_L {L G : ℝ} (hG : 0 < G) (hGL : G < L) :
    HasDerivAt (fun L' ↦ delaunayEcc L' G) (G ^ 2 / (delaunayEcc L G * L ^ 3)) L := by
  have hL : 0 < L := lt_trans hG hGL; have he_pos : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  have harg_pos : 0 < 1 - (G / L) ^ 2 := by
    have hlt : G / L < 1 := (div_lt_one hL).2 hGL; nlinarith [div_nonneg hG.le hL.le]
  have hdiv : HasDerivAt (fun L' ↦ G / L') (G * (-(L ^ 2)⁻¹)) L := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hL.ne').const_mul G
  have hsq : HasDerivAt (fun L' ↦ 1 - (G / L') ^ 2) _ L := (hdiv.pow 2).const_sub (1 : ℝ)
  change HasDerivAt (fun L' ↦ Real.sqrt (1 - (G / L') ^ 2)) _ L
  convert hsq.sqrt harg_pos.ne' using 1
  rw [← delaunayEcc_def L G]; norm_num; field_simp [he_pos.ne', hL.ne']
/-- Partial derivative of `delaunayEcc` with respect to `G` for `0 < G < L`. -/
theorem hasDerivAt_delaunayEcc_G {L G : ℝ} (hG : 0 < G) (hGL : G < L) :
    HasDerivAt (fun G' ↦ delaunayEcc L G') (-G / (delaunayEcc L G * L ^ 2)) G := by
  have hL : 0 < L := lt_trans hG hGL; have he_pos : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  have harg_pos : 0 < 1 - (G / L) ^ 2 := by
    have hlt : G / L < 1 := (div_lt_one hL).2 hGL; nlinarith [div_nonneg hG.le hL.le]
  have hsq : HasDerivAt (fun G' ↦ 1 - (G' / L) ^ 2) _ G :=
    (((hasDerivAt_id G).div_const L).pow 2).const_sub (1 : ℝ)
  change HasDerivAt (fun G' ↦ Real.sqrt (1 - (G' / L) ^ 2)) _ G
  convert hsq.sqrt harg_pos.ne' using 1
  rw [← delaunayEcc_def L G]; norm_num; field_simp [he_pos.ne', hL.ne']
/-- Exact derivative `∂(a/r)/∂e = (a/r)² cos ν` for `|e| < 1`. -/
theorem hasDerivAt_aOverR_e {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasDerivAt (fun e' ↦ aOverR e' l) (aOverR e l ^ 2 * Real.cos (trueAnomaly e l)) e := by
  set ν := trueAnomaly e l; have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  have hnum : HasDerivAt (fun e' ↦ 1 + e' * Real.cos (trueAnomaly e' l)) _ e :=
    ((hasDerivAt_id e).mul ((hasDerivAt_trueAnomaly_e he l).cos)).const_add 1
  have hden : HasDerivAt (fun e' ↦ 1 - e' ^ 2) _ e := (hasDerivAt_pow 2 e).const_sub (1 : ℝ)
  rw [funext fun e' ↦ aOverR_def e' l, aOverR_def]
  convert hnum.div hden h1e2.ne' using 1
  have hsin2 : Real.sin ν ^ 2 = 1 - Real.cos ν ^ 2 := by linarith [Real.sin_sq_add_cos_sq ν]
  change ((1 + e * Real.cos ν) / (1 - e ^ 2)) ^ 2 * Real.cos ν = _
  norm_num; field_simp [h1e2.ne']; rw [hsin2]; ring
/-- Derivative of `aOverR e` with respect to mean anomaly `l` for `|e| < 1`. -/
theorem hasDerivAt_aOverR_l {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasDerivAt (aOverR e)
      (-e * Real.sin (trueAnomaly e l) * aOverR e l ^ 2 / Real.sqrt (1 - e ^ 2)) l := by
  set ν := trueAnomaly e l; have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  have hsqrt_pos : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.2 h1e2
  have ha : HasDerivAt (fun l' ↦ (1 + e * Real.cos (trueAnomaly e l')) / (1 - e ^ 2)) _ l :=
    ((((hasDerivAt_trueAnomaly_l he l).cos).const_mul e).const_add 1).div_const (1 - e ^ 2)
  rw [aOverR_def e l, funext fun l' ↦ aOverR_def e l']
  convert ha using 1
  rw [pow_succ (Real.sqrt (1 - e ^ 2)) 2, Real.sq_sqrt h1e2.le]
  change -e * Real.sin ν * ((1 + e * Real.cos ν) / (1 - e ^ 2)) ^ 2 / Real.sqrt (1 - e ^ 2) = _
  simp only [ν]; field_simp [h1e2.ne', hsqrt_pos.ne']
/-- Partial derivative of `radiusRatio` with respect to `L` for `0 < G < L`. -/
theorem hasDerivAt_radiusRatio_L {L G : ℝ} (hG : 0 < G) (hGL : G < L) (l : ℝ) :
    HasDerivAt (fun L' ↦ radiusRatio L' G l)
      (radiusRatio L G l ^ 2 * Real.cos (trueAnomaly (delaunayEcc L G) l) *
        (G ^ 2 / (delaunayEcc L G * L ^ 3))) L := by
  have hcomp := HasDerivAt.comp L (h₂ := fun e' ↦ aOverR e' l)
    (hasDerivAt_aOverR_e (abs_delaunayEcc_lt_one hG hGL.le) l) (hasDerivAt_delaunayEcc_L hG hGL)
  rw [← radiusRatio_eq_aOverR hG hGL.le l] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hGL] with L' hL' using radiusRatio_eq_aOverR hG hL'.le l
/-- Partial derivative of `radiusRatio` with respect to `G` for `0 < G < L`. -/
theorem hasDerivAt_radiusRatio_G {L G : ℝ} (hG : 0 < G) (hGL : G < L) (l : ℝ) :
    HasDerivAt (fun G' ↦ radiusRatio L G' l)
      (radiusRatio L G l ^ 2 * Real.cos (trueAnomaly (delaunayEcc L G) l) *
        (-G / (delaunayEcc L G * L ^ 2))) G := by
  have hcomp := HasDerivAt.comp G (h₂ := fun e' ↦ aOverR e' l)
    (hasDerivAt_aOverR_e (abs_delaunayEcc_lt_one hG hGL.le) l) (hasDerivAt_delaunayEcc_G hG hGL)
  rw [← radiusRatio_eq_aOverR hG hGL.le l] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hG hGL] with G' hG' using radiusRatio_eq_aOverR hG'.1 hG'.2.le l
/-- Derivative of `radiusRatio L G` with respect to mean anomaly `l` for `0 < G ≤ L`. -/
theorem hasDerivAt_radiusRatio_l {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (l : ℝ) :
    HasDerivAt (radiusRatio L G)
      (-delaunayEcc L G * Real.sin (trueAnomaly (delaunayEcc L G) l) *
        radiusRatio L G l ^ 2 * (L / G)) l := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  rw [funext fun l' ↦ radiusRatio_eq_aOverR hG hGL l']
  convert hasDerivAt_aOverR_l (abs_delaunayEcc_lt_one hG hGL) l using 1
  rw [sqrt_one_sub_delaunayEcc_sq hG hGL]; field_simp [hG.ne', hL.ne']
/-- Partial derivative of true anomaly with respect to `L` for `0 < G < L`. -/
theorem hasDerivAt_trueAnomaly_L {L G : ℝ} (hG : 0 < G) (hGL : G < L) (l : ℝ) :
    HasDerivAt (fun L' ↦ trueAnomaly (delaunayEcc L' G) l)
      (((2 + delaunayEcc L G * Real.cos (trueAnomaly (delaunayEcc L G) l)) *
        Real.sin (trueAnomaly (delaunayEcc L G) l)) / (delaunayEcc L G * L)) L := by
  have he_pos : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL; have hL : 0 < L := lt_trans hG hGL
  have hcomp : HasDerivAt (fun L' ↦ trueAnomaly (delaunayEcc L' G) l) _ L :=
    HasDerivAt.comp L (h₂ := fun e' ↦ trueAnomaly e' l)
      (hasDerivAt_trueAnomaly_e (abs_delaunayEcc_lt_one hG hGL.le) l)
      (hasDerivAt_delaunayEcc_L hG hGL)
  convert hcomp using 1
  rw [one_sub_delaunayEcc_sq hG hGL.le]; field_simp [hG.ne', hL.ne', he_pos.ne']
/-- Partial derivative of true anomaly with respect to `G` for `0 < G < L`. -/
theorem hasDerivAt_trueAnomaly_G {L G : ℝ} (hG : 0 < G) (hGL : G < L) (l : ℝ) :
    HasDerivAt (fun G' ↦ trueAnomaly (delaunayEcc L G') l)
      (-((2 + delaunayEcc L G * Real.cos (trueAnomaly (delaunayEcc L G) l)) *
        Real.sin (trueAnomaly (delaunayEcc L G) l)) / (delaunayEcc L G * G)) G := by
  have he_pos : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL; have hL : 0 < L := lt_trans hG hGL
  have hcomp : HasDerivAt (fun G' ↦ trueAnomaly (delaunayEcc L G') l) _ G :=
    HasDerivAt.comp G (h₂ := fun e' ↦ trueAnomaly e' l)
      (hasDerivAt_trueAnomaly_e (abs_delaunayEcc_lt_one hG hGL.le) l)
      (hasDerivAt_delaunayEcc_G hG hGL)
  convert hcomp using 1
  rw [one_sub_delaunayEcc_sq hG hGL.le]; field_simp [hG.ne', hL.ne', he_pos.ne']
end DelaunayVariables
section Hamiltonians
/-- Unperturbed Keplerian Hamiltonian `\mathcal{H}_0(L) = \mu^2 / (2 L^2)`. -/
noncomputable def keplerH0 (μ L : ℝ) : ℝ := μ ^ 2 / (2 * L ^ 2)
/-- Definitional equation for `keplerH0`. -/
theorem keplerH0_def (μ L : ℝ) : keplerH0 μ L = μ ^ 2 / (2 * L ^ 2) := (rfl)
/-- First derivative of `\mathcal{H}_0` with respect to `L`. -/
theorem hasDerivAt_keplerH0 (μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt (keplerH0 μ) (-μ ^ 2 / L ^ 3) L := by
  rw [funext fun L' ↦ keplerH0_def μ L']
  have hden := (hasDerivAt_pow 2 L).const_mul (2 : ℝ)
  convert (hasDerivAt_const L (μ ^ 2)).div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hL)) using 1
  norm_num; field_simp [hL]
/-- Second derivative of `\mathcal{H}_0` with respect to `L`:
`HasDerivAt (deriv (keplerH0 μ)) (3 * μ ^ 2 / L ^ 4) L`. -/
theorem hasDerivAt_keplerH0_deriv (μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt (deriv (keplerH0 μ)) (3 * μ ^ 2 / L ^ 4) L := by
  have hd : HasDerivAt (fun L' ↦ -μ ^ 2 / L' ^ 3) (3 * μ ^ 2 / L ^ 4) L := by
    convert (hasDerivAt_const L (-μ ^ 2)).div (hasDerivAt_pow 3 L) (pow_ne_zero 3 hL) using 1
    norm_num; field_simp [hL]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hL] with L' hL' using (hasDerivAt_keplerH0 μ hL').deriv
/-- First-order $J_2$ oblateness Hamiltonian `\mathcal{H}_1(L, G, H, l, g)`. -/
noncomputable def oblateH1 (μ R L G H l g : ℝ) : ℝ :=
  (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) * radiusRatio L G l ^ 3 *
    ((-G ^ 2 + 3 * H ^ 2) +
      3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l))
/-- Definitional equation for `oblateH1`. -/
theorem oblateH1_def (μ R L G H l g : ℝ) : oblateH1 μ R L G H l g =
    (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) * radiusRatio L G l ^ 3 * ((-G ^ 2 + 3 * H ^ 2) +
      3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l)) := (rfl)
@[simp, grind =] theorem oblateH1_add_two_pi_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) : oblateH1 μ R L G H (l + 2 * Real.pi) g = oblateH1 μ R L G H l g := by
  simp only [oblateH1_def, radiusRatio_add_two_pi hG hGL,
    trueAnomaly_add_two_pi (abs_delaunayEcc_lt_one hG hGL)]
  rw [show 2 * g + 2 * (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi) =
      (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]
@[simp, grind =] theorem oblateH1_add_two_pi_g (μ R L G H l g : ℝ) :
    oblateH1 μ R L G H l (g + 2 * Real.pi) = oblateH1 μ R L G H l g := by
  simp only [oblateH1_def]
  rw [show 2 * (g + 2 * Real.pi) + 2 * trueAnomaly (delaunayEcc L G) l =
      (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]
/-- For `0 < G ≤ L`, `oblateH1` is continuous in mean anomaly `l`. -/
theorem continuous_oblateH1_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H g : ℝ) :
    Continuous (fun l ↦ oblateH1 μ R L G H l g) := by
  rw [funext fun l ↦ oblateH1_def μ R L G H l g]
  exact (continuous_const.mul ((continuous_radiusRatio hG hGL).pow 3)).mul
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.add
      (continuous_const.mul (continuous_trueAnomaly (abs_delaunayEcc_lt_one hG hGL)))))))
end Hamiltonians

section HansenSeries

/-- Hansen cosine coefficient `P_n(e)` in the expansion of `(a / r)^3`. -/
noncomputable def hansenP (e : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), aOverR e l ^ 3 * Real.cos (n * l)
/-- Definitional equation for `hansenP`. -/
theorem hansenP_def (e : ℝ) (n : ℕ) : hansenP e n =
    (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), aOverR e l ^ 3 * Real.cos (n * l) := (rfl)

/-- Hansen coefficient `Q_n(e)` in the expansion of `(a / r)^3 cos(2g + 2ν)`. -/
noncomputable def hansenQ (e : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ l in (0 : ℝ)..(2 * Real.pi), aOverR e l ^ 3 * Real.cos (2 * trueAnomaly e l - n * l)
/-- Definitional equation for `hansenQ`. -/
theorem hansenQ_def (e : ℝ) (n : ℤ) : hansenQ e n = (2 * Real.pi)⁻¹ *
    ∫ l in (0 : ℝ)..(2 * Real.pi), aOverR e l ^ 3 * Real.cos (2 * trueAnomaly e l - n * l) := (rfl)

private lemma integral_cos_add_nat_mul_two_pi (α : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (α + k * x) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (α + k * t) / k) (Real.cos (α + k * x)) x := fun x _ ↦ by
    have hdiv : HasDerivAt (fun t ↦ Real.sin (α + k * t) / k) _ x :=
      ((((hasDerivAt_id x).const_mul (k : ℝ)).const_add α).sin).div_const (k : ℝ)
    convert hdiv using 1; simp only [id_eq]; field_simp [hk']
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (α + k * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    show α + k * (2 * Real.pi) = α + (k : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]
  simp

/-- Zeroth Hansen coefficient `P_0(e) = (1 - e^2)^(-3/2)` for `|e| < 1`. -/
theorem hansenP_zero {e : ℝ} (he : |e| < 1) : hansenP e 0 = 1 / Real.sqrt (1 - e ^ 2) ^ 3 := by
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  have hsqrt := (Real.sqrt_pos.2 h1e2).ne'; have hsq := Real.sq_sqrt h1e2.le
  rw [hansenP_def]; simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hF : Continuous (fun ν : ℝ ↦ ((1 + e * Real.cos ν) / (1 - e ^ 2)) ^ 3) := by fun_prop
  have hEq : ∫ l in (0 : ℝ)..(2 * Real.pi), aOverR e l ^ 3 =
      ∫ ν in (0 : ℝ)..(2 * Real.pi), (1 / Real.sqrt (1 - e ^ 2) ^ 3) * (1 + e * Real.cos ν) := by
    rw [intervalIntegral.integral_congr fun l _ ↦ show aOverR e l ^ 3 =
      ((1 + e * Real.cos (trueAnomaly e l)) / (1 - e ^ 2)) ^ 3 by rw [aOverR_def],
      integral_meanAnomaly_eq_trueAnomaly he hF]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    have hden := (one_add_mul_cos_pos he ν).ne'
    have hsq6 : (1 - e ^ 2) ^ 3 = Real.sqrt (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2) ^ 3 := by
      rw [← mul_pow, ← pow_two, hsq]
    rw [div_pow, hsq6]; field_simp [hden, hsqrt]
  rw [hEq, intervalIntegral.integral_const_mul]
  have hcos : ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν = 0 := by
    simpa using integral_cos_add_nat_mul_two_pi 0 one_ne_zero
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((Real.continuous_cos.const_mul e).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hcos]
  simp only [mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi, hsqrt]

/-- Zeroth Hansen coefficient in Delaunay variables: `P_0(e) = (L / G)^3` for `0 < G ≤ L`. -/
theorem hansenP_zero_delaunay {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) :
    hansenP (delaunayEcc L G) 0 = (L / G) ^ 3 := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  rw [hansenP_zero (abs_delaunayEcc_lt_one hG hGL), sqrt_one_sub_delaunayEcc_sq hG hGL]
  field_simp [hG.ne', hL.ne']

private lemma integral_aOverR_cube_cos_two_g_add_two_nu {e : ℝ} (he : |e| < 1) (g : ℝ) :
    ∫ l in (0 : ℝ)..(2 * Real.pi),
      aOverR e l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly e l) = 0 := by
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos he
  have hsqrt := (Real.sqrt_pos.2 h1e2).ne'; have hsq := Real.sq_sqrt h1e2.le
  have hF : Continuous (fun ν : ℝ ↦
      ((1 + e * Real.cos ν) / (1 - e ^ 2)) ^ 3 * Real.cos (2 * g + 2 * ν)) := by fun_prop
  have hEq : ∫ l in (0 : ℝ)..(2 * Real.pi),
        aOverR e l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly e l) =
      ∫ ν in (0 : ℝ)..(2 * Real.pi), (1 / Real.sqrt (1 - e ^ 2) ^ 3) *
        (Real.cos (2 * g + 2 * ν) + (e / 2) * Real.cos (2 * g + 3 * ν) +
          (e / 2) * Real.cos (2 * g + ν)) := by
    rw [intervalIntegral.integral_congr fun l _ ↦
      show aOverR e l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly e l) =
        ((1 + e * Real.cos (trueAnomaly e l)) / (1 - e ^ 2)) ^ 3 *
          Real.cos (2 * g + 2 * trueAnomaly e l) by rw [aOverR_def],
      integral_meanAnomaly_eq_trueAnomaly he hF]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    have hden := (one_add_mul_cos_pos he ν).ne'
    have htrig : Real.cos (2 * g + ν) =
        2 * Real.cos ν * Real.cos (2 * g + 2 * ν) - Real.cos (2 * g + 3 * ν) := by
      have hc1 := Real.cos_add (2 * g + 2 * ν) ν; have hc2 := Real.cos_sub (2 * g + 2 * ν) ν
      rw [show (2 * g + 2 * ν) + ν = 2 * g + 3 * ν by ring] at hc1
      rw [show (2 * g + 2 * ν) - ν = 2 * g + ν by ring] at hc2; linarith
    have hsq6 : (1 - e ^ 2) ^ 3 = Real.sqrt (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2) ^ 3 := by
      rw [← mul_pow, ← pow_two, hsq]
    rw [div_pow, hsq6, htrig]; field_simp [hden, hsqrt]; ring
  rw [hEq, intervalIntegral.integral_const_mul]
  have hi2 := integral_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (2 : ℕ) ≠ 0)
  have hi3 := integral_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (3 : ℕ) ≠ 0)
  have hi1 := integral_cos_add_nat_mul_two_pi (2 * g) one_ne_zero
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hi2 hi3 hi1
  have hc2 := (by fun_prop : Continuous fun ν ↦ Real.cos (2 * g + 2 * ν)).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have hc3 := (by fun_prop : Continuous fun ν ↦ (e / 2) * Real.cos (2 * g + 3 * ν))
    |>.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hc1 := (by fun_prop : Continuous fun ν ↦ (e / 2) * Real.cos (2 * g + ν))
    |>.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hc2.add hc3) hc1, intervalIntegral.integral_add hc2 hc3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi2, hi3, hi1]; ring

/-- The zeroth Hansen coefficient `Q_0(e)` vanishes for all `|e| < 1`. -/
@[simp, grind =] theorem hansenQ_zero {e : ℝ} (he : |e| < 1) : hansenQ e 0 = 0 := by
  rw [hansenQ_def]; have h := integral_aOverR_cube_cos_two_g_add_two_nu he 0
  simp only [Int.cast_zero, zero_mul, sub_zero, mul_zero, zero_add] at h ⊢; rw [h, mul_zero]

/-- Vanishing of the mean-anomaly integral of `(a / r)^3 cos(2g + 2ν)` in Delaunay variables. -/
theorem integral_radiusRatio_cube_cos_two_g_add_two_nu {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (g : ℝ) :
    ∫ l in (0 : ℝ)..(2 * Real.pi),
      radiusRatio L G l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) = 0 := by
  simpa only [radiusRatio_eq_aOverR hG hGL] using
    integral_aOverR_cube_cos_two_g_add_two_nu (abs_delaunayEcc_lt_one hG hGL) g

private lemma integral_odd_periodic_two_pi {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hodd : ∀ x, f (-x) = -f x)
    (hcont : Continuous f) : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 := by
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hneg := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
  simp only [neg_zero, hodd, intervalIntegral.integral_neg] at hneg
  linarith [intervalIntegral.integral_symm (f := f) (μ := volume) 0 (-Real.pi),
    intervalIntegral.integral_symm (f := f) (μ := volume) 0 Real.pi, hneg]

private lemma exp_ofReal_mul_I_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma hasSum_fourier_of_periodic_hasDerivAt {f f' : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'cont : Continuous f') (l : ℝ) :
    HasSum (fun n : ℤ ↦ ((2 * Real.pi)⁻¹ •
      ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * n * t) * f t) *
        Complex.exp (Complex.I * n * l)) (f l) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  have hfcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hfcont⟩
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff F n = fourierCoeffOn h2pi f n := fun n ↦ by
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add, fourierCoeffOn_eq_integral, sub_zero,
      one_div]
    exact congrArg ((2 * Real.pi)⁻¹ • ·)
      (intervalIntegral.integral_congr fun t _ ↦ by simp [F, Function.Periodic.lift_coe])
  have hf'_memLp : MemLp f' 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf'cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
    refine MemLp.of_bound hf'cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hC t ⟨ht.1.le, ht.2⟩
  have hsq_sum := (hasSum_sq_fourierCoeffOn h2pi hf'_memLp).summable
  have hinv_sum : Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat := Real.summable_one_div_nat_pow.2 one_lt_two; simp only [one_div] at hnat
    exact ⟨hnat, hnat.congr fun n ↦ by simp⟩
  have hdom : Summable (fun n : ℤ ↦ (‖fourierCoeffOn h2pi f' n‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹) / 2 +
      (if n = 0 then ‖fourierCoeff F 0‖ else 0)) :=
    ((hsq_sum.add hinv_sum).div_const 2).add
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn])
  have hsumm_norm : Summable (fun n : ℤ ↦ ‖fourierCoeff F n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    by_cases hn : n = 0
    · subst hn
      have h0 : 0 ≤ (‖fourierCoeffOn h2pi f' 0‖ ^ 2 + ((0 : ℝ) ^ 2)⁻¹) / 2 := by positivity
      simp only [↓reduceIte, Int.cast_zero]; linarith
    · simp only [hn, ↓reduceIte, add_zero, hcoeff_eq n]
      have hparts := fourierCoeffOn_of_hasDerivAt h2pi hn (fun x _ ↦ hderiv x)
        (hf'cont.intervalIntegrable _ _)
      have hper0 : f (2 * Real.pi) - f 0 = 0 := by
        rw [sub_eq_zero]; simpa only [zero_add] using hper 0
      rw [hper0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hparts
      rw [hparts, norm_mul, norm_neg, norm_mul, norm_div, norm_one]
      have hden_norm : ‖(-2 * (Real.pi : ℂ) * Complex.I * n)‖ = 2 * Real.pi * |(n : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
          Complex.norm_intCast, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos Real.pi_pos]; ring
      have h2pi_norm : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi]
      rw [hden_norm, h2pi_norm]; have hn_pos : (0 : ℝ) < |(n : ℝ)| :=
        abs_pos.2 (Int.cast_ne_zero (α := ℝ).2 hn)
      have hsimp : 1 / (2 * Real.pi * |(n : ℝ)|) * (2 * Real.pi * ‖fourierCoeffOn h2pi f' n‖) =
          ‖fourierCoeffOn h2pi f' n‖ * |(n : ℝ)|⁻¹ := by field_simp [h2pi.ne', hn_pos.ne']
      rw [hsimp]
      have ham : ‖fourierCoeffOn h2pi f' n‖ * |(n : ℝ)|⁻¹ ≤
          (‖fourierCoeffOn h2pi f' n‖ ^ 2 + (|(n : ℝ)|⁻¹) ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖fourierCoeffOn h2pi f' n‖ - |(n : ℝ)|⁻¹)]
      rwa [inv_pow, sq_abs] at ham
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_norm.of_norm
    (l : AddCircle (2 * Real.pi))
  rw [show F (l : AddCircle (2 * Real.pi)) = f l from hper.lift_coe l] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [hcoeff_eq n, fourierCoeffOn_eq_integral, sub_zero, one_div, smul_eq_mul, fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  have hexp_l : Complex.exp (2 * Real.pi * Complex.I * n * l / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * n * l) := by congr 1; push_cast; field_simp [hpi]
  rw [hexp_l]; congr 1; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; field_simp [hpi]

private lemma hasSum_real_cos_mod_fourier {A φ A' φ' : ℝ → ℝ}
    (hAper : Function.Periodic A (2 * Real.pi)) (hAeven : ∀ t, A (-t) = A t)
    (hφper : ∀ t, ∃ k : ℤ, φ (t + 2 * Real.pi) = φ t + k * (2 * Real.pi))
    (hφodd : ∀ t, φ (-t) = -φ t) (hAderiv : ∀ t, HasDerivAt A (A' t) t)
    (hφderiv : ∀ t, HasDerivAt φ (φ' t) t) (hA'cont : Continuous A') (hφ'cont : Continuous φ')
    (l α : ℝ) :
    HasSum (fun n : ℤ ↦ ((2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), A t * Real.cos (φ t - n * t)) * Real.cos (α + n * l))
      (A l * Real.cos (α + φ l)) := by
  have hAcont : Continuous A := continuous_iff_continuousAt.2 fun t ↦ (hAderiv t).continuousAt
  have hφcont : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφderiv t).continuousAt
  let f : ℝ → ℂ := fun t ↦ (A t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))
  let f' : ℝ → ℂ := fun t ↦
    ((A' t : ℂ) + (A t : ℂ) * (Complex.I * (φ' t : ℂ))) * Complex.exp (Complex.I * (φ t : ℂ))
  have hper : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    obtain ⟨k, hk⟩ := hφper t
    change (A (t + 2 * Real.pi) : ℂ) * Complex.exp (Complex.I * (φ (t + 2 * Real.pi) : ℂ)) =
      (A t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))
    rw [hAper t, hk]; congr 1
    rw [show Complex.I * ((φ t + k * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (φ t : ℂ) + k * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hexp := HasDerivAt.comp t (Complex.hasDerivAt_exp _)
      ((hφderiv t).ofReal_comp.const_mul Complex.I)
    refine ((hAderiv t).ofReal_comp.mul hexp).congr_deriv ?_
    change (A' t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) +
      (A t : ℂ) * (Complex.exp (Complex.I * (φ t : ℂ)) * (Complex.I * (φ' t : ℂ))) =
      ((A' t : ℂ) + (A t : ℂ) * (Complex.I * (φ' t : ℂ))) * Complex.exp (Complex.I * (φ t : ℂ))
    ring
  have hf'cont : Continuous f' :=
    ((Complex.continuous_ofReal.comp hA'cont).add ((Complex.continuous_ofReal.comp hAcont).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ'cont)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφcont)))
  have hsumC := hasSum_fourier_of_periodic_hasDerivAt hper hderiv hf'cont l
  have hcoeff : ∀ n : ℤ, ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * n * t) * f t) =
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), A t * Real.cos (φ t - n * t) : ℝ) : ℂ) :=
    fun n ↦ by
      have hre : ∀ t : ℝ, Complex.exp (-Complex.I * n * t) * f t =
          ((A t * Real.cos (φ t - n * t) : ℝ) : ℂ) +
            Complex.I * ((A t * Real.sin (φ t - n * t) : ℝ) : ℂ) := fun t ↦ by
        dsimp only [f]
        have hexp : (-Complex.I * n * t + Complex.I * (φ t : ℂ)) =
            (((φ t - n * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, hexp,
          exp_ofReal_mul_I_eq]; push_cast; ring
      simp_rw [hre]
      have harg_cont : Continuous (fun t : ℝ ↦ φ t - n * t) :=
        hφcont.sub (continuous_const.mul continuous_id)
      have hc1 : Continuous (fun t : ℝ ↦ ((A t * Real.cos (φ t - n * t) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hAcont.mul (Real.continuous_cos.comp harg_cont))
      have hc2 : Continuous (fun t : ℝ ↦ Complex.I * ((A t * Real.sin (φ t - n * t) : ℝ) : ℂ)) :=
        continuous_const.mul
          (Complex.continuous_ofReal.comp (hAcont.mul (Real.continuous_sin.comp harg_cont)))
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
      have hodd : ∫ t in (0 : ℝ)..(2 * Real.pi), A t * Real.sin (φ t - n * t) = 0 :=
        integral_odd_periodic_two_pi
          (fun t ↦ by
            obtain ⟨k, hk⟩ := hφper t; simp only [hAper t, hk]
            rw [show φ t + k * (2 * Real.pi) - n * (t + 2 * Real.pi) =
                (φ t - n * t) + ((k - n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
              Real.sin_add_int_mul_two_pi])
          (fun t ↦ by
            simp only [hAeven t, hφodd t]
            rw [show -φ t - (n : ℝ) * -t = -(φ t - n * t) by ring, Real.sin_neg]; ring)
          (hAcont.mul (Real.continuous_sin.comp harg_cont))
      rw [hodd, Complex.ofReal_zero, mul_zero, add_zero, Complex.real_smul]; push_cast; rfl
  have hre_prod : ∀ (r θ : ℝ),
      (Complex.exp (Complex.I * (α : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
        r * Real.cos (α + θ) := fun r θ ↦ by
    have ha : Complex.I * (α : ℂ) + Complex.I * (θ : ℂ) = (((α + θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hexp : Complex.exp (Complex.I * (α : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ((r * Real.cos (α + θ) : ℝ) : ℂ) + ((r * Real.sin (α + θ) : ℝ) : ℂ) * Complex.I := by
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, ha,
        exp_ofReal_mul_I_eq]; push_cast; ring
    rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
  have hre := Complex.reCLM.hasSum (hsumC.mul_left (Complex.exp (Complex.I * (α : ℂ))))
  have hrhs : Complex.reCLM (Complex.exp (Complex.I * (α : ℂ)) * f l) = A l * Real.cos (α + φ l) :=
    hre_prod (A l) (φ l)
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [hcoeff n, show Complex.I * (n : ℂ) * (l : ℂ) = Complex.I * ((n * l : ℝ) : ℂ) by
    push_cast; ring]
  exact (hre_prod _ (n * l)).symm

/-- Pointwise convergent Hansen Fourier series for `(a / r)^3`. -/
theorem hasSum_aOverR_cube {e : ℝ} (he : |e| < 1) (l : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * hansenP e (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * l))
      (aOverR e l ^ 3 - 1 / Real.sqrt (1 - e ^ 2) ^ 3) := by
  have ha := continuous_aOverR he
  have hsum0 := hasSum_real_cos_mod_fourier (A := fun t ↦ aOverR e t ^ 3) (φ := fun _ ↦ 0)
    (A' := fun t ↦ 3 * aOverR e t ^ 2 *
      (-e * Real.sin (trueAnomaly e t) * aOverR e t ^ 2 / Real.sqrt (1 - e ^ 2)))
    (φ' := fun _ ↦ 0)
    (fun t ↦ by simp [aOverR_add_two_pi he]) (fun t ↦ by simp [aOverR_neg he])
    (fun _ ↦ ⟨0, by simp⟩) (fun _ ↦ by simp)
    (fun t ↦ (hasDerivAt_aOverR_l he t).pow 3) (fun t ↦ hasDerivAt_const t 0)
    ((continuous_const.mul (ha.pow 2)).mul
      (((continuous_const.mul (Real.continuous_sin.comp (continuous_trueAnomaly he))).mul
        (ha.pow 2)).div_const _)) continuous_const l 0
  have hsumR : HasSum (fun n : ℤ ↦ hansenP e n.natAbs * Real.cos (n * l)) (aOverR e l ^ 3) := by
    simp only [zero_add, Real.cos_zero, mul_one, zero_sub, Real.cos_neg] at hsum0
    refine hsum0.congr_fun fun n ↦ ?_
    congr 1; rw [hansenP_def]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; rcases Int.natAbs_eq n with hn | hn <;> conv_rhs => rw [hn]
    · simp
    · simp [Real.cos_neg]
  have heven : Function.Even (fun n : ℤ ↦ hansenP e n.natAbs * Real.cos (n * l)) := fun n ↦ by
    simp [Real.cos_neg]
  have hpnat : Summable (fun n : ℕ+ ↦ hansenP e (n : ℕ) * Real.cos ((n : ℝ) * l)) := by
    have h1 := (summable_int_iff_summable_nat_and_neg.1 hsumR.summable).1
    simp only [Int.natAbs_natCast, Int.cast_natCast] at h1
    exact h1.comp_injective PNat.coe_injective
  have hsucc := (summable_pnat_iff_summable_succ
    (f := fun k : ℕ ↦ hansenP e k * Real.cos ((k : ℝ) * l))).1 hpnat
  have hsum2 : HasSum (fun n : ℕ ↦ 2 * hansenP e (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * l))
      (2 * ∑' n : ℕ, hansenP e (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * l)) := by
    simpa [mul_assoc] using hsucc.hasSum.mul_left 2
  have htot := hsumR.tsum_eq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsumR.summable] at htot
  simp only [Int.natAbs_zero, Int.cast_zero, zero_mul, Real.cos_zero, mul_one,
    Int.natAbs_natCast, Int.cast_natCast, two_nsmul] at htot
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ hansenP e k * Real.cos ((k : ℝ) * l)),
    hansenP_zero he] at htot
  rwa [show 2 * ∑' n : ℕ, hansenP e (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * l) =
    aOverR e l ^ 3 - 1 / Real.sqrt (1 - e ^ 2) ^ 3 by linarith] at hsum2

/-- Pointwise convergent Hansen Fourier series for `(a / r)^3 cos(2g + 2ν)`. -/
theorem hasSum_aOverR_cube_cos {e : ℝ} (he : |e| < 1) (l g : ℝ) :
    HasSum (fun n : ℤ ↦ hansenQ e n * Real.cos (2 * g + n * l))
      (aOverR e l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly e l)) := by
  have ha := continuous_aOverR he; have hν := continuous_trueAnomaly he
  have hsum := hasSum_real_cos_mod_fourier (A := fun t ↦ aOverR e t ^ 3)
    (φ := fun t ↦ 2 * trueAnomaly e t)
    (A' := fun t ↦ 3 * aOverR e t ^ 2 *
      (-e * Real.sin (trueAnomaly e t) * aOverR e t ^ 2 / Real.sqrt (1 - e ^ 2)))
    (φ' := fun t ↦ 2 * ((1 + e * Real.cos (trueAnomaly e t)) ^ 2 / Real.sqrt (1 - e ^ 2) ^ 3))
    (fun t ↦ by simp [aOverR_add_two_pi he]) (fun t ↦ by simp [aOverR_neg he])
    (fun t ↦ ⟨2, by simp only [trueAnomaly_add_two_pi he]; push_cast; ring⟩)
    (fun t ↦ by simp [trueAnomaly_neg he])
    (fun t ↦ (hasDerivAt_aOverR_l he t).pow 3)
    (fun t ↦ (hasDerivAt_trueAnomaly_l he t).const_mul 2)
    ((continuous_const.mul (ha.pow 2)).mul
      (((continuous_const.mul (Real.continuous_sin.comp hν)).mul (ha.pow 2)).div_const _))
    (continuous_const.mul
      (((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hν))).pow 2).div_const
        _)) l (2 * g)
  exact hsum.congr_fun fun n ↦ by rw [hansenQ_def]

end HansenSeries

section FirstOrderBrouwer

/-- First-order secular Hamiltonian `\mathcal{K}_1(L, G, H)`. -/
noncomputable def brouwerK1 (μ R L G H : ℝ) : ℝ :=
  (μ ^ 4 * R ^ 2 / (4 * L ^ 3 * G ^ 5)) * (-G ^ 2 + 3 * H ^ 2)
/-- Definitional equation for `brouwerK1`. -/
theorem brouwerK1_def (μ R L G H : ℝ) :
    brouwerK1 μ R L G H = (μ ^ 4 * R ^ 2 / (4 * L ^ 3 * G ^ 5)) * (-G ^ 2 + 3 * H ^ 2) := (rfl)

/-- Mean-anomaly average of `\mathcal{H}_1` equals `\mathcal{K}_1` for `0 < G ≤ L`. -/
theorem secular_oblateH1_eq_brouwerK1 (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), oblateH1 μ R L G H l g =
      brouwerK1 μ R L G H := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  simp_rw [fun l ↦ show oblateH1 μ R L G H l g = (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
    ((-G ^ 2 + 3 * H ^ 2) * radiusRatio L G l ^ 3 + 3 * (G ^ 2 - H ^ 2) *
      (radiusRatio L G l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l))) by
    rw [oblateH1_def]; ring]
  have hint1 : IntervalIntegrable (fun l ↦ (-G ^ 2 + 3 * H ^ 2) * radiusRatio L G l ^ 3)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_radiusRatio hG hGL).pow 3)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun l ↦ 3 * (G ^ 2 - H ^ 2) *
      (radiusRatio L G l ^ 3 * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (((continuous_radiusRatio hG hGL).pow 3).mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul
        (continuous_trueAnomaly (abs_delaunayEcc_lt_one hG hGL))))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_radiusRatio_cube_cos_two_g_add_two_nu hG hGL g, mul_zero, add_zero]
  have havg : (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), radiusRatio L G l ^ 3 =
      (L / G) ^ 3 := by
    have hp := hansenP_zero_delaunay hG hGL
    rw [hansenP_def] at hp; simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hp
    simpa only [radiusRatio_eq_aOverR hG hGL] using hp
  rw [show (2 * Real.pi)⁻¹ * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) *
      ((-G ^ 2 + 3 * H ^ 2) * ∫ l in (0 : ℝ)..(2 * Real.pi), radiusRatio L G l ^ 3)) =
      (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) * (-G ^ 2 + 3 * H ^ 2) *
        ((2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), radiusRatio L G l ^ 3) by ring,
    havg, brouwerK1_def]
  field_simp [hG.ne', hL.ne']

/-- Double `(l, g)`-average of `\mathcal{H}_1` equals `\mathcal{K}_1` for `0 < G ≤ L`. -/
theorem doubleAvg_oblateH1_eq_brouwerK1 (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), oblateH1 μ R L G H l g =
      brouwerK1 μ R L G H := by
  simp_rw [secular_oblateH1_eq_brouwerK1 μ R hG hGL H]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Closed-form first-order Von Zeipel / Brouwer generating function `S_1(L, G, H, l, g)`
(with the corrected coefficient `e / 2` on `\sin(2g + 3\nu)`). -/
noncomputable def brouwerS1 (μ R L G H l g : ℝ) : ℝ :=
  let e := delaunayEcc L G
  let ν := trueAnomaly e l
  (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) *
    ((G ^ 2 - 3 * H ^ 2) * (l - ν - e * Real.sin ν) +
      (G ^ 2 - H ^ 2) *
        ((3 / 2) * Real.sin (2 * g + 2 * ν) +
          (3 * e / 2) * Real.sin (2 * g + ν) +
          (e / 2) * Real.sin (2 * g + 3 * ν)))
/-- Definitional equation for `brouwerS1`. -/
theorem brouwerS1_def (μ R L G H l g : ℝ) : brouwerS1 μ R L G H l g =
    (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * ((G ^ 2 - 3 * H ^ 2) * (l - trueAnomaly (delaunayEcc L G) l -
      delaunayEcc L G * Real.sin (trueAnomaly (delaunayEcc L G) l)) + (G ^ 2 - H ^ 2) *
        ((3 / 2) * Real.sin (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) +
          (3 * delaunayEcc L G / 2) * Real.sin (2 * g + trueAnomaly (delaunayEcc L G) l) +
          (delaunayEcc L G / 2) * Real.sin (2 * g + 3 * trueAnomaly (delaunayEcc L G) l))) := (rfl)

/-- Exact `l`-derivative of `brouwerS1`. -/
theorem hasDerivAt_brouwerS1_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H l g : ℝ) :
    HasDerivAt (fun l' ↦ brouwerS1 μ R L G H l' g)
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (radiusRatio L G l ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * radiusRatio L G l ^ 3 *
            Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l))) l := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  set e := delaunayEcc L G; set ν := trueAnomaly e l
  set ν' := (1 + e * Real.cos ν) ^ 2 / (G / L) ^ 3
  have hν : HasDerivAt (trueAnomaly e) ν' l := by
    simpa only [ν', sqrt_one_sub_delaunayEcc_sq hG hGL] using
      hasDerivAt_trueAnomaly_l (abs_delaunayEcc_lt_one hG hGL) l
  have hpart1 : HasDerivAt (fun l' ↦ l' - trueAnomaly e l' - e * Real.sin (trueAnomaly e l'))
      _ l := ((hasDerivAt_id l).sub hν).sub ((hν.sin).const_mul e)
  have hpart2 : HasDerivAt (fun l' ↦ (3 / 2) * Real.sin (2 * g + 2 * trueAnomaly e l') +
      (3 * e / 2) * Real.sin (2 * g + trueAnomaly e l') +
      (e / 2) * Real.sin (2 * g + 3 * trueAnomaly e l')) _ l :=
    (((((hν.const_mul 2).const_add (2 * g)).sin).const_mul (3 / 2)).add
      ((((hν.const_add (2 * g)).sin).const_mul (3 * e / 2)))).add
      (((((hν.const_mul 3).const_add (2 * g)).sin).const_mul (e / 2)))
  have hfull := ((hpart1.const_mul (G ^ 2 - 3 * H ^ 2)).add
    (hpart2.const_mul (G ^ 2 - H ^ 2))).const_mul (μ ^ 2 * R ^ 2 / (4 * G ^ 5))
  rw [funext fun l' ↦ brouwerS1_def μ R L G H l' g, radiusRatio_def]
  convert hfull using 1
  have htrig : Real.cos (2 * g + ν) =
      2 * Real.cos (2 * g + 2 * ν) * Real.cos ν - Real.cos (2 * g + 3 * ν) := by
    have h1 := Real.cos_add (2 * g + 2 * ν) ν; have h2 := Real.cos_sub (2 * g + 2 * ν) ν
    rw [show (2 * g + 2 * ν) + ν = 2 * g + 3 * ν by ring] at h1
    rw [show (2 * g + 2 * ν) - ν = 2 * g + ν by ring] at h2; linarith
  change (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
      ((-G ^ 2 + 3 * H ^ 2) * (((L / G) ^ 2 * (1 + e * Real.cos ν)) ^ 3 - (L / G) ^ 3) +
        3 * (G ^ 2 - H ^ 2) * ((L / G) ^ 2 * (1 + e * Real.cos ν)) ^ 3 *
          Real.cos (2 * g + 2 * ν)) = _
  rw [htrig]; simp only [ν', ν]; field_simp [hG.ne', hL.ne']; ring

/-- First-order homological equation relating `\partial \mathcal{H}_0 / \partial L`,
`\partial S_1 / \partial l`, and `-(\mathcal{H}_1 - \mathcal{K}_1)`. -/
theorem brouwerS1_solves_homological (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) : (-μ ^ 2 / L ^ 3) * deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l =
      -(oblateH1 μ R L G H l g - brouwerK1 μ R L G H) := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  rw [(hasDerivAt_brouwerS1_l μ R hG hGL H l g).deriv, oblateH1_def, brouwerK1_def]
  field_simp [hG.ne', hL.ne']; ring

/-- Partial derivative of `brouwerS1` with respect to argument of pericenter `g`. -/
theorem hasDerivAt_brouwerS1_g (μ R L G H l g : ℝ) :
    HasDerivAt (fun g' ↦ brouwerS1 μ R L G H l g')
      ((μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * (G ^ 2 - H ^ 2) *
        (3 * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) +
          3 * delaunayEcc L G * Real.cos (2 * g + trueAnomaly (delaunayEcc L G) l) +
          delaunayEcc L G * Real.cos (2 * g + 3 * trueAnomaly (delaunayEcc L G) l))) g := by
  set e := delaunayEcc L G; set ν := trueAnomaly e l
  have h2g : HasDerivAt (fun g' ↦ 2 * g') (2 * 1) g := (hasDerivAt_id g).const_mul (2 : ℝ)
  have hpart2 := ((((h2g.add_const (2 * ν)).sin).const_mul (3 / 2)).add
    (((h2g.add_const ν).sin).const_mul (3 * e / 2))).add
    (((h2g.add_const (3 * ν)).sin).const_mul (e / 2))
  rw [funext fun g' ↦ brouwerS1_def μ R L G H l g']
  convert ((hpart2.const_mul (G ^ 2 - H ^ 2)).const_add
    ((G ^ 2 - 3 * H ^ 2) * (l - ν - e * Real.sin ν))).const_mul (μ ^ 2 * R ^ 2 / (4 * G ^ 5))
    using 1
  ring

private lemma sin_two_mul_add_two_pi (a b : ℝ) (k : ℕ) :
    Real.sin (a + k * (b + 2 * Real.pi)) = Real.sin (a + k * b) := by
  rw [show a + k * (b + 2 * Real.pi) = (a + k * b) + k * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

@[simp, grind =] theorem brouwerS1_add_two_pi_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) : brouwerS1 μ R L G H (l + 2 * Real.pi) g = brouwerS1 μ R L G H l g := by
  simp only [brouwerS1_def, trueAnomaly_add_two_pi (abs_delaunayEcc_lt_one hG hGL),
    Real.sin_add_two_pi]
  have hs2 := sin_two_mul_add_two_pi (2 * g) (trueAnomaly (delaunayEcc L G) l) 2
  have hs1 := sin_two_mul_add_two_pi (2 * g) (trueAnomaly (delaunayEcc L G) l) 1
  have hs3 := sin_two_mul_add_two_pi (2 * g) (trueAnomaly (delaunayEcc L G) l) 3
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hs2 hs1 hs3
  rw [show l + 2 * Real.pi - (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi) =
      l - trueAnomaly (delaunayEcc L G) l by ring, hs2, hs1, hs3]

@[simp, grind =] theorem brouwerS1_add_two_pi_g (μ R L G H l g : ℝ) :
    brouwerS1 μ R L G H l (g + 2 * Real.pi) = brouwerS1 μ R L G H l g := by
  simp only [brouwerS1_def]
  have hs : ∀ x : ℝ, Real.sin (2 * (g + 2 * Real.pi) + x) = Real.sin (2 * g + x) := fun x ↦ by
    rw [show 2 * (g + 2 * Real.pi) + x = (2 * g + x) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  rw [hs, hs, hs]

/-- Printed formula for `S_1` in `arXiv:2212.14243v1` (line 901), with `(1 / 2) * sin(2g + 3ν)`
missing the eccentricity factor `e`. -/
noncomputable def brouwerS1Paper (μ R L G H l g : ℝ) : ℝ :=
  let e := delaunayEcc L G
  let ν := trueAnomaly e l
  (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) *
    ((G ^ 2 - 3 * H ^ 2) * (l - ν - e * Real.sin ν) +
      (G ^ 2 - H ^ 2) *
        ((3 / 2) * Real.sin (2 * g + 2 * ν) +
          (3 * e / 2) * Real.sin (2 * g + ν) +
          (1 / 2) * Real.sin (2 * g + 3 * ν)))
/-- Definitional equation for `brouwerS1Paper`. -/
theorem brouwerS1Paper_def (μ R L G H l g : ℝ) : brouwerS1Paper μ R L G H l g =
    (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * ((G ^ 2 - 3 * H ^ 2) * (l - trueAnomaly (delaunayEcc L G) l -
      delaunayEcc L G * Real.sin (trueAnomaly (delaunayEcc L G) l)) + (G ^ 2 - H ^ 2) *
        ((3 / 2) * Real.sin (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) +
          (3 * delaunayEcc L G / 2) * Real.sin (2 * g + trueAnomaly (delaunayEcc L G) l) +
          (1 / 2) * Real.sin (2 * g + 3 * trueAnomaly (delaunayEcc L G) l))) := (rfl)

/-- Explicit erratum witness on a genuine non-degenerate elliptical orbit
(`μ = 1, R = 1, L = 2, G = 1, H = 0, l = 0, g = 0`): the printed formula `brouwerS1Paper`
(line 901 of `arXiv:2212.14243v1`) fails equation `\label{eqn:condition-on-S1-I}`. -/
theorem brouwerS1_paper_typo_counterexample :
    deriv (fun l' ↦ brouwerS1Paper 1 1 2 1 0 l' 0) 0 ≠
      (1 ^ 2 * 1 ^ 2 / (4 * 2 ^ 3 * 1 ^ 2)) *
        ((-1 ^ 2 + 3 * 0 ^ 2) * (radiusRatio 2 1 0 ^ 3 - (2 / 1) ^ 3) +
          3 * (1 ^ 2 - 0 ^ 2) * radiusRatio 2 1 0 ^ 3 *
            Real.cos (2 * 0 + 2 * trueAnomaly (delaunayEcc 2 1) 0)) := by
  have hG : (0 : ℝ) < 1 := zero_lt_one; have hGL : (1 : ℝ) ≤ 2 := by norm_num
  set e := delaunayEcc 2 1
  have he : |e| < 1 := abs_delaunayEcc_lt_one hG hGL
  have he_lt : e < 1 := delaunayEcc_lt_one hG hGL; have he_nn : 0 ≤ e := delaunayEcc_nonneg 2 1
  have hdiff_eq : (fun l' ↦ brouwerS1Paper 1 1 2 1 0 l' 0) =
      (fun l' ↦ brouwerS1 1 1 2 1 0 l' 0) +
        fun l' ↦ ((1 - e) / 8) * Real.sin (3 * trueAnomaly e l') := by
    ext l'; simp only [Pi.add_apply, brouwerS1Paper_def, brouwerS1_def, mul_zero, zero_add]
    change (1 ^ 2 * 1 ^ 2 / (4 * 1 ^ 5)) *
        ((1 ^ 2 - 3 * 0 ^ 2) * (l' - trueAnomaly e l' - e * Real.sin (trueAnomaly e l')) +
          (1 ^ 2 - 0 ^ 2) * ((3 / 2) * Real.sin (2 * trueAnomaly e l') +
            (3 * e / 2) * Real.sin (trueAnomaly e l') +
              (1 / 2) * Real.sin (3 * trueAnomaly e l'))) =
      (1 ^ 2 * 1 ^ 2 / (4 * 1 ^ 5)) *
        ((1 ^ 2 - 3 * 0 ^ 2) * (l' - trueAnomaly e l' - e * Real.sin (trueAnomaly e l')) +
          (1 ^ 2 - 0 ^ 2) * ((3 / 2) * Real.sin (2 * trueAnomaly e l') +
            (3 * e / 2) * Real.sin (trueAnomaly e l') +
              (e / 2) * Real.sin (3 * trueAnomaly e l'))) +
        ((1 - e) / 8) * Real.sin (3 * trueAnomaly e l')
    ring
  have hν0 : trueAnomaly e 0 = 0 := trueAnomaly_zero he
  have hν' : HasDerivAt (trueAnomaly e) (8 * (1 + e) ^ 2) 0 := by
    have h := hasDerivAt_trueAnomaly_l he 0
    rw [hν0, Real.cos_zero, mul_one, sqrt_one_sub_delaunayEcc_sq hG hGL] at h
    convert h using 1; ring
  have hrem : HasDerivAt (fun l' ↦ ((1 - e) / 8) * Real.sin (3 * trueAnomaly e l'))
      (3 * (1 - e) * (1 + e) ^ 2) 0 := by
    have hsin := (hν'.const_mul 3).sin
    rw [hν0, mul_zero, Real.cos_zero, one_mul] at hsin
    convert hsin.const_mul ((1 - e) / 8) using 1; ring
  rw [hdiff_eq, ((hasDerivAt_brouwerS1_l 1 1 hG hGL 0 0 0).add hrem).deriv]
  have hpos : 0 < 3 * (1 - e) * (1 + e) ^ 2 := by positivity
  linarith

end FirstOrderBrouwer

end

end Papers.arxiv_2212_14243
