module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import Papers.lipics_itcs_2022_22.Norms

import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Berry–Esseen Central Limit Theorem via Stein's Method

Formalizes Theorem 2.10 of Bhattiprolu, Lee, and Tulsiani,
*"Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem"*
(LIPIcs ITCS 2022, `doi:10.4230/LIPIcs.ITCS.2022.22`), unconditionally under standard Lean axioms.

The proof follows the Chen–Shao Stein's method approach:
1. Establish elementary Mills-ratio bounds `u (1 - Φ u) ≤ φ u` and `M(u) ≤ √(π / 2)` for the
   standard Gaussian.
2. Construct the exact Stein solution `steinSol z` for the indicator `1_{(-∞, z]}`, prove its
   uniform bounds `0 < steinSol z w ≤ √(π / 2) / 2` and `|steinSolDeriv z w| ≤ 1`, and verify
   piecewise fundamental theorem of calculus `steinSol z b - steinSol z a = ∫ t in a..b, ...`.
3. Prove the Chen–Shao concentration inequality `P(a ≤ W ≤ b) ≤ (2/3)(b - a) + (8/3) γ` for
   unit-variance sums of independent centered `L³` random variables using a piecewise-linear ramp.
4. Combine Stein's identity with leave-one-out concentration on `W - X_i` to deduce
   `|P(W ≤ z) - Φ(z)| ≤ 10 γ`, and rescale to arbitrary variance `‖a‖_{ℓ_2}^2`.

## Main results

* `Papers.lipics_itcs_2022_22.berryEsseen_normalized_pi`: normalized Berry–Esseen bound
  `|P(∑ X_i ≤ z) - Φ(z)| ≤ 10 ∑ E|X_i|³` on product measures.
* `Papers.lipics_itcs_2022_22.berryEsseen_pi`: general Berry–Esseen bound (Theorem 2.10) on
  product measures with arbitrary variance `‖a‖_{ℓ_2}^2`.
* `Papers.lipics_itcs_2022_22.berryEsseen_rademacher`: Berry–Esseen bound for weighted sums
  `⟨a, x⟩` of uniform `±1` signs on the Boolean hypercube.
-/

public section

namespace Papers.lipics_itcs_2022_22

open MeasureTheory ProbabilityTheory Finset Real Set Filter
open scoped BigOperators NNReal ENNReal Topology

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### 1. Gaussian density, CDF derivatives, and Mills-ratio bounds -/

section MillsRatio

private theorem gaussianPDFReal_std_pos (x : ℝ) : 0 < φ x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

private theorem hasDerivAt_cdf_std (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have hcont : Continuous φ := continuous_gaussianPDFReal 0 1
  have hint : Integrable φ volume := by
    have h := integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1)
      (g := fun _ => (1 : ℝ)) one_ne_zero
    simpa using h.1 (integrable_const 1)
  have hfun : Φ = fun y => ∫ t in Iic y, φ t := funext (cdf_gaussianReal_eq_integral 0 one_ne_zero)
  rw [hfun]
  have hsplit (y : ℝ) : ∫ t in Iic y, φ t = (∫ t in Iic x, φ t) + ∫ t in x..y, φ t := by
    have h1 := hint.integrableOn (s := Iic x)
    have h2 := hint.integrableOn (s := Iic y)
    rcases le_total x y with hxy | hyx
    · rw [intervalIntegral.integral_of_le hxy, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc h1 (hint.integrableOn (s := Ioc x y)), Iic_union_Ioc_eq_Iic hxy]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx]
      have hu := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h2
        (hint.integrableOn (s := Ioc y x))
      rw [Iic_union_Ioc_eq_Iic hyx] at hu
      linarith
  have hd : HasDerivAt (fun y => (∫ t in Iic x, φ t) + ∫ t in x..y, φ t) (φ x) x := by
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (∫ t in Iic x, φ t)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hsplit)

private theorem one_sub_cdf_eq_integral_Ioi (x : ℝ) :
    1 - Φ x = ∫ t in Ioi x, φ t := by
  have h1 : (gaussianReal 0 1).real (Iic x) + (gaussianReal 0 1).real (Ioi x) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      probReal_univ]
  have hcdf : (gaussianReal 0 1).real (Iic x) = Φ x := (cdf_eq_real _ _).symm
  have hioi : (gaussianReal 0 1).real (Ioi x) = ∫ t in Ioi x, φ t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        fun t _ => gaussianPDFReal_nonneg 0 1 t)]
  linarith

private theorem integrable_mul_gaussianPDFReal_Ioi (x : ℝ) :
    IntegrableOn (fun t => t * φ t) (Ioi x) volume := by
  have h := (integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1)
    (g := id) one_ne_zero).1 ((memLp_id_gaussianReal 1).integrable le_rfl)
  exact (h.congr (ae_of_all _ fun t => by simp [mul_comm])).integrableOn

private theorem integral_Ioi_mul_gaussianPDFReal (x : ℝ) :
    ∫ t in Ioi x, t * φ t = φ x := by
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun s => -φ s) (t * φ t) t := fun t _ => by
    have h := (hasDerivAt_gaussianPDFReal 0 1 t).neg
    convert h using 1
    simp
  have htend : Tendsto (fun s => -φ s) atTop (𝓝 0) := by
    have hφ0 : Tendsto φ atTop (𝓝 0) := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
      have h2 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
        simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_exp_atBot.comp h2).const_mul (√(2 * π))⁻¹
    simpa only [neg_zero] using hφ0.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrable_mul_gaussianPDFReal_Ioi x)
    htend
  linarith

/-- Mills-ratio upper bound: `x * (1 - Φ x) ≤ φ x` for all `x : ℝ`. -/
private theorem mul_one_sub_cdf_le_pdf (x : ℝ) :
    x * (1 - Φ x) ≤ φ x := by
  rw [one_sub_cdf_eq_integral_Ioi, ← integral_const_mul, ← integral_Ioi_mul_gaussianPDFReal x]
  have hint1 : IntegrableOn (fun t => x * φ t) (Ioi x) volume := by
    have h := (integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1)
      (g := fun _ => (1 : ℝ)) one_ne_zero).1 (integrable_const 1)
    exact ((h.congr (ae_of_all _ fun t => by simp)).const_mul x).integrableOn
  refine setIntegral_mono_on hint1 (integrable_mul_gaussianPDFReal_Ioi x) measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (gaussianPDFReal_nonneg 0 1 t)

/-- Mills-ratio value bound: `(1 - Φ x) / φ x ≤ √(π / 2)` for all `x ≥ 0`. -/
private theorem millsRatio_le {x : ℝ} (hx : 0 ≤ x) :
    (1 - Φ x) / φ x ≤ √(π / 2) := by
  let M : ℝ → ℝ := fun t => (1 - Φ t) / φ t
  have hderiv (t : ℝ) : HasDerivAt M (t * M t - 1) t := by
    have hne : φ t ≠ 0 := (gaussianPDFReal_std_pos t).ne'
    refine (((hasDerivAt_cdf_std t).const_sub 1).div
      (by simpa using hasDerivAt_gaussianPDFReal 0 1 t) hne).congr_deriv ?_
    dsimp only [M]; field_simp; ring
  have hanti : AntitoneOn M (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t _ => by
        rw [(hderiv t).deriv]; dsimp only [M]
        rw [mul_div_assoc', sub_nonpos, div_le_one (gaussianPDFReal_std_pos t)]
        exact mul_one_sub_cdf_le_pdf t
  refine (hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx).trans_eq ?_
  dsimp only [M]
  rw [cdf_gaussianReal_zero_zero one_ne_zero, gaussianPDFReal_def]
  dsimp only
  have hpi : 0 < π := Real.pi_pos
  rw [sub_zero, NNReal.coe_one, mul_one, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
    mul_one, div_inv_eq_mul, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num,
    Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  field_simp; linarith [hsq2]

private theorem gaussianPDFReal_std_neg (x : ℝ) : φ (-x) = φ x := by
  simp [gaussianPDFReal_def]

end MillsRatio

/-! ### 2. The Stein solution for indicator test functions -/

section SteinSolution

/-- The exact Stein solution `f_z` for the indicator `1_{(-∞, z]}`:
`f_z'(w) - w f_z(w) = 1_{w ≤ z} - Φ(z)`. -/
noncomputable def steinSol (z w : ℝ) : ℝ :=
  if w ≤ z then (1 - Φ z) * Φ w / φ w else Φ z * (1 - Φ w) / φ w

/-- The canonical derivative `f_z'(w) = w f_z(w) + 1_{w ≤ z} - Φ(z)` of `steinSol z`. -/
noncomputable def steinSolDeriv (z w : ℝ) : ℝ :=
  w * steinSol z w + (if w ≤ z then 1 else 0) - Φ z

private theorem steinSol_pos (z w : ℝ) : 0 < steinSol z w := by
  have hpos (t : ℝ) : 0 < Φ t := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t
  have hlt1 (t : ℝ) : Φ t < 1 := by
    have := hpos (-t); rw [cdf_gaussianReal_neg one_ne_zero] at this; linarith
  have h1 := hpos w; have h2 := hlt1 w; have h3 := hpos z; have h4 := hlt1 z
  have h5 := gaussianPDFReal_std_pos w
  dsimp only [steinSol]
  split_ifs <;> positivity

private theorem continuous_steinSol (z : ℝ) : Continuous (steinSol z) := by
  have hcΦ : Continuous Φ := continuous_cdf_gaussianReal 0 one_ne_zero
  have hcφ : Continuous φ := continuous_gaussianPDFReal 0 1
  have hne : ∀ w, φ w ≠ 0 := fun w => (gaussianPDFReal_std_pos w).ne'
  have hc1 : Continuous (fun w => (1 - Φ z) * Φ w / φ w) :=
    (continuous_const.mul hcΦ).div hcφ hne
  have hc2 : Continuous (fun w => Φ z * (1 - Φ w) / φ w) :=
    (continuous_const.mul (continuous_const.sub hcΦ)).div hcφ hne
  have heq : steinSol z = fun w =>
      if w ≤ z then (1 - Φ z) * Φ w / φ w else Φ z * (1 - Φ w) / φ w := rfl
  rw [heq]
  refine Continuous.if_le hc1 hc2 continuous_id continuous_const fun w hw => ?_
  rw [hw]
  ring

private theorem steinSol_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    steinSol z w ≤ √(π / 2) := by
  have hΦz0 : 0 ≤ Φ z := cdf_nonneg _ _
  have hΦz1 : Φ z ≤ 1 := cdf_le_one _ _
  have hΦw0 : 0 ≤ Φ w := cdf_nonneg _ _
  have hΦw1 : Φ w ≤ 1 := cdf_le_one _ _
  dsimp only [steinSol]
  split_ifs with hwz
  · rcases le_total w 0 with hw0 | hw0
    · have h1 : Φ w / φ w = (1 - Φ (-w)) / φ (-w) := by
        rw [cdf_gaussianReal_neg one_ne_zero, gaussianPDFReal_std_neg]; ring
      rw [mul_div_assoc, h1]
      exact (mul_le_of_le_one_left (div_nonneg (by linarith [cdf_le_one (gaussianReal 0 1) (-w)])
        (gaussianPDFReal_std_pos _).le) (by linarith)).trans (millsRatio_le (by linarith))
    · have hmono : Φ w ≤ Φ z := monotone_cdf _ hwz
      have h1 : 1 - Φ z ≤ 1 - Φ w := by linarith
      have hφ : 0 ≤ φ w := (gaussianPDFReal_std_pos w).le
      calc (1 - Φ z) * Φ w / φ w ≤ (1 - Φ w) * 1 / φ w := by gcongr
        _ = (1 - Φ w) / φ w := by rw [mul_one]
        _ ≤ √(π / 2) := millsRatio_le hw0
  · have hw0 : 0 ≤ w := le_trans hz (le_of_lt (not_le.1 hwz))
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_left (div_nonneg (by linarith) (gaussianPDFReal_std_pos _).le)
      hΦz1).trans (millsRatio_le hw0)

private theorem steinSol_le_four_thirds {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    steinSol z w ≤ 4 / 3 := by
  refine (steinSol_le_of_nonneg hz w).trans ?_
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩

private theorem abs_steinSolDeriv_le_one {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    |steinSolDeriv z w| ≤ 1 := by
  have hΦz0 : 0 ≤ Φ z := cdf_nonneg _ _
  have hΦz1 : Φ z ≤ 1 := cdf_le_one _ _
  have hΦw0 : 0 ≤ Φ w := cdf_nonneg _ _
  have hΦw1 : Φ w ≤ 1 := cdf_le_one _ _
  dsimp only [steinSolDeriv, steinSol]
  split_ifs with hwz
  · rcases le_total w 0 with hw0 | hw0
    · have h1 : w * ((1 - Φ z) * Φ w / φ w) = -(1 - Φ z) * ((-w) * (1 - Φ (-w)) / φ (-w)) := by
        rw [cdf_gaussianReal_neg one_ne_zero, gaussianPDFReal_std_neg]; ring
      have hm : (-w) * (1 - Φ (-w)) / φ (-w) ≤ 1 :=
        (div_le_one (gaussianPDFReal_std_pos (-w))).2 (mul_one_sub_cdf_le_pdf (-w))
      have hm0 : 0 ≤ (-w) * (1 - Φ (-w)) / φ (-w) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith [cdf_le_one (gaussianReal 0 1) (-w)]))
          (gaussianPDFReal_std_pos (-w)).le
      rw [h1, abs_le]
      constructor <;> nlinarith
    · have hm : w * (1 - Φ w) / φ w ≤ 1 :=
        (div_le_one (gaussianPDFReal_std_pos w)).2 (mul_one_sub_cdf_le_pdf w)
      have hmono : Φ w ≤ Φ z := monotone_cdf _ hwz
      have hφ : 0 ≤ φ w := (gaussianPDFReal_std_pos w).le
      have hterm0 : 0 ≤ w * ((1 - Φ z) * Φ w / φ w) := by
        have := gaussianPDFReal_std_pos w
        positivity
      have hterm1 : w * ((1 - Φ z) * Φ w / φ w) ≤ Φ w := by
        calc w * ((1 - Φ z) * Φ w / φ w)
            = (w * (1 - Φ z) / φ w) * Φ w := by ring
          _ ≤ (w * (1 - Φ w) / φ w) * Φ w := by gcongr
          _ ≤ 1 * Φ w := mul_le_mul_of_nonneg_right hm hΦw0
          _ = Φ w := one_mul _
      rw [abs_le]
      constructor <;> linarith
  · have hw0 : 0 ≤ w := le_trans hz (le_of_lt (not_le.1 hwz))
    have hm : w * (1 - Φ w) / φ w ≤ 1 :=
      (div_le_one (gaussianPDFReal_std_pos w)).2 (mul_one_sub_cdf_le_pdf w)
    have hm0 : 0 ≤ w * (1 - Φ w) / φ w :=
      div_nonneg (mul_nonneg hw0 (by linarith)) (gaussianPDFReal_std_pos w).le
    have heq : w * (Φ z * (1 - Φ w) / φ w) + 0 - Φ z = Φ z * (w * (1 - Φ w) / φ w - 1) := by
      ring
    rw [heq, abs_le]
    constructor <;> nlinarith

private theorem hasDerivAt_steinSol_of_lt {z w : ℝ} (hw : w < z) :
    HasDerivAt (steinSol z) (steinSolDeriv z w) w := by
  have hne : φ w ≠ 0 := (gaussianPDFReal_std_pos w).ne'
  have hd : HasDerivAt (fun s => (1 - Φ z) * Φ s / φ s) (steinSolDeriv z w) w := by
    refine (((hasDerivAt_cdf_std w).const_mul (1 - Φ z)).div
      (by simpa using hasDerivAt_gaussianPDFReal 0 1 w) hne).congr_deriv ?_
    simp only [steinSolDeriv, steinSol, hw.le, ↓reduceIte]; field_simp; ring
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [eventually_lt_nhds hw] with s hs; simp only [steinSol, hs.le, ↓reduceIte])

private theorem hasDerivAt_steinSol_of_gt {z w : ℝ} (hw : z < w) :
    HasDerivAt (steinSol z) (steinSolDeriv z w) w := by
  have hne : φ w ≠ 0 := (gaussianPDFReal_std_pos w).ne'
  have hd : HasDerivAt (fun s => Φ z * (1 - Φ s) / φ s) (steinSolDeriv z w) w := by
    refine ((((hasDerivAt_cdf_std w).const_sub 1).const_mul (Φ z)).div
      (by simpa using hasDerivAt_gaussianPDFReal 0 1 w) hne).congr_deriv ?_
    simp only [steinSolDeriv, steinSol, not_le.2 hw, ↓reduceIte]; field_simp; ring
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hw] with s hs; simp only [steinSol, not_le.2 hs, ↓reduceIte])

private theorem measurable_steinSolDeriv (z : ℝ) : Measurable (steinSolDeriv z) := by
  have h1 : Measurable (fun w => w * steinSol z w) :=
    measurable_id.mul (continuous_steinSol z).measurable
  have h2 : Measurable (fun w : ℝ => if w ≤ z then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_Iic) measurable_const measurable_const
  exact (h1.add h2).sub measurable_const

private theorem intervalIntegrable_steinSolDeriv {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    IntervalIntegrable (steinSolDeriv z) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ))
    intervalIntegrable_const (measurable_steinSolDeriv z).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_steinSolDeriv_le_one hz t

/-- Piecewise fundamental theorem of calculus for `steinSol z` on any interval `[a, b]`. -/
private theorem steinSol_sub_eq_intervalIntegral {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    steinSol z b - steinSol z a = ∫ t in a..b, steinSolDeriv z t := by
  have hle : ∀ {u v : ℝ}, u ≤ v → steinSol z v - steinSol z u = ∫ t in u..v, steinSolDeriv z t := by
    intro u v huv
    have hpiece : ∀ {p q : ℝ}, p ≤ q → (q ≤ z ∨ z ≤ p) →
        steinSol z q - steinSol z p = ∫ t in p..q, steinSolDeriv z t := by
      intro p q hpq hside
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
        (continuous_steinSol z).continuousOn (fun t ht => ?_)
        (intervalIntegrable_steinSolDeriv hz p q)).symm
      rcases hside with hq | hp
      · exact hasDerivAt_steinSol_of_lt (lt_of_lt_of_le ht.2 hq)
      · exact hasDerivAt_steinSol_of_gt (lt_of_le_of_lt hp ht.1)
    by_cases h1 : v ≤ z
    · exact hpiece huv (Or.inl h1)
    · by_cases h2 : z ≤ u
      · exact hpiece huv (Or.inr h2)
      · have huz : u ≤ z := le_of_lt (not_le.1 h2)
        have hzv : z ≤ v := le_of_lt (not_le.1 h1)
        have ha := hpiece huz (Or.inl le_rfl)
        have hb := hpiece hzv (Or.inr le_rfl)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_steinSolDeriv hz u z) (intervalIntegrable_steinSolDeriv hz z v)]
        linarith
  rcases le_total a b with hab | hba
  · exact hle hab
  · rw [intervalIntegral.integral_symm, ← hle hba]
    ring

private theorem abs_intervalIntegral_le_of_bound {g : ℝ → ℝ} {a b C : ℝ}
    (hg : IntervalIntegrable g volume a b) (hbd : ∀ t, |g t| ≤ C) :
    |∫ t in a..b, g t| ≤ C * |b - a| := by
  have hle : ∀ {u v : ℝ}, u ≤ v → IntervalIntegrable g volume u v →
      |∫ t in u..v, g t| ≤ C * (v - u) := fun {u v} huv hgi =>
    calc |∫ t in u..v, g t|
        ≤ ∫ t in u..v, |g t| := intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ _ in u..v, C := intervalIntegral.integral_mono_on huv hgi.abs intervalIntegrable_const
            fun t _ => hbd t
      _ = C * (v - u) := by simp [mul_comm]
  rcases le_total a b with hab | hba
  · simpa [abs_of_nonneg (sub_nonneg.2 hab)] using hle hab hg
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hba)]
    exact hle hba hg.symm

/-- `steinSol z` is `1`-Lipschitz whenever `0 ≤ z`. -/
private theorem abs_steinSol_sub_le {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    |steinSol z b - steinSol z a| ≤ |b - a| := by
  rw [steinSol_sub_eq_intervalIntegral hz a b]
  simpa using abs_intervalIntegral_le_of_bound (intervalIntegrable_steinSolDeriv hz a b)
    (abs_steinSolDeriv_le_one hz)

end SteinSolution

/-! ### 3. Moments, variance, and Chen–Shao concentration inequality -/

section Concentration

variable {ι : Type*} [Fintype ι]

private theorem probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private theorem memLp_sum_pi_real {p : ℝ≥0∞} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, MemLp id p (μ i)) :
    MemLp (fun w : ι → ℝ => ∑ i, w i) p (Measure.pi μ) :=
  memLp_finsetSum (f := fun i (w : ι → ℝ) => w i) _ fun i _ =>
    (hμ i).comp_measurePreserving (measurePreserving_eval μ i)

private theorem memLp_sum_erase_pi_real [DecidableEq ι] {p : ℝ≥0∞} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, MemLp id p (μ i)) (i : ι) :
    MemLp (fun w : ι → ℝ => ∑ j ∈ univ.erase i, w j) p (Measure.pi μ) :=
  memLp_finsetSum (f := fun j (w : ι → ℝ) => w j) _ fun j _ =>
    (hμ j).comp_measurePreserving (measurePreserving_eval μ j)

private theorem integral_mul_indep_coord [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : ℝ → ℝ} {g : (ι → ℝ) → ℝ}
    (hf : Integrable f (μ i)) (hg : Integrable g (Measure.pi μ))
    (hignore : ∀ w z, g (Function.update w i z) = g w) :
    ∫ w, f (w i) * g w ∂Measure.pi μ = (∫ s, f s ∂μ i) * (∫ w, g w ∂Measure.pi μ) := by
  have hint : Integrable (fun w : ι → ℝ => f (w i) * g w) (Measure.pi μ) := by
    have hmp := measurePreserving_update μ i
    have hcomp : Integrable ((fun w => f (w i) * g w) ∘ fun p : (ι → ℝ) × ℝ =>
        Function.update p.1 i p.2) ((Measure.pi μ).prod (μ i)) := by
      have hprod : Integrable (fun p : (ι → ℝ) × ℝ => g p.1 * f p.2) ((Measure.pi μ).prod (μ i)) :=
        hg.mul_prod hf
      exact hprod.congr (ae_of_all _ fun p => by
        simp only [Function.comp_def, Function.update_self, hignore, mul_comm])
    exact (hmp.integrable_comp
      ((hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval μ i)).mul
        hg.aestronglyMeasurable)).1 hcomp
  rw [← integral_integral_update μ hint i]
  simp_rw [Function.update_self, hignore, integral_mul_const, integral_const_mul]

private theorem integral_eval_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (μ i)) :
    ∫ w, f (w i) ∂Measure.pi μ = ∫ x, f x ∂μ i := by
  have hmp : (Measure.pi μ).map (fun w : ι → ℝ => w i) = μ i :=
    (measurePreserving_eval μ i).map_eq
  rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable (by rwa [hmp])]

private theorem integral_sum_fn_sq_eq (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ι → ℝ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 (μ i)) (hmean : ∀ i, ∫ s, Z i s ∂μ i = 0)
    (s : Finset ι) :
    ∫ w, (∑ i ∈ s, Z i (w i)) ^ 2 ∂Measure.pi μ = ∑ i ∈ s, ∫ x, Z i x ^ 2 ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsi : MemLp (fun w : ι → ℝ => ∑ j ∈ s, Z j (w j)) 2 (Measure.pi μ) :=
      memLp_finsetSum _ fun j _ => (hZ j).comp_measurePreserving (measurePreserving_eval μ j)
    have hwi : MemLp (fun w : ι → ℝ => Z i (w i)) 2 (Measure.pi μ) :=
      (hZ i).comp_measurePreserving (measurePreserving_eval μ i)
    have hsq1 : Integrable (fun w : ι → ℝ => Z i (w i) ^ 2) (Measure.pi μ) := hwi.integrable_sq
    have hsq2 : Integrable (fun w : ι → ℝ => (∑ j ∈ s, Z j (w j)) ^ 2) (Measure.pi μ) :=
      hsi.integrable_sq
    have hmul : Integrable (fun w : ι → ℝ => 2 * (Z i (w i) * ∑ j ∈ s, Z j (w j))) (Measure.pi μ) :=
      (hwi.integrable_mul hsi).const_mul 2
    have hadd : Integrable (fun w : ι → ℝ =>
        Z i (w i) ^ 2 + 2 * (Z i (w i) * ∑ j ∈ s, Z j (w j))) (Measure.pi μ) := hsq1.add hmul
    have hexp (w : ι → ℝ) : (∑ j ∈ insert i s, Z j (w j)) ^ 2 =
        Z i (w i) ^ 2 + 2 * (Z i (w i) * ∑ j ∈ s, Z j (w j)) +
          (∑ j ∈ s, Z j (w j)) ^ 2 := by
      rw [sum_insert hi]; ring
    simp_rw [hexp]
    rw [integral_add hadd hsq2, integral_add hsq1 hmul, integral_const_mul,
      integral_mul_indep_coord μ i ((hZ i).integrable one_le_two) (hsi.integrable one_le_two)
        (fun w z => sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]),
      hmean i, zero_mul, mul_zero, add_zero, ih, sum_insert hi]
    congr 1
    exact integral_eval_pi μ i ((hZ i).aestronglyMeasurable.pow 2)

private theorem integral_sum_sq_eq (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (hmean : ∀ i, ∫ s, s ∂μ i = 0) (s : Finset ι) :
    ∫ w, (∑ i ∈ s, w i) ^ 2 ∂Measure.pi μ = ∑ i ∈ s, ∫ x, x ^ 2 ∂μ i :=
  integral_sum_fn_sq_eq μ (fun _ => id) hμ hmean s

private theorem integrable_mul_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} (hf : Integrable f P) (hg : AEStronglyMeasurable g P)
    (hbd : ∀ ω, |g ω| ≤ C) : Integrable (fun ω => f ω * g ω) P := by
  refine (hf.abs.const_mul C).mono' (hf.aestronglyMeasurable.mul hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd ω) (abs_nonneg _)

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hcs := sq_integral_mul_le (P := P) (f := fun ω => |f ω|) (g := fun _ => (1 : ℝ))
    (by simpa [sq_abs] using hf.integrable_sq) (by simp)
    (by simpa using (hf.integrable one_le_two).abs)
  simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private theorem isProb_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    IsProbabilityMeasure (μ.map (c * ·)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).2 inferInstance

private theorem memLp_map_mul {μ : Measure ℝ} {p : ℝ≥0∞} (hμ : MemLp id p μ) (c : ℝ) :
    MemLp id p (μ.map (c * ·)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul c).aemeasurable).2
    (hμ.const_mul c)

private theorem integral_map_mul (μ : Measure ℝ) (c : ℝ) :
    ∫ s, s ∂μ.map (c * ·) = c * ∫ s, s ∂μ := by
  rw [integral_map (measurable_const_mul c).aemeasurable (f := fun s : ℝ => s) (by fun_prop),
    integral_const_mul]

private theorem integral_sq_map_mul (μ : Measure ℝ) (c : ℝ) :
    ∫ s, s ^ 2 ∂μ.map (c * ·) = c ^ 2 * ∫ s, s ^ 2 ∂μ := by
  rw [integral_map (measurable_const_mul c).aemeasurable (f := fun s : ℝ => s ^ 2) (by fun_prop)]
  simp only [mul_pow, integral_const_mul]

private theorem integral_abs_cube_map_mul (μ : Measure ℝ) (c : ℝ) :
    ∫ s, |s| ^ 3 ∂μ.map (c * ·) = |c| ^ 3 * ∫ s, |s| ^ 3 ∂μ := by
  rw [integral_map (measurable_const_mul c).aemeasurable (f := fun s : ℝ => |s| ^ 3) (by fun_prop)]
  simp only [abs_mul, mul_pow, integral_const_mul]

/-- The piecewise-linear ramp function used in Chen–Shao's concentration proof. -/
private noncomputable def csRamp (a b δ x : ℝ) : ℝ :=
  max (-(b - a) / 2 - δ) (min ((b - a) / 2 + δ) (x - (a + b) / 2))

private theorem continuous_csRamp (a b δ : ℝ) : Continuous (csRamp a b δ) := by
  unfold csRamp
  fun_prop

private theorem abs_csRamp_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (x : ℝ) :
    |csRamp a b δ x| ≤ (b - a) / 2 + δ := by
  unfold csRamp
  rw [abs_le]
  constructor
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact max_le (by linarith) (min_le_left _ _)

private theorem csRamp_mono (a b δ : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    csRamp a b δ x ≤ csRamp a b δ y := by
  unfold csRamp
  exact max_le_max (le_refl _) (min_le_min (le_refl _) (by linarith))

private theorem csRamp_eq_of_mem {a b δ x : ℝ} (hlo : a - δ ≤ x) (hhi : x ≤ b + δ) :
    csRamp a b δ x = x - (a + b) / 2 := by
  unfold csRamp
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem mul_csRamp_sub_nonneg (a b δ w x : ℝ) :
    0 ≤ x * (csRamp a b δ w - csRamp a b δ (w - x)) := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (sub_nonneg.2 (csRamp_mono a b δ (by linarith)))
  · have h1 : csRamp a b δ w ≤ csRamp a b δ (w - x) := csRamp_mono a b δ (by linarith)
    nlinarith

private theorem mul_csRamp_sub_ge_of_mem {a b δ w x : ℝ} (hδ : 0 ≤ δ) (hw : w ∈ Icc a b) :
    |x| * min |x| δ ≤ x * (csRamp a b δ w - csRamp a b δ (w - x)) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    set r := min x δ
    have hr1 : r ≤ x := min_le_left _ _
    have hr2 : r ≤ δ := min_le_right _ _
    have hr0 : 0 ≤ r := le_min hx hδ
    have h1 := csRamp_eq_of_mem (a := a) (b := b) (δ := δ) (x := w)
      (by linarith [hw.1]) (by linarith [hw.2])
    have h2 := csRamp_eq_of_mem (a := a) (b := b) (δ := δ) (x := w - r)
      (by linarith [hw.1]) (by linarith [hw.2])
    have h3 : csRamp a b δ (w - x) ≤ csRamp a b δ (w - r) := csRamp_mono a b δ (by linarith)
    nlinarith
  · rw [abs_of_nonpos hx]
    set r := min (-x) δ
    have hr1 : r ≤ -x := min_le_left _ _
    have hr2 : r ≤ δ := min_le_right _ _
    have hr0 : 0 ≤ r := le_min (by linarith) hδ
    have h1 := csRamp_eq_of_mem (a := a) (b := b) (δ := δ) (x := w)
      (by linarith [hw.1]) (by linarith [hw.2])
    have h2 := csRamp_eq_of_mem (a := a) (b := b) (δ := δ) (x := w + r)
      (by linarith [hw.1]) (by linarith [hw.2])
    have h3 : csRamp a b δ (w + r) ≤ csRamp a b δ (w - x) := csRamp_mono a b δ (by linarith)
    nlinarith

private theorem sq_sub_mul_min_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    t ^ 2 - t * min t δ ≤ t ^ 3 / (4 * δ) := by
  rcases le_total t δ with h | h
  · rw [min_eq_left h]
    have : (0 : ℝ) ≤ t ^ 3 / (4 * δ) := by positivity
    nlinarith
  · rw [min_eq_right h, le_div_iff₀ (by positivity)]
    have hsq : 0 ≤ t * (t - 2 * δ) ^ 2 := by positivity
    nlinarith

private theorem gamma_pos_of_var_eq_one (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 3 (μ i)) (hvar : ∑ i, ∫ s, s ^ 2 ∂μ i = 1) :
    0 < ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
  have hnonneg : 0 ≤ ∑ i, ∫ s, |s| ^ 3 ∂μ i :=
    sum_nonneg fun i _ => integral_nonneg fun s => by positivity
  refine lt_of_le_of_ne hnonneg (fun h0 => ?_)
  have hall : ∀ i ∈ (univ : Finset ι), ∫ s, |s| ^ 3 ∂μ i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg fun s => by positivity).1 h0.symm
  have hv0 : ∑ i, ∫ s, s ^ 2 ∂μ i = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hlyap := sqrt_integral_sq_pow_three_le (hμ i)
    rw [hall i (mem_univ i)] at hlyap
    have hnn : 0 ≤ ∫ s, s ^ 2 ∂μ i := integral_nonneg fun _ => sq_nonneg _
    have hsq0 : √(∫ s, s ^ 2 ∂μ i) = 0 :=
      le_antisymm (by by_contra hgt; push Not at hgt; linarith [pow_pos hgt 3]) (Real.sqrt_nonneg _)
    exact (Real.sqrt_eq_zero hnn).1 hsq0
  linarith

/-- **Chen–Shao concentration inequality** for unit-variance sums of independent centered `L³`
random variables: `P(a ≤ ∑ X_i ≤ b) ≤ (2 / 3)(b - a) + (8 / 3) γ`. -/
private theorem concentration_unit_var (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 3 (μ i)) (hmean : ∀ i, ∫ s, s ∂μ i = 0)
    (hvar : ∑ i, ∫ s, s ^ 2 ∂μ i = 1) {a b : ℝ} (hab : a ≤ b) :
    (Measure.pi μ).real {w | a ≤ ∑ i, w i ∧ ∑ i, w i ≤ b} ≤
      (2 / 3 : ℝ) * (b - a) + (8 / 3 : ℝ) * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
  classical
  set P := Measure.pi μ
  set γ := ∑ i, ∫ s, |s| ^ 3 ∂μ i
  have hγ : 0 < γ := gamma_pos_of_var_eq_one μ hμ hvar
  set g : ℝ → ℝ := csRamp a b γ
  set W : (ι → ℝ) → ℝ := fun w => ∑ i, w i
  have hWm : Measurable W := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hμ2 : ∀ i, MemLp id 2 (μ i) := fun i => (hμ i).mono_exponent (by norm_num)
  have hW2 : MemLp W 2 P := memLp_sum_pi_real μ hμ2
  have hWsq : ∫ w, W w ^ 2 ∂P = 1 := (integral_sum_sq_eq μ hμ2 hmean univ).trans hvar
  have hWabs : ∫ w, |W w| ∂P ≤ 1 := by
    simpa [hWsq] using integral_abs_le_sqrt_integral_sq hW2
  have hg_bound (x : ℝ) : |g x| ≤ (b - a) / 2 + γ := abs_csRamp_le hab hγ.le x
  have hWg_int : Integrable (fun w => W w * g (W w)) P :=
    integrable_mul_bounded (hW2.integrable one_le_two)
      ((continuous_csRamp a b γ).comp_aestronglyMeasurable hW2.aestronglyMeasurable)
      fun w => hg_bound (W w)
  have hupper : ∫ w, W w * g (W w) ∂P ≤ (b - a) / 2 + γ := by
    calc ∫ w, W w * g (W w) ∂P
        ≤ ∫ w, ((b - a) / 2 + γ) * |W w| ∂P := by
          refine integral_mono hWg_int (((hW2.integrable one_le_two).abs).const_mul _) fun w => ?_
          calc W w * g (W w) ≤ |W w * g (W w)| := le_abs_self _
            _ = |W w| * |g (W w)| := abs_mul _ _
            _ ≤ |W w| * ((b - a) / 2 + γ) := mul_le_mul_of_nonneg_left (hg_bound _) (abs_nonneg _)
            _ = ((b - a) / 2 + γ) * |W w| := mul_comm _ _
      _ = ((b - a) / 2 + γ) * ∫ w, |W w| ∂P := integral_const_mul _ _
      _ ≤ ((b - a) / 2 + γ) * 1 := mul_le_mul_of_nonneg_left hWabs (by linarith)
      _ = (b - a) / 2 + γ := mul_one _
  have hwi_g_int (i : ι) : Integrable (fun w : ι → ℝ => w i * g (W w)) P :=
    integrable_mul_bounded
      (((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two)
      ((continuous_csRamp a b γ).comp_aestronglyMeasurable hW2.aestronglyMeasurable)
      fun w => hg_bound (W w)
  have hwi_grem_int (i : ι) :
      Integrable (fun w : ι → ℝ => w i * g (∑ j ∈ univ.erase i, w j)) P :=
    integrable_mul_bounded
      (((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two)
      ((continuous_csRamp a b γ).comp_aestronglyMeasurable
        (memLp_sum_erase_pi_real μ hμ2 i).aestronglyMeasurable)
      fun _ => hg_bound _
  have hrem_zero (i : ι) : ∫ w : ι → ℝ, w i * g (∑ j ∈ univ.erase i, w j) ∂P = 0 := by
    have hgrem : Integrable (fun w : ι → ℝ => g (∑ j ∈ univ.erase i, w j)) P :=
      Integrable.of_bound
        ((continuous_csRamp a b γ).comp_aestronglyMeasurable
          (memLp_sum_erase_pi_real μ hμ2 i).aestronglyMeasurable)
        ((b - a) / 2 + γ) (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hg_bound _)
    rw [integral_mul_indep_coord μ i (f := fun s => s) ((hμ2 i).integrable one_le_two) hgrem
      (fun w z => congrArg g (sum_congr rfl fun j hj =>
        Function.update_of_ne (ne_of_mem_erase hj) _ _)), hmean i, zero_mul]
  have hexpand : ∫ w, W w * g (W w) ∂P =
      ∫ w, ∑ i, w i * (g (W w) - g (W w - w i)) ∂P := by
    have hsum1 : ∫ w, W w * g (W w) ∂P = ∑ i, ∫ w, w i * g (W w) ∂P := by
      simp_rw [W, sum_mul]
      exact integral_finsetSum _ fun i _ => hwi_g_int i
    rw [hsum1, integral_finsetSum]
    · refine sum_congr rfl fun i _ => ?_
      have hsub (w : ι → ℝ) : W w - w i = ∑ j ∈ univ.erase i, w j := by
        simp only [W, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
      simp_rw [hsub, mul_sub]
      rw [integral_sub (hwi_g_int i) (hwi_grem_int i), hrem_zero i, sub_zero]
    · intro i _
      have hsub : (fun w : ι → ℝ => w i * (g (W w) - g (W w - w i))) =
          fun w => w i * g (W w) - w i * g (∑ j ∈ univ.erase i, w j) := funext fun w => by
        rw [mul_sub, show W w - w i = ∑ j ∈ univ.erase i, w j by
          simp only [W, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]]
      rw [hsub]
      exact (hwi_g_int i).sub (hwi_grem_int i)
  set A : Set (ι → ℝ) := {w | a ≤ W w ∧ W w ≤ b}
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const hWm).inter (measurableSet_le hWm measurable_const)
  let h : ℝ → ℝ := fun x => |x| * min |x| γ
  have hh_sq_le (x : ℝ) : h x ^ 2 ≤ γ * |x| ^ 3 := by
    dsimp only [h]
    have h1 : min |x| γ ≤ |x| := min_le_left _ _
    have h2 : min |x| γ ≤ γ := min_le_right _ _
    have h0 : 0 ≤ min |x| γ := le_min (abs_nonneg _) hγ.le
    calc (|x| * min |x| γ) ^ 2 = |x| ^ 2 * (min |x| γ * min |x| γ) := by ring
      _ ≤ |x| ^ 2 * (|x| * γ) := by gcongr
      _ = γ * |x| ^ 3 := by ring
  have hh_memLp (i : ι) : MemLp h 2 (μ i) := by
    have h3 : Integrable (fun x : ℝ => γ * |x| ^ 3) (μ i) :=
      (integrable_abs_pow_of_memLp (hμ i) (j := 3) le_rfl).const_mul γ
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    exact h3.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hh_sq_le x)
  let V : (ι → ℝ) → ℝ := fun w => ∑ i, h (w i)
  have hV_memLp : MemLp V 2 P :=
    memLp_finsetSum _ fun i _ => (hh_memLp i).comp_measurePreserving (measurePreserving_eval μ i)
  have hEV_eq : ∫ w, V w ∂P = ∑ i, ∫ x, h x ∂μ i := by
    rw [integral_finsetSum]
    · exact sum_congr rfl fun i _ => integral_eval_pi μ i (hh_memLp i).aestronglyMeasurable
    · intro i _
      exact ((hh_memLp i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two
  have hEV_ge : (3 / 4 : ℝ) ≤ ∫ w, V w ∂P := by
    rw [hEV_eq]
    have hsub : ∑ i, ∫ x, x ^ 2 ∂μ i - ∑ i, ∫ x, h x ∂μ i ≤ γ / (4 * γ) := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [← integral_sub (integrable_pow_of_memLp (hμ i) (j := 2) (by norm_num))
        ((hh_memLp i).integrable one_le_two), ← integral_div]
      exact integral_mono ((integrable_pow_of_memLp (hμ i) (j := 2) (by norm_num)).sub
        ((hh_memLp i).integrable one_le_two))
        ((integrable_abs_pow_of_memLp (hμ i) (j := 3) le_rfl).div_const _)
        fun x => by
          simpa only [sq_abs] using sq_sub_mul_min_le (abs_nonneg x) hγ
    rw [hvar] at hsub
    have h4 : γ / (4 * γ) = 1 / 4 := by field_simp
    linarith
  have hVarV : ∫ w, (V w - ∫ u, V u ∂P) ^ 2 ∂P ≤ γ ^ 2 := by
    let Z : ι → ℝ → ℝ := fun i x => h x - ∫ y, h y ∂μ i
    have hZ2 (i : ι) : MemLp (Z i) 2 (μ i) := (hh_memLp i).sub (memLp_const _)
    have hZmean (i : ι) : ∫ x, Z i x ∂μ i = 0 := by
      rw [integral_sub ((hh_memLp i).integrable one_le_two) (integrable_const _)]
      simp
    have hVsub (w : ι → ℝ) : V w - ∫ u, V u ∂P = ∑ i, Z i (w i) := by
      rw [hEV_eq, ← sum_sub_distrib]
    have hvar_eq : ∫ w, (∑ i, Z i (w i)) ^ 2 ∂P = ∑ i, ∫ x, Z i x ^ 2 ∂μ i :=
      integral_sum_fn_sq_eq μ Z hZ2 hZmean univ
    simp_rw [hVsub]
    rw [hvar_eq]
    calc ∑ i, ∫ x, Z i x ^ 2 ∂μ i
        ≤ ∑ i, ∫ x, h x ^ 2 ∂μ i := by
          refine sum_le_sum fun i _ => ?_
          have h1 : Integrable (fun x => h x ^ 2) (μ i) := (hh_memLp i).integrable_sq
          have h2 : Integrable (fun x => (2 * ∫ y, h y ∂μ i) * h x) (μ i) :=
            ((hh_memLp i).integrable one_le_two).const_mul _
          have h12 : Integrable (fun x => h x ^ 2 - (2 * ∫ y, h y ∂μ i) * h x) (μ i) := h1.sub h2
          have hexp (x : ℝ) : Z i x ^ 2 =
              h x ^ 2 - (2 * ∫ y, h y ∂μ i) * h x + (∫ y, h y ∂μ i) ^ 2 := by
            dsimp only [Z]; ring
          simp_rw [hexp]
          rw [integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
            integral_const, probReal_univ, one_smul]
          nlinarith [sq_nonneg (∫ y, h y ∂μ i)]
      _ ≤ ∑ i, ∫ x, γ * |x| ^ 3 ∂μ i := sum_le_sum fun i _ =>
          integral_mono (hh_memLp i).integrable_sq
            ((integrable_abs_pow_of_memLp (hμ i) (j := 3) le_rfl).const_mul γ) hh_sq_le
      _ = γ ^ 2 := by simp_rw [integral_const_mul, ← mul_sum, sq]; rfl
  have hlower : ∫ w, A.indicator V w ∂P ≤ ∫ w, W w * g (W w) ∂P := by
    rw [hexpand]
    refine integral_mono ((hV_memLp.integrable one_le_two).indicator hAm) ?_ fun w => ?_
    · refine integrable_finsetSum _ fun i _ => ?_
      have hsub : (fun w : ι → ℝ => w i * (g (W w) - g (W w - w i))) =
          fun w => w i * g (W w) - w i * g (∑ j ∈ univ.erase i, w j) := funext fun w => by
        rw [mul_sub, show W w - w i = ∑ j ∈ univ.erase i, w j by
          simp only [W, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]]
      rw [hsub]
      exact (hwi_g_int i).sub (hwi_grem_int i)
    · by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        exact sum_le_sum fun i _ => mul_csRamp_sub_ge_of_mem hγ.le hw
      · rw [indicator_of_notMem hw]
        exact sum_nonneg fun i _ => mul_csRamp_sub_nonneg a b γ (W w) (w i)
  have hEV_P : (∫ u, V u ∂P) * P.real A - ∫ w, A.indicator V w ∂P ≤ γ := by
    have hdiff : (∫ u, V u ∂P) * P.real A - ∫ w, A.indicator V w ∂P =
        ∫ w, A.indicator (1 : (ι → ℝ) → ℝ) w * ((∫ u, V u ∂P) - V w) ∂P := by
      have h1 : Integrable (fun w => A.indicator (1 : (ι → ℝ) → ℝ) w * (∫ u, V u ∂P)) P :=
        ((integrable_const (1 : ℝ)).indicator hAm).mul_const _
      have h2 : Integrable (fun w => A.indicator (1 : (ι → ℝ) → ℝ) w * V w) P :=
        ((hV_memLp.integrable one_le_two).indicator hAm).congr
          (ae_of_all _ fun w => by by_cases hw : w ∈ A <;> simp [hw])
      simp_rw [mul_sub]
      rw [integral_sub h1 h2, integral_mul_const, integral_indicator_one hAm, mul_comm (P.real A)]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun w => by
        by_cases hw : w ∈ A <;> simp [hw]))
    rw [hdiff]
    have hcs := sq_integral_mul_le (P := P)
      (f := A.indicator (1 : (ι → ℝ) → ℝ)) (g := fun w => (∫ u, V u ∂P) - V w)
      (((integrable_const (1 : ℝ)).indicator hAm).congr (ae_of_all _ fun w => by
        by_cases hw : w ∈ A <;> simp [hw]))
      ((memLp_const _).sub hV_memLp).integrable_sq
      (((memLp_const (p := 2) (1 : ℝ)).indicator hAm.nullMeasurableSet).integrable_mul
        ((memLp_const _).sub hV_memLp))
    have h1 : ∫ w, (A.indicator (1 : (ι → ℝ) → ℝ) w) ^ 2 ∂P = P.real A := by
      rw [← integral_indicator_one hAm]
      exact integral_congr_ae (ae_of_all _ fun w => by by_cases hw : w ∈ A <;> simp [hw])
    have h2 : ∫ w, ((∫ u, V u ∂P) - V w) ^ 2 ∂P = ∫ w, (V w - ∫ u, V u ∂P) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [h1, h2] at hcs
    have hsq : (∫ w, A.indicator (1 : (ι → ℝ) → ℝ) w * ((∫ u, V u ∂P) - V w) ∂P) ^ 2 ≤ γ ^ 2 :=
      hcs.trans (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (probReal_le_one' A)
        |>.trans hVarV)
    nlinarith [sq_nonneg (∫ w, A.indicator (1 : (ι → ℝ) → ℝ) w * ((∫ u, V u ∂P) - V w) ∂P - γ)]
  have hPA0 : 0 ≤ P.real A := measureReal_nonneg
  nlinarith

/-- Rescaled Chen–Shao concentration inequality for arbitrary positive variance `σ² = ∑ E[X_i²]`. -/
private theorem concentration_general_var (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 3 (μ i)) (hmean : ∀ i, ∫ s, s ∂μ i = 0)
    {v : ℝ} (hv : 0 < v) (hvar : ∑ i, ∫ s, s ^ 2 ∂μ i = v) {a b : ℝ} (hab : a ≤ b) :
    (Measure.pi μ).real {w | a ≤ ∑ i, w i ∧ ∑ i, w i ≤ b} ≤
      (2 / 3 : ℝ) * (b - a) / √v + (8 / 3 : ℝ) * (∑ i, ∫ s, |s| ^ 3 ∂μ i) / v ^ (3 / 2 : ℝ) := by
  set σ := √v
  have hσ : 0 < σ := Real.sqrt_pos.2 hv
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt hv.le
  let ν : ι → Measure ℝ := fun i => (μ i).map (σ⁻¹ * ·)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProb_map_mul (μ i) σ⁻¹
  have hν3 (i : ι) : MemLp id 3 (ν i) := memLp_map_mul (hμ i) σ⁻¹
  have hνmean (i : ι) : ∫ s, s ∂ν i = 0 := by rw [integral_map_mul, hmean i, mul_zero]
  have hνvar : ∑ i, ∫ s, s ^ 2 ∂ν i = 1 := by
    simp_rw [ν, integral_sq_map_mul, ← mul_sum, hvar, inv_pow, hσ2, inv_mul_cancel₀ hv.ne']
  have hν3sum : ∑ i, ∫ s, |s| ^ 3 ∂ν i = (∑ i, ∫ s, |s| ^ 3 ∂μ i) / v ^ (3 / 2 : ℝ) := by
    have hσ3 : σ ^ 3 = v ^ (3 / 2 : ℝ) := by
      dsimp only [σ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
    simp_rw [ν, integral_abs_cube_map_mul, ← mul_sum, abs_inv, abs_of_pos hσ, inv_pow, hσ3,
      inv_mul_eq_div]
  have hmap : Measure.pi ν = (Measure.pi μ).map (fun w i => σ⁻¹ * w i) :=
    (Measure.pi_map_pi fun _ => (measurable_const_mul σ⁻¹).aemeasurable).symm
  have hsum_m : Measurable fun w : ι → ℝ => ∑ i, w i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hset : (Measure.pi μ).real {w | a ≤ ∑ i, w i ∧ ∑ i, w i ≤ b} =
      (Measure.pi ν).real {w | a / σ ≤ ∑ i, w i ∧ ∑ i, w i ≤ b / σ} := by
    have hm_set : MeasurableSet {w : ι → ℝ | a / σ ≤ ∑ i, w i ∧ ∑ i, w i ≤ b / σ} :=
      (measurableSet_le measurable_const hsum_m).inter (measurableSet_le hsum_m measurable_const)
    rw [hmap, map_measureReal_apply
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_mul σ⁻¹) hm_set]
    congr 1; ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, inv_mul_eq_div, ← sum_div,
      div_le_div_iff_of_pos_right hσ]
  rw [hset]
  have hc := concentration_unit_var ν hν3 hνmean hνvar (div_le_div_of_nonneg_right hab hσ.le)
  rw [hν3sum, ← sub_div] at hc
  simpa only [mul_div_assoc] using hc

end Concentration

/-! ### 4. Main Stein bound and Theorem 2.10 (Berry–Esseen CLT) -/

section BerryEsseenMain

variable {ι : Type*} [Fintype ι]

private theorem cdf_gaussianReal_scale {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg _))) x = Φ (x / σ) := by
  have hgm : gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg _)) =
      (gaussianReal 0 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact NNReal.eq (by simp)
  rw [cdf_eq_real, cdf_eq_real, hgm,
    map_measureReal_apply (measurable_const_mul σ) measurableSet_Iic]
  congr 1; ext t
  simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' hσ]

private theorem berryEsseen_normalized_nonneg (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, MemLp id 3 (μ i))
    (hmean : ∀ i, ∫ s, s ∂μ i = 0) (hvar : ∑ i, ∫ s, s ^ 2 ∂μ i = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    |(Measure.pi μ).real {w | ∑ i, w i ≤ z} - Φ z| ≤ 10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
  classical
  set P := Measure.pi μ
  set γ := ∑ i, ∫ s, |s| ^ 3 ∂μ i
  have hγ_pos : 0 < γ := gamma_pos_of_var_eq_one μ hμ hvar
  by_cases hbig : 1 / 10 ≤ γ
  · have h1 : 0 ≤ P.real {w | ∑ i, w i ≤ z} := measureReal_nonneg
    have h2 : P.real {w | ∑ i, w i ≤ z} ≤ 1 := probReal_le_one' _
    have h3 : 0 ≤ Φ z := cdf_nonneg _ _
    have h4 : Φ z ≤ 1 := cdf_le_one _ _
    rw [abs_le]
    constructor <;> linarith
  · push Not at hbig
    have hμ2 : ∀ i, MemLp id 2 (μ i) := fun i => (hμ i).mono_exponent (by norm_num)
    set W : (ι → ℝ) → ℝ := fun w => ∑ i, w i
    have hWm : Measurable W := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    set f : ℝ → ℝ := steinSol z
    set f' : ℝ → ℝ := steinSolDeriv z
    have hf_le (t : ℝ) : |f t| ≤ 4 / 3 := by
      rw [abs_of_pos (steinSol_pos z t)]
      exact steinSol_le_four_thirds hz t
    have hf'_le (t : ℝ) : |f' t| ≤ 1 := abs_steinSolDeriv_le_one hz t
    have hW2 : MemLp W 2 P := memLp_sum_pi_real μ hμ2
    have hWf_int : Integrable (fun w => W w * f (W w)) P :=
      integrable_mul_bounded (hW2.integrable one_le_two)
        ((continuous_steinSol z).comp_aestronglyMeasurable hW2.aestronglyMeasurable)
        fun w => hf_le (W w)
    have hf'W_int : Integrable (fun w => f' (W w)) P :=
      Integrable.of_bound ((measurable_steinSolDeriv z).comp hWm).aestronglyMeasurable 1
        (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hf'_le (W w))
    have hstein_eq : P.real {w | W w ≤ z} - Φ z = ∫ w, f' (W w) ∂P - ∫ w, W w * f (W w) ∂P := by
      rw [← integral_sub hf'W_int hWf_int]
      have hpt (w : ι → ℝ) : f' (W w) - W w * f (W w) =
          ({w' : ι → ℝ | W w' ≤ z}.indicator (1 : (ι → ℝ) → ℝ) w) - Φ z := by
        dsimp only [f', f, steinSolDeriv]
        by_cases hw : W w ≤ z <;> simp [hw]
        ring
      simp_rw [hpt]
      have hmA : MeasurableSet {w' : ι → ℝ | W w' ≤ z} :=
        measurableSet_le hWm measurable_const
      have h1A : Integrable ({w' : ι → ℝ | W w' ≤ z}.indicator (1 : (ι → ℝ) → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator hmA
      rw [integral_sub h1A (integrable_const _), integral_indicator_one hmA, integral_const,
        probReal_univ, one_smul]
    have hterm_decomp : ∫ w, f' (W w) ∂P - ∫ w, W w * f (W w) ∂P =
        ∑ i, ((∫ s, s ^ 2 ∂μ i) * (∫ w, f' (W w) ∂P) -
          ∫ w, w i * (f (W w) - f (∑ j ∈ univ.erase i, w j)) ∂P) := by
      rw [sum_sub_distrib, ← sum_mul, hvar, one_mul]
      congr 1
      have hwi_f_int (i : ι) : Integrable (fun w : ι → ℝ => w i * f (W w)) P :=
        integrable_mul_bounded
          (((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two)
          ((continuous_steinSol z).comp_aestronglyMeasurable hW2.aestronglyMeasurable)
          fun w => hf_le (W w)
      have hwi_frem_int (i : ι) :
          Integrable (fun w : ι → ℝ => w i * f (∑ j ∈ univ.erase i, w j)) P :=
        integrable_mul_bounded
          (((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two)
          ((continuous_steinSol z).comp_aestronglyMeasurable
            (memLp_sum_erase_pi_real μ hμ2 i).aestronglyMeasurable)
          fun _ => hf_le _
      have hrem0 (i : ι) : ∫ w : ι → ℝ, w i * f (∑ j ∈ univ.erase i, w j) ∂P = 0 := by
        have hfrem : Integrable (fun w : ι → ℝ => f (∑ j ∈ univ.erase i, w j)) P :=
          Integrable.of_bound
            ((continuous_steinSol z).comp_aestronglyMeasurable
              (memLp_sum_erase_pi_real μ hμ2 i).aestronglyMeasurable) (4 / 3)
            (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hf_le _)
        rw [integral_mul_indep_coord μ i (f := fun s => s) ((hμ2 i).integrable one_le_two) hfrem
          (fun w s => congrArg f (sum_congr rfl fun j hj =>
            Function.update_of_ne (ne_of_mem_erase hj) _ _)), hmean i, zero_mul]
      calc ∫ w, W w * f (W w) ∂P
          = ∑ i, ∫ w, w i * f (W w) ∂P := by
            simp_rw [W, sum_mul]
            exact integral_finsetSum _ fun i _ => hwi_f_int i
        _ = ∑ i, ∫ w, w i * (f (W w) - f (∑ j ∈ univ.erase i, w j)) ∂P := by
            refine sum_congr rfl fun i _ => ?_
            simp_rw [mul_sub]
            rw [integral_sub (hwi_f_int i) (hwi_frem_int i), hrem0 i, sub_zero]
    have hcoord_bound (i : ι) :
        |(∫ s, s ^ 2 ∂μ i) * (∫ w, f' (W w) ∂P) -
          ∫ w, w i * (f (W w) - f (∑ j ∈ univ.erase i, w j)) ∂P| ≤
          (4.7 : ℝ) * (∫ s, |s| ^ 3 ∂μ i) + (4.5 : ℝ) * (∫ s, s ^ 2 ∂μ i) * γ := by
      let U : (ι → ℝ) → ℝ := fun w => ∑ j ∈ univ.erase i, w j
      have hU2 : MemLp U 2 P := memLp_sum_erase_pi_real μ hμ2 i
      have hUsq : ∫ w, U w ^ 2 ∂P = 1 - ∫ s, s ^ 2 ∂μ i := by
        have h := integral_sum_sq_eq μ hμ2 hmean (univ.erase i)
        rw [sum_erase_eq_sub (mem_univ i), hvar] at h
        exact h
      have hUabs : ∫ w, |U w| ∂P ≤ 1 := by
        have h := integral_abs_le_sqrt_integral_sq hU2
        rw [hUsq] at h
        exact h.trans (Real.sqrt_le_one.2 (by
          linarith [integral_nonneg (μ := μ i) fun s => sq_nonneg s]))
      set σ2i := ∫ s, s ^ 2 ∂μ i
      set ρ3i := ∫ s, |s| ^ 3 ∂μ i
      have hρ3i_le : ρ3i ≤ γ :=
        single_le_sum (f := fun j => ∫ s, |s| ^ 3 ∂μ j)
          (fun j _ => integral_nonneg fun s => by positivity) (mem_univ i)
      have hσ2i_le : σ2i ≤ 1 / 4 := by
        have hσ2nn : 0 ≤ σ2i := integral_nonneg fun _ => sq_nonneg _
        have h1 : √σ2i ^ 3 < 1 / 10 :=
          lt_of_le_of_lt ((sqrt_integral_sq_pow_three_le (hμ i)).trans hρ3i_le) hbig
        have h2 : √σ2i ≤ 1 / 2 := by
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 3 ≠ 0)
          norm_num at this; linarith
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        rw [Real.sq_sqrt hσ2nn] at h3; norm_num at h3; exact h3
      set vi := 1 - σ2i
      have hvi_ge : (3 / 4 : ℝ) ≤ vi := by linarith
      have hvi_pos : 0 < vi := by linarith
      have hUm : Measurable U := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
      have hU_conc (a b : ℝ) (hab : a ≤ b) :
          P.real {w | a ≤ U w ∧ U w ≤ b} ≤ (4 / 5 : ℝ) * (b - a) + (4.2 : ℝ) * γ := by
        let μ' : {j : ι // j ≠ i} → Measure ℝ := fun j => μ j.1
        have : ∀ j, IsProbabilityMeasure (μ' j) := fun j => inferInstance
        have hμ'3 (j : {j : ι // j ≠ i}) : MemLp id 3 (μ' j) := hμ j.1
        have hμ'm (j : {j : ι // j ≠ i}) : ∫ s, s ∂μ' j = 0 := hmean j.1
        have hsum_erase (F : ι → ℝ) :
            ∑ j : {j : ι // j ≠ i}, F j.1 = ∑ j ∈ univ.erase i, F j :=
          Finset.sum_bij (fun j _ => j.1) (fun j _ => mem_erase.2 ⟨j.2, mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (mem_erase.1 hj).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
        have hsum_eq : ∑ j : {j : ι // j ≠ i}, ∫ s, s ^ 2 ∂μ' j = vi := by
          rw [hsum_erase (fun j => ∫ s, s ^ 2 ∂μ j), sum_erase_eq_sub (mem_univ i), hvar]
        have hsum3_le : ∑ j : {j : ι // j ≠ i}, ∫ s, |s| ^ 3 ∂μ' j ≤ γ := by
          rw [hsum_erase (fun j => ∫ s, |s| ^ 3 ∂μ j)]
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun j _ _ => integral_nonneg fun s => by positivity
        have hproj : MeasurePreserving (fun (w : ι → ℝ) (j : {j : ι // j ≠ i}) => w j.1)
            P (Measure.pi μ') :=
          MeasureTheory.measurePreserving_fst.comp
            (measurePreserving_piEquivPiSubtypeProd μ (fun j => j ≠ i))
        have hsum'_m : Measurable fun x : {j : ι // j ≠ i} → ℝ => ∑ j, x j :=
          Finset.measurable_sum _ fun j _ => measurable_pi_apply j
        have hmeas_set :
            MeasurableSet {x : {j : ι // j ≠ i} → ℝ | a ≤ ∑ j, x j ∧ ∑ j, x j ≤ b} :=
          (measurableSet_le measurable_const hsum'_m).inter
            (measurableSet_le hsum'_m measurable_const)
        have hU_eq : {w : ι → ℝ | a ≤ U w ∧ U w ≤ b} =
            (fun (w : ι → ℝ) (j : {j : ι // j ≠ i}) => w j.1) ⁻¹'
              {x : {j : ι // j ≠ i} → ℝ | a ≤ ∑ j, x j ∧ ∑ j, x j ≤ b} := by
          ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, U, ← hsum_erase w]
        rw [hU_eq, hproj.measureReal_preimage hmeas_set.nullMeasurableSet]
        have hc := concentration_general_var μ' hμ'3 hμ'm hvi_pos hsum_eq hab
        have hsqrt_vi : (86 / 100 : ℝ) ≤ √vi := Real.le_sqrt_of_sq_le (by norm_num; linarith)
        have hvi32 : (645 / 1000 : ℝ) ≤ vi ^ (3 / 2 : ℝ) := by
          have h1 : vi ^ (3 / 2 : ℝ) = vi * √vi := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hvi_pos.le (by norm_num)]; norm_num
          rw [h1]; nlinarith
        have hterm1 : (2 / 3 : ℝ) * (b - a) / √vi ≤ (4 / 5 : ℝ) * (b - a) := by
          rw [div_le_iff₀ (Real.sqrt_pos.2 hvi_pos)]; nlinarith
        have hterm2 : (8 / 3 : ℝ) * (∑ j : {j : ι // j ≠ i}, ∫ s, |s| ^ 3 ∂μ' j) /
            vi ^ (3 / 2 : ℝ) ≤ (4.2 : ℝ) * γ := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hvi_pos _)]; nlinarith
        linarith
      have hpair (x t : ℝ) :
          |∫ w, (f' (U w + x) - f' (U w + t)) ∂P| ≤
            (7 / 3 + 4 / 5 : ℝ) * (|x| + |t|) + (4.2 : ℝ) * γ := by
        have hpt (w : ι → ℝ) : f' (U w + x) - f' (U w + t) =
            ((U w + x) * f (U w + x) - (U w + t) * f (U w + t)) +
              ((if U w + x ≤ z then (1 : ℝ) else 0) - (if U w + t ≤ z then 1 else 0)) := by
          dsimp only [f', f, steinSolDeriv]; ring
        have hint_sm :
            Integrable (fun w => (U w + x) * f (U w + x) - (U w + t) * f (U w + t)) P := by
          have h1 (c : ℝ) : Integrable (fun w => (U w + c) * f (U w + c)) P :=
            integrable_mul_bounded ((hU2.add (memLp_const c)).integrable one_le_two)
              ((continuous_steinSol z).measurable.comp
                (hUm.add measurable_const)).aestronglyMeasurable
              fun _ => hf_le _
          exact (h1 x).sub (h1 t)
        have hint_ind : Integrable (fun w =>
            (if U w + x ≤ z then (1 : ℝ) else 0) - (if U w + t ≤ z then 1 else 0)) P := by
          have h1 (c : ℝ) : Integrable (fun w => if U w + c ≤ z then (1 : ℝ) else 0) P :=
            Integrable.of_bound
              (Measurable.ite (measurableSet_le (hUm.add measurable_const) measurable_const)
                measurable_const measurable_const).aestronglyMeasurable 1
              (ae_of_all _ fun w => by split_ifs <;> simp)
          exact (h1 x).sub (h1 t)
        simp_rw [hpt]
        rw [integral_add hint_sm hint_ind]
        have hsm_pt (w : ι → ℝ) :
            |(U w + x) * f (U w + x) - (U w + t) * f (U w + t)| ≤
              (4 / 3 + |U w|) * (|x| + |t|) := by
          have h1 (c : ℝ) : |(U w + c) * f (U w + c) - U w * f (U w)| ≤
              (4 / 3 + |U w|) * |c| := by
            have hid : (U w + c) * f (U w + c) - U w * f (U w) =
                c * f (U w + c) + U w * (f (U w + c) - f (U w)) := by ring
            rw [hid]
            calc |c * f (U w + c) + U w * (f (U w + c) - f (U w))|
                ≤ |c * f (U w + c)| + |U w * (f (U w + c) - f (U w))| := abs_add_le _ _
              _ = |c| * |f (U w + c)| + |U w| * |f (U w + c) - f (U w)| := by rw [abs_mul, abs_mul]
              _ ≤ |c| * (4 / 3) + |U w| * |U w + c - U w| :=
                  add_le_add (mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left (abs_steinSol_sub_le hz _ _) (abs_nonneg _))
              _ = (4 / 3 + |U w|) * |c| := by simp [add_sub_cancel_left]; ring
          calc |(U w + x) * f (U w + x) - (U w + t) * f (U w + t)|
              = |((U w + x) * f (U w + x) - U w * f (U w)) -
                  ((U w + t) * f (U w + t) - U w * f (U w))| := by ring_nf
            _ ≤ |(U w + x) * f (U w + x) - U w * f (U w)| +
                  |(U w + t) * f (U w + t) - U w * f (U w)| := abs_sub _ _
            _ ≤ (4 / 3 + |U w|) * |x| + (4 / 3 + |U w|) * |t| := add_le_add (h1 x) (h1 t)
            _ = (4 / 3 + |U w|) * (|x| + |t|) := by ring
        have hsm : |∫ w, ((U w + x) * f (U w + x) - (U w + t) * f (U w + t)) ∂P| ≤
            (7 / 3 : ℝ) * (|x| + |t|) := by
          calc |∫ w, ((U w + x) * f (U w + x) - (U w + t) * f (U w + t)) ∂P|
              ≤ ∫ w, |(U w + x) * f (U w + x) - (U w + t) * f (U w + t)| ∂P :=
                abs_integral_le_integral_abs
            _ ≤ ∫ w, (4 / 3 + |U w|) * (|x| + |t|) ∂P :=
                integral_mono hint_sm.abs
                  (((integrable_const (4 / 3 : ℝ)).add (hU2.integrable one_le_two).abs).mul_const _)
                  hsm_pt
            _ = (4 / 3 + ∫ w, |U w| ∂P) * (|x| + |t|) := by
                rw [integral_mul_const, integral_add (integrable_const _)
                  (hU2.integrable one_le_two).abs, integral_const, probReal_univ, one_smul]
            _ ≤ (4 / 3 + 1) * (|x| + |t|) := by gcongr
            _ = (7 / 3 : ℝ) * (|x| + |t|) := by norm_num
        set lo := min (z - x) (z - t)
        set hi := max (z - x) (z - t)
        have hlo_hi : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
        have hind_pt (w : ι → ℝ) :
            |(if U w + x ≤ z then (1 : ℝ) else 0) - (if U w + t ≤ z then 1 else 0)| ≤
              {w' : ι → ℝ | lo ≤ U w' ∧ U w' ≤ hi}.indicator (1 : (ι → ℝ) → ℝ) w := by
          by_cases hx : U w + x ≤ z <;> by_cases ht : U w + t ≤ z
          · simp [hx, ht, Set.indicator_nonneg]
          · have hmem : lo ≤ U w ∧ U w ≤ hi :=
              ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
            simp [hx, ht, hmem]
          · have hmem : lo ≤ U w ∧ U w ≤ hi :=
              ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
            simp [hx, ht, hmem]
          · simp [hx, ht, Set.indicator_nonneg]
        have hmI : MeasurableSet {w' : ι → ℝ | lo ≤ U w' ∧ U w' ≤ hi} :=
          (measurableSet_le measurable_const hUm).inter (measurableSet_le hUm measurable_const)
        have hind : |∫ w, ((if U w + x ≤ z then (1 : ℝ) else 0) -
              (if U w + t ≤ z then 1 else 0)) ∂P| ≤
            (4 / 5 : ℝ) * (|x| + |t|) + (4.2 : ℝ) * γ := by
          calc |∫ w, ((if U w + x ≤ z then (1 : ℝ) else 0) -
                (if U w + t ≤ z then 1 else 0)) ∂P|
              ≤ ∫ w, |(if U w + x ≤ z then (1 : ℝ) else 0) -
                  (if U w + t ≤ z then 1 else 0)| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ w, {w' : ι → ℝ | lo ≤ U w' ∧ U w' ≤ hi}.indicator (1 : (ι → ℝ) → ℝ) w ∂P :=
                integral_mono hint_ind.abs ((integrable_const (1 : ℝ)).indicator hmI) hind_pt
            _ = P.real {w' : ι → ℝ | lo ≤ U w' ∧ U w' ≤ hi} := integral_indicator_one hmI
            _ ≤ (4 / 5 : ℝ) * (hi - lo) + (4.2 : ℝ) * γ := hU_conc lo hi hlo_hi
            _ ≤ (4 / 5 : ℝ) * (|x| + |t|) + (4.2 : ℝ) * γ := by
                have hdiff : hi - lo ≤ |x| + |t| := by
                  dsimp only [hi, lo]
                  rw [max_sub_min_eq_abs]
                  calc |(z - t) - (z - x)| = |x - t| := by ring_nf
                    _ ≤ |x| + |t| := abs_sub x t
                gcongr
        calc |∫ w, ((U w + x) * f (U w + x) - (U w + t) * f (U w + t)) ∂P +
              ∫ w, ((if U w + x ≤ z then (1 : ℝ) else 0) -
                (if U w + t ≤ z then 1 else 0)) ∂P|
            ≤ |∫ w, ((U w + x) * f (U w + x) - (U w + t) * f (U w + t)) ∂P| +
              |∫ w, ((if U w + x ≤ z then (1 : ℝ) else 0) -
                (if U w + t ≤ z then 1 else 0)) ∂P| := abs_add_le _ _
          _ ≤ (7 / 3 : ℝ) * (|x| + |t|) + ((4 / 5 : ℝ) * (|x| + |t|) + (4.2 : ℝ) * γ) :=
              add_le_add hsm hind
          _ = (7 / 3 + 4 / 5 : ℝ) * (|x| + |t|) + (4.2 : ℝ) * γ := by ring
      have hterm1 : ∫ w, f' (W w) ∂P = ∫ x, (∫ w, f' (U w + x) ∂P) ∂μ i := by
        rw [← integral_integral_update_swap μ hf'W_int i]
        refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun w => ?_))
        have hWupd : W (Function.update w i x) = U w + x := by
          simp only [W, U, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
          rw [add_comm]
          exact congrArg (· + x) (sum_congr rfl fun j hj =>
            Function.update_of_ne (ne_of_mem_erase hj) _ _)
        dsimp only
        rw [hWupd]
      have hterm2 : ∫ w, w i * (f (W w) - f (U w)) ∂P =
          ∫ s, s * (∫ t in (0 : ℝ)..s, ∫ w, f' (U w + t) ∂P) ∂μ i := by
        have hint2 : Integrable (fun w : ι → ℝ => w i * (f (W w) - f (U w))) P :=
          integrable_mul_bounded (C := 8 / 3)
            (((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two)
            (((continuous_steinSol z).measurable.comp hWm).sub
              ((continuous_steinSol z).measurable.comp hUm)).aestronglyMeasurable
            fun w => (abs_sub _ _).trans (by linarith [hf_le (W w), hf_le (U w)])
        rw [← integral_integral_update_swap μ hint2 i]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        have heq_w (w : ι → ℝ) :
            Function.update w i s i *
              (f (W (Function.update w i s)) - f (U (Function.update w i s))) =
              s * ∫ t in (0 : ℝ)..s, f' (U w + t) := by
          have hUupd : U (Function.update w i s) = U w :=
            sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
          have hWupd : W (Function.update w i s) = U w + s := by
            simp only [W, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
            rw [add_comm]; exact congrArg (· + s) hUupd
          rw [Function.update_self, hWupd, hUupd,
            steinSol_sub_eq_intervalIntegral hz (U w) (U w + s)]
          congr 1; simp [f']
        simp_rw [heq_w, integral_const_mul]; congr 1
        have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) s)) := ⟨by simp [Real.volume_uIoc]⟩
        have hFub : Integrable (Function.uncurry fun (t : ℝ) (w : ι → ℝ) => f' (U w + t))
            ((volume.restrict (uIoc (0 : ℝ) s)).prod P) :=
          Integrable.of_bound
            ((measurable_steinSolDeriv z).comp
              ((hUm.comp measurable_snd).add measurable_fst)).aestronglyMeasurable 1
            (ae_of_all _ fun p => by
              simpa [Function.uncurry, Real.norm_eq_abs] using hf'_le (U p.2 + p.1))
        exact (intervalIntegral_integral_swap hFub).symm
      set g_bar : ℝ → ℝ := fun t => ∫ w, f' (U w + t) ∂P
      have hf'_shift (t : ℝ) : Integrable (fun w => f' (U w + t)) P :=
        Integrable.of_bound
          ((measurable_steinSolDeriv z).comp (hUm.add measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hf'_le _)
      have hg_bar_le (t : ℝ) : |g_bar t| ≤ 1 := by
        calc |∫ w, f' (U w + t) ∂P| ≤ ∫ w, |f' (U w + t)| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _, (1 : ℝ) ∂P :=
              integral_mono (hf'_shift t).abs (integrable_const 1) fun w => hf'_le _
          _ = 1 := by simp
      have hg_bar_meas : Measurable g_bar := by
        have hmeas : Measurable (Function.uncurry fun (t : ℝ) (w : ι → ℝ) => f' (U w + t)) :=
          (measurable_steinSolDeriv z).comp ((hUm.comp measurable_snd).add measurable_fst)
        exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
      have hg_bar_ii (a b : ℝ) : IntervalIntegrable g_bar volume a b :=
        IntervalIntegrable.mono_fun' intervalIntegrable_const hg_bar_meas.aestronglyMeasurable
          (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hg_bar_le t)
      have hint_s_gbar : Integrable (fun s : ℝ => s * ∫ t in (0 : ℝ)..s, g_bar t) (μ i) := by
        refine (integrable_pow_of_memLp (hμ i) (j := 2) (by norm_num)).mono'
          (measurable_id.aestronglyMeasurable.mul
            (intervalIntegral.continuous_primitive hg_bar_ii 0).aestronglyMeasurable)
          (ae_of_all _ fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hib : |∫ t in (0 : ℝ)..s, g_bar t| ≤ |s| := by
          simpa using abs_intervalIntegral_le_of_bound (hg_bar_ii 0 s) hg_bar_le
        calc |s| * |∫ t in (0 : ℝ)..s, g_bar t| ≤ |s| * |s| :=
              mul_le_mul_of_nonneg_left hib (abs_nonneg _)
          _ = s ^ 2 := by rw [← sq, sq_abs]
      have hcomb : (∫ s, s ^ 2 ∂μ i) * (∫ w, f' (W w) ∂P) -
          ∫ w, w i * (f (W w) - f (U w)) ∂P =
          ∫ x, ∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i ∂μ i := by
        rw [hterm1, hterm2]
        have h1 (x : ℝ) : (∫ s, s ^ 2 ∂μ i) * g_bar x -
            ∫ s, s * (∫ t in (0 : ℝ)..s, g_bar t) ∂μ i =
            ∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i := by
          have hint_a : Integrable (fun s : ℝ => s ^ 2 * g_bar x) (μ i) :=
            (integrable_pow_of_memLp (hμ i) (j := 2) (by norm_num)).mul_const _
          rw [← integral_mul_const, ← integral_sub hint_a hint_s_gbar]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_bar_ii 0 s),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]
          ring
        have hint_outer1 : Integrable (fun x => (∫ s, s ^ 2 ∂μ i) * g_bar x) (μ i) :=
          Integrable.of_bound (hg_bar_meas.aestronglyMeasurable.const_mul _) (|∫ s, s ^ 2 ∂μ i|)
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (hg_bar_le x))
        rw [← integral_const_mul]
        have hconst : ∫ s, s * (∫ t in (0 : ℝ)..s, g_bar t) ∂μ i =
            ∫ _x : ℝ, (∫ s, s * (∫ t in (0 : ℝ)..s, g_bar t) ∂μ i) ∂μ i := by simp
        rw [hconst, ← integral_sub hint_outer1 (integrable_const _)]
        exact integral_congr_ae (ae_of_all _ h1)
      rw [hcomb]
      have hinner_bd (x s : ℝ) :
          |s * ∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)| ≤
            (7 / 3 + 4 / 5 : ℝ) * (s ^ 2 * |x| + |s| ^ 3 / 2) + (4.2 : ℝ) * s ^ 2 * γ := by
        rw [abs_mul]
        have hgint : IntervalIntegrable (fun t => g_bar x - g_bar t) volume 0 s :=
          intervalIntegrable_const.sub (hg_bar_ii 0 s)
        have htri : |∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)| ≤
            (7 / 3 + 4 / 5 : ℝ) * (|s| * |x| + s ^ 2 / 2) + (4.2 : ℝ) * |s| * γ := by
          rcases le_total 0 s with hs | hs
          · have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 s :=
              continuous_id.intervalIntegrable 0 s
            calc |∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)|
                ≤ ∫ t in (0 : ℝ)..s, |g_bar x - g_bar t| :=
                  intervalIntegral.abs_integral_le_integral_abs hs
              _ ≤ ∫ t in (0 : ℝ)..s, ((7 / 3 + 4 / 5 : ℝ) * (|x| + t) + (4.2 : ℝ) * γ) :=
                  intervalIntegral.integral_mono_on hs hgint.abs
                    (Continuous.intervalIntegrable (by fun_prop) 0 s) fun t ht => by
                    simpa only [g_bar, ← integral_sub (hf'_shift x) (hf'_shift t),
                      abs_of_nonneg ht.1] using hpair x t
              _ = (7 / 3 + 4 / 5 : ℝ) * (|s| * |x| + s ^ 2 / 2) + (4.2 : ℝ) * |s| * γ := by
                  rw [intervalIntegral.integral_add
                    ((intervalIntegrable_const.add hid).const_mul _) intervalIntegrable_const,
                    intervalIntegral.integral_const_mul,
                    intervalIntegral.integral_add intervalIntegrable_const hid,
                    intervalIntegral.integral_const, intervalIntegral.integral_const,
                    integral_id, abs_of_nonneg hs]
                  simp; ring
          · rw [intervalIntegral.integral_symm, abs_neg]
            have hneg : IntervalIntegrable (fun t : ℝ => -t) volume s 0 :=
              continuous_neg.intervalIntegrable s 0
            calc |∫ t in s..(0 : ℝ), (g_bar x - g_bar t)|
                ≤ ∫ t in s..(0 : ℝ), |g_bar x - g_bar t| :=
                  intervalIntegral.abs_integral_le_integral_abs hs
              _ ≤ ∫ t in s..(0 : ℝ), ((7 / 3 + 4 / 5 : ℝ) * (|x| + (-t)) + (4.2 : ℝ) * γ) :=
                  intervalIntegral.integral_mono_on hs hgint.symm.abs
                    (Continuous.intervalIntegrable (by fun_prop) s 0) fun t ht => by
                    simpa only [g_bar, ← integral_sub (hf'_shift x) (hf'_shift t),
                      abs_of_nonpos ht.2] using hpair x t
              _ = (7 / 3 + 4 / 5 : ℝ) * (|s| * |x| + s ^ 2 / 2) + (4.2 : ℝ) * |s| * γ := by
                  rw [intervalIntegral.integral_add
                    ((intervalIntegrable_const.add hneg).const_mul _) intervalIntegrable_const,
                    intervalIntegral.integral_const_mul,
                    intervalIntegral.integral_add intervalIntegrable_const hneg,
                    intervalIntegral.integral_neg, intervalIntegral.integral_const,
                    intervalIntegral.integral_const, integral_id, abs_of_nonpos hs]
                  simp; ring
        refine (mul_le_mul_of_nonneg_left htri (abs_nonneg s)).trans_eq ?_
        have hsq : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
        have hcube : |s| * s ^ 2 = |s| ^ 3 := by rw [← sq_abs s]; ring
        rw [← hcube, ← hsq]; ring
      have hi2 : Integrable (fun s : ℝ => s ^ 2) (μ i) :=
        integrable_pow_of_memLp (hμ i) (j := 2) (by norm_num)
      have hi3 : Integrable (fun s : ℝ => |s| ^ 3) (μ i) :=
        integrable_abs_pow_of_memLp (hμ i) (j := 3) le_rfl
      have hi1 : Integrable (fun x : ℝ => |x|) (μ i) :=
        ((hμ2 i).integrable one_le_two).abs
      have hbd_s (x : ℝ) :
          |∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i| ≤
            (7 / 3 + 4 / 5 : ℝ) * (σ2i * |x| + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ := by
        have hr1 : Integrable (fun s : ℝ => s ^ 2 * |x|) (μ i) := hi2.mul_const |x|
        have hr2 : Integrable (fun s : ℝ => |s| ^ 3 / 2) (μ i) := hi3.div_const 2
        have hr12 :
            Integrable (fun s : ℝ => (7 / 3 + 4 / 5 : ℝ) * (s ^ 2 * |x| + |s| ^ 3 / 2)) (μ i) :=
          (hr1.add hr2).const_mul _
        have hr3 : Integrable (fun s : ℝ => (4.2 : ℝ) * s ^ 2 * γ) (μ i) :=
          (hi2.const_mul _).mul_const _
        have hint_rhs : Integrable (fun s : ℝ =>
            (7 / 3 + 4 / 5 : ℝ) * (s ^ 2 * |x| + |s| ^ 3 / 2) + (4.2 : ℝ) * s ^ 2 * γ) (μ i) :=
          hr12.add hr3
        have hint_lhs :
            Integrable (fun s : ℝ => s * ∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) (μ i) :=
          hint_rhs.mono'
            (measurable_id.aestronglyMeasurable.mul
              (intervalIntegral.continuous_primitive (fun a b =>
                intervalIntegrable_const.sub (hg_bar_ii a b)) 0).aestronglyMeasurable)
            (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hinner_bd x s)
        calc |∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i|
            ≤ ∫ s, |s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t))| ∂μ i :=
              abs_integral_le_integral_abs
          _ ≤ ∫ s, ((7 / 3 + 4 / 5 : ℝ) * (s ^ 2 * |x| + |s| ^ 3 / 2) +
                (4.2 : ℝ) * s ^ 2 * γ) ∂μ i :=
              integral_mono hint_lhs.abs hint_rhs (hinner_bd x)
          _ = (7 / 3 + 4 / 5 : ℝ) * (σ2i * |x| + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ := by
              rw [integral_add hr12 hr3, integral_const_mul, integral_add hr1 hr2,
                integral_mul_const, integral_div, integral_mul_const, integral_const_mul]
      have hx1 : Integrable (fun x : ℝ => σ2i * |x|) (μ i) := hi1.const_mul σ2i
      have hx12 : Integrable (fun x : ℝ => (7 / 3 + 4 / 5 : ℝ) * (σ2i * |x| + ρ3i / 2)) (μ i) :=
        (hx1.add (integrable_const _)).const_mul _
      have hint_x_rhs : Integrable (fun x : ℝ =>
          (7 / 3 + 4 / 5 : ℝ) * (σ2i * |x| + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ) (μ i) :=
        hx12.add (integrable_const _)
      have hint_x_lhs : Integrable (fun x : ℝ =>
          ∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i) (μ i) := by
        refine hint_x_rhs.mono' ?_ (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbd_s x)
        have h1 (x : ℝ) : ∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i =
            σ2i * g_bar x - ∫ s, s * (∫ t in (0 : ℝ)..s, g_bar t) ∂μ i := by
          have hpt (s : ℝ) : s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) =
              s ^ 2 * g_bar x - s * (∫ t in (0 : ℝ)..s, g_bar t) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_bar_ii 0 s),
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]; ring
          simp_rw [hpt]
          rw [integral_sub (hi2.mul_const _) hint_s_gbar, integral_mul_const]
        simp_rw [h1]
        exact (hg_bar_meas.aestronglyMeasurable.const_mul _).sub aestronglyMeasurable_const
      have hlyap1 : σ2i * (∫ x, |x| ∂μ i) ≤ ρ3i := by
        have h1 : ∫ x, |x| ∂μ i ≤ √σ2i := integral_abs_le_sqrt_integral_sq (hμ2 i)
        have h2 : √σ2i ^ 3 ≤ ρ3i := sqrt_integral_sq_pow_three_le (hμ i)
        have hσ2nn : 0 ≤ σ2i := integral_nonneg fun _ => sq_nonneg _
        calc σ2i * ∫ x, |x| ∂μ i ≤ σ2i * √σ2i := mul_le_mul_of_nonneg_left h1 hσ2nn
          _ = √σ2i ^ 3 := by rw [pow_succ, Real.sq_sqrt hσ2nn]
          _ ≤ ρ3i := h2
      calc |∫ x, ∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i ∂μ i|
          ≤ ∫ x, |∫ s, s * (∫ t in (0 : ℝ)..s, (g_bar x - g_bar t)) ∂μ i| ∂μ i :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, ((7 / 3 + 4 / 5 : ℝ) * (σ2i * |x| + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ) ∂μ i :=
            integral_mono hint_x_lhs.abs hint_x_rhs hbd_s
        _ = (7 / 3 + 4 / 5 : ℝ) * (σ2i * (∫ x, |x| ∂μ i) + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ := by
            rw [integral_add hx12 (integrable_const _), integral_const_mul,
              integral_add hx1 (integrable_const _), integral_const_mul,
              integral_const, integral_const, probReal_univ, one_smul, one_smul]
        _ ≤ (7 / 3 + 4 / 5 : ℝ) * (ρ3i + ρ3i / 2) + (4.2 : ℝ) * σ2i * γ := by gcongr
        _ = (4.7 : ℝ) * ρ3i + (4.2 : ℝ) * σ2i * γ := by ring
        _ ≤ (4.7 : ℝ) * ρ3i + (4.5 : ℝ) * σ2i * γ := by
            have hσ2nn : 0 ≤ σ2i := integral_nonneg fun _ => sq_nonneg _
            nlinarith
    -- Step 4: Sum over `i`
    rw [hstein_eq, hterm_decomp]
    calc |∑ i, ((∫ s, s ^ 2 ∂μ i) * (∫ w, f' (W w) ∂P) -
            ∫ w, w i * (f (W w) - f (∑ j ∈ univ.erase i, w j)) ∂P)|
        ≤ ∑ i, |(∫ s, s ^ 2 ∂μ i) * (∫ w, f' (W w) ∂P) -
            ∫ w, w i * (f (W w) - f (∑ j ∈ univ.erase i, w j)) ∂P| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((4.7 : ℝ) * (∫ s, |s| ^ 3 ∂μ i) + (4.5 : ℝ) * (∫ s, s ^ 2 ∂μ i) * γ) :=
          sum_le_sum fun i _ => hcoord_bound i
      _ = (4.7 : ℝ) * γ + (4.5 : ℝ) * (∑ i, ∫ s, s ^ 2 ∂μ i) * γ := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
      _ = (9.2 : ℝ) * γ := by rw [hvar, mul_one]; ring
      _ ≤ 10 * γ := by linarith

/-- **Normalized Berry–Esseen Central Limit Theorem**: for independent centered `L³` random
variables `X_i ∼ μ_i` with `∑ E[X_i²] = 1`, `|P(∑ X_i ≤ z) - Φ(z)| ≤ 10 ∑ E|X_i|³` for every
`z : ℝ`. -/
theorem berryEsseen_normalized_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 3 (μ i)) (hmean : ∀ i, ∫ s, s ∂μ i = 0)
    (hvar : ∑ i, ∫ s, s ^ 2 ∂μ i = 1) (z : ℝ) :
    |(Measure.pi μ).real {w | ∑ i, w i ≤ z} - Φ z| ≤ 10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
  rcases le_total 0 z with hz | hz
  · exact berryEsseen_normalized_nonneg μ hμ hmean hvar hz
  · let ν : ι → Measure ℝ := fun i => (μ i).map ((-1 : ℝ) * ·)
    have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProb_map_mul (μ i) (-1)
    have hν3 (i : ι) : MemLp id 3 (ν i) := memLp_map_mul (hμ i) (-1)
    have hνm (i : ι) : ∫ s, s ∂ν i = 0 := by rw [integral_map_mul, hmean i, mul_zero]
    have hνv : ∑ i, ∫ s, s ^ 2 ∂ν i = 1 := by
      simp_rw [ν, integral_sq_map_mul]; norm_num [hvar]
    have hνg : ∑ i, ∫ s, |s| ^ 3 ∂ν i = ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
      simp_rw [ν, integral_abs_cube_map_mul]; norm_num
    have hmap : Measure.pi ν = (Measure.pi μ).map (fun w i => (-1 : ℝ) * w i) :=
      (Measure.pi_map_pi fun _ => (measurable_const_mul (-1 : ℝ)).aemeasurable).symm
    have hsum_m : Measurable fun w : ι → ℝ => ∑ i, w i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hlt_eq (t : ℝ) : (Measure.pi μ).real {w | ∑ i, w i < t} =
        1 - (Measure.pi ν).real {w | ∑ i, w i ≤ -t} := by
      have h1 : (Measure.pi ν).real {w | ∑ i, w i ≤ -t} =
          (Measure.pi μ).real {w | t ≤ ∑ i, w i} := by
        rw [hmap, map_measureReal_apply (Measurable.of_eval fun i =>
            (measurable_pi_apply i).const_mul (-1 : ℝ)) (measurableSet_le hsum_m measurable_const)]
        congr 1; ext w; simp
      rw [h1, show {w : ι → ℝ | ∑ i, w i < t} = {w : ι → ℝ | t ≤ ∑ i, w i}ᶜ from by ext w; simp,
        probReal_compl_eq_one_sub (measurableSet_le measurable_const hsum_m)]
    have hup : (Measure.pi μ).real {w | ∑ i, w i ≤ z} - Φ z ≤
        10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
      have hfor : ∀ ε > 0, (Measure.pi μ).real {w | ∑ i, w i ≤ z} ≤
          Φ (z + ε) + 10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
        intro ε hε
        rcases le_total 0 (z + ε) with hze | hze
        · have hb := (abs_sub_le_iff.1 (berryEsseen_normalized_nonneg μ hμ hmean hvar hze)).1
          have hmono : (Measure.pi μ).real {w | ∑ i, w i ≤ z} ≤
              (Measure.pi μ).real {w | ∑ i, w i ≤ z + ε} :=
            measureReal_mono fun w (hw : ∑ i, w i ≤ z) => le_trans hw (by linarith)
          linarith
        · have hb := berryEsseen_normalized_nonneg ν hν3 hνm hνv (z := -(z + ε)) (by linarith)
          rw [hνg, cdf_gaussianReal_neg one_ne_zero] at hb
          have hmono : (Measure.pi μ).real {w | ∑ i, w i ≤ z} ≤
              (Measure.pi μ).real {w | ∑ i, w i < z + ε} :=
            measureReal_mono fun w (hw : ∑ i, w i ≤ z) => lt_of_le_of_lt hw (by linarith)
          rw [hlt_eq] at hmono
          linarith [(abs_sub_le_iff.1 hb).2]
      have htend : Tendsto (fun ε : ℝ => Φ (z + ε) + 10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i)
          (𝓝[>] 0) (𝓝 (Φ z + 10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i)) := by
        have hc : Continuous (fun ε : ℝ => Φ (z + ε)) :=
          (continuous_cdf_gaussianReal 0 one_ne_zero).comp (continuous_const.add continuous_id)
        simpa only [add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.add
            tendsto_const_nhds
      have hle := ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hfor ε hε)
      linarith
    have hlo : Φ z - (Measure.pi μ).real {w | ∑ i, w i ≤ z} ≤
        10 * ∑ i, ∫ s, |s| ^ 3 ∂μ i := by
      have hb := berryEsseen_normalized_nonneg ν hν3 hνm hνv (z := -z) (by linarith)
      rw [hνg, cdf_gaussianReal_neg one_ne_zero] at hb
      have hmono : (Measure.pi μ).real {w | ∑ i, w i < z} ≤
          (Measure.pi μ).real {w | ∑ i, w i ≤ z} :=
        measureReal_mono fun w (hw : ∑ i, w i < z) => le_of_lt hw
      rw [hlt_eq] at hmono
      linarith [(abs_sub_le_iff.1 hb).1]
    exact abs_sub_le_iff.2 ⟨hup, hlo⟩

/-- **Theorem 2.10 (Berry–Esseen Central Limit Theorem)**: for independent centered `L³` random
variables `X_i ∼ μ_i` with variance `E[X_i²] = a_i²`, third absolute moment `E|X_i|³ = b_i³`, and
positive total variance `0 < ‖a‖_{ℓ_2}^2`, the CDF of `∑ X_i` differs from the CDF of the centered
Gaussian of variance `‖a‖_{ℓ_2}^2` by at most `10 · ‖b‖_{ℓ_3}^3 / ‖a‖_{ℓ_2}^3` everywhere. -/
theorem berryEsseen_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 3 (μ i)) (hmean : ∀ i, ∫ s, s ∂μ i = 0)
    (a b : ι → ℝ) (ha : ∀ i, ∫ s, s ^ 2 ∂μ i = a i ^ 2)
    (hb : ∀ i, ∫ s, |s| ^ 3 ∂μ i = |b i| ^ 3) (ha_pos : 0 < ellPNorm 2 a) (x : ℝ) :
    |(Measure.pi μ).real {w | ∑ i, w i ≤ x} -
        cdf (gaussianReal 0 (NNReal.mk (ellPNorm 2 a ^ 2) (sq_nonneg _))) x| ≤
      10 * (ellPNorm 3 b ^ 3 / ellPNorm 2 a ^ 3) := by
  set σ := ellPNorm 2 a
  have hσ2 : ∑ i, ∫ s, s ^ 2 ∂μ i = σ ^ 2 := by
    simp_rw [ha]
    rw [show σ = ellPNorm 2 a from rfl, ellPNorm_two,
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have hb3 : ∑ i, ∫ s, |s| ^ 3 ∂μ i = ellPNorm 3 b ^ 3 := by
    simp_rw [hb, ellPNorm_three_pow_three]
  let ν : ι → Measure ℝ := fun i => (μ i).map (σ⁻¹ * ·)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProb_map_mul (μ i) σ⁻¹
  have hν3 (i : ι) : MemLp id 3 (ν i) := memLp_map_mul (hμ i) σ⁻¹
  have hνm (i : ι) : ∫ s, s ∂ν i = 0 := by rw [integral_map_mul, hmean i, mul_zero]
  have hνv : ∑ i, ∫ s, s ^ 2 ∂ν i = 1 := by
    simp_rw [ν, integral_sq_map_mul, ← mul_sum, hσ2, inv_pow,
      inv_mul_cancel₀ (pow_pos ha_pos 2).ne']
  have hνg : ∑ i, ∫ s, |s| ^ 3 ∂ν i = ellPNorm 3 b ^ 3 / σ ^ 3 := by
    simp_rw [ν, integral_abs_cube_map_mul, ← mul_sum, hb3, abs_inv, abs_of_pos ha_pos, inv_pow,
      inv_mul_eq_div]
  have hmap : Measure.pi ν = (Measure.pi μ).map (fun w i => σ⁻¹ * w i) :=
    (Measure.pi_map_pi fun _ => (measurable_const_mul σ⁻¹).aemeasurable).symm
  have hsum_m : Measurable fun w : ι → ℝ => ∑ i, w i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hprob : (Measure.pi μ).real {w | ∑ i, w i ≤ x} =
      (Measure.pi ν).real {w | ∑ i, w i ≤ x / σ} := by
    rw [hmap, map_measureReal_apply (Measurable.of_eval fun i =>
        (measurable_pi_apply i).const_mul σ⁻¹) (measurableSet_le hsum_m measurable_const)]
    congr 1; ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, inv_mul_eq_div, ← sum_div,
      div_le_div_iff_of_pos_right ha_pos]
  rw [hprob, cdf_gaussianReal_scale ha_pos x, ← hνg]
  exact berryEsseen_normalized_pi ν hν3 hνm hνv (x / σ)

/-- **Berry–Esseen bound for weighted Rademacher sums**: for `a : ι → ℝ` with `‖a‖_{ℓ_2} > 0`
and uniformly random `x : ι → Bool`,
`|Pr_x[⟨a, x⟩ ≤ t] - Φ(t / ‖a‖_{ℓ_2})| ≤ 10 · (∑ |a_i|³) / ‖a‖_{ℓ_2}³`. -/
theorem berryEsseen_rademacher [DecidableEq ι] (a : ι → ℝ) (ha : 0 < ellPNorm 2 a) (t : ℝ) :
    |(dens {x : ι → Bool | ∑ i, a i * Cslib.BitString.signVal (x i) ≤ t} : ℝ) -
        Φ (t / ellPNorm 2 a)| ≤
      10 * (ellPNorm 3 a ^ 3 / ellPNorm 2 a ^ 3) := by
  let μ : ι → Measure ℝ := fun i => Cslib.BitString.rademacher.map (a i * ·)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => isProb_map_mul Cslib.BitString.rademacher (a i)
  have hμ3 (i : ι) : MemLp id 3 (μ i) :=
    memLp_map_mul (Cslib.BitString.hasInvarianceMoments_rademacher.memLp_four.mono_exponent
      (by norm_num)) (a i)
  have hμm (i : ι) : ∫ s, s ∂μ i = 0 := by
    rw [integral_map_mul, Cslib.BitString.integral_rademacher]; ring
  have hμv (i : ι) : ∫ s, s ^ 2 ∂μ i = a i ^ 2 := by
    rw [integral_sq_map_mul, Cslib.BitString.integral_rademacher]; ring
  have hμb (i : ι) : ∫ s, |s| ^ 3 ∂μ i = |a i| ^ 3 := by
    rw [integral_abs_cube_map_mul, Cslib.BitString.integral_rademacher]; norm_num
  have hmap : Measure.pi μ = (Measure.pi fun _ : ι => Cslib.BitString.rademacher).map
      (fun z i => a i * z i) :=
    (Measure.pi_map_pi fun i => (measurable_const_mul (a i)).aemeasurable).symm
  have hsum_m : Measurable fun w : ι → ℝ => ∑ i, w i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hprob : (Measure.pi μ).real {w | ∑ i, w i ≤ t} =
      (dens {x : ι → Bool | ∑ i, a i * Cslib.BitString.signVal (x i) ≤ t} : ℝ) := by
    have hm_lin : Measurable fun z : ι → ℝ => ∑ i, a i * z i :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    rw [hmap, map_measureReal_apply (Measurable.of_eval fun i =>
        (measurable_pi_apply i).const_mul (a i)) (measurableSet_le hsum_m measurable_const)]
    have hpre : (fun z i => a i * z i) ⁻¹' {w : ι → ℝ | ∑ i, w i ≤ t} =
        {z : ι → ℝ | ∑ i, a i * z i ≤ t} := rfl
    rw [hpre, Cslib.BitString.measureReal_pi_rademacher (measurableSet_le hm_lin measurable_const)]
    rfl
  have hbe := berryEsseen_pi μ hμ3 hμm a a hμv hμb ha t
  rwa [hprob, cdf_gaussianReal_scale ha t] at hbe

end BerryEsseenMain

end Papers.lipics_itcs_2022_22
