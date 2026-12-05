module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2204_09354.ExampleA.Generator

import Papers.arxiv_2204_09354.ExitLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example A Resolvent and Semigroup Generation

Constructs the explicit resolvent `(λ I - A)⁻¹` (`exaAResolventOp`) for the sticky-elastic-exit
Brownian motion generator `exaAGenerator a b c` on `C(HalfLineComp, ℝ)`, proves `IsResolventAt` and
`IsFellerGeneratorC`, and obtains the unique Feller contraction semigroup `exaASemigroup` together
with its hyperbolic-sine resolvent representation for Section 6.1 (`\ref{exa1}`,
`konkusarchiv.tex`, ll. 853–858).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2204_09354

/-! ### 4. Explicit resolvent, Feller generation, and unique semigroup -/

section ResolventAndGeneration

/-- Boundary integration constant `C(λ, g) = (2λ)^{-1/2} ∫_0^∞ e^{-√(2λ) y} g(y) dy`. -/
def exaAResolventC (lam : ℝ) (g : C(HalfLineComp, ℝ)) : ℝ :=
  (1 / √(2 * lam)) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-√(2 * lam) * y) * halfLineExtend g y

theorem exaAResolventC_def (lam : ℝ) (g : C(HalfLineComp, ℝ)) :
    exaAResolventC lam g = (1 / √(2 * lam)) *
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-√(2 * lam) * y) * halfLineExtend g y := rfl

/-- Boundary reflection constant `D(a, b, c, λ, g)` solving `\eqref{bc}`. -/
def exaAResolventD (a b c lam : ℝ) (g : C(HalfLineComp, ℝ)) : ℝ :=
  ((b * √(2 * lam) - 2 * a * lam - c) * exaAResolventC lam g + 2 * a * g (0 : ℝ≥0)) /
    (2 * a * lam + b * √(2 * lam) + c)

theorem exaAResolventD_def (a b c lam : ℝ) (g : C(HalfLineComp, ℝ)) :
    exaAResolventD a b c lam g =
      ((b * √(2 * lam) - 2 * a * lam - c) * exaAResolventC lam g + 2 * a * g (0 : ℝ≥0)) /
        (2 * a * lam + b * √(2 * lam) + c) := rfl

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp

private lemma exaAResolventD_denom_pos {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) : 0 < 2 * a * lam + b * √(2 * lam) + c := by
  have hsqrt : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by linarith)
  rcases ha.lt_or_eq with ha_pos | rfl
  · have := mul_pos (by positivity : 0 < 2 * a) hlam; have := mul_nonneg hb hsqrt.le; linarith
  · have := mul_pos (by linarith : 0 < b) hsqrt; linarith

theorem integrableOn_exp_neg_mul_halfLineExtend {μ : ℝ} (hμ : 0 < μ)
    (g : C(HalfLineComp, ℝ)) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-μ * y) * halfLineExtend g y) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hμ).const_mul ‖g‖).mono'
    ((by fun_prop : Continuous fun y ↦ Real.exp (-μ * y) * halfLineExtend g y).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ‖g‖]
  exact mul_le_mul_of_nonneg_left (abs_halfLineExtend_le g y) (Real.exp_pos _).le

theorem integrableOn_exp_neg_mul_abs_halfLineExtend {μ : ℝ} (hμ : 0 < μ) (x : ℝ)
    (g : C(HalfLineComp, ℝ)) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-μ * |x - y|) * halfLineExtend g y) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hμ).const_mul (Real.exp (μ * |x|) * ‖g‖)).mono'
    ((by fun_prop :
      Continuous fun y ↦ Real.exp (-μ * |x - y|) * halfLineExtend g y).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : y - |x| ≤ |x - y| := by
    have h1 := abs_sub_abs_le_abs_sub y x; rwa [abs_of_pos hy, abs_sub_comm] at h1
  have hexp : Real.exp (-μ * |x - y|) ≤ Real.exp (μ * |x|) * Real.exp (-μ * y) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  calc Real.exp (-μ * |x - y|) * |halfLineExtend g y|
      ≤ (Real.exp (μ * |x|) * Real.exp (-μ * y)) * ‖g‖ :=
        mul_le_mul hexp (abs_halfLineExtend_le g y) (abs_nonneg _) (by positivity)
    _ = Real.exp (μ * |x|) * ‖g‖ * Real.exp (-μ * y) := by ring

private lemma integral_Ioi_exp_neg_mul {μ : ℝ} (hμ : 0 < μ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) = μ⁻¹ := by
  have hlim : Tendsto (fun y : ℝ ↦ -μ⁻¹ * Real.exp (-μ * y)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul (-μ⁻¹)
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -μ⁻¹ * Real.exp (-μ * t)) (Real.exp (-μ * y)) y := fun y _ ↦
    ((hasDerivAt_exp_mul (-μ) y).const_mul (-μ⁻¹)).congr_deriv (by field_simp [hμ.ne'])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (exp_neg_integrableOn_Ioi 0 hμ) hlim]; simp

theorem exaAResolventC_add (lam : ℝ) (g₁ g₂ : C(HalfLineComp, ℝ)) (hlam : 0 < lam) :
    exaAResolventC lam (g₁ + g₂) = exaAResolventC lam g₁ + exaAResolventC lam g₂ := by
  have hμ : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by linarith)
  simp only [exaAResolventC_def, halfLineExtend_add, mul_add]
  rw [integral_add (integrableOn_exp_neg_mul_halfLineExtend hμ g₁)
    (integrableOn_exp_neg_mul_halfLineExtend hμ g₂), mul_add]

theorem exaAResolventC_smul (lam r : ℝ) (g : C(HalfLineComp, ℝ)) :
    exaAResolventC lam (r • g) = r * exaAResolventC lam g := by
  simp only [exaAResolventC_def, halfLineExtend_smul]
  rw [show (fun y : ℝ ↦ Real.exp (-√(2 * lam) * y) * (r * halfLineExtend g y)) =
      fun y : ℝ ↦ r * (Real.exp (-√(2 * lam) * y) * halfLineExtend g y) by ext y; ring,
    integral_const_mul]; ring

private lemma exaAResolventD_add (a b c lam : ℝ) (g₁ g₂ : C(HalfLineComp, ℝ)) (hlam : 0 < lam) :
    exaAResolventD a b c lam (g₁ + g₂) =
      exaAResolventD a b c lam g₁ + exaAResolventD a b c lam g₂ := by
  simp only [exaAResolventD_def, exaAResolventC_add lam g₁ g₂ hlam, ContinuousMap.add_apply]; ring

private lemma exaAResolventD_smul (a b c lam r : ℝ) (g : C(HalfLineComp, ℝ)) :
    exaAResolventD a b c lam (r • g) = r * exaAResolventD a b c lam g := by
  simp only [exaAResolventD_def, exaAResolventC_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem integral_Ioi_exp_neg_mul_abs_eq {μ : ℝ} (hμ : 0 < μ) (g : C(HalfLineComp, ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g y =
      Real.exp (-μ * x) * (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y) +
        Real.exp (μ * x) *
          ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
            ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y) := by
  have hint := integrableOn_exp_neg_mul_abs_halfLineExtend hμ x g
  conv_lhs =>
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))]
  have hleft : ∫ y in Set.Ioc 0 x, Real.exp (-μ * |x - y|) * halfLineExtend g y =
      Real.exp (-μ * x) * ∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2), show Real.exp (-μ * (x - y)) =
      Real.exp (-μ * x) * Real.exp (μ * y) by rw [← Real.exp_add]; congr 1; ring]; ring
  have hright : ∫ y in Set.Ioi x, Real.exp (-μ * |x - y|) * halfLineExtend g y =
      Real.exp (μ * x) * ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
        ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y) := by
    have hcon : ∫ y in Set.Ioi x, Real.exp (-μ * |x - y|) * halfLineExtend g y =
        ∫ y in Set.Ioi x, Real.exp (μ * x) * (Real.exp (-μ * y) * halfLineExtend g y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : x < y) ↦ ?_
      rw [abs_of_neg (sub_neg.mpr hy), neg_sub, show Real.exp (-μ * (y - x)) =
        Real.exp (μ * x) * Real.exp (-μ * y) by rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hcon, integral_const_mul]; congr 1
    linarith [intervalIntegral.integral_Ioi_sub_Ioi
      (integrableOn_exp_neg_mul_halfLineExtend hμ g) hx]
  rw [hleft, hright]

private lemma integral_Ioi_exp_neg_mul_abs_eq_sinh {lam D : ℝ} (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    (1 / √(2 * lam)) *
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-√(2 * lam) * |x - y|) * halfLineExtend g y) +
      D * Real.exp (-√(2 * lam) * x) =
      exaAResolventC lam g * Real.exp (√(2 * lam) * x) + D * Real.exp (-√(2 * lam) * x) -
        √(2 / lam) *
          ∫ y in (0 : ℝ)..x, Real.sinh (√(2 * lam) * (x - y)) * halfLineExtend g y := by
  set μ := √(2 * lam)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  rw [integral_Ioi_exp_neg_mul_abs_eq hμ g hx]
  have hc1 : Real.exp (-μ * x) * (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y) =
      ∫ y in (0 : ℝ)..x, Real.exp (-μ * (x - y)) * halfLineExtend g y := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, show Real.exp (-μ * x) * Real.exp (μ * y) = Real.exp (-μ * (x - y)) by
      rw [← Real.exp_add]; congr 1; ring]
  have hc2 : Real.exp (μ * x) * (∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y) =
      ∫ y in (0 : ℝ)..x, Real.exp (μ * (x - y)) * halfLineExtend g y := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, show Real.exp (μ * x) * Real.exp (-μ * y) = Real.exp (μ * (x - y)) by
      rw [← Real.exp_add]; congr 1; ring]
  have hsinh : ∫ y in (0 : ℝ)..x, Real.sinh (μ * (x - y)) * halfLineExtend g y =
      (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..x, Real.exp (μ * (x - y)) * halfLineExtend g y) -
        ∫ y in (0 : ℝ)..x, Real.exp (-μ * (x - y)) * halfLineExtend g y) := by
    have hi1 : Continuous fun y ↦ Real.exp (μ * (x - y)) * halfLineExtend g y := by fun_prop
    have hi2 : Continuous fun y ↦ Real.exp (-μ * (x - y)) * halfLineExtend g y := by fun_prop
    rw [← intervalIntegral.integral_sub (hi1.intervalIntegrable 0 x) (hi2.intervalIntegrable 0 x),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Real.sinh_eq, neg_mul]; ring
  have hsqrt : √(2 / lam) = 2 / μ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / μ), div_pow, Real.sq_sqrt (by linarith)]
    congr 1; field_simp
  rw [exaAResolventC_def, hsinh, hsqrt, mul_sub, hc1, hc2]; ring

private lemma integrable_exp_neg_mul_abs {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun u : ℝ ↦ Real.exp (-μ * |u|)) := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-μ * |u|)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hμ).congr_fun
      (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0) (f := fun u : ℝ ↦ Real.exp (-μ * |u|))
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext u; simp
  rw [hpre] at hmp
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-μ * |u|)) (Set.Iio 0) :=
    (hmp.mpr hpos).congr_fun (fun u _ ↦ by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio (f := fun u : ℝ ↦ Real.exp (-μ * |u|))).mpr
    hneg).union hpos

private lemma integral_exp_neg_mul_abs {μ : ℝ} (hμ : 0 < μ) :
    ∫ u : ℝ, Real.exp (-μ * |u|) = 2 / μ := by
  have hi : Integrable (fun u : ℝ ↦ Real.exp (-μ * |u|)) := integrable_exp_neg_mul_abs hμ
  have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-μ * |u|) = μ⁻¹ := by
    rw [← integral_Ioi_exp_neg_mul hμ]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]
  have h2 : ∫ u in Set.Iic (0 : ℝ), Real.exp (-μ * |u|) = μ⁻¹ := by
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext u; simp
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun u : ℝ ↦ Real.exp (-μ * |u|)) (Set.Ici 0)
    rw [hpre] at hm
    have hsym : ∫ x in Set.Iic (0 : ℝ), Real.exp (-μ * |x|) =
        ∫ x in Set.Ici (0 : ℝ), Real.exp (-μ * |x|) := by
      rw [← hm]; exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by simp [abs_neg]
    rw [hsym, integral_Ici_eq_integral_Ioi, h1]
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h1, h2]; ring

private lemma tendsto_integral_Ioi_exp_neg_mul_abs {lam : ℝ} (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) :
    Tendsto (fun x : ℝ ↦ (1 / √(2 * lam)) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-√(2 * lam) * |x - y|) * halfLineExtend g y)
      atTop (𝓝 (g (∞ : HalfLineComp) / lam)) := by
  set μ := √(2 * lam); have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  let F : ℝ → ℝ → ℝ := fun x u ↦
    if -x < u then Real.exp (-μ * |u|) * halfLineExtend g (x + u) else 0
  have heq : ∀ x : ℝ,
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g y) = ∫ u : ℝ, F x u := by
    intro x; rw [← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self _ x]
    congr 1; ext u; by_cases hu : -x < u
    · have hxu : x + u ∈ Set.Ioi (0 : ℝ) := by dsimp [Set.Ioi]; linarith
      simp [F, hu, hxu, Set.indicator_of_mem, show x - (x + u) = -u by ring, abs_neg]
    · have hxu : x + u ∉ Set.Ioi (0 : ℝ) := by dsimp [Set.Ioi]; linarith
      simp [F, hu, hxu, Set.indicator_of_notMem]
  have hint_dct : Tendsto (fun x : ℝ ↦ ∫ u : ℝ, F x u) atTop
      (𝓝 (∫ u : ℝ, Real.exp (-μ * |u|) * g (∞ : HalfLineComp))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ ‖g‖ * Real.exp (-μ * |u|)) ?_ ?_
      ((integrable_exp_neg_mul_abs hμ).const_mul ‖g‖) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have heqF : F x = (Set.Ioi (-x)).indicator
          (fun u : ℝ ↦ Real.exp (-μ * |u|) * halfLineExtend g (x + u)) := by
        ext u; by_cases hu : -x < u <;> simp [F, hu, Set.indicator]
      rw [heqF]; exact (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-μ * |u|) *
        halfLineExtend g (x + u)).aestronglyMeasurable.indicator measurableSet_Ioi
    · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun u ↦ ?_
      dsimp only [F]; split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ‖g‖]
        exact mul_le_mul_of_nonneg_left (abs_halfLineExtend_le g (x + u)) (Real.exp_pos _).le
      · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    · refine Eventually.of_forall fun u ↦ ?_
      have hev : (fun x : ℝ ↦ F x u) =ᶠ[atTop]
          fun x : ℝ ↦ Real.exp (-μ * |u|) * halfLineExtend g (x + u) :=
        eventually_atTop.mpr ⟨-u + 1, fun x hx ↦ by
          dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -x < u) h⟩
      exact (((tendsto_halfLineExtend_atTop g).comp
        (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul _).congr' hev.symm
  have hlim_val : (1 / μ) * (∫ u : ℝ, Real.exp (-μ * |u|) * g (∞ : HalfLineComp)) =
      g (∞ : HalfLineComp) / lam := by
    rw [integral_mul_const, integral_exp_neg_mul_abs hμ]
    have hsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
    rw [show (1 / μ) * (2 / μ * g (∞ : HalfLineComp)) = (2 / μ ^ 2) * g (∞ : HalfLineComp) by ring,
      hsq]; field_simp [hlam.ne']
  simpa only [heq, hlim_val] using hint_dct.const_mul (1 / μ)

private lemma hasDerivAt_exp_integral_pos (μ : ℝ) (g : C(HalfLineComp, ℝ)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, Real.exp (μ * y) * halfLineExtend g y)
      (Real.exp (μ * x) * halfLineExtend g x) x := by
  have hc : Continuous fun y ↦ Real.exp (μ * y) * halfLineExtend g y := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_exp_integral_neg (μ : ℝ) (g : C(HalfLineComp, ℝ)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
        ∫ y in (0 : ℝ)..t, Real.exp (-μ * y) * halfLineExtend g y)
      (-(Real.exp (-μ * x) * halfLineExtend g x)) x :=
  ((hasDerivAt_exp_integral_pos (-μ) g x).const_sub
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp only [neg_mul]) |>.congr_deriv (by simp)

/-- Explicit resolvent kernel core on `C(HalfLineComp, ℝ)` parameterized by `D`. -/
def halfLineResolventCore (lam D : ℝ) (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) : C(HalfLineComp, ℝ) :=
  let μ := √(2 * lam); let hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  let fn : ℝ → ℝ := fun x ↦
    (1 / μ) * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g y) +
      D * Real.exp (-μ * x)
  have hcont_on : ContinuousOn fn (Set.Ici 0) := by
    have hc1 : Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_exp_integral_pos μ g x).continuousAt
    have hc2 : Continuous fun x : ℝ ↦
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
          ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_exp_integral_neg μ g x).continuousAt
    have hc_rhs : Continuous fun x : ℝ ↦
        (1 / μ) * (Real.exp (-μ * x) * (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y) +
          Real.exp (μ * x) * ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
            ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y)) +
          D * Real.exp (-μ * x) := by fun_prop
    exact hc_rhs.continuousOn.congr fun x (hx : 0 ≤ x) ↦ by
      dsimp only [fn]; rw [integral_Ioi_exp_neg_mul_abs_eq hμ g hx]
  have hlim : Tendsto fn atTop (𝓝 (g (∞ : HalfLineComp) / lam)) := by
    have h2 : Tendsto (fun x : ℝ ↦ D * Real.exp (-μ * x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul D
    simpa only [add_zero] using (tendsto_integral_Ioi_exp_neg_mul_abs hlam g).add h2
  halfLineCMapMk fn (g (∞ : HalfLineComp) / lam) hcont_on hlim

@[simp] theorem halfLineResolventCore_coe (lam D : ℝ) (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) (x : ℝ≥0) :
    halfLineResolventCore lam D hlam g (x : HalfLineComp) =
      (1 / √(2 * lam)) * (∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * halfLineExtend g y) +
        D * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  dsimp only [halfLineResolventCore]; rw [halfLineCMapMk_coe]

@[simp] theorem halfLineResolventCore_infty (lam D : ℝ) (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) :
    halfLineResolventCore lam D hlam g (∞ : HalfLineComp) = g (∞ : HalfLineComp) / lam := by
  dsimp only [halfLineResolventCore]; rw [halfLineCMapMk_infty]

/-- First derivative on `[0, ∞)` of `halfLineResolventCore lam D hlam g`. -/
def halfLineResolventDeriv (lam D : ℝ) (g : C(HalfLineComp, ℝ)) (x : ℝ) : ℝ :=
  let μ := √(2 * lam);
  -Real.exp (-μ * x) * (∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y) +
    Real.exp (μ * x) * ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
      ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y) - μ * D * Real.exp (-μ * x)

theorem halfLineResolventCore_hasDerivWithinAt (lam D : ℝ) (hlam : 0 < lam)
    (g : C(HalfLineComp, ℝ)) :
    let f := halfLineResolventCore lam D hlam g
    let f' := halfLineResolventDeriv lam D g
    ContinuousOn f' (Set.Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (((2 : ℝ) • (lam • f - g)) (x.toNNReal : HalfLineComp))
          (Set.Ici 0) x) ∧
      f (0 : ℝ≥0) = exaAResolventC lam g + D ∧
      f' 0 = √(2 * lam) * (exaAResolventC lam g - D) ∧
      ((2 : ℝ) • (lam • f - g)) (0 : ℝ≥0) =
        2 * lam * (exaAResolventC lam g + D) - 2 * g (0 : ℝ≥0) := by
  intro f f'; set μ := √(2 * lam)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  have hsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  let I₁ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Real.exp (μ * y) * halfLineExtend g y
  let I₂ : ℝ → ℝ := fun x ↦ (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) -
    ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) * halfLineExtend g y
  let u : ℝ → ℝ := fun x ↦ (1 / μ) * (Real.exp (-μ * x) * I₁ x + Real.exp (μ * x) * I₂ x) +
    D * Real.exp (-μ * x)
  have hu_eq : Set.EqOn u (halfLineExtend f) (Set.Ici 0) := fun y hy ↦ by
    rw [halfLineExtend_def, show f = halfLineResolventCore lam D hlam g from rfl,
      halfLineResolventCore_coe, Real.coe_toNNReal y hy]
    dsimp only [u, I₁, I₂]; rw [integral_Ioi_exp_neg_mul_abs_eq hμ g hy]
  have hexp_c1 : ∀ x : ℝ, Real.exp (-(μ * x)) * Real.exp (μ * x) = 1 := fun x ↦ by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd_u : ∀ x : ℝ, HasDerivAt u (f' x) x := fun x ↦ by
    have he₁ := hasDerivAt_exp_mul (-μ) x; have he₂ := hasDerivAt_exp_mul μ x
    refine (((he₁.mul (hasDerivAt_exp_integral_pos μ g x)).add
      (he₂.mul (hasDerivAt_exp_integral_neg μ g x))).const_mul (1 / μ)).add
      (he₁.const_mul D) |>.congr_deriv ?_
    dsimp only [f', halfLineResolventDeriv, I₁, I₂]; rw [show √(2 * lam) = μ from rfl]
    simp only [neg_mul]; field_simp [hμ.ne']; ring
  have hd_f' : ∀ x : ℝ, HasDerivAt f' (2 * lam * u x - 2 * halfLineExtend g x) x := fun x ↦ by
    have he₁ := hasDerivAt_exp_mul (-μ) x; have he₂ := hasDerivAt_exp_mul μ x
    have hcomb := (((he₁.neg).mul (hasDerivAt_exp_integral_pos μ g x)).add
      (he₂.mul (hasDerivAt_exp_integral_neg μ g x))).sub (he₁.const_mul (μ * D))
    refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [f', halfLineResolventDeriv, show √(2 * lam) = μ from rfl, Pi.add_apply,
        Pi.sub_apply, Pi.mul_apply, Pi.neg_apply])).congr_deriv ?_
    dsimp only [u, I₁, I₂]; rw [show 2 * lam = μ ^ 2 from hsq.symm]
    simp only [Pi.neg_apply, neg_mul]; field_simp [hμ.ne']
    linear_combination (-2 * halfLineExtend g x) * hexp_c1 x
  have hf0 : f (0 : ℝ≥0) = exaAResolventC lam g + D := by
    rw [← halfLineExtend_coe f 0, ← hu_eq (mem_Ici.mpr (0 : ℝ≥0).coe_nonneg)]
    dsimp only [u, I₁, I₂, exaAResolventC]
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, intervalIntegral.integral_same, mul_one,
      sub_zero, zero_add]; ring
  have hf'0 : f' 0 = μ * (exaAResolventC lam g - D) := by
    dsimp only [f', halfLineResolventDeriv]; rw [show √(2 * lam) = μ from rfl]
    have hC : exaAResolventC lam g =
        (1 / μ) * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g y) := rfl
    rw [hC, mul_sub]; simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, sub_zero,
      mul_one, neg_mul, zero_add]; field_simp [hμ.ne']
  refine ⟨(continuous_iff_continuousAt.mpr fun x ↦ (hd_f' x).continuousAt).continuousOn,
    fun x hx ↦ ⟨(hd_u x).hasDerivWithinAt.congr hu_eq.symm (hu_eq hx).symm, ?_⟩, hf0, hf'0, ?_⟩
  · have hval : ((2 : ℝ) • (lam • f - g)) (x.toNNReal : HalfLineComp) =
        2 * lam * u x - 2 * halfLineExtend g x := by
      simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
      rw [← halfLineExtend_def f x, ← halfLineExtend_def g x, ← hu_eq hx]; ring
    rw [hval]; exact (hd_f' x).hasDerivWithinAt
  · simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, hf0]; ring

/-- Candidate resolvent map `exaAResolventFun a b c lam hlam g`. -/
def exaAResolventFun (a b c lam : ℝ) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    C(HalfLineComp, ℝ) :=
  halfLineResolventCore lam (exaAResolventD a b c lam g) hlam g

theorem exaAResolventFun_mem_exaADomain {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    exaAResolventFun a b c lam hlam g ∈ exaADomain a b c := by
  rcases halfLineResolventCore_hasDerivWithinAt lam (exaAResolventD a b c lam g) hlam g with
    ⟨hf'_cont, hderiv, hf0, hf'0, hf''0⟩
  dsimp only [exaAResolventFun]
  refine ⟨halfLineResolventDeriv lam (exaAResolventD a b c lam g) g,
    (2 : ℝ) • (lam • halfLineResolventCore lam (exaAResolventD a b c lam g) hlam g - g),
    hf'_cont, hderiv, ?_⟩
  have hden := (exaAResolventD_denom_pos ha hb hc hab hlam).ne'
  have hd_eq : (2 * a * lam + b * √(2 * lam) + c) * exaAResolventD a b c lam g =
      (b * √(2 * lam) - 2 * a * lam - c) * exaAResolventC lam g + 2 * a * g (0 : ℝ≥0) := by
    rw [exaAResolventD_def, mul_comm, div_mul_cancel₀ _ hden]
  rw [hf0, hf'0, hf''0]; linear_combination hd_eq

theorem smul_sub_exaAGenerator_exaAResolventFun {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    lam • exaAResolventFun a b c lam hlam g -
        exaAGenerator a b c ⟨exaAResolventFun a b c lam hlam g,
          exaAResolventFun_mem_exaADomain ha hb hc hab hlam g⟩ = g := by
  have hd := halfLineResolventCore_hasDerivWithinAt lam (exaAResolventD a b c lam g) hlam g
  rw [exaAGenerator_apply_eq_of_hasDerivWithinAt _ hd.2.1]
  ext z; simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change lam * halfLineResolventCore lam (exaAResolventD a b c lam g) hlam g z - (1 / 2 : ℝ) *
      (2 * (lam * halfLineResolventCore lam (exaAResolventD a b c lam g) hlam g z - g z)) = g z
  ring

theorem halfLineResolventCore_add_integral (μ x : ℝ) (hμ : 0 < μ)
    (g₁ g₂ : C(HalfLineComp, ℝ)) :
    (∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-μ * |x - y|) * (halfLineExtend g₁ y + halfLineExtend g₂ y)) =
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g₁ y) +
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g₂ y) := by
  rw [← integral_add (integrableOn_exp_neg_mul_abs_halfLineExtend hμ x g₁)
    (integrableOn_exp_neg_mul_abs_halfLineExtend hμ x g₂)]
  congr 1; ext y; ring

theorem halfLineResolventCore_smul_integral (μ x r : ℝ) (g : C(HalfLineComp, ℝ)) :
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * (r * halfLineExtend g y)) =
      r * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) * halfLineExtend g y) := by
  rw [← integral_const_mul]; congr 1; ext y; ring

/-- Explicit continuous linear resolvent `(λ I - A)⁻¹` for `exaAGenerator a b c`. -/
def exaAResolventOp (a b c lam : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) : C(HalfLineComp, ℝ) →L[ℝ] C(HalfLineComp, ℝ) :=
  let lin : C(HalfLineComp, ℝ) →ₗ[ℝ] C(HalfLineComp, ℝ) :=
    { toFun := exaAResolventFun a b c lam hlam
      map_add' := fun g₁ g₂ ↦ by
        ext z; induction z using OnePoint.rec with
        | infty => simp [exaAResolventFun]; ring
        | coe x =>
          have hμ : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by linarith)
          simp only [exaAResolventFun, halfLineResolventCore_coe, ContinuousMap.add_apply,
            halfLineExtend_add, exaAResolventD_add _ _ _ _ _ _ hlam]
          rw [halfLineResolventCore_add_integral (√(2 * lam)) (x : ℝ) hμ g₁ g₂]; ring
      map_smul' := fun r g ↦ by
        ext z; induction z using OnePoint.rec with
        | infty => simp [exaAResolventFun]; ring
        | coe x =>
          simp only [exaAResolventFun, halfLineResolventCore_coe, ContinuousMap.smul_apply,
            smul_eq_mul, RingHom.id_apply, halfLineExtend_smul, exaAResolventD_smul]
          rw [halfLineResolventCore_smul_integral (√(2 * lam)) (x : ℝ) r g]; ring }
  lin.mkContinuous lam⁻¹ fun g ↦ by
    have hdis := (positiveMaximumPrinciple_exaAGenerator ha hb hc hab).isDissipative lam hlam
      ⟨exaAResolventFun a b c lam hlam g, exaAResolventFun_mem_exaADomain ha hb hc hab hlam g⟩
    rw [smul_sub_exaAGenerator_exaAResolventFun ha hb hc hab hlam g] at hdis
    change ‖exaAResolventFun a b c lam hlam g‖ ≤ lam⁻¹ * ‖g‖
    rwa [inv_mul_eq_div, le_div_iff₀' hlam]

@[simp] theorem exaAResolventOp_apply_coe {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) (x : ℝ≥0) :
    exaAResolventOp a b c lam ha hb hc hab hlam g (x : HalfLineComp) =
      (1 / √(2 * lam)) * (∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * halfLineExtend g y) +
        exaAResolventD a b c lam g * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  change exaAResolventFun a b c lam hlam g (x : HalfLineComp) = _; simp [exaAResolventFun]

@[simp] theorem exaAResolventOp_apply_infty {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    exaAResolventOp a b c lam ha hb hc hab hlam g (∞ : HalfLineComp) =
      g (∞ : HalfLineComp) / lam := by
  change exaAResolventFun a b c lam hlam g (∞ : HalfLineComp) = _; simp [exaAResolventFun]

theorem exaAResolventOp_apply_sinh {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) (x : ℝ≥0) :
    exaAResolventOp a b c lam ha hb hc hab hlam g (x : HalfLineComp) =
      exaAResolventC lam g * Real.exp (√(2 * lam) * (x : ℝ)) +
        exaAResolventD a b c lam g * Real.exp (-√(2 * lam) * (x : ℝ)) -
        √(2 / lam) *
          ∫ y in (0 : ℝ)..(x : ℝ), Real.sinh (√(2 * lam) * ((x : ℝ) - y)) * halfLineExtend g y := by
  rw [exaAResolventOp_apply_coe]; exact integral_Ioi_exp_neg_mul_abs_eq_sinh hlam g x.coe_nonneg

theorem isResolventAt_exaAGenerator {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (exaAGenerator a b c) lam
      (exaAResolventOp a b c lam ha hb hc hab hlam) where
  mem_domain g := exaAResolventFun_mem_exaADomain ha hb hc hab hlam g
  smul_sub_apply g := smul_sub_exaAGenerator_exaAResolventFun ha hb hc hab hlam g
  apply_smul_sub f := by
    let g := lam • (f : C(HalfLineComp, ℝ)) - exaAGenerator a b c f
    let h : (exaAGenerator a b c).domain :=
      ⟨exaAResolventFun a b c lam hlam g,
        exaAResolventFun_mem_exaADomain ha hb hc hab hlam g⟩
    change (h : C(HalfLineComp, ℝ)) = f
    have hdiff : lam • ((h - f : (exaAGenerator a b c).domain) : C(HalfLineComp, ℝ)) -
        exaAGenerator a b c (h - f) = 0 := by
      have h1 := smul_sub_exaAGenerator_exaAResolventFun ha hb hc hab hlam g
      calc lam • ((h - f : (exaAGenerator a b c).domain) : C(HalfLineComp, ℝ)) -
            exaAGenerator a b c (h - f)
          = (lam • (h : C(HalfLineComp, ℝ)) - exaAGenerator a b c h) -
              (lam • (f : C(HalfLineComp, ℝ)) - exaAGenerator a b c f) := by
            rw [Submodule.coe_sub, LinearPMap.map_sub, smul_sub]; abel
        _ = g - g := by rw [h1]
        _ = 0 := sub_self g
    have hdis :=
      (positiveMaximumPrinciple_exaAGenerator ha hb hc hab).isDissipative lam hlam (h - f)
    rw [hdiff, norm_zero] at hdis
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hdis hlam))

theorem isFellerGeneratorC_exaAGenerator {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) : IsFellerGeneratorC (exaAGenerator a b c) :=
  isFellerGeneratorC_iff.mpr
    ⟨dense_exaADomain ha hc hab, positiveMaximumPrinciple_exaAGenerator ha hb hc hab, fun _ hlam ↦
      (isResolventAt_exaAGenerator ha hb hc hab hlam).smul_sub_surjective⟩

/-- The unique Feller contraction semigroup generated by `exaAGenerator a b c`. -/
def exaASemigroup (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : 0 < a + b) :
    ContractionSemigroup C(HalfLineComp, ℝ) :=
  (isFellerGeneratorC_exaAGenerator ha hb hc hab).exists_isFellerSemigroupC.choose

theorem isFellerSemigroupC_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) : IsFellerSemigroupC (exaASemigroup a b c ha hb hc hab) :=
  (isFellerGeneratorC_exaAGenerator ha hb hc hab).exists_isFellerSemigroupC.choose_spec.1

theorem generator_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) :
    (exaASemigroup a b c ha hb hc hab).toStronglyContinuousSemigroup.generator =
      exaAGenerator a b c :=
  (isFellerGeneratorC_exaAGenerator ha hb hc hab).exists_isFellerSemigroupC.choose_spec.2

theorem isFellerResolvent_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) : IsFellerResolvent (exaASemigroup a b c ha hb hc hab).resolventFun :=
  IsFellerResolvent.of_semigroup (isFellerSemigroupC_exaASemigroup ha hb hc hab)

theorem resolventFun_exaASemigroup {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) :
    (exaASemigroup a b c ha hb hc hab).resolventFun lam =
      exaAResolventOp a b c lam ha hb hc hab hlam := by
  let T := exaASemigroup a b c ha hb hc hab
  rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam,
    generator_exaASemigroup ha hb hc hab]
  exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_exaAGenerator ha hb hc hab hlam)

theorem existsUnique_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) :
    ∃! T : ContractionSemigroup C(HalfLineComp, ℝ),
      IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = exaAGenerator a b c := by
  refine ⟨exaASemigroup a b c ha hb hc hab,
    ⟨isFellerSemigroupC_exaASemigroup ha hb hc hab, generator_exaASemigroup ha hb hc hab⟩,
    fun T ⟨hFT, hTgen⟩ ↦ ?_⟩
  have hTeq : ∀ lam : ℝ, 0 < lam →
      T.resolventFun lam = (exaASemigroup a b c ha hb hc hab).resolventFun lam := by
    intro lam hlam
    rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam, hTgen,
      resolventFun_exaASemigroup ha hb hc hab hlam]
    exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_exaAGenerator ha hb hc hab hlam)
  obtain ⟨_, _, hSuniq⟩ :=
    (IsFellerResolvent.existsUnique_isFellerSemigroupC
      (isFellerResolvent_exaASemigroup ha hb hc hab))
  exact (hSuniq T ⟨hFT, hTeq⟩).trans
    (hSuniq (exaASemigroup a b c ha hb hc hab)
      ⟨isFellerSemigroupC_exaASemigroup ha hb hc hab, fun _ _ ↦ rfl⟩).symm

theorem resolventFun_exaASemigroup_apply_coe {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) (x : ℝ≥0) :
    (exaASemigroup a b c ha hb hc hab).resolventFun lam g (x : HalfLineComp) =
      exaAResolventC lam g * Real.exp (√(2 * lam) * (x : ℝ)) +
        exaAResolventD a b c lam g * Real.exp (-√(2 * lam) * (x : ℝ)) -
        √(2 / lam) *
          ∫ y in (0 : ℝ)..(x : ℝ), Real.sinh (√(2 * lam) * ((x : ℝ) - y)) * halfLineExtend g y := by
  rw [resolventFun_exaASemigroup ha hb hc hab hlam]
  exact exaAResolventOp_apply_sinh ha hb hc hab hlam g x

theorem resolventFun_exaASemigroup_apply_infty {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    (exaASemigroup a b c ha hb hc hab).resolventFun lam g (∞ : HalfLineComp) =
      g (∞ : HalfLineComp) / lam := by
  rw [resolventFun_exaASemigroup ha hb hc hab hlam, exaAResolventOp_apply_infty]

end ResolventAndGeneration

end Papers.arxiv_2204_09354
end
