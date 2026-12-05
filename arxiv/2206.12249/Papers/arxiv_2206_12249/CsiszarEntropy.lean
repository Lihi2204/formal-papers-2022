module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_12249.LoskotRudnicki

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Csiszár's Relative Entropy Inequality and Discrete-Time Semigroup GRE

This module formalizes extended-real integration on $L^0(\mu; \overline{\mathbb{R}})$,
Csiszár's generalized relative entropy inequality $H_{\eta, 2}(U f \mid U g) \le
H_{\eta, 1}(f \mid g)$ for stochastic operators between $L^1$ spaces (Corollary 2.2),
order-ideal domination for bounded-below convex functions, and
discrete-time semigroup relative entropy monotonicity in Lean with standard axioms for
Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for
Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`.

## Main declarations

- `Papers.arxiv_2206_12249.erealIntegral`,
  `Papers.arxiv_2206_12249.erealIntegral_toERealAEEqFun`,
  `Papers.arxiv_2206_12249.erealIntegral_mono_of_le_lp`,
  `Papers.arxiv_2206_12249.extPosOp_erealIntegral_le`
- `Papers.arxiv_2206_12249.relativeEntropy`, `Papers.arxiv_2206_12249.relativeEntropyReal`,
  `Papers.arxiv_2206_12249.relativeEntropyReal_eq_integral_mul_div`,
  `Papers.arxiv_2206_12249.csiszar_relativeEntropy_le`,
  `Papers.arxiv_2206_12249.csiszar_relativeEntropyReal_le`,
  `Papers.arxiv_2206_12249.csiszar_relativeEntropy_endo_le`,
  `Papers.arxiv_2206_12249.csiszar_relativeEntropyReal_endo_le`
- `Papers.arxiv_2206_12249.integrable_perspectivePhi_of_bddBelow_of_le_lp`,
  `Papers.arxiv_2206_12249.antitone_relativeEntropy_iterate`,
  `Papers.arxiv_2206_12249.antitone_relativeEntropy_iterate_of_subStochastic`

## Source correspondence

- `GREArXiv.tex`, Section 2 (`\label{reformulation}`, Corollary
  2.2, lines 182–192): `erealIntegral`, `relativeEntropy`,
  `relativeEntropyReal`, `relativeEntropyReal_eq_integral_mul_div`,
  `extPosOp_erealIntegral_le`, `csiszar_relativeEntropy_le`,
  `csiszar_relativeEntropyReal_le`, `csiszar_relativeEntropy_endo_le`,
  `csiszar_relativeEntropyReal_endo_le`.
- `GREArXiv.tex`, Section 3.2 (`\label{examples}`, lines 254–272):
  `integrable_perspectivePhi_of_bddBelow_of_le_lp`, `antitone_relativeEntropy_iterate`,
  `antitone_relativeEntropy_iterate_of_subStochastic`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Extended Lebesgue Integral on `X →ₘ[μ] EReal` -/

section ExtendedIntegral

private lemma measurable_coeFn_ereal' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X →ₘ[μ] EReal) : Measurable (f : X → EReal) := by
  let _ : TopologicalSpace.MetrizableSpace EReal :=
    EReal.expHomeomorph.isEmbedding.metrizableSpace
  exact f.measurable

/-- Extended-real Lebesgue integral $\int_X f\, d\mu = \int_X^+ f^+\, d\mu - \int_X^+ f^-\, d\mu$
on `X →ₘ[μ] EReal`. -/
@[expose] def erealIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X →ₘ[μ] EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Defining identity for `erealIntegral`. -/
theorem erealIntegral_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X →ₘ[μ] EReal) :
    erealIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl

/-- `erealIntegral` respects almost-everywhere equality. -/
theorem erealIntegral_congr_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X →ₘ[μ] EReal} (h : (f : X → EReal) =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g := by
  rw [erealIntegral_def, erealIntegral_def]
  congr 2
  · exact lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])
  · exact lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- For a nonnegative `f : X →ₘ[μ] EReal`, `erealIntegral μ f` reduces to the lower Lebesgue
integral `((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal)`. -/
theorem erealIntegral_of_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X →ₘ[μ] EReal} (hf : 0 ≤ f) :
    erealIntegral μ f = ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have hneg : (fun x ↦ (-f x).toENNReal) =ᵐ[μ] fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [AEEqFun.coeFn_le.mpr hf,
      (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] EReal) : X → EReal) =ᵐ[μ] 0)] with x hfx h0
    rw [h0, Pi.zero_apply] at hfx
    have hneg0 : (-f x : EReal) ≤ 0 := by simpa using EReal.neg_le_neg_iff.mpr hfx
    exact EReal.toENNReal_of_nonpos hneg0
  rw [erealIntegral_def, lintegral_congr_ae hneg, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]

/-- On any `Lp ℝ 1 μ` element embedded via `toERealAEEqFun`, `erealIntegral` coincides with the
Bochner integral `∫ x, g x ∂μ`. -/
theorem erealIntegral_toERealAEEqFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : Lp ℝ 1 μ) :
    erealIntegral μ (toERealAEEqFun μ g) = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  have hpos : (fun x ↦ ((toERealAEEqFun μ g : X → EReal) x).toENNReal) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (g x) := by
    filter_upwards [coeFn_toERealAEEqFun μ g] with x hx
    rw [hx]; rfl
  have hneg : (fun x ↦ (-((toERealAEEqFun μ g : X → EReal) x)).toENNReal) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (-g x) := by
    filter_upwards [coeFn_toERealAEEqFun μ g] with x hx
    rw [hx, ← EReal.coe_neg]; rfl
  have hint : Integrable g μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have hhas : HasFiniteIntegral g μ := hint.2
  have hp_fin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ⊤ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt hhas
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hn_fin : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ⊤ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt hhas
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  rw [erealIntegral_def, lintegral_congr_ae hpos, lintegral_congr_ae hneg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    EReal.coe_sub, EReal.coe_ennreal_toReal hp_fin.ne, EReal.coe_ennreal_toReal hn_fin.ne]

private lemma lintegral_neg_toENNReal_lt_top_of_le_lp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g₀ : Lp ℝ 1 μ} {f : X →ₘ[μ] EReal}
    (hg₀ : toERealAEEqFun μ g₀ ≤ f) :
    (∫⁻ x, (-f x).toENNReal ∂μ) < ⊤ := by
  have hint : Integrable g₀ μ := memLp_one_iff_integrable.mp (Lp.memLp g₀)
  have hhas : HasFiniteIntegral g₀ μ := hint.2
  have hle : (fun x ↦ (-f x).toENNReal) ≤ᵐ[μ] fun x ↦ ENNReal.ofReal (-g₀ x) := by
    filter_upwards [AEEqFun.coeFn_le.mpr hg₀, coeFn_toERealAEEqFun μ g₀] with x hle hg
    have hneg_le : -f x ≤ -((g₀ x : ℝ) : EReal) := EReal.neg_le_neg_iff.mpr (hg ▸ hle)
    rw [← EReal.coe_neg] at hneg_le
    exact (EReal.toENNReal_le_toENNReal hneg_le).trans_eq rfl
  refine (lintegral_mono_ae hle).trans_lt ?_
  refine (lintegral_mono fun x ↦ ?_).trans_lt hhas
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (neg_le_abs _)

/-- Monotonicity of `erealIntegral` when `f₁` is bounded below by an `Lp ℝ 1 μ` function. -/
theorem erealIntegral_mono_of_le_lp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g₀ : Lp ℝ 1 μ} {f₁ f₂ : X →ₘ[μ] EReal}
    (hg₀ : toERealAEEqFun μ g₀ ≤ f₁) (hle : f₁ ≤ f₂) :
    erealIntegral μ f₁ ≤ erealIntegral μ f₂ := by
  have hn1_fin : (∫⁻ x, (-f₁ x).toENNReal ∂μ) < ⊤ :=
    lintegral_neg_toENNReal_lt_top_of_le_lp μ hg₀
  have hn2_fin : (∫⁻ x, (-f₂ x).toENNReal ∂μ) < ⊤ :=
    lintegral_neg_toENNReal_lt_top_of_le_lp μ (hg₀.trans hle)
  have hp_mono : ((∫⁻ x, (f₁ x).toENNReal ∂μ : ℝ≥0∞) : EReal) ≤
      ((∫⁻ x, (f₂ x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    exact lintegral_mono_ae ((AEEqFun.coeFn_le.mpr hle).mono fun x hx ↦
      EReal.toENNReal_le_toENNReal hx)
  have hn_mono : (∫⁻ x, (-f₂ x).toENNReal ∂μ) ≤ (∫⁻ x, (-f₁ x).toENNReal ∂μ) :=
    lintegral_mono_ae ((AEEqFun.coeFn_le.mpr hle).mono fun x hx ↦
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx))
  rw [erealIntegral_def, erealIntegral_def,
    ← EReal.coe_ennreal_toReal hn1_fin.ne, ← EReal.coe_ennreal_toReal hn2_fin.ne]
  change ((∫⁻ x, (f₁ x).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      -((∫⁻ x, (-f₁ x).toENNReal ∂μ).toReal : EReal) ≤
    ((∫⁻ x, (f₂ x).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      -((∫⁻ x, (-f₂ x).toENNReal ∂μ).toReal : EReal)
  exact add_le_add hp_mono (EReal.neg_le_neg_iff.mpr
    (EReal.coe_le_coe_iff.mpr (ENNReal.toReal_mono hn1_fin.ne hn_mono)))

private lemma ofReal_eq_ofReal_max (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
  rcases le_total 0 r with hr | hr <;> simp [hr]

private lemma pointwise_ennreal_shift {z : EReal} {c : ℝ} (hc : (c : EReal) ≤ z) :
    z.toENNReal + ENNReal.ofReal (-c) =
      (z - (c : EReal)).toENNReal + (-z).toENNReal + ENNReal.ofReal c := by
  cases z with
  | bot => exact absurd hc (not_le_of_gt (EReal.bot_lt_coe c))
  | top =>
    have hsub : (⊤ : EReal) - (c : EReal) = ⊤ := rfl
    rw [hsub]
    simp
  | coe r =>
    have hcr : c ≤ r := EReal.coe_le_coe_iff.mp hc
    rw [← EReal.coe_sub, ← EReal.coe_neg]
    have hto : ∀ y : ℝ, ((y : ℝ) : EReal).toENNReal = ENNReal.ofReal y := fun _ ↦ rfl
    rw [hto r, hto (r - c), hto (-r)]
    have h1 : ENNReal.ofReal r + ENNReal.ofReal (-c) =
        ENNReal.ofReal (max r 0 + max (-c) 0) := by
      rw [ofReal_eq_ofReal_max r, ofReal_eq_ofReal_max (-c),
        ENNReal.ofReal_add (p := max r 0) (q := max (-c) 0)
          (le_max_right _ _) (le_max_right _ _)]
    have h2 : ENNReal.ofReal (r - c) + ENNReal.ofReal (-r) + ENNReal.ofReal c =
        ENNReal.ofReal ((r - c) + max (-r) 0 + max c 0) := by
      rw [ofReal_eq_ofReal_max (-r), ofReal_eq_ofReal_max c,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hcr) (le_max_right _ _),
        ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hcr) (le_max_right _ _))
          (le_max_right _ _)]
    rw [h1, h2]
    congr 1
    rcases le_total 0 r with hr | hr <;> rcases le_total 0 c with hc0 | hc0 <;>
      simp [hr, hc0, neg_nonneg.mpr, neg_nonpos.mpr] <;> linarith

private lemma measurable_ereal_toENNReal : Measurable EReal.toENNReal :=
  Monotone.measurable fun _ _ h ↦ EReal.toENNReal_le_toENNReal h

private lemma measurable_ereal_toReal : Measurable EReal.toReal := by
  refine measurable_of_Ioi fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have hpre : EReal.toReal ⁻¹' Set.Ioi r = Set.Ioo (r : EReal) ⊤ := by
      ext z
      cases z with
      | bot => simp [hr]
      | top => simp [hr]
      | coe x => simp
    rw [hpre]
    exact isOpen_Ioo.measurableSet
  · push Not at hr
    have hpre : EReal.toReal ⁻¹' Set.Ioi r =
        Set.Ioo (r : EReal) ⊤ ∪ ({(⊥ : EReal), (⊤ : EReal)} : Set EReal) := by
      ext z
      cases z with
      | bot => simp [hr]
      | top => simp [hr]
      | coe x => simp
    rw [hpre]
    exact isOpen_Ioo.measurableSet.union
      ((measurableSet_singleton _).union (measurableSet_singleton _))

private lemma erealIntegral_eq_lintegral_sub_add_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g₀ : Lp ℝ 1 μ} {w : X →ₘ[μ] EReal}
    (hg₀ : toERealAEEqFun μ g₀ ≤ w) :
    erealIntegral μ w =
      ((∫⁻ x, (w x - ((g₀ x : ℝ) : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) +
        ((∫ x, g₀ x ∂μ : ℝ) : EReal) := by
  have hint : Integrable g₀ μ := memLp_one_iff_integrable.mp (Lp.memLp g₀)
  have hhas : HasFiniteIntegral g₀ μ := hint.2
  have hp_fin : (∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ) < ⊤ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt hhas
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hn_fin : (∫⁻ x, ENNReal.ofReal (-g₀ x) ∂μ) < ⊤ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt hhas
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hw_neg_fin : (∫⁻ x, (-w x).toENNReal ∂μ) < ⊤ :=
    lintegral_neg_toENNReal_lt_top_of_le_lp μ hg₀
  have hae_id : (fun x ↦ (w x).toENNReal + ENNReal.ofReal (-g₀ x)) =ᵐ[μ]
      fun x ↦ (w x - ((g₀ x : ℝ) : EReal)).toENNReal + (-w x).toENNReal +
        ENNReal.ofReal (g₀ x) := by
    filter_upwards [AEEqFun.coeFn_le.mpr hg₀, coeFn_toERealAEEqFun μ g₀] with x hle hg
    exact pointwise_ennreal_shift (hg ▸ hle)
  have hmeas_w : Measurable (w : X → EReal) := measurable_coeFn_ereal' w
  have hmeas_w_pos : Measurable (fun x ↦ (w x).toENNReal) :=
    measurable_ereal_toENNReal.comp hmeas_w
  have hmeas_w_neg : Measurable (fun x ↦ (-w x).toENNReal) :=
    measurable_ereal_toENNReal.comp hmeas_w.neg
  have hlint_eq : (∫⁻ x, (w x).toENNReal ∂μ) + (∫⁻ x, ENNReal.ofReal (-g₀ x) ∂μ) =
      (∫⁻ x, (w x - ((g₀ x : ℝ) : EReal)).toENNReal ∂μ) + (∫⁻ x, (-w x).toENNReal ∂μ) +
        (∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ) := by
    rw [← lintegral_add_left hmeas_w_pos,
      lintegral_congr_ae hae_id,
      lintegral_add_right _ (Lp.stronglyMeasurable g₀).measurable.ennreal_ofReal,
      lintegral_add_right _ hmeas_w_neg]
  have hereal_eq : ((∫⁻ x, (w x).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      ((∫⁻ x, ENNReal.ofReal (-g₀ x) ∂μ : ℝ≥0∞) : EReal) =
      ((∫⁻ x, (w x - ((g₀ x : ℝ) : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) +
        ((∫⁻ x, (-w x).toENNReal ∂μ : ℝ≥0∞) : EReal) +
        ((∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ : ℝ≥0∞) : EReal) := by
    simpa only [EReal.coe_ennreal_add] using congrArg (fun u : ℝ≥0∞ ↦ (u : EReal)) hlint_eq
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub]
  rw [← EReal.coe_ennreal_toReal hn_fin.ne, ← EReal.coe_ennreal_toReal hp_fin.ne,
    ← EReal.coe_ennreal_toReal hw_neg_fin.ne] at hereal_eq
  rw [← EReal.coe_ennreal_toReal hw_neg_fin.ne]
  set A : EReal := ((∫⁻ x, (w x).toENNReal ∂μ : ℝ≥0∞) : EReal)
  set D : EReal := ((∫⁻ x, (w x - ((g₀ x : ℝ) : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal)
  set p : ℝ := (∫⁻ x, ENNReal.ofReal (g₀ x) ∂μ).toReal
  set q : ℝ := (∫⁻ x, ENNReal.ofReal (-g₀ x) ∂μ).toReal
  set r : ℝ := (∫⁻ x, (-w x).toENNReal ∂μ).toReal
  have h1 : A = D + (r : EReal) + (p : EReal) - (q : EReal) := by
    rw [← hereal_eq, add_sub_assoc, ← EReal.coe_sub q q, sub_self, EReal.coe_zero, add_zero]
  rw [h1]
  rw [sub_eq_add_neg, sub_eq_add_neg (D + (r : EReal) + (p : EReal)),
    add_assoc (D + (r : EReal) + (p : EReal)),
    add_comm (-((q : ℝ) : EReal)) (-((r : ℝ) : EReal)),
    ← add_assoc (D + (r : EReal) + (p : EReal)),
    add_assoc D (r : EReal), add_comm (r : EReal), ← add_assoc D,
    add_assoc (D + (p : EReal)), ← EReal.coe_neg r, ← EReal.coe_add r (-r),
    add_neg_eq_zero.mpr rfl, EReal.coe_zero, add_zero, sub_eq_add_neg, add_assoc D]

private lemma integral_eq_norm_of_nonneg_lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : Lp ℝ 1 μ} (hu : 0 ≤ u) :
    ∫ x, u x ∂μ = ‖u‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_le 0 u).mpr hu, Lp.coeFn_zero ℝ 1 _] with x hx h0
  rw [h0, Pi.zero_apply] at hx
  exact (Real.norm_of_nonneg hx).symm

/-- Every stochastic operator `U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂` preserves the Bochner integral of
all integrable functions in `Lp ℝ 1 μ₁`. -/
theorem integral_apply_eq_integral_of_isStochasticOperator
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂)
    {U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂} (hU : IsStochasticOperator U) (g : Lp ℝ 1 μ₁) :
    ∫ x, U g x ∂μ₂ = ∫ x, g x ∂μ₁ := by
  have hint_pos : ∀ h : Lp ℝ 1 μ₁, 0 ≤ h → ∫ x, U h x ∂μ₂ = ∫ x, h x ∂μ₁ := fun h hh ↦ by
    rw [integral_eq_norm_of_nonneg_lp (hU.apply_nonneg hh), integral_eq_norm_of_nonneg_lp hh,
      hU.norm_apply_of_nonneg hh]
  have hdecomp : g = g⁺ - g⁻ := riesz_eq_posPart_sub_negPart g
  have hUdecomp : U g = U g⁺ - U g⁻ := by conv_lhs => rw [hdecomp, map_sub]
  have h1 : ∫ x, U g x ∂μ₂ = ∫ x, U g⁺ x ∂μ₂ - ∫ x, U g⁻ x ∂μ₂ := by
    rw [hUdecomp]
    refine (integral_congr_ae (Lp.coeFn_sub (U g⁺) (U g⁻))).trans ?_
    exact integral_sub (memLp_one_iff_integrable.mp (Lp.memLp (U g⁺)))
      (memLp_one_iff_integrable.mp (Lp.memLp (U g⁻)))
  have h2 : ∫ x, g x ∂μ₁ = ∫ x, g⁺ x ∂μ₁ - ∫ x, g⁻ x ∂μ₁ := by
    conv_lhs => rw [hdecomp]
    refine (integral_congr_ae (Lp.coeFn_sub g⁺ g⁻)).trans ?_
    exact integral_sub (memLp_one_iff_integrable.mp (Lp.memLp g⁺))
      (memLp_one_iff_integrable.mp (Lp.memLp g⁻))
  rw [h1, h2, hint_pos g⁺ (posPart_nonneg g), hint_pos g⁻ (negPart_nonneg g)]

private lemma measurable_finset_sup_ennreal {X : Type*} [MeasurableSpace X]
    (s : Finset ℕ) (f : ℕ → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s' ha ih =>
    have hfun : (fun x ↦ (insert a s').sup fun i ↦ f i x) =
        fun x ↦ f a x ⊔ s'.sup fun i ↦ f i x := by
      ext x; exact Finset.sup_insert
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s')).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma toENNReal_le_of_le_coe_ereal {z : EReal} {c : ℝ≥0∞} (h : z ≤ (c : EReal)) :
    z.toENNReal ≤ c := by
  cases z with
  | bot => simp
  | top =>
    have htop : c = ⊤ := EReal.coe_ennreal_eq_top_iff.mp (top_le_iff.mp h)
    simp [htop]
  | coe r =>
    have hto : ((r : ℝ) : EReal).toENNReal = ENNReal.ofReal r := rfl
    rw [hto, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact max_le h (EReal.coe_ennreal_nonneg c)

/-- **Stochastic operator integral bound on extended-$L^0$**: if `U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂`
is a stochastic operator (`[SigmaFinite μ₂]`) and `h : X₁ →ₘ[μ₁] EReal` is
bounded below by an `Lp ℝ 1 μ₁` element, then `∫ Ũ h dμ₂ ≤ ∫ h dμ₁`. -/
theorem extPosOp_erealIntegral_le
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂} (hU : IsStochasticOperator U)
    {g₀ : Lp ℝ 1 μ₁} {h : X₁ →ₘ[μ₁] EReal} (hg₀ : toERealAEEqFun μ₁ g₀ ≤ h) :
    erealIntegral μ₂ (extPosOp μ₁ μ₂ U h) ≤ erealIntegral μ₁ h := by
  obtain ⟨k, hk_mono, hg₀_le, hk_le_h, hext_ae⟩ :=
    exists_monotone_seq_le_ae_eq_extPosOp μ₁ μ₂ hU.1 hg₀
  let fPos : ℕ → X₂ → ℝ≥0∞ := fun n x ↦
    Finset.sup (Finset.range (n + 1)) fun i ↦ ENNReal.ofReal ((U (k i) - U g₀) x)
  have hfPos_meas : ∀ n, Measurable (fPos n) := fun n ↦
    measurable_finset_sup_ennreal _ _ fun i _ ↦
      (Lp.stronglyMeasurable (U (k i) - U g₀)).measurable.ennreal_ofReal
  have hfPos_mono : Monotone fPos := fun m n hmn _ ↦
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hfPos_ae : ∀ n, fPos n =ᵐ[μ₂] fun x ↦ ENNReal.ofReal ((U (k n) - U g₀) x) := fun n ↦ by
    have hall : ∀ i ∈ Finset.range (n + 1),
        (fun x ↦ ENNReal.ofReal ((U (k i) - U g₀) x)) ≤ᵐ[μ₂]
          fun x ↦ ENNReal.ofReal ((U (k n) - U g₀) x) := fun i hi ↦ by
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hle_lp : U (k i) - U g₀ ≤ U (k n) - U g₀ :=
        sub_le_sub_right (hU.monotone (hk_mono hin)) _
      filter_upwards [(Lp.coeFn_le _ _).mpr hle_lp] with x hx
      exact ENNReal.ofReal_le_ofReal hx
    filter_upwards [(eventually_all_finset _).mpr hall] with x hx
    refine le_antisymm (Finset.sup_le fun i hi ↦ hx i hi) ?_
    exact Finset.le_sup (f := fun i ↦ ENNReal.ofReal ((U (k i) - U g₀) x))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hsup_ae : (fun x ↦ ⨆ n, fPos n x) =ᵐ[μ₂]
      fun x ↦ ((extPosOp μ₁ μ₂ U h x) - ((U g₀ x : ℝ) : EReal)).toENNReal := by
    filter_upwards [hext_ae, ae_all_iff.mpr hfPos_ae,
      ae_all_iff.mpr fun n ↦ Lp.coeFn_sub (U (k n)) (U g₀),
      ae_all_iff.mpr fun n ↦ (Lp.coeFn_le (U g₀) (U (k n))).mpr (hU.monotone (hg₀_le n))] with
      x hext hfn hsub hle_ug
    have h1 : (⨆ n, fPos n x) = ⨆ n, ENNReal.ofReal ((U (k n) - U g₀) x) :=
      iSup_congr fun n ↦ hfn n
    rw [h1, hext]
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · have hval_n : ENNReal.ofReal ((U (k n) - U g₀) x) =
          (((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k n)) x : ℝ) : EReal) -
            ((U g₀ x : ℝ) : EReal)).toENNReal := by
        rw [hsub n, Pi.sub_apply, ← EReal.coe_sub]
        rfl
      rw [hval_n]
      refine EReal.toENNReal_le_toENNReal ?_
      change ((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k n)) x : ℝ) : EReal) +
          -((U g₀ x : ℝ) : EReal) ≤
        (⨆ m, ((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k m)) x : ℝ) : EReal)) +
          -((U g₀ x : ℝ) : EReal)
      exact add_le_add_left
        (le_iSup (fun m ↦ ((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k m)) x : ℝ) : EReal)) n) _
    · refine toENNReal_le_of_le_coe_ereal ?_
      rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
      refine iSup_le fun n ↦ ?_
      have hdiff_nonneg : 0 ≤ (U (k n) - U g₀) x := by
        rw [hsub n, Pi.sub_apply]; exact sub_nonneg.mpr (hle_ug n)
      have hcoe_enn : ((ENNReal.ofReal ((U (k n) - U g₀) x) : ℝ≥0∞) : EReal) =
          (((U (k n) - U g₀) x : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hdiff_nonneg]
      have hle_n : ((KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U (k n)) x : ℝ) : EReal) -
          ((U g₀ x : ℝ) : EReal) ≤
          ((⨆ m, ENNReal.ofReal ((U (k m) - U g₀) x) : ℝ≥0∞) : EReal) := by
        change (((U (k n) x : ℝ) : EReal) - ((U g₀ x : ℝ) : EReal)) ≤ _
        rw [← EReal.coe_sub, ← Pi.sub_apply (U (k n)) (U g₀), ← hsub n, ← hcoe_enn,
          EReal.coe_ennreal_le_coe_ennreal_iff]
        exact le_iSup (fun m ↦ ENNReal.ofReal ((U (k m) - U g₀) x)) n
      exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).mp hle_n
  have hUg₀_le : toERealAEEqFun μ₂ (U g₀) ≤ extPosOp μ₁ μ₂ U h :=
    (toERealAEEqFun_le_toERealAEEqFun.mpr (hU.monotone (hg₀_le 0))).trans
      (le_extPosOp (hk_le_h 0))
  rw [erealIntegral_eq_lintegral_sub_add_integral μ₂ hUg₀_le,
    erealIntegral_eq_lintegral_sub_add_integral μ₁ hg₀,
    integral_apply_eq_integral_of_isStochasticOperator μ₁ μ₂ hU g₀]
  refine add_le_add_left ?_ _
  rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hfPos_meas hfPos_mono,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun n ↦ ?_
  have hdiff_nonneg : 0 ≤ U (k n) - U g₀ := sub_nonneg.mpr (hU.monotone (hg₀_le n))
  have hk_diff_nonneg : 0 ≤ k n - g₀ := sub_nonneg.mpr (hg₀_le n)
  have hlint_n : (∫⁻ x, fPos n x ∂μ₂) = ENNReal.ofReal (∫ x, (U (k n) - U g₀) x ∂μ₂) := by
    have hae_nn : ∀ᵐ x ∂μ₂, (0 : ℝ) ≤ (U (k n) - U g₀) x := by
      filter_upwards [(Lp.coeFn_le 0 (U (k n) - U g₀)).mpr hdiff_nonneg,
        Lp.coeFn_zero ℝ 1 μ₂] with x hx h0
      rw [h0, Pi.zero_apply] at hx; exact hx
    rw [lintegral_congr_ae (hfPos_ae n),
      ← ofReal_integral_eq_lintegral_ofReal
        (memLp_one_iff_integrable.mp (Lp.memLp (U (k n) - U g₀))) hae_nn]
  have hint_eq : ∫ x, (U (k n) - U g₀) x ∂μ₂ = ∫ x, (k n - g₀) x ∂μ₁ := by
    rw [← map_sub, integral_apply_eq_integral_of_isStochasticOperator μ₁ μ₂ hU (k n - g₀)]
  rw [hlint_n, hint_eq]
  have hae_hk_nn : ∀ᵐ x ∂μ₁, (0 : ℝ) ≤ (k n - g₀) x := by
    filter_upwards [(Lp.coeFn_le 0 (k n - g₀)).mpr hk_diff_nonneg,
      Lp.coeFn_zero ℝ 1 μ₁] with x hx h0
    rw [h0, Pi.zero_apply] at hx; exact hx
  have h1 : erealIntegral μ₁ (toERealAEEqFun μ₁ (k n)) =
      ((∫ x, (k n - g₀) x ∂μ₁ : ℝ) : EReal) + ((∫ x, g₀ x ∂μ₁ : ℝ) : EReal) := by
    rw [erealIntegral_toERealAEEqFun]
    have hsub_int : ∫ x, (k n - g₀) x ∂μ₁ = ∫ x, k n x ∂μ₁ - ∫ x, g₀ x ∂μ₁ := by
      refine (integral_congr_ae (Lp.coeFn_sub (k n) g₀)).trans ?_
      exact integral_sub (memLp_one_iff_integrable.mp (Lp.memLp (k n)))
        (memLp_one_iff_integrable.mp (Lp.memLp g₀))
    rw [hsub_int, ← EReal.coe_add, sub_add_cancel]
  have h2 : erealIntegral μ₁ (toERealAEEqFun μ₁ (k n)) ≤ erealIntegral μ₁ h :=
    erealIntegral_mono_of_le_lp μ₁
      (toERealAEEqFun_le_toERealAEEqFun.mpr (hg₀_le n)) (hk_le_h n)
  rw [h1, erealIntegral_eq_lintegral_sub_add_integral μ₁ hg₀] at h2
  have hcoe_enn : ((ENNReal.ofReal (∫ x, (k n - g₀) x ∂μ₁) : ℝ≥0∞) : EReal) =
      ((∫ x, (k n - g₀) x ∂μ₁ : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hae_hk_nn)]
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hcoe_enn]
  cases hR : ((∫⁻ x, (h x - ((g₀ x : ℝ) : EReal)).toENNReal ∂μ₁ : ℝ≥0∞) : EReal) with
  | bot => exact absurd hR (EReal.coe_ennreal_ne_bot _)
  | top => exact le_top
  | coe y =>
    rw [hR, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    rw [EReal.coe_le_coe_iff]
    linarith

end ExtendedIntegral

/-! ### Csiszár's Relative Entropy Inequality and Discrete Semigroup GRE -/

section CsiszarAndDiscreteGRE

/-- Generalized relative entropy $H_\eta(f \mid g) = \int \phi_\eta(f, g)\, d\mu$ in `EReal` for
an extended-real convex function `η : ℝ → EReal` on `[0, ∞)` and `f, g : Lp ℝ 1 μ`. -/
@[expose] def relativeEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) (f g : Lp ℝ 1 μ) : EReal :=
  erealIntegral μ (aePerspectivePhiEReal μ η hη
    (KoetheFunctionSpace.toAEEqFun (μ := μ) f) (KoetheFunctionSpace.toAEEqFun (μ := μ) g))

/-- Defining identity for `relativeEntropy`. -/
theorem relativeEntropy_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) (f g : Lp ℝ 1 μ) :
    relativeEntropy μ η hη f g =
      erealIntegral μ (aePerspectivePhiEReal μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) := rfl

/-- Generalized relative entropy $H_\eta(f \mid g) = \int \phi_\eta(f, g)\, d\mu$ in `EReal` for
a real convex function `η : ℝ → ℝ` on `[0, ∞)` and `f, g : Lp ℝ 1 μ`. -/
@[expose] def relativeEntropyReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → ℝ) (hη : ConvexOn ℝ (Set.Ici 0) η) (f g : Lp ℝ 1 μ) : EReal :=
  relativeEntropy μ (fun x ↦ (η x : EReal)) (ConvexOn.isConvexERealOnIciZero hη) f g

/-- Defining identity for `relativeEntropyReal`. -/
theorem relativeEntropyReal_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → ℝ) (hη : ConvexOn ℝ (Set.Ici 0) η) (f g : Lp ℝ 1 μ) :
    relativeEntropyReal μ η hη f g =
      relativeEntropy μ (fun x ↦ (η x : EReal)) (ConvexOn.isConvexERealOnIciZero hη) f g := rfl

/-- When `0 ≤ f`, `0 < g` almost everywhere, and `x ↦ g x * H (f x / g x)` is Bochner
integrable, `relativeEntropyReal μ H hH f g` coincides with the coerced Bochner integral
`((∫ x, g x * H (f x / g x) ∂μ : ℝ) : EReal)`. -/
theorem relativeEntropyReal_eq_integral_mul_div {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : ∀ᵐ x ∂μ, 0 < g x)
    (hint : Integrable (fun x ↦ g x * H (f x / g x)) μ) :
    relativeEntropyReal μ H hH f g = ((∫ x, g x * H (f x / g x) ∂μ : ℝ) : EReal) := by
  have hmem : MemLp (fun x ↦ g x * H (f x / g x)) 1 μ := memLp_one_iff_integrable.mpr hint
  let h : Lp ℝ 1 μ := hmem.toLp (fun x ↦ g x * H (f x / g x))
  have hae_eq : aePerspectivePhi μ H hH
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g) =
      toERealAEEqFun μ h := by
    refine AEEqFun.ext ?_
    have hphi_ae := coeFn_aePerspectivePhi_eq_mul_div μ H hH
      (f := KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      (g := KoetheFunctionSpace.toAEEqFun (μ := μ) g)
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf) hg
    filter_upwards [hphi_ae, coeFn_toERealAEEqFun μ h, hmem.coeFn_toLp] with x hphi hto hlp
    rw [hphi, hto]
    change ((g x * H (f x / g x) : ℝ) : EReal) = ((h x : ℝ) : EReal)
    rw [hlp]
  rw [relativeEntropyReal_def, relativeEntropy_def, ← aePerspectivePhi_def μ H hH, hae_eq,
    erealIntegral_toERealAEEqFun]
  exact congrArg (fun r : ℝ ↦ (r : EReal)) (integral_congr_ae hmem.coeFn_toLp)

private lemma affine_le_aePerspectivePhiEReal_lp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {a b : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → ((a * s + b : ℝ) : EReal) ≤ η s)
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    toERealAEEqFun μ (a • f + b • g) ≤
      aePerspectivePhiEReal μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f) (KoetheFunctionSpace.toAEEqFun (μ := μ) g) := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_toERealAEEqFun μ (a • f + b • g),
    AEEqFun.coeFn_add (a • KoetheFunctionSpace.toAEEqFun (μ := μ) f)
      (b • KoetheFunctionSpace.toAEEqFun (μ := μ) g),
    AEEqFun.coeFn_smul a (KoetheFunctionSpace.toAEEqFun (μ := μ) f),
    AEEqFun.coeFn_smul b (KoetheFunctionSpace.toAEEqFun (μ := μ) g),
    coeFn_aePerspectivePhiEReal_of_nonneg μ η hη
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf)
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg),
    ae_nonneg_toAEEqFun μ hf, ae_nonneg_toAEEqFun μ hg] with ω hlin hadd hsm1 hsm2 hphi hfω hgω
  rw [hlin, map_add, map_smul, map_smul, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hphi]
  exact affine_le_perspectivePhiEReal hη hab hfω hgω

/-- **Csiszár's relative entropy inequality for stochastic operators**
(Corollary 2.2): for any stochastic operator
`U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂` (`[SigmaFinite μ₂]`), any extended-real convex
function `η : ℝ → EReal` on `[0, ∞)`, and any `0 ≤ f, g` in `Lp ℝ 1 μ₁`,
`H_{η, 2}(U f | U g) ≤ H_{η, 1}(f | g)`. -/
theorem csiszar_relativeEntropy_le
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂} (hU : IsStochasticOperator U)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f g : Lp ℝ 1 μ₁} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    relativeEntropy μ₂ η hη (U f) (U g) ≤ relativeEntropy μ₁ η hη f g := by
  have ⟨_, _⟩ := lp_isFunctionKBSpace μ₁ (p := 1) (by norm_num)
  obtain ⟨a₀, b₀, hab₀⟩ := hη.exists_affine_le
  have hg₀_le : toERealAEEqFun μ₁ (a₀ • f + b₀ • g) ≤
      aePerspectivePhiEReal μ₁ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f) (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) :=
    affine_le_aePerspectivePhiEReal_lp μ₁ hη hab₀ hf hg
  have hUg₀_le : toERealAEEqFun μ₂ (a₀ • U f + b₀ • U g) ≤
      aePerspectivePhiEReal μ₂ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g)) :=
    affine_le_aePerspectivePhiEReal_lp μ₂ hη hab₀ (hU.apply_nonneg hf) (hU.apply_nonneg hg)
  have hlr := loskot_rudnicki_inequality_ereal μ₁ μ₂ hU.1 hη hf hg
  exact (erealIntegral_mono_of_le_lp μ₂ hUg₀_le hlr).trans
    (extPosOp_erealIntegral_le μ₁ μ₂ hU hg₀_le)

/-- Real-valued convex specialization of `csiszar_relativeEntropy_le`. -/
theorem csiszar_relativeEntropyReal_le
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂} (hU : IsStochasticOperator U)
    {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : Lp ℝ 1 μ₁} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    relativeEntropyReal μ₂ η hη (U f) (U g) ≤ relativeEntropyReal μ₁ η hη f g :=
  csiszar_relativeEntropy_le μ₁ μ₂ hU (ConvexOn.isConvexERealOnIciZero hη) hf hg

/-- Endomorphism specialization of `csiszar_relativeEntropy_le` for a stochastic operator
`U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` (`[SigmaFinite μ]`). -/
theorem csiszar_relativeEntropy_endo_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} (hU : IsStochasticOperator U)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    relativeEntropy μ η hη (U f) (U g) ≤ relativeEntropy μ η hη f g :=
  csiszar_relativeEntropy_le μ μ hU hη hf hg

/-- Real-valued convex endomorphism specialization of `csiszar_relativeEntropy_le`. -/
theorem csiszar_relativeEntropyReal_endo_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} (hU : IsStochasticOperator U)
    {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    relativeEntropyReal μ η hη (U f) (U g) ≤ relativeEntropyReal μ η hη f g :=
  csiszar_relativeEntropyReal_le μ μ hU hη hf hg

/-- Order-ideal domination in `Lp ℝ 1` for bounded-below convex functions (Section 3.2, lines
258–262): if `η : ℝ → EReal` satisfies `IsConvexERealOnIciZero η` and `∀ s ≥ 0, 0 ≤ η s + C`,
and `aePerspectivePhiEReal μ₁ η hη f g` is dominated by `toERealAEEqFun μ₁ h₀` for some
`h₀ : Lp ℝ 1 μ₁`, then `x ↦ (perspectivePhiEReal η (U f x) (U g x)).toReal` is Bochner
integrable on `(X₂, μ₂)`,
`∫ x, (perspectivePhiEReal η (U f x) (U g x)).toReal ∂μ₂ ≤ ∫ x, U h₀ x ∂μ₂`, and
`perspectivePhiEReal η (U f x) (U g x)` is finite (`≠ ⊥` and `≠ ⊤`) `μ₂`-almost
everywhere. -/
theorem integrable_perspectivePhi_of_bddBelow_of_le_lp
    {X₁ : Type*} [MeasurableSpace X₁] (μ₁ : Measure X₁)
    {X₂ : Type*} [MeasurableSpace X₂] (μ₂ : Measure X₂) [SigmaFinite μ₂]
    {U : Lp ℝ 1 μ₁ →L[ℝ] Lp ℝ 1 μ₂} (hU : ∀ x : Lp ℝ 1 μ₁, 0 ≤ x → 0 ≤ U x)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s + (C : EReal))
    {f g h₀ : Lp ℝ 1 μ₁} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hh₀ : aePerspectivePhiEReal μ₁ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ₁) f) (KoetheFunctionSpace.toAEEqFun (μ := μ₁) g) ≤
      toERealAEEqFun μ₁ h₀) :
    Integrable (fun x ↦ (perspectivePhiEReal η (U f x) (U g x)).toReal) μ₂ ∧
      ∫ x, (perspectivePhiEReal η (U f x) (U g x)).toReal ∂μ₂ ≤ ∫ x, U h₀ x ∂μ₂ ∧
      ∀ᵐ x ∂μ₂, perspectivePhiEReal η (U f x) (U g x) ≠ ⊥ ∧
        perspectivePhiEReal η (U f x) (U g x) ≠ ⊤ := by
  have ⟨_, _⟩ := lp_isFunctionKBSpace μ₁ (p := 1) (by norm_num)
  have hab : ∀ s : ℝ, 0 ≤ s → ((0 * s + (-C) : ℝ) : EReal) ≤ η s := fun s hs ↦ by
    cases hηs : η s with
    | bot => exact absurd hηs (hη.ne_bot hs)
    | top => exact le_top
    | coe r =>
      have h1 := hC s hs
      rw [hηs, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
      rw [zero_mul, zero_add, EReal.coe_le_coe_iff]
      linarith
  have hlr : aePerspectivePhiEReal μ₂ η hη
      (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U f))
      (KoetheFunctionSpace.toAEEqFun (μ := μ₂) (U g)) ≤
      toERealAEEqFun μ₂ (U h₀) :=
    (loskot_rudnicki_inequality_ereal μ₁ μ₂ hU hη hf hg).trans
      ((extPosOp_mono U hh₀).trans_eq (extPosOp_toERealAEEqFun μ₁ μ₂ hU h₀))
  have hae_all : ∀ᵐ x ∂μ₂,
      (-(C * U g x) ≤ (perspectivePhiEReal η (U f x) (U g x)).toReal ∧
        (perspectivePhiEReal η (U f x) (U g x)).toReal ≤ U h₀ x) ∧
      (perspectivePhiEReal η (U f x) (U g x) ≠ ⊥ ∧
        perspectivePhiEReal η (U f x) (U g x) ≠ ⊤) := by
    filter_upwards [AEEqFun.coeFn_le.mpr hlr, coeFn_toERealAEEqFun μ₂ (U h₀),
      coeFn_aePerspectivePhiEReal_of_nonneg μ₂ η hη
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU f hf))
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ₂)).mpr (hU g hg)),
      ae_nonneg_toAEEqFun μ₂ (hU f hf), ae_nonneg_toAEEqFun μ₂ (hU g hg)] with
      x hle hUh₀ hphi hUfx hUgx
    rw [hUh₀, hphi] at hle
    have hlow : ((-(C * U g x) : ℝ) : EReal) ≤
        perspectivePhiEReal η (U f x) (U g x) := by
      have haff := affine_le_perspectivePhiEReal hη hab hUfx hUgx
      rwa [zero_mul, zero_add, neg_mul] at haff
    have hne_bot : perspectivePhiEReal η (U f x) (U g x) ≠ ⊥ :=
      fun hbot ↦ not_lt_of_ge hlow (hbot ▸ EReal.bot_lt_coe _)
    have hne_top : perspectivePhiEReal η (U f x) (U g x) ≠ ⊤ :=
      fun htop ↦ not_lt_of_ge hle (htop ▸ EReal.coe_lt_top _)
    have hval : ((perspectivePhiEReal η (U f x) (U g x)).toReal : EReal) =
        perspectivePhiEReal η (U f x) (U g x) := EReal.coe_toReal hne_top hne_bot
    exact ⟨⟨EReal.coe_le_coe_iff.mp (hval.symm ▸ hlow),
      EReal.coe_le_coe_iff.mp (hval.symm ▸ hle)⟩, hne_bot, hne_top⟩
  have hae_bounds : ∀ᵐ x ∂μ₂,
      -(C * U g x) ≤ (perspectivePhiEReal η (U f x) (U g x)).toReal ∧
      (perspectivePhiEReal η (U f x) (U g x)).toReal ≤ U h₀ x :=
    hae_all.mono fun _ h ↦ h.1
  have haesm : AEStronglyMeasurable
      (fun x ↦ (perspectivePhiEReal η (U f x) (U g x)).toReal) μ₂ := by
    refine ((measurable_ereal_toReal.comp
      (hη.measurable_perspectivePhiEReal_max.comp
        ((Lp.stronglyMeasurable (U f)).measurable.prodMk
          (Lp.stronglyMeasurable (U g)).measurable))).aestronglyMeasurable).congr ?_
    filter_upwards [ae_nonneg_toAEEqFun μ₂ (hU f hf), ae_nonneg_toAEEqFun μ₂ (hU g hg)] with
      x hUfx hUgx
    change (perspectivePhiEReal η (max (U f x) 0) (max (U g x) 0)).toReal =
      (perspectivePhiEReal η (U f x) (U g x)).toReal
    change 0 ≤ (U f : X₂ → ℝ) x at hUfx
    change 0 ≤ (U g : X₂ → ℝ) x at hUgx
    rw [max_eq_left hUfx, max_eq_left hUgx]
  have hdom : Integrable (fun x ↦ |C * U g x| + |U h₀ x|) μ₂ :=
    ((memLp_one_iff_integrable.mp (Lp.memLp (U g))).const_mul C).norm.add
      (memLp_one_iff_integrable.mp (Lp.memLp (U h₀))).norm
  have hint : Integrable (fun x ↦ (perspectivePhiEReal η (U f x) (U g x)).toReal) μ₂ := by
    refine hdom.mono' haesm ?_
    filter_upwards [hae_bounds] with x ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, h2.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    have hneg : -(|C * U g x| + |U h₀ x|) ≤ -(C * U g x) := by
      linarith [le_abs_self (C * U g x), abs_nonneg (U h₀ x)]
    exact hneg.trans h1
  exact ⟨hint,
    integral_mono_ae hint (memLp_one_iff_integrable.mp (Lp.memLp (U h₀)))
      (hae_bounds.mono fun _ h ↦ h.2),
    hae_all.mono fun _ h ↦ h.2⟩

/-- **Discrete-time semigroup GRE monotonicity (conservative case)** (Section 3.2, line 272):
for any stochastic endomorphism `U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` (`[SigmaFinite μ]`) and any
extended-real convex function `η : ℝ → EReal` on `[0, ∞)`, the relative entropy
`n ↦ H_η(U^n f₀ | U^n g₀)` is antitone on `ℕ`. -/
theorem antitone_relativeEntropy_iterate
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} (hU : IsStochasticOperator U)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {f₀ g₀ : Lp ℝ 1 μ} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀) :
    Antitone (fun n : ℕ ↦ relativeEntropy μ η hη ((U ^ n) f₀) ((U ^ n) g₀)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [pow_succ', ContinuousLinearMap.mul_def]
    exact csiszar_relativeEntropy_endo_le μ hU hη
      ((hU.iterate n).apply_nonneg hf₀) ((hU.iterate n).apply_nonneg hg₀)

/-- **Discrete-time semigroup GRE monotonicity (non-conservative sub-stochastic case)**
(Section 3.2, line 272): if `U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` (`[SigmaFinite μ]`) is a positive
sub-stochastic endomorphism (`∀ h ≥ 0, 0 ≤ U h ∧ ∫ x, U h x ∂μ ≤ ∫ x, h x ∂μ`) and
`η : ℝ → EReal` is nonnegative (`∀ s ≥ 0, 0 ≤ η s`) and convex on `[0, ∞)`, then
`n ↦ relativeEntropy μ η hη (U^n f₀) (U^n g₀)` is antitone on `ℕ`. -/
theorem antitone_relativeEntropy_iterate_of_subStochastic
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {U : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hU_pos : ∀ h : Lp ℝ 1 μ, 0 ≤ h → 0 ≤ U h)
    (hU_mass : ∀ h : Lp ℝ 1 μ, 0 ≤ h → ∫ x, U h x ∂μ ≤ ∫ x, h x ∂μ)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    (hη_nonneg : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s)
    {f₀ g₀ : Lp ℝ 1 μ} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀) :
    Antitone (fun n : ℕ ↦ relativeEntropy μ η hη ((U ^ n) f₀) ((U ^ n) g₀)) := by
  have ⟨_, _⟩ := lp_isFunctionKBSpace μ (p := 1) (by norm_num)
  have hab : ∀ s : ℝ, 0 ≤ s → ((0 * s + 0 : ℝ) : EReal) ≤ η s := fun s hs ↦ by
    simpa only [zero_mul, add_zero, EReal.coe_zero] using hη_nonneg s hs
  have hstep : ∀ f g : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ g →
      relativeEntropy μ η hη (U f) (U g) ≤ relativeEntropy μ η hη f g := fun f g hf hg ↦ by
    have hphi_nonneg : ∀ (u v : Lp ℝ 1 μ), 0 ≤ u → 0 ≤ v →
        toERealAEEqFun μ (0 : Lp ℝ 1 μ) ≤ aePerspectivePhiEReal μ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ) u)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) v) :=
      fun u v hu hv ↦ by
        simpa only [zero_smul, add_zero] using
          affine_le_aePerspectivePhiEReal_lp μ hη hab hu hv
    have hlr := loskot_rudnicki_inequality_ereal μ μ hU_pos hη hf hg
    have hmono := erealIntegral_mono_of_le_lp μ
      (hphi_nonneg (U f) (U g) (hU_pos f hf) (hU_pos g hg))
      hlr
    refine hmono.trans ?_
    obtain ⟨k, hk_mono, hg₀_le, hk_le_h, hext_ae⟩ :=
      exists_monotone_seq_le_ae_eq_extPosOp (g₀ := (0 : Lp ℝ 1 μ)) μ μ hU_pos
        (hphi_nonneg f g hf hg)
    let fPos : ℕ → X → ℝ≥0∞ := fun n x ↦
      Finset.sup (Finset.range (n + 1)) fun i ↦ ENNReal.ofReal ((U (k i)) x)
    have hfPos_meas : ∀ n, Measurable (fPos n) := fun n ↦
      measurable_finset_sup_ennreal _ _ fun i _ ↦
        (Lp.stronglyMeasurable (U (k i))).measurable.ennreal_ofReal
    have hfPos_mono : Monotone fPos := fun m n hmn _ ↦
      Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
    have hfPos_ae : ∀ n, fPos n =ᵐ[μ] fun x ↦ ENNReal.ofReal ((U (k n)) x) := fun n ↦ by
      have hall : ∀ i ∈ Finset.range (n + 1),
          (fun x ↦ ENNReal.ofReal ((U (k i)) x)) ≤ᵐ[μ]
            fun x ↦ ENNReal.ofReal ((U (k n)) x) := fun i hi ↦ by
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        filter_upwards [(Lp.coeFn_le _ _).mpr (hU_pos _ (sub_nonneg.mpr (hk_mono hin))),
          Lp.coeFn_sub (U (k n)) (U (k i)), Lp.coeFn_zero ℝ 1 μ] with x hx hsub h0
        rw [h0, Pi.zero_apply, map_sub, hsub, Pi.sub_apply, sub_nonneg] at hx
        exact ENNReal.ofReal_le_ofReal hx
      filter_upwards [(eventually_all_finset _).mpr hall] with x hx
      refine le_antisymm (Finset.sup_le fun i hi ↦ hx i hi) ?_
      exact Finset.le_sup (f := fun i ↦ ENNReal.ofReal ((U (k i)) x))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hsup_ae : (fun x ↦ ⨆ n, fPos n x) =ᵐ[μ]
        fun x ↦ (extPosOp μ μ U (aePerspectivePhiEReal μ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) x).toENNReal := by
      filter_upwards [hext_ae, ae_all_iff.mpr hfPos_ae,
        ae_all_iff.mpr fun n ↦ (Lp.coeFn_le 0 (U (k n))).mpr (hU_pos _ (hg₀_le n)),
        Lp.coeFn_zero ℝ 1 μ] with
        x hext hfn hnn h0
      rw [iSup_congr fun n ↦ hfn n, hext]
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · exact EReal.toENNReal_le_toENNReal
          (le_iSup (fun m ↦ ((KoetheFunctionSpace.toAEEqFun (μ := μ) (U (k m)) x : ℝ) : EReal)) n)
      · refine toENNReal_le_of_le_coe_ereal (iSup_le fun n ↦ ?_)
        have hnnx : 0 ≤ U (k n) x := by have h := hnn n; rwa [h0, Pi.zero_apply] at h
        have hcoe_enn : ((ENNReal.ofReal ((U (k n)) x) : ℝ≥0∞) : EReal) =
            ((U (k n) x : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hnnx]
        change ((U (k n) x : ℝ) : EReal) ≤ _
        rw [← hcoe_enn, EReal.coe_ennreal_le_coe_ennreal_iff]
        exact le_iSup (fun m ↦ ENNReal.ofReal ((U (k m)) x)) n
    have hex_nonneg : 0 ≤ extPosOp μ μ U (aePerspectivePhiEReal μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) :=
      calc (0 : X →ₘ[μ] EReal) = toERealAEEqFun μ (U (0 : Lp ℝ 1 μ)) := by
            rw [map_zero, toERealAEEqFun_zero]
        _ ≤ extPosOp μ μ U (aePerspectivePhiEReal μ η hη
              (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
              (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) :=
            le_extPosOp (μ₂ := μ) (U := U)
              ((toERealAEEqFun_le_toERealAEEqFun.mpr (hg₀_le 0)).trans (hk_le_h 0))
    rw [relativeEntropy_def,
      erealIntegral_of_nonneg μ hex_nonneg,
      erealIntegral_of_nonneg μ (toERealAEEqFun_zero (E := Lp ℝ 1 μ) μ ▸ hphi_nonneg f g hf hg),
      ← lintegral_congr_ae hsup_ae,
      lintegral_iSup hfPos_meas hfPos_mono, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun n ↦ ?_
    have hae_uk_nn : ∀ᵐ x ∂μ, (0 : ℝ) ≤ (U (k n) : X → ℝ) x := by
      filter_upwards [(Lp.coeFn_le 0 (U (k n))).mpr (hU_pos _ (hg₀_le n)),
        Lp.coeFn_zero ℝ 1 μ] with x hx h0
      rw [h0, Pi.zero_apply] at hx; exact hx
    rw [lintegral_congr_ae (hfPos_ae n),
      ← ofReal_integral_eq_lintegral_ofReal
        (memLp_one_iff_integrable.mp (Lp.memLp (U (k n)))) hae_uk_nn]
    have hk_le_int : ((∫ x, U (k n) x ∂μ : ℝ) : EReal) ≤
        ((∫⁻ x, (aePerspectivePhiEReal μ η hη
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g) x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
      have h1 : ((∫ x, k n x ∂μ : ℝ) : EReal) = erealIntegral μ (toERealAEEqFun μ (k n)) :=
        (erealIntegral_toERealAEEqFun μ (k n)).symm
      have h2 := erealIntegral_mono_of_le_lp μ
        (toERealAEEqFun_le_toERealAEEqFun.mpr (hg₀_le n)) (hk_le_h n)
      rw [← h1, erealIntegral_of_nonneg μ
        (toERealAEEqFun_zero (E := Lp ℝ 1 μ) μ ▸ hphi_nonneg f g hf hg)] at h2
      exact (EReal.coe_le_coe_iff.mpr (hU_mass (k n) (hg₀_le n))).trans h2
    have hcoe_enn : ((ENNReal.ofReal (∫ x, U (k n) x ∂μ) : ℝ≥0∞) : EReal) =
        ((∫ x, U (k n) x ∂μ : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hae_uk_nn)]
    rw [← hcoe_enn, EReal.coe_ennreal_le_coe_ennreal_iff] at hk_le_int
    exact hk_le_int
  have hpow_nonneg : ∀ n : ℕ, 0 ≤ (U ^ n) f₀ ∧ 0 ≤ (U ^ n) g₀ := fun n ↦ by
    induction n with
    | zero => simpa [pow_zero] using ⟨hf₀, hg₀⟩
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact ⟨hU_pos _ ih.1, hU_pos _ ih.2⟩
  exact antitone_nat_of_succ_le fun n ↦ by
    rw [pow_succ', ContinuousLinearMap.mul_def]
    exact hstep _ _ (hpow_nonneg n).1 (hpow_nonneg n).2

end CsiszarAndDiscreteGRE

end Papers.arxiv_2206_12249
end
