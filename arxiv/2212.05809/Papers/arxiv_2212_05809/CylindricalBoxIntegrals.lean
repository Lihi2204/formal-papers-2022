/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Cylindrical
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cylindrical Parameter Box Integrals and Smoothness Helpers

Defines the 2D meridian rectangle `[R - 1, R] × [0, 1]` (`rectDomP`, `rectIntP`) and 3D
cylindrical parameter box `[R - 1, R] × [0, 2π] × [0, 1]` (`boxDomP`, `boxIntP`), together with
smoothness lemmas for cylindrical coordinates, components, and partial derivatives, box-integral
linearity/monotonicity, and Cauchy--Schwarz bounds used across the Cases (i)--(iii) pressure flux
estimates of `arXiv:2212.05809`.

## Main declarations

* `Papers.arxiv_2212_05809.rectDomP`, `Papers.arxiv_2212_05809.boxDomP`,
  `Papers.arxiv_2212_05809.rectIntP`, `Papers.arxiv_2212_05809.boxIntP`:
  rectangular and cylindrical parameter box domains and iterated integrals.
* `Papers.arxiv_2212_05809.contDiff_cylPartialR`,
  `Papers.arxiv_2212_05809.contDiff_cylPartialTheta`,
  `Papers.arxiv_2212_05809.contDiff_cylPartialZ`:
  smoothness of cylindrical partial derivatives.
* `Papers.arxiv_2212_05809.abs_boxIntP_mul_le_sqrt`:
  Cauchy--Schwarz inequality on `boxDomP R`.

## Source correspondence

Corresponds to cylindrical box integration and smoothness prerequisites in
`main.tex` (`arXiv:2212.05809`), Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Real Interval

section SmoothnessAndIntegrals

private abbrev e3P (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

/-- Closed 2D meridian rectangle `[R - 1, R] × [0, 1]` in `(r, z)` coordinates. -/
def rectDomP (R : ℝ) : Set (ℝ × ℝ) :=
  Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1

lemma rectDomP_def (R : ℝ) : rectDomP R = Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1 := rfl

/-- Closed 3D cylindrical parameter box `[R - 1, R] × [0, 2π] × [0, 1]` in `(r, θ, z)`. -/
def boxDomP (R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1

lemma boxDomP_def (R : ℝ) :
    boxDomP R = (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1 := rfl

/-- Iterated integral `∫_{R-1}^R ∫_0^1 g(r, z) dz dr` over the 2D meridian rectangle. -/
def rectIntP (R : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, g r z

lemma rectIntP_def (R : ℝ) (g : ℝ → ℝ → ℝ) :
    rectIntP R g = ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, g r z := rfl

/-- Iterated integral `∫_{R-1}^R ∫_0^{2π} ∫_0^1 g(r, θ, z) dz dθ dr` over the parameter box. -/
def boxIntP (R : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z

lemma boxIntP_def (R : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    boxIntP R g =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z := rfl

lemma norm_sq_lp2_sqP {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u : α → ℝ) x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

lemma continuous_int01P {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ ↦ f p.1 p.2)) :
    Continuous (fun a ↦ ∫ z in (0 : ℝ)..1, f a z) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

lemma contDiff_cylPointP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) =
      fun p ↦ (r p * Real.cos (θ p)) • e3P 0 + (r p * Real.sin (θ p)) • e3P 1 +
        (z p) • e3P 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3P, EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hr.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hz.smul contDiff_const)

lemma continuous_cylPoint3P :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
  (contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous

lemma contDiff_cylRadialCompP
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2) := by
  have hpt := contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd
  have hth : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2) =
      fun q ↦ u (cylPoint q.1.1 q.1.2 q.2) 0 * Real.cos q.1.2 +
        u (cylPoint q.1.1 q.1.2 q.2) 1 * Real.sin q.1.2 := by
    funext q; simp [cylRadialComp_def]
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt)).mul
    (Real.contDiff_cos.comp hth)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt)).mul
      (Real.contDiff_sin.comp hth))

lemma contDiff_cylSwirlCompP
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylSwirlComp u q.1.1 q.1.2 q.2) := by
  have hpt := contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd
  have hth : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylSwirlComp u q.1.1 q.1.2 q.2) =
      fun q ↦ -u (cylPoint q.1.1 q.1.2 q.2) 0 * Real.sin q.1.2 +
        u (cylPoint q.1.1 q.1.2 q.2) 1 * Real.cos q.1.2 := by
    funext q; simp [cylSwirlComp_def]
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt)).neg.mul
    (Real.contDiff_sin.comp hth)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt)).mul
      (Real.contDiff_cos.comp hth))

lemma contDiff_cylAxialCompP
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylAxialComp u q.1.1 q.1.2 q.2) := by
  have hpt := contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylAxialComp u q.1.1 q.1.2 q.2) =
      fun q ↦ u (cylPoint q.1.1 q.1.2 q.2) 2 := by
    funext q; simp [cylAxialComp_def]
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hu.comp hpt)

private lemma deriv_fst3_eq_fderivP {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun ρ ↦ G ρ b c) a =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((1, 0), 0) := by
  have hp : HasDerivAt (fun ρ : ℝ ↦ ((ρ, b), c)) ((1, 0), 0) a := by
    simpa using (((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)).prodMk
      (hasFDerivAt_const c a)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt a hp).deriv

lemma deriv_snd3_eq_fderivP {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun φ ↦ G a φ c) b =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((0, 1), 0) := by
  have hp : HasDerivAt (fun φ : ℝ ↦ ((a, φ), c)) ((0, 1), 0) b := by
    simpa using (((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)).prodMk
      (hasFDerivAt_const c b)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt b hp).deriv

private lemma deriv_thd3_eq_fderivP {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun ζ ↦ G a b ζ) c =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((0, 0), 1) := by
  have hp : HasDerivAt (fun ζ : ℝ ↦ ((a, b), ζ)) ((0, 0), 1) c := by
    simpa using (((hasFDerivAt_const a c).prodMk (hasFDerivAt_const b c)).prodMk
      (hasFDerivAt_id c)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt c hp).deriv

lemma contDiff_cylPartialR {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialR g q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialR g q.1.1 q.1.2 q.2) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) q ((1, 0), 0) :=
    funext fun q ↦ deriv_fst3_eq_fderivP ((hg.differentiable (by simp)) q)
  rw [heq]; exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_cylPartialTheta {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta g q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta g q.1.1 q.1.2 q.2) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) q ((0, 1), 0) :=
    funext fun q ↦ deriv_snd3_eq_fderivP ((hg.differentiable (by simp)) q)
  rw [heq]; exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_cylPartialZ {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ g q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ g q.1.1 q.1.2 q.2) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) q ((0, 0), 1) :=
    funext fun q ↦ deriv_thd3_eq_fderivP ((hg.differentiable (by simp)) q)
  rw [heq]; exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma continuous_gradNormSq3P
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) : Continuous (gradNormSq3 u) := by
  have h : ∀ i j : Fin 3, Continuous (fun x ↦ vecPartialDeriv i u x j) := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have heq : gradNormSq3 u = fun x ↦
      (vecPartialDeriv 0 u x 0 ^ 2 + vecPartialDeriv 0 u x 1 ^ 2 + vecPartialDeriv 0 u x 2 ^ 2) +
      (vecPartialDeriv 1 u x 0 ^ 2 + vecPartialDeriv 1 u x 1 ^ 2 + vecPartialDeriv 1 u x 2 ^ 2) +
      (vecPartialDeriv 2 u x 0 ^ 2 + vecPartialDeriv 2 u x 1 ^ 2 +
        vecPartialDeriv 2 u x 2 ^ 2) := by
    funext x; simp only [gradNormSq3_def, Fin.sum_univ_three]
  rw [heq]
  exact ((((h 0 0).pow 2).add ((h 0 1).pow 2) |>.add ((h 0 2).pow 2)).add
    (((h 1 0).pow 2).add ((h 1 1).pow 2) |>.add ((h 1 2).pow 2))).add
    (((h 2 0).pow 2).add ((h 2 1).pow 2) |>.add ((h 2 2).pow 2))

lemma integrableOn_box3DP_of_continuous {R : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2) (boxDomP R) volume :=
  hc.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)

private lemma boxInt_eq_setIntegral {R : ℝ} (_hR : 2 ≤ R) {h : ℝ → ℝ → ℝ → ℝ}
    (hh : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2) (boxDomP R) volume) :
    boxIntP R h = ∫ q in boxDomP R, h q.1.1 q.1.2 q.2 := by
  have hab : R - 1 ≤ R := by linarith
  have hcd : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hef : (0 : ℝ) ≤ 1 := zero_le_one
  have hh_prod : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)
      ((volume.restrict (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi))).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hh
  have hh1 : IntegrableOn
      (fun q : ℝ × ℝ ↦ ∫ z in Icc (0 : ℝ) 1, h q.1 q.2 z)
      (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hh_prod.integral_prod_left
  rw [boxIntP_def, boxDomP_def, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by rw [← boxDomP_def, ← Measure.volume_eq_prod]; exact hh),
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hh1),
    intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le hcd, restrict_Ioc_eq_restrict_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hef, restrict_Ioc_eq_restrict_Icc]

lemma boxIntP_congr (R : ℝ) {f g : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      f r θ z = g r θ z) : boxIntP R f = boxIntP R g := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le (by linarith)] at hr
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_; rw [uIcc_of_le (by positivity)] at hθ
  refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [uIcc_of_le zero_le_one] at hz
  exact h r hr θ hθ z hz

lemma boxIntP_add {R : ℝ} (hR : 2 ≤ R) {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2) (boxDomP R) volume)
    (hg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDomP R) volume) :
    boxIntP R (fun r θ z ↦ f r θ z + g r θ z) = boxIntP R f + boxIntP R g := by
  rw [boxInt_eq_setIntegral hR (hf.add hg), boxInt_eq_setIntegral hR hf,
    boxInt_eq_setIntegral hR hg]
  exact integral_add hf hg

lemma boxIntP_sub {R : ℝ} (hR : 2 ≤ R) {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2) (boxDomP R) volume)
    (hg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDomP R) volume) :
    boxIntP R (fun r θ z ↦ f r θ z - g r θ z) = boxIntP R f - boxIntP R g := by
  rw [boxInt_eq_setIntegral hR (hf.sub hg), boxInt_eq_setIntegral hR hf,
    boxInt_eq_setIntegral hR hg]
  exact integral_sub hf hg

lemma boxIntP_neg {R : ℝ} (f : ℝ → ℝ → ℝ → ℝ) :
    boxIntP R (fun r θ z ↦ -f r θ z) = -boxIntP R f := by
  simp only [boxIntP_def, intervalIntegral.integral_neg]

lemma boxIntP_nonneg {R : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      0 ≤ f r θ z) :
    0 ≤ boxIntP R f :=
  intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
    intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦
      intervalIntegral.integral_nonneg zero_le_one fun z hz ↦ hf r hr θ hθ z hz

lemma boxIntP_mono {R : ℝ} (hR : 2 ≤ R) {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2) (boxDomP R) volume)
    (hg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDomP R) volume)
    (hfg : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      f r θ z ≤ g r θ z) :
    boxIntP R f ≤ boxIntP R g := by
  rw [boxInt_eq_setIntegral hR hf, boxInt_eq_setIntegral hR hg]
  exact setIntegral_mono_on hf hg
    ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc)
    fun q hq ↦ hfg q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2

lemma integrableOn_mul_of_sq_box3DP (R : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hm₁ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2))
    (hm₂ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2))
    (hsq₁ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hsq₂ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2 * g₂ q.1.1 q.1.2 q.2)
      (boxDomP R) volume := by
  refine ((hsq₁.add hsq₂).const_mul (1 / 2 : ℝ)).mono'
    ((hm₁.mul hm₂).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := sq_nonneg (|g₁ x.1.1 x.1.2 x.2| - |g₂ x.1.1 x.1.2 x.2|)
  have ha := sq_abs (g₁ x.1.1 x.1.2 x.2)
  have hb := sq_abs (g₂ x.1.1 x.1.2 x.2)
  nlinarith

lemma integrableOn_cont_mul_meas_box3DP (R : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hc₁ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2))
    (hm₂ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2))
    (hsq₂ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2 * g₂ q.1.1 q.1.2 q.2)
      (boxDomP R) volume :=
  integrableOn_mul_of_sq_box3DP R
    (hc₁.measurable.comp (measurable_fst.prodMk measurable_snd)) hm₂
    (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ g₁ r θ z ^ 2) (hc₁.pow 2)) hsq₂

lemma abs_boxIntP_mul_le_sqrt {R : ℝ} (hR : 2 ≤ R)
    {F G : ℝ → ℝ → ℝ → ℝ}
    (hFm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hGm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2))
    (hFsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hGsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume) :
    |boxIntP R (fun r θ z ↦ F r θ z * G r θ z)| ≤
      Real.sqrt (boxIntP R (fun r θ z ↦ F r θ z ^ 2)) *
      Real.sqrt (boxIntP R (fun r θ z ↦ G r θ z ^ 2)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomP R)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).measure_lt_top⟩
  let hfMem : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) 2 (volume.restrict (boxDomP R)) :=
    (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hFsq
  let hgMem : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) 2 (volume.restrict (boxDomP R)) :=
    (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hGsq
  let fLp := hfMem.toLp (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)
  let gLp := hgMem.toLp (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)
  have hinner : inner ℝ fLp gLp = boxIntP R (fun r θ z ↦ F r θ z * G r θ z) := by
    rw [L2.inner_def, boxInt_eq_setIntegral hR (integrableOn_mul_of_sq_box3DP R hFm hGm hFsq hGsq)]
    refine integral_congr_ae ?_
    filter_upwards [hfMem.coeFn_toLp, hgMem.coeFn_toLp] with q h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
  have hnf : ‖fLp‖ = Real.sqrt (boxIntP R (fun r θ z ↦ F r θ z ^ 2)) := by
    have hsq : ‖fLp‖ ^ 2 = boxIntP R (fun r θ z ↦ F r θ z ^ 2) := by
      rw [norm_sq_lp2_sqP, boxInt_eq_setIntegral hR hFsq]
      refine integral_congr_ae ?_
      filter_upwards [hfMem.coeFn_toLp] with q hq; rw [hq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hng : ‖gLp‖ = Real.sqrt (boxIntP R (fun r θ z ↦ G r θ z ^ 2)) := by
    have hsq : ‖gLp‖ ^ 2 = boxIntP R (fun r θ z ↦ G r θ z ^ 2) := by
      rw [norm_sq_lp2_sqP, boxInt_eq_setIntegral hR hGsq]
      refine integral_congr_ae ?_
      filter_upwards [hgMem.coeFn_toLp] with q hq; rw [hq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner, ← hnf, ← hng]
  exact abs_real_inner_le_norm fLp gLp

end SmoothnessAndIntegrals

end Papers.arxiv_2212_05809
