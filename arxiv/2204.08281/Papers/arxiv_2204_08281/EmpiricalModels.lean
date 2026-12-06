module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2204_08281.FirstOrderSuperEpoch
public import Papers.arxiv_2204_08281.ZerothOrder

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Empirical Models and 2D Continuous-Measure Joint Intended-Domain Witness

This module formalizes the concrete empirical models of Section 4 and Appendix D of
`arXiv:2204.08281v1` together with a non-atomic 2D continuous-measure joint intended-domain
witness establishing non-vacuity of both the repaired zeroth-order and repaired first-order
convergence theorems, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.sfparkLoss`, `Papers.arxiv_2204_08281.sfparkDist`,
  `Papers.arxiv_2204_08281.sfpark_isLocationScaleFamily`,
  `Papers.arxiv_2204_08281.sfpark_isMixtureDominant`,
  `Papers.arxiv_2204_08281.sfpark_isSmoothPerformativeRisk`,
  `Papers.arxiv_2204_08281.sfparkBeachSTX`: SFpark dynamic pricing model (`experiments.tex`)
  with exact quadratic performative risk, mixture dominance, and Beach ST 600 instantiation.
- `Papers.arxiv_2204_08281.strategicUtility`,
  `Papers.arxiv_2204_08281.strategicBestResponse`,
  `Papers.arxiv_2204_08281.strategicBestResponse_isMaxOn`,
  `Papers.arxiv_2204_08281.strategicLogisticLoss`,
  `Papers.arxiv_2204_08281.strategicLogisticLoss_strongConvexOn`: strategic classification
  best-response characterization (`eq:best_response`) and regularized logistic loss
  (`app:synthetic`, `app:semi-synthetic`).
- `Papers.arxiv_2204_08281.emp2dX`, `Papers.arxiv_2204_08281.emp2dP`,
  `Papers.arxiv_2204_08281.emp2dA`, `Papers.arxiv_2204_08281.emp2dD`,
  `Papers.arxiv_2204_08281.emp2dLoss`, `Papers.arxiv_2204_08281.emp2d_isBoundedLossOn`,
  `Papers.arxiv_2204_08281.emp2d_zo_convergence`,
  `Papers.arxiv_2204_08281.emp2d_zo_sample_complexity`,
  `Papers.arxiv_2204_08281.emp2d_fo_convergence`,
  `Papers.arxiv_2204_08281.emp2d_fo_superEpoch_convergence`: 2D non-atomic uniform
  continuous-measure location-scale witness jointly instantiating the repaired zeroth-order and
  first-order theorems.

## Source correspondence

- Section 4 (`experiments.tex:35–75`) & Appendix D.1–D.3 (`2022aaai_final.tex:574–640`):
  `sfparkLoss`, `sfparkDist`, `sfpark_isLocationScaleFamily`, `sfpark_isMixtureDominant`,
  `sfpark_isSmoothPerformativeRisk`, `sfparkBeachSTX`.
- Appendix D.4–D.5 (`2022aaai_final.tex:641–755`): `strategicUtility`,
  `strategicBestResponse`, `strategicBestResponse_isMaxOn`, `strategicLogisticLoss`,
  `strategicLogisticLoss_strongConvexOn`, `strategic_isMixtureDominant`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. SFpark dynamic pricing model (Section 4 & Appendix D.1) -/

section SFpark

/-- SFpark dynamic decision-dependent loss (`experiments.tex`):
`sfparkLoss target ν x z = ‖z - target‖^2 + (ν / 2) * ‖x‖^2`. -/
@[expose, nolint defsWithUnderscore]
def sfparkLoss {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    (target : Z) (ν : ℝ) (x : E) (z : Z) : ℝ :=
  ‖z - target‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `sfparkLoss`. -/
theorem sfparkLoss_def {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    (target : Z) (ν : ℝ) (x : E) (z : Z) :
    sfparkLoss target ν x z = ‖z - target‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2 := rfl

/-- SFpark linear-shift response distribution `D(x) = P.map (ζ ↦ ζ + A x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sfparkDist {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (P : Measure Z) (A : E →L[ℝ] Z) (x : E) : Measure Z :=
  P.map (fun ζ ↦ ζ + A x)

/-- Definitional unfolding of `sfparkDist`. -/
theorem sfparkDist_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (P : Measure Z) (A : E →L[ℝ] Z) (x : E) :
    sfparkDist P A x = P.map (fun ζ ↦ ζ + A x) := rfl

/-- `sfparkDist P A` is a parametric location-scale family whenever `P` is a probability measure
with finite second moment. -/
theorem sfpark_isLocationScaleFamily {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    {P : Measure Z} (hP : IsProbabilityMeasure P) (h2 : TauCeti.HasFiniteMoment 2 P)
    (A : E →L[ℝ] Z) : IsLocationScaleFamily (sfparkDist P A) P A := by
  rw [isLocationScaleFamily_iff]; exact ⟨hP, h2, fun _ ↦ rfl⟩

/-- `sfparkLoss` is `C^∞` (hence `C^2`) jointly on `WithLp 2 (E × Z)`. -/
theorem sfparkLoss_contDiff {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (target : Z) (ν : ℝ) (n : ℕ) :
    ContDiff ℝ n (jointLoss (sfparkLoss (E := E) target ν)) := by
  have heq : jointLoss (sfparkLoss (E := E) target ν) = fun p : WithLp 2 (E × Z) ↦
      ⟪p.snd - target, p.snd - target⟫_ℝ + (ν / 2) * ⟪p.fst, p.fst⟫_ℝ := by
    ext p
    simp [jointLoss_def, sfparkLoss_def]
  rw [heq]
  have hfst : ContDiff ℝ n (fun p : WithLp 2 (E × Z) ↦ p.fst) :=
    ((ContinuousLinearMap.fst ℝ E Z).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ n (fun p : WithLp 2 (E × Z) ↦ p.snd) :=
    ((ContinuousLinearMap.snd ℝ E Z).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E Z).toContinuousLinearMap).contDiff
  have hdiff : ContDiff ℝ n (fun p : WithLp 2 (E × Z) ↦ p.snd - target) :=
    hsnd.sub contDiff_const
  exact (ContDiff.inner ℝ hdiff hdiff).add (contDiff_const.mul (ContDiff.inner ℝ hfst hfst))

/-- Exact `x`-strong convexity of `sfparkLoss target ν` (`0 < ν`). -/
theorem sfparkLoss_strongConvexOn {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] (target : Z) {ν : ℝ} (_hν : 0 < ν) (z : Z) :
    StrongConvexOn Set.univ ν (fun x : E ↦ sfparkLoss target ν x z) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦ sfparkLoss target ν x z - ν / 2 * ‖x‖ ^ 2) =
      fun _ ↦ ‖z - target‖ ^ 2 := by
    ext x; simp [sfparkLoss_def]
  rw [heq]
  exact convexOn_const _ convex_univ

private lemma convexOn_univ_norm_sq_sub {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (target : Z) :
    ConvexOn ℝ Set.univ (fun z : Z ↦ ‖z - target‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsub : (a • u + b • v) - target = a • (u - target) + b • (v - target) := by
    rw [smul_sub, smul_sub]
    calc a • u + b • v - target = a • u + b • v - (a + b) • target := by rw [hab, one_smul]
      _ = (a • u - a • target) + (b • v - b • target) := by rw [add_smul]; abel
  have htri : ‖a • (u - target) + b • (v - target)‖ ≤
      a * ‖u - target‖ + b * ‖v - target‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • (u - target) + b • (v - target)‖ ^ 2 ≤
      (a * ‖u - target‖ + b * ‖v - target‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hconv_real : (a * ‖u - target‖ + b * ‖v - target‖) ^ 2 ≤
      a * ‖u - target‖ ^ 2 + b * ‖v - target‖ ^ 2 := by
    have hdiff : a * ‖u - target‖ ^ 2 + b * ‖v - target‖ ^ 2 -
        (a * ‖u - target‖ + b * ‖v - target‖) ^ 2 =
        a * b * (‖u - target‖ - ‖v - target‖) ^ 2 := by
      have ha' : a - a ^ 2 = a * b := by nlinarith
      have hb' : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    have hnn : 0 ≤ a * b * (‖u - target‖ - ‖v - target‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  dsimp only
  rw [hsub]
  simpa only [smul_eq_mul] using hsq.trans hconv_real

/-- Mixture dominance (`IsMixtureDominant`) for the SFpark pricing model over any convex
decision set `X`. -/
theorem sfpark_isMixtureDominant {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {X : Set E} (target : Z) (ν : ℝ) {P : Measure Z} [IsProbabilityMeasure P]
    (h2 : TauCeti.HasFiniteMoment 2 P) (A : E →L[ℝ] Z) :
    IsMixtureDominant X (sfparkLoss (E := E) target ν) (sfparkDist P A) := by
  refine isMixtureDominant_of_isLocationScaleFamily (sfpark_isLocationScaleFamily ‹_› h2 A)
    (fun x _ ↦ (convexOn_univ_norm_sq_sub target).add (convexOn_const _ convex_univ))
    (fun x _ ↦ by unfold sfparkLoss; fun_prop) (fun x _ y ↦ ?_)
  have hmem : MemLp (fun ζ : Z ↦ ζ + A y - target) 2 P :=
    (h2.memLp_id.add (memLp_const _)).sub (memLp_const _)
  have hsq : Integrable (fun ζ : Z ↦ ‖ζ + A y - target‖ ^ 2) P :=
    hmem.integrable_norm_pow two_ne_zero
  exact hsq.add (integrable_const _)

/-- Exact performative risk formula for SFpark:
`performativeRisk (sfparkLoss target ν) (sfparkDist P A) x =`
`‖A x + (locationScaleMean P - target)‖^2 + (ν / 2) * ‖x‖^2 + ∫ ‖ζ - μ‖^2 dP`. -/
theorem sfpark_performativeRisk_eq {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (target : Z) (ν : ℝ) {P : Measure Z} [IsProbabilityMeasure P]
    (h2 : TauCeti.HasFiniteMoment 2 P) (A : E →L[ℝ] Z) (x : E) :
    performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A) x =
      ‖A x + (locationScaleMean P - target)‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2 +
        ∫ ζ, ‖ζ - locationScaleMean P‖ ^ 2 ∂P := by
  let μ := locationScaleMean P
  have hm : AEMeasurable (fun ζ : Z ↦ ζ + A x) P := (measurable_id.add_const (A x)).aemeasurable
  have hcont : Continuous (sfparkLoss (E := E) target ν x) := by unfold sfparkLoss; fun_prop
  rw [performativeRisk_def, sfparkDist_def, integral_map hm hcont.aestronglyMeasurable]
  simp only [sfparkLoss_def]
  have h1 : TauCeti.HasFiniteMoment 1 P :=
    let ⟨z₀, hz₀⟩ := TauCeti.hasFiniteMoment_def.mp h2
    TauCeti.hasFiniteMoment_def.mpr ⟨z₀, hz₀.mono_exponent one_le_two⟩
  have hId : Integrable (fun ζ : Z ↦ ζ) P := h1.memLp_id.integrable (le_rfl : (1 : ℝ≥0∞) ≤ 1)
  have hsub_int : Integrable (fun ζ : Z ↦ ζ - μ) P := hId.sub (integrable_const μ)
  have hv_sq : Integrable (fun ζ : Z ↦ ‖ζ - μ‖ ^ 2) P :=
    (h2.memLp_id.sub (memLp_const μ)).integrable_norm_pow two_ne_zero
  let c := A x + (μ - target)
  have hin : Integrable (fun ζ : Z ↦ 2 * ⟪ζ - μ, c⟫_ℝ) P := by
    have heq : (fun ζ : Z ↦ 2 * ⟪ζ - μ, c⟫_ℝ) = fun ζ ↦ 2 * (innerSL ℝ c) (ζ - μ) := by
      ext ζ; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact ((innerSL ℝ c).integrable_comp hsub_int).const_mul 2
  have hin_zero : ∫ ζ, 2 * ⟪ζ - μ, c⟫_ℝ ∂P = 0 := by
    have heq : (fun ζ : Z ↦ ⟪ζ - μ, c⟫_ℝ) = fun ζ ↦ (innerSL ℝ c) (ζ - μ) := by
      ext ζ; rw [innerSL_apply_apply, real_inner_comm]
    rw [integral_const_mul, heq, ContinuousLinearMap.integral_comp_comm _ hsub_int,
      integral_sub hId (integrable_const μ), integral_const, probReal_univ, one_smul]
    have hμ : ∫ ζ, ζ ∂P = μ := (locationScaleMean_def P).symm
    rw [hμ, sub_self, map_zero, mul_zero]
  have hexp : ∀ ζ : Z, ‖ζ + A x - target‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2 =
      ‖ζ - μ‖ ^ 2 + (2 * ⟪ζ - μ, c⟫_ℝ + (‖c‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2)) := by
    intro ζ
    have hs : ζ + A x - target = (ζ - μ) + c := by dsimp [c]; abel
    rw [hs, norm_add_sq_real]
    ring
  have hrhs_int : Integrable (fun ζ : Z ↦ 2 * ⟪ζ - μ, c⟫_ℝ + (‖c‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2)) P :=
    hin.add (integrable_const _)
  have heq_fn : (fun ζ : Z ↦ ‖ζ + A x - target‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2) =
      (fun ζ : Z ↦ ‖ζ - μ‖ ^ 2) +
        ((fun ζ : Z ↦ 2 * ⟪ζ - μ, c⟫_ℝ) + fun _ ↦ ‖c‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2) := by
    ext ζ; simp [hexp ζ]
  rw [heq_fn]
  change ∫ ζ, (‖ζ - μ‖ ^ 2 + (2 * ⟪ζ - μ, c⟫_ℝ + (‖c‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2))) ∂P = _
  rw [integral_add hv_sq hrhs_int, integral_add hin (integrable_const _),
    integral_const, probReal_univ, one_smul, hin_zero, zero_add]
  ring

/-- `IsSmoothPerformativeRisk` for the SFpark quadratic risk (`G = 2 * ‖A‖^2 + |ν|`, `H = 0`). -/
theorem sfpark_isSmoothPerformativeRisk {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (target : Z) (ν : ℝ) {P : Measure Z} [IsProbabilityMeasure P]
    (h2 : TauCeti.HasFiniteMoment 2 P) (A : E →L[ℝ] Z) :
    IsSmoothPerformativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A)
      (2 * ‖A‖ ^ 2 + |ν|) 0 := by
  let c₀ := locationScaleMean P - target
  let C₀ := ∫ ζ, ‖ζ - locationScaleMean P‖ ^ 2 ∂P
  let g : E → E := fun x ↦ (2 : ℝ) • A.adjoint (A x + c₀) + ν • x
  have hpr : performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A) =
      fun x ↦ ‖A x + c₀‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2 + C₀ :=
    funext (sfpark_performativeRisk_eq target ν h2 A)
  have hg_cont :
      ContDiff ℝ 2 (performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A)) := by
    rw [hpr]
    have heq : (fun x : E ↦ ‖A x + c₀‖ ^ 2 + (ν / 2) * ‖x‖ ^ 2 + C₀) =
        fun x : E ↦ ⟪A x + c₀, A x + c₀⟫_ℝ + (ν / 2) * ⟪x, x⟫_ℝ + C₀ := by
      ext x; simp
    rw [heq]
    have hA : ContDiff ℝ 2 (fun x : E ↦ A x + c₀) := A.contDiff.add contDiff_const
    exact ((ContDiff.inner ℝ hA hA).add
      (contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id))).add
      contDiff_const
  have hgrad : ∀ x : E,
      gradient (performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A)) x = g x := by
    intro x
    have h1 : HasFDerivAt (fun y : E ↦ ‖A y + c₀‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ (A x + c₀)).comp A) x := by
      have hn : HasFDerivAt (fun w : Z ↦ ‖w‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (A x + c₀)) (A x + c₀) := by
        refine (hasStrictFDerivAt_norm_sq (A x + c₀)).hasFDerivAt.congr_fderiv ?_
        ext v; simp [two_smul]
      exact hn.comp x (A.hasFDerivAt.add_const c₀)
    have h2' : HasFDerivAt (fun y : E ↦ (ν / 2) * ‖y‖ ^ 2) (ν • innerSL ℝ x) x := by
      have hn : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
        ext v; simp [two_smul]
      have hmul := hn.const_mul (ν / 2)
      refine hmul.congr_fderiv ?_
      ext v
      simp [smul_eq_mul]; ring
    have htot := (h1.add h2').add_const C₀
    have hg_at : HasGradientAt (performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A))
        (g x) x := by
      rw [hpr, hasGradientAt_iff_hasFDerivAt_innerSL]
      refine htot.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, g,
        inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      ring
    exact hg_at.gradient
  have hlin : (fun x ↦ g x) =
      fun x ↦ ((2 : ℝ) • A.adjoint.comp A + ν • ContinuousLinearMap.id ℝ E) x +
        (2 : ℝ) • A.adjoint c₀ := by
    ext x
    simp only [g, map_add, smul_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    abel
  let L_op : E →L[ℝ] E := (2 : ℝ) • A.adjoint.comp A + ν • ContinuousLinearMap.id ℝ E
  have hg_aff : gradient (performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A)) =
      fun x ↦ L_op x + (2 : ℝ) • A.adjoint c₀ :=
    (funext hgrad).trans hlin
  have hL_norm : ‖L_op‖ ≤ 2 * ‖A‖ ^ 2 + |ν| := by
    calc ‖L_op‖ ≤ ‖(2 : ℝ) • A.adjoint.comp A‖ + ‖ν • ContinuousLinearMap.id ℝ E‖ :=
          norm_add_le _ _
      _ = 2 * ‖A.adjoint.comp A‖ + |ν| * ‖ContinuousLinearMap.id ℝ E‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
      _ = 2 * (‖A‖ * ‖A‖) + |ν| * ‖ContinuousLinearMap.id ℝ E‖ := by
          rw [ContinuousLinearMap.norm_adjoint_comp_self]
      _ ≤ 2 * ‖A‖ ^ 2 + |ν| := by
          rw [sq]
          have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          nlinarith [abs_nonneg ν]
  rw [isSmoothPerformativeRisk_iff]
  refine ⟨hg_cont, by positivity, le_rfl, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hg_aff, add_sub_add_right_eq_sub, ← map_sub]
    exact (L_op.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
  · have hfd : ∀ z : E, fderiv ℝ
        (gradient (performativeRisk (sfparkLoss (E := E) target ν) (sfparkDist P A))) z = L_op :=
      fun z ↦ by rw [hg_aff]; simp
    rw [hfd x, hfd y, sub_self, norm_zero, zero_mul]

/-- Concrete SFpark Beach ST 600 decision set `[-3, 5]` and parameters (`experiments.tex`):
`A = -0.157`, `lam = 0.959`, `ν = 1e-3`, `target = 0.7`. -/
@[expose, nolint defsWithUnderscore] def sfparkBeachSTX : Set ℝ := Set.Icc (-3 : ℝ) 5

/-- Beach ST 600 price elasticity linear operator `A = -0.157 • id`. -/
@[expose, nolint defsWithUnderscore] noncomputable def sfparkBeachSTA : ℝ →L[ℝ] ℝ :=
  (-(157 : ℝ) / 1000) • ContinuousLinearMap.id ℝ ℝ

/-- `0 ∈ sfparkBeachSTX` (nominal starting price perturbation `0` is feasible). -/
theorem zero_mem_sfparkBeachST_X : (0 : ℝ) ∈ sfparkBeachSTX := ⟨by norm_num, by norm_num⟩

end SFpark

/-! ### 2. Strategic classification with logistic loss and best response (Appendix D.4–D.5) -/

section StrategicClassification

/-- Agent best-response utility in strategic classification (`eq:best_response`, Appendix D.4):
`strategicUtility eps x φBar w = -⟪x, w⟫ - (1 / (2 * eps)) * ‖w - φBar‖^2`. -/
@[expose, nolint defsWithUnderscore]
def strategicUtility {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (eps : ℝ) (x φBar w : E) : ℝ :=
  -⟪x, w⟫_ℝ - (1 / (2 * eps)) * ‖w - φBar‖ ^ 2

/-- Closed-form agent best response `φBar - eps • x` (`eq:best_response`). -/
@[expose, nolint defsWithUnderscore]
def strategicBestResponse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (eps : ℝ) (x φBar : E) : E :=
  φBar - eps • x

/-- Exact quadratic completion identity for `strategicUtility`. -/
theorem strategicUtility_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} (heps : 0 < eps) (x φBar w : E) :
    strategicUtility eps x φBar w =
      strategicUtility eps x φBar (strategicBestResponse eps x φBar) -
        (1 / (2 * eps)) * ‖w - strategicBestResponse eps x φBar‖ ^ 2 := by
  dsimp [strategicUtility, strategicBestResponse]
  have h1 : w - (φBar - eps • x) = (w - φBar) + eps • x := by abel
  rw [h1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg heps.le, real_inner_smul_right,
    show φBar - eps • x - φBar = -(eps • x) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg heps.le, inner_sub_right, real_inner_smul_right]
  have h2 : (1 / (2 * eps)) * (‖w - φBar‖ ^ 2 + 2 * (eps * ⟪w - φBar, x⟫_ℝ) +
      (eps * ‖x‖) ^ 2) =
      (1 / (2 * eps)) * ‖w - φBar‖ ^ 2 + ⟪w - φBar, x⟫_ℝ + (eps / 2) * ‖x‖ ^ 2 := by
    field_simp [heps.ne']
  have h3 : (1 / (2 * eps)) * (eps * ‖x‖) ^ 2 = (eps / 2) * ‖x‖ ^ 2 := by
    field_simp [heps.ne']
  rw [h2, h3, real_inner_self_eq_norm_sq, inner_sub_left, real_inner_comm x φBar,
    real_inner_comm x w]
  ring

/-- **Best-response optimality (`eq:best_response`)**: for `0 < eps`, `φBar - eps • x` is the
unique global maximizer of `strategicUtility eps x φBar` on `Set.univ`. -/
theorem strategicBestResponse_isMaxOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} (heps : 0 < eps) (x φBar : E) :
    IsMaxOn (strategicUtility eps x φBar) Set.univ (strategicBestResponse eps x φBar) := by
  rw [isMaxOn_iff]
  intro w _
  rw [strategicUtility_eq heps x φBar w]
  have hnn : 0 ≤ (1 / (2 * eps)) * ‖w - strategicBestResponse eps x φBar‖ ^ 2 := by positivity
  linarith

/-- Regularized logistic loss for strategic classification (Appendix D.4):
`strategicLogisticLoss y ν x φ = -y * ⟪x, φ⟫ + log(1 + exp ⟪x, φ⟫) + (ν / 2) * ‖x‖^2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def strategicLogisticLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y ν : ℝ) (x φ : E) : ℝ :=
  -y * ⟪x, φ⟫_ℝ + Real.log (1 + Real.exp ⟪x, φ⟫_ℝ) + (ν / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `strategicLogisticLoss`. -/
theorem strategicLogisticLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y ν : ℝ) (x φ : E) :
    strategicLogisticLoss y ν x φ =
      -y * ⟪x, φ⟫_ℝ + Real.log (1 + Real.exp ⟪x, φ⟫_ℝ) + (ν / 2) * ‖x‖ ^ 2 := rfl

private lemma contDiff_log_one_add_exp (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
  (contDiff_const.add Real.contDiff_exp).log fun _ ↦ (by positivity)

private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact h1.log (by positivity)

private lemma deriv_sigmoid_nonneg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have he := Real.hasDerivAt_exp t
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using he.const_add 1
  convert he.div h1 (by positivity) using 1
  ring

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hd : ∀ t : ℝ, deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u)) t =
      Real.exp t / (1 + Real.exp t) := fun t ↦ (hasDerivAt_log_one_add_exp t).deriv
  have hmono : Monotone (deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u))) := by
    have heq : deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u)) =
        fun t ↦ Real.exp t / (1 + Real.exp t) := funext hd
    rw [heq]
    refine monotone_of_deriv_nonneg ?_ (fun t ↦ ?_)
    · exact Real.differentiable_exp.div ((differentiable_const _).add Real.differentiable_exp)
        (fun _ ↦ by positivity)
    · rw [(deriv_sigmoid_nonneg t).deriv]; positivity
  exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ
    (contDiff_log_one_add_exp 1).continuous.continuousOn
    ((contDiff_log_one_add_exp 1).differentiable one_ne_zero).differentiableOn

/-- `strategicLogisticLoss y ν` is `C^∞` jointly on `WithLp 2 (E × E)`. -/
theorem strategicLogisticLoss_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y ν : ℝ) (n : ℕ) :
    ContDiff ℝ n (jointLoss (strategicLogisticLoss (E := E) y ν)) := by
  have heq : jointLoss (strategicLogisticLoss (E := E) y ν) = fun p : WithLp 2 (E × E) ↦
      -y * ⟪p.fst, p.snd⟫_ℝ + Real.log (1 + Real.exp ⟪p.fst, p.snd⟫_ℝ) +
        (ν / 2) * ⟪p.fst, p.fst⟫_ℝ := by
    ext p
    simp [jointLoss_def, strategicLogisticLoss_def]
  rw [heq]
  have hfst : ContDiff ℝ n (fun p : WithLp 2 (E × E) ↦ p.fst) :=
    ((ContinuousLinearMap.fst ℝ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ n (fun p : WithLp 2 (E × E) ↦ p.snd) :=
    ((ContinuousLinearMap.snd ℝ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap).contDiff
  have hinn : ContDiff ℝ n (fun p : WithLp 2 (E × E) ↦ ⟪p.fst, p.snd⟫_ℝ) :=
    ContDiff.inner ℝ hfst hsnd
  exact ((contDiff_const.mul hinn).add ((contDiff_log_one_add_exp n).comp hinn)).add
    (contDiff_const.mul (ContDiff.inner ℝ hfst hfst))

/-- `ν`-strong convexity of `strategicLogisticLoss y ν · φ` on `Set.univ` (`0 < ν`). -/
theorem strategicLogisticLoss_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : ℝ) {ν : ℝ} (_hν : 0 < ν) (φ : E) :
    StrongConvexOn Set.univ ν (fun x : E ↦ strategicLogisticLoss y ν x φ) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦ strategicLogisticLoss y ν x φ - ν / 2 * ‖x‖ ^ 2) =
      fun x ↦ -y * ⟪x, φ⟫_ℝ + Real.log (1 + Real.exp ⟪x, φ⟫_ℝ) := by
    ext x; simp [strategicLogisticLoss_def]
  rw [heq]
  have h1 : ConvexOn ℝ Set.univ (fun x : E ↦ -y * ⟪x, φ⟫_ℝ) :=
    (LinearMap.convexOn (-y • (innerSL ℝ φ).toLinearMap) convex_univ).congr fun x ↦ by
      simp [real_inner_comm]
  have h2 : ConvexOn ℝ Set.univ (fun x : E ↦ Real.log (1 + Real.exp ⟪x, φ⟫_ℝ)) :=
    (convexOn_log_one_add_exp.comp_linearMap (innerSL ℝ φ).toLinearMap).congr fun x ↦ by
      simp [real_inner_comm]
  exact h1.add h2

/-- Convexity of `φ ↦ strategicLogisticLoss y ν x φ` on `Set.univ`. -/
theorem strategicLogisticLoss_convexOn_snd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y ν : ℝ) (x : E) :
    ConvexOn ℝ Set.univ (fun φ : E ↦ strategicLogisticLoss y ν x φ) := by
  have h1 : ConvexOn ℝ Set.univ (fun φ : E ↦ -y * ⟪x, φ⟫_ℝ) :=
    (LinearMap.convexOn (-y • (innerSL ℝ x).toLinearMap) convex_univ).congr fun φ ↦ by
      simp
  have h2 : ConvexOn ℝ Set.univ (fun φ : E ↦ Real.log (1 + Real.exp ⟪x, φ⟫_ℝ)) :=
    (convexOn_log_one_add_exp.comp_linearMap (innerSL ℝ x).toLinearMap).congr fun φ ↦ by
      simp
  exact (h1.add h2).add (convexOn_const _ convex_univ)

/-- `IsMixtureDominant` for strategic classification with location-scale shift
`D(x) = P.map (ζ ↦ ζ + A x)`, whenever `ζ ↦ ℓ(x, ζ + A u)` is integrable against `P`. -/
theorem strategic_isMixtureDominant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Set E} (y ν : ℝ) {D : E → Measure E}
    {P : Measure E} {A : E →L[ℝ] E} (hLS : IsLocationScaleFamily D P A)
    (hint : ∀ x ∈ X, ∀ u : E, Integrable (fun ζ ↦ strategicLogisticLoss y ν x (ζ + A u)) P) :
    IsMixtureDominant X (strategicLogisticLoss y ν) D :=
  isMixtureDominant_of_isLocationScaleFamily hLS
    (fun x _ ↦ strategicLogisticLoss_convexOn_snd y ν x)
    (fun x _ ↦ by
      unfold strategicLogisticLoss
      have hc_in : Continuous (fun φ : E ↦ ⟪x, φ⟫_ℝ) := continuous_const.inner continuous_id
      exact ((continuous_const.mul hc_in).add
        ((continuous_const.add (Real.continuous_exp.comp hc_in)).log fun φ ↦
          (add_pos zero_lt_one (Real.exp_pos _)).ne')).add
        continuous_const)
    hint

end StrategicClassification

/-! ### 3. 2D non-atomic continuous-measure joint intended-domain witness -/

section ContinuousWitness2D

/-- 2D Euclidean space `ℝ^2` (`finrank ℝ E₂ = 2`). -/
@[nolint defsWithUnderscore]
abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- Decision set `X₂ = closedBall (0 : E₂) 1` (`r = 1`, `R = 1`). -/
@[expose, nolint defsWithUnderscore] def emp2dX : Set E₂ := Metric.closedBall (0 : E₂) 1

/-- `emp2dX` is a valid decision set with `r = 1` and `R = 1`. -/
theorem emp2dX_isDecisionSet : IsDecisionSet emp2dX 1 1 := by
  rw [isDecisionSet_iff]
  exact ⟨isClosed_closedBall, convex_closedBall _ _, zero_lt_one, zero_lt_one,
    subset_rfl, subset_rfl⟩

/-- Uniform product probability measure on `[-1 / 2, 1 / 2]^2` in `Fin 2 → ℝ`. -/
@[nolint defsWithUnderscore]
def emp2dCoordMeas : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

private lemma isProbabilityMeasure_coord :
    IsProbabilityMeasure (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance instIsProbEmp2dCoord : IsProbabilityMeasure emp2dCoordMeas := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    fun _ ↦ isProbabilityMeasure_coord
  unfold emp2dCoordMeas
  infer_instance

/-- Continuous non-atomic uniform probability measure on `[-1/2, 1/2]^2 ⊆ E₂`. -/
@[nolint defsWithUnderscore]
noncomputable def emp2dP : Measure E₂ :=
  emp2dCoordMeas.map (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- `emp2dP` is a probability measure. -/
instance instIsProbEmp2dP : IsProbabilityMeasure emp2dP := by
  refine ⟨?_⟩
  rw [emp2dP, Measure.map_apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Every `emp2dP`-a.e. vector has coordinates in `[-1/2, 1/2]`. -/
theorem ae_emp2dP_mem_box :
    ∀ᵐ ζ : E₂ ∂emp2dP, ∀ i : Fin 2, ζ i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    fun _ ↦ isProbabilityMeasure_coord
  let B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_prob : emp2dCoordMeas B = 1 := by
    rw [emp2dCoordMeas, Measure.pi_pi]
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  have hB_ae : ∀ᵐ f : Fin 2 → ℝ ∂emp2dCoordMeas, f ∈ B := by
    rw [ae_iff, show {a : Fin 2 → ℝ | ¬ a ∈ B} = Bᶜ from rfl,
      measure_compl hB_meas (measure_ne_top _ _), measure_univ, hB_prob, tsub_self]
  have hpre : {ζ : E₂ | ∀ i : Fin 2, ζ i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' B := by
    ext ζ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, B]; rfl
  have hmeas_set : MeasurableSet {ζ : E₂ | ∀ i : Fin 2, ζ i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} :=
    hpre ▸ hB_meas.preimage (EuclideanSpace.equiv (Fin 2) ℝ).continuous.measurable
  rw [emp2dP, ae_map_iff (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.aemeasurable hmeas_set]
  refine hB_ae.mono fun f hf i ↦ ?_
  simpa using hf i (mem_univ i)

/-- Every `emp2dP`-a.e. vector has norm `≤ 1`. -/
theorem ae_emp2dP_norm_le_one : ∀ᵐ ζ : E₂ ∂emp2dP, ‖ζ‖ ≤ 1 := by
  refine ae_emp2dP_mem_box.mono fun ζ hζ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [Fin.sum_univ_two]
  have h01 : -(1 / 2 : ℝ) ≤ ζ 0 ∧ ζ 0 ≤ 1 / 2 := by
    have h := hζ 0; norm_num at h; exact h
  have h11 : -(1 / 2 : ℝ) ≤ ζ 1 ∧ ζ 1 ≤ 1 / 2 := by
    have h := hζ 1; norm_num at h; exact h
  have hsq0 : ‖ζ 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h01.1, h01.2]
  have hsq1 : ‖ζ 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [h11.1, h11.2]
  norm_num at hsq0 hsq1 ⊢; linarith

/-- `emp2dP` has finite second moment (`TauCeti.HasFiniteMoment 2 emp2dP`). -/
theorem emp2dP_hasFiniteMoment2 : TauCeti.HasFiniteMoment 2 emp2dP :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₂)
    (isBounded_closedBall (x := (0 : E₂)) (r := 1))
    (ae_emp2dP_norm_le_one.mono fun ζ hζ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ)

/-- `emp2dP` is strictly non-atomic (`emp2dP {z} = 0` for all `z : E₂`), hence non-Dirac. -/
theorem emp2dP_singleton_eq_zero (z : E₂) : emp2dP {z} = 0 := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    fun _ ↦ isProbabilityMeasure_coord
  rw [emp2dP, Measure.map_apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
    (measurableSet_singleton z)]
  let f₀ : Fin 2 → ℝ := EuclideanSpace.equiv (Fin 2) ℝ z
  have hpre : (EuclideanSpace.equiv (Fin 2) ℝ).symm ⁻¹' {z} ⊆
      Set.univ.pi fun i ↦ ({f₀ i} : Set ℝ) := by
    intro f hf i _
    have hfz : f = f₀ := (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective
      (by simpa [f₀] using hf)
    simp [hfz]
  refine measure_mono_null hpre ?_
  rw [emp2dCoordMeas, Measure.pi_pi, Fin.prod_univ_two]
  have h0 : (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ({f₀ 0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [h0, zero_mul]

/-- `emp2dP` is never a Dirac point mass (`emp2dP ≠ Measure.dirac z`). -/
theorem emp2dP_ne_dirac (z : E₂) : emp2dP ≠ Measure.dirac z := by
  intro heq
  have h := congrArg (fun μ : Measure E₂ ↦ μ {z}) heq
  rw [emp2dP_singleton_eq_zero, Measure.dirac_apply' _ (measurableSet_singleton z),
    Set.indicator_of_mem (Set.mem_singleton z)] at h
  exact zero_ne_one h

/-- Nonzero 2D location-scale shift map `A₂ = (1 / 16) • id`. -/
@[expose, nolint defsWithUnderscore] noncomputable def emp2dA : E₂ →L[ℝ] E₂ :=
  (1 / 16 : ℝ) • ContinuousLinearMap.id ℝ E₂

/-- Exact operator norm `‖emp2dA‖ = 1 / 16`. -/
theorem norm_emp2dA : ‖emp2dA‖ = 1 / 16 := by
  rw [emp2dA, norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]
  norm_num

/-- Non-atomic continuous location-scale family `D₂(x) = emp2dP.map (ζ ↦ ζ + emp2dA x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def emp2dD (x : E₂) : Measure E₂ := emp2dP.map (fun ζ ↦ ζ + emp2dA x)

/-- `emp2dD` is a location-scale family with non-atomic base `emp2dP` and `emp2dA`. -/
theorem emp2d_isLocationScale : IsLocationScaleFamily emp2dD emp2dP emp2dA := by
  rw [isLocationScaleFamily_iff]; exact ⟨instIsProbEmp2dP, emp2dP_hasFiniteMoment2, fun _ ↦ rfl⟩

/-- Smooth, globally Lipschitz, globally bounded, strongly convex (on `emp2dX`) 2D loss:
`emp2dLoss x z = 2 * ((1 - cos(x₀)) + (1 - cos(x₁))) + (1 / 4) * ((1 - cos(z₀)) + (1 - cos(z₁)))`.
-/
@[expose, nolint defsWithUnderscore] noncomputable def emp2dLoss (x z : E₂) : ℝ :=
  2 * ((1 - Real.cos (x 0)) + (1 - Real.cos (x 1))) +
    (1 / 4 : ℝ) * ((1 - Real.cos (z 0)) + (1 - Real.cos (z 1)))

private lemma cos_one_gt_half : (1 / 2 : ℝ) < Real.cos 1 := by
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])

private lemma hasDerivAt_one_sub_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin t) t := by
  simpa using (Real.hasDerivAt_cos t).const_sub 1

private lemma convexOn_one_sub_cos_Icc :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ 1 - Real.cos t) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc (-1 : ℝ) 1)
    (continuous_const.sub Real.continuous_cos).continuousOn
    (fun t _ ↦ (hasDerivAt_one_sub_cos t).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [show deriv (fun u ↦ 1 - Real.cos u) x = Real.sin x from (hasDerivAt_one_sub_cos x).deriv,
    show deriv (fun u ↦ 1 - Real.cos u) y = Real.sin y from (hasDerivAt_one_sub_cos y).deriv]
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ hxy

private lemma convexOn_two_sub_cos_sub_half_sq :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t : ℝ ↦ 2 * (1 - Real.cos t) - (1 / 2 : ℝ) * t ^ 2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * (1 - Real.cos u) - (1 / 2 : ℝ) * u ^ 2)
      (2 * Real.sin t - t) t := fun t ↦ by
    have h1 := (hasDerivAt_one_sub_cos t).const_mul 2
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) t t := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn (deriv (fun u : ℝ ↦ 2 * (1 - Real.cos u) - (1 / 2 : ℝ) * u ^ 2))
      (interior (Set.Icc (-1 : ℝ) 1)) := by
    have hd2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * Real.sin u - u) (2 * Real.cos t - 1) t :=
      fun t ↦ (Real.hasDerivAt_sin t).const_mul 2 |>.sub (hasDerivAt_id t)
    have hmono_full : MonotoneOn (fun u : ℝ ↦ 2 * Real.sin u - u) (Set.Icc (-1 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 1)
        ((Real.continuous_sin.const_mul 2).sub continuous_id).continuousOn
        (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := interior_subset ht
      rw [(hd2 t).deriv]
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht'.1, ht'.2⟩
      have hcos_ge : Real.cos 1 ≤ Real.cos t := by
        rw [← Real.cos_abs t]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg t, htabs.trans (by linarith [Real.pi_gt_three])⟩
          ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ htabs
      linarith [cos_one_gt_half]
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact hmono_full (interior_subset hx) (interior_subset hy) hxy
  exact hmono.convexOn_of_deriv (convex_Icc (-1 : ℝ) 1)
    (((continuous_const.sub Real.continuous_cos).const_mul 2).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)

private noncomputable def projE₂ (i : Fin 2) : E₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma projE₂_apply (i : Fin 2) (x : E₂) : projE₂ i x = x i := rfl

private noncomputable def vecE₂ (a b : ℝ) : E₂ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma vecE₂_apply_zero (a b : ℝ) : (vecE₂ a b) 0 = a := by simp [vecE₂]

private lemma vecE₂_apply_one (a b : ℝ) : (vecE₂ a b) 1 = b := by simp [vecE₂]

private lemma inner_vecE₂ (a b : ℝ) (v : E₂) :
    ⟪vecE₂ a b, v⟫_ℝ = a * v 0 + b * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, vecE₂_apply_zero, vecE₂_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_vecE₂ (a b : ℝ) : ‖vecE₂ a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vecE₂_apply_zero, vecE₂_apply_one]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def emp2dGradX (x : E₂) : E₂ :=
  vecE₂ (2 * Real.sin (x 0)) (2 * Real.sin (x 1))

private noncomputable def emp2dGradZ (z : E₂) : E₂ :=
  vecE₂ ((1 / 4 : ℝ) * Real.sin (z 0)) ((1 / 4 : ℝ) * Real.sin (z 1))

private noncomputable def emp2dHess (x z : E₂) :
    WithLp 2 (E₂ × E₂) →L[ℝ] WithLp 2 (E₂ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℝ E₂ E₂).comp
        ((ContinuousLinearMap.smulRight (projE₂ 0) (vecE₂ (2 * Real.cos (x 0)) 0) +
          ContinuousLinearMap.smulRight (projE₂ 1) (vecE₂ 0 (2 * Real.cos (x 1)))).comp
          ((ContinuousLinearMap.fst ℝ E₂ E₂).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap)) +
      (ContinuousLinearMap.inr ℝ E₂ E₂).comp
        ((ContinuousLinearMap.smulRight (projE₂ 0)
            (vecE₂ ((1 / 4 : ℝ) * Real.cos (z 0)) 0) +
          ContinuousLinearMap.smulRight (projE₂ 1)
            (vecE₂ 0 ((1 / 4 : ℝ) * Real.cos (z 1)))).comp
          ((ContinuousLinearMap.snd ℝ E₂ E₂).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap)))

private lemma hasFDerivAt_emp2dXPart (x : E₂) :
    HasFDerivAt (fun u : E₂ ↦ 2 * ((1 - Real.cos (u 0)) + (1 - Real.cos (u 1))))
      (innerSL ℝ (emp2dGradX x)) x := by
  have h0 : HasFDerivAt (fun u : E₂ ↦ 2 * (1 - Real.cos (u 0)))
      ((2 * Real.sin (x 0)) • projE₂ 0) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 - Real.cos t)) (2 * Real.sin (x 0)) (x 0) := by
      simpa using (hasDerivAt_one_sub_cos (x 0)).const_mul 2
    refine (hd.comp_hasFDerivAt x (projE₂ 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [projE₂_apply, smul_eq_mul]
  have h1 : HasFDerivAt (fun u : E₂ ↦ 2 * (1 - Real.cos (u 1)))
      ((2 * Real.sin (x 1)) • projE₂ 1) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 - Real.cos t)) (2 * Real.sin (x 1)) (x 1) := by
      simpa using (hasDerivAt_one_sub_cos (x 1)).const_mul 2
    refine (hd.comp_hasFDerivAt x (projE₂ 1).hasFDerivAt).congr_fderiv ?_
    ext v; simp [projE₂_apply, smul_eq_mul]
  have hsum := h0.add h1
  have heq : ((fun u : E₂ ↦ 2 * (1 - Real.cos (u 0))) +
      fun u : E₂ ↦ 2 * (1 - Real.cos (u 1))) =
      fun u : E₂ ↦ 2 * ((1 - Real.cos (u 0)) + (1 - Real.cos (u 1))) := by
    ext u; simp only [Pi.add_apply]; ring
  rw [heq] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, projE₂_apply, smul_eq_mul, innerSL_apply_apply, emp2dGradX,
    inner_vecE₂]

private lemma hasFDerivAt_emp2dZPart (z : E₂) :
    HasFDerivAt (fun w : E₂ ↦ (1 / 4 : ℝ) * ((1 - Real.cos (w 0)) + (1 - Real.cos (w 1))))
      (innerSL ℝ (emp2dGradZ z)) z := by
  have h0 : HasFDerivAt (fun w : E₂ ↦ (1 / 4 : ℝ) * (1 - Real.cos (w 0)))
      (((1 / 4 : ℝ) * Real.sin (z 0)) • projE₂ 0) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - Real.cos t))
        ((1 / 4 : ℝ) * Real.sin (z 0)) (z 0) := by
      simpa using (hasDerivAt_one_sub_cos (z 0)).const_mul (1 / 4 : ℝ)
    refine (hd.comp_hasFDerivAt z (projE₂ 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [projE₂_apply, smul_eq_mul]
  have h1 : HasFDerivAt (fun w : E₂ ↦ (1 / 4 : ℝ) * (1 - Real.cos (w 1)))
      (((1 / 4 : ℝ) * Real.sin (z 1)) • projE₂ 1) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - Real.cos t))
        ((1 / 4 : ℝ) * Real.sin (z 1)) (z 1) := by
      simpa using (hasDerivAt_one_sub_cos (z 1)).const_mul (1 / 4 : ℝ)
    refine (hd.comp_hasFDerivAt z (projE₂ 1).hasFDerivAt).congr_fderiv ?_
    ext v; simp [projE₂_apply, smul_eq_mul]
  have hsum := h0.add h1
  have heq : ((fun w : E₂ ↦ (1 / 4 : ℝ) * (1 - Real.cos (w 0))) +
      fun w : E₂ ↦ (1 / 4 : ℝ) * (1 - Real.cos (w 1))) =
      fun w : E₂ ↦ (1 / 4 : ℝ) * ((1 - Real.cos (w 0)) + (1 - Real.cos (w 1))) := by
    ext w; simp only [Pi.add_apply]; ring
  rw [heq] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, projE₂_apply, smul_eq_mul, innerSL_apply_apply, emp2dGradZ,
    inner_vecE₂]

/-- `jointLoss emp2dLoss` is `C^∞` (in particular `C^2`). -/
theorem emp2dLoss_contDiff (n : ℕ) : ContDiff ℝ n (jointLoss emp2dLoss) := by
  have heq : jointLoss emp2dLoss = fun p : WithLp 2 (E₂ × E₂) ↦
      2 * ((1 - Real.cos (projE₂ 0 p.fst)) + (1 - Real.cos (projE₂ 1 p.fst))) +
        (1 / 4 : ℝ) * ((1 - Real.cos (projE₂ 0 p.snd)) + (1 - Real.cos (projE₂ 1 p.snd))) := by
    ext p; simp [jointLoss_def, emp2dLoss, projE₂_apply]
  rw [heq]
  have hfst : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ p.fst) :=
    ((ContinuousLinearMap.fst ℝ E₂ E₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ p.snd) :=
    ((ContinuousLinearMap.snd ℝ E₂ E₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap).contDiff
  have hx0 : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ Real.cos (projE₂ 0 p.fst)) :=
    Real.contDiff_cos.comp ((projE₂ 0).contDiff.comp hfst)
  have hx1 : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ Real.cos (projE₂ 1 p.fst)) :=
    Real.contDiff_cos.comp ((projE₂ 1).contDiff.comp hfst)
  have hz0 : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ Real.cos (projE₂ 0 p.snd)) :=
    Real.contDiff_cos.comp ((projE₂ 0).contDiff.comp hsnd)
  have hz1 : ContDiff ℝ n (fun p : WithLp 2 (E₂ × E₂) ↦ Real.cos (projE₂ 1 p.snd)) :=
    Real.contDiff_cos.comp ((projE₂ 1).contDiff.comp hsnd)
  exact (contDiff_const.mul ((contDiff_const.sub hx0).add (contDiff_const.sub hx1))).add
    (contDiff_const.mul ((contDiff_const.sub hz0).add (contDiff_const.sub hz1)))

private lemma emp2dLoss_gradient (p : WithLp 2 (E₂ × E₂)) :
    gradient (jointLoss emp2dLoss) p =
      WithLp.toLp 2 (emp2dGradX p.fst, emp2dGradZ p.snd) := by
  have hd : Differentiable ℝ (jointLoss emp2dLoss) :=
    (emp2dLoss_contDiff 1).differentiable one_ne_zero
  have heq : p = WithLp.toLp 2 (p.fst, p.snd) := WithLp.ofLp_injective 2 rfl
  rw [heq, gradient_jointLoss_eq (hd _)]
  have hgx : gradX emp2dLoss p.fst p.snd = emp2dGradX p.fst := by
    rw [gradX_def]
    have hadd := (hasFDerivAt_emp2dXPart p.fst).add_const
      ((1 / 4 : ℝ) * ((1 - Real.cos (p.snd 0)) + (1 - Real.cos (p.snd 1))))
    have hg : HasGradientAt (fun y ↦ emp2dLoss y p.snd) (emp2dGradX p.fst) p.fst := by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      simpa [emp2dLoss] using hadd
    exact hg.gradient
  have hgz : gradZ emp2dLoss p.fst p.snd = emp2dGradZ p.snd := by
    rw [gradZ_def]
    have hadd := (hasFDerivAt_emp2dZPart p.snd).const_add
      (2 * ((1 - Real.cos (p.fst 0)) + (1 - Real.cos (p.fst 1))))
    have hg : HasGradientAt (fun w ↦ emp2dLoss p.fst w) (emp2dGradZ p.snd) p.snd := by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      simpa [emp2dLoss] using hadd
    exact hg.gradient
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hgx]) (by simp [hgz]))

private lemma hasFDerivAt_emp2dGradX (x : E₂) :
    HasFDerivAt emp2dGradX
      (ContinuousLinearMap.smulRight (projE₂ 0) (vecE₂ (2 * Real.cos (x 0)) 0) +
        ContinuousLinearMap.smulRight (projE₂ 1) (vecE₂ 0 (2 * Real.cos (x 1)))) x := by
  have heq : emp2dGradX = fun u : E₂ ↦
      (2 * Real.sin (u 0)) • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
        (2 * Real.sin (u 1)) • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    ext u i
    fin_cases i <;> simp [emp2dGradX, vecE₂]
  rw [heq]
  have h0 : HasFDerivAt (fun u : E₂ ↦ (2 * Real.sin (u 0)) •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])
      (ContinuousLinearMap.smulRight (projE₂ 0) (vecE₂ (2 * Real.cos (x 0)) 0)) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t) (2 * Real.cos (x 0)) (x 0) := by
      simpa using (Real.hasDerivAt_sin (x 0)).const_mul 2
    have hsc := hd.comp_hasFDerivAt x (projE₂ 0).hasFDerivAt
    refine (hsc.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [projE₂_apply, vecE₂, mul_comm]
  have h1 : HasFDerivAt (fun u : E₂ ↦ (2 * Real.sin (u 1)) •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1])
      (ContinuousLinearMap.smulRight (projE₂ 1) (vecE₂ 0 (2 * Real.cos (x 1)))) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t) (2 * Real.cos (x 1)) (x 1) := by
      simpa using (Real.hasDerivAt_sin (x 1)).const_mul 2
    have hsc := hd.comp_hasFDerivAt x (projE₂ 1).hasFDerivAt
    refine (hsc.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1])).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [projE₂_apply, vecE₂, mul_comm]
  exact h0.add h1

private lemma hasFDerivAt_emp2dGradZ (z : E₂) :
    HasFDerivAt emp2dGradZ
      (ContinuousLinearMap.smulRight (projE₂ 0) (vecE₂ ((1 / 4 : ℝ) * Real.cos (z 0)) 0) +
        ContinuousLinearMap.smulRight (projE₂ 1) (vecE₂ 0 ((1 / 4 : ℝ) * Real.cos (z 1)))) z := by
  have heq : emp2dGradZ = fun w : E₂ ↦
      ((1 / 4 : ℝ) * Real.sin (w 0)) • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
        ((1 / 4 : ℝ) * Real.sin (w 1)) • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    ext w i
    fin_cases i <;> simp [emp2dGradZ, vecE₂]
  rw [heq]
  have h0 : HasFDerivAt (fun w : E₂ ↦ ((1 / 4 : ℝ) * Real.sin (w 0)) •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])
      (ContinuousLinearMap.smulRight (projE₂ 0) (vecE₂ ((1 / 4 : ℝ) * Real.cos (z 0)) 0)) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin t)
        ((1 / 4 : ℝ) * Real.cos (z 0)) (z 0) := by
      simpa using (Real.hasDerivAt_sin (z 0)).const_mul (1 / 4 : ℝ)
    have hsc := hd.comp_hasFDerivAt z (projE₂ 0).hasFDerivAt
    refine (hsc.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [projE₂_apply, vecE₂, mul_comm]
  have h1 : HasFDerivAt (fun w : E₂ ↦ ((1 / 4 : ℝ) * Real.sin (w 1)) •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1])
      (ContinuousLinearMap.smulRight (projE₂ 1) (vecE₂ 0 ((1 / 4 : ℝ) * Real.cos (z 1)))) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin t)
        ((1 / 4 : ℝ) * Real.cos (z 1)) (z 1) := by
      simpa using (Real.hasDerivAt_sin (z 1)).const_mul (1 / 4 : ℝ)
    have hsc := hd.comp_hasFDerivAt z (projE₂ 1).hasFDerivAt
    refine (hsc.smul_const ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1])).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [projE₂_apply, vecE₂, mul_comm]
  exact h0.add h1

private lemma fderiv_emp2dLoss_grad (p : WithLp 2 (E₂ × E₂)) :
    fderiv ℝ (gradient (jointLoss emp2dLoss)) p = emp2dHess p.fst p.snd := by
  have heq : gradient (jointLoss emp2dLoss) =
      fun q : WithLp 2 (E₂ × E₂) ↦ WithLp.toLp 2 (emp2dGradX q.fst, emp2dGradZ q.snd) :=
    funext emp2dLoss_gradient
  rw [heq]
  have h1 := ((hasFDerivAt_emp2dGradX p.fst).comp p
    ((ContinuousLinearMap.fst ℝ E₂ E₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap).hasFDerivAt)
  have h2 := ((hasFDerivAt_emp2dGradZ p.snd).comp p
    ((ContinuousLinearMap.snd ℝ E₂ E₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).toContinuousLinearMap).hasFDerivAt)
  have hprod := ((ContinuousLinearMap.inl ℝ E₂ E₂).hasFDerivAt.comp p h1).add
    ((ContinuousLinearMap.inr ℝ E₂ E₂).hasFDerivAt.comp p h2)
  have hwrap : HasFDerivAt
      (⇑(WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).symm.toContinuousLinearMap ∘
        (⇑(ContinuousLinearMap.inl ℝ E₂ E₂) ∘ emp2dGradX ∘ WithLp.fst +
          ⇑(ContinuousLinearMap.inr ℝ E₂ E₂) ∘ emp2dGradZ ∘ WithLp.snd))
      (emp2dHess p.fst p.snd) p :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).symm.toContinuousLinearMap.hasFDerivAt.comp
      p hprod).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro q; apply WithLp.ofLp_injective 2
      apply Prod.ext <;> ext i <;> fin_cases i <;>
        simp [emp2dHess, projE₂_apply, vecE₂])
  have hfn : (⇑(WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₂).symm.toContinuousLinearMap ∘
        (⇑(ContinuousLinearMap.inl ℝ E₂ E₂) ∘ emp2dGradX ∘ WithLp.fst +
          ⇑(ContinuousLinearMap.inr ℝ E₂ E₂) ∘ emp2dGradZ ∘ WithLp.snd)) =
      fun q : WithLp 2 (E₂ × E₂) ↦ WithLp.toLp 2 (emp2dGradX q.fst, emp2dGradZ q.snd) := by
    funext q; apply WithLp.ofLp_injective 2; simp
  rw [← hfn]
  exact hwrap.fderiv

private lemma withLp2_eq_of_parts {A B : Type*} {p q : WithLp 2 (A × B)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- `emp2dLoss` satisfies `StandingAssumptions` on `emp2dX` with `L = 3`, `β = 2`, `ξ = 1`,
`γ = 1 / 16` (`α = 3 / 4 > 0`). -/
theorem emp2d_standing : StandingAssumptions emp2dX emp2dLoss emp2dD 3 2 1 (1 / 16) := by
  have hgrad_norm : ∀ p : WithLp 2 (E₂ × E₂), ‖gradient (jointLoss emp2dLoss) p‖ ≤ 3 := by
    intro p
    rw [emp2dLoss_gradient, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hx_sq : ‖emp2dGradX p.fst‖ ^ 2 ≤ 8 := by
      rw [emp2dGradX, norm_sq_vecE₂]
      have h0 := Real.sin_sq_le_one (p.fst 0)
      have h1 := Real.sin_sq_le_one (p.fst 1)
      nlinarith
    have hz_sq : ‖emp2dGradZ p.snd‖ ^ 2 ≤ 1 / 8 := by
      rw [emp2dGradZ, norm_sq_vecE₂]
      have h0 := Real.sin_sq_le_one (p.snd 0)
      have h1 := Real.sin_sq_le_one (p.snd 1)
      nlinarith
    calc Real.sqrt (‖emp2dGradX p.fst‖ ^ 2 + ‖emp2dGradZ p.snd‖ ^ 2)
        ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hL : ∀ p₁ p₂ : WithLp 2 (E₂ × E₂),
      |jointLoss emp2dLoss p₁ - jointLoss emp2dLoss p₂| ≤ 3 * ‖p₁ - p₂‖ := by
    intro p₁ p₂
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ ((emp2dLoss_contDiff 1).differentiable one_ne_zero p).hasFDerivAt.differentiableAt)
      (fun p _ ↦ by
        have hgd : ‖fderiv ℝ (jointLoss emp2dLoss) p‖ = ‖gradient (jointLoss emp2dLoss) p‖ := by
          rw [gradient, LinearIsometryEquiv.norm_map]
        rw [hgd]; exact hgrad_norm p)
      (mem_univ p₂) (mem_univ p₁)
    simpa [Real.norm_eq_abs] using h
  have hβ : ∀ p₁ p₂ : WithLp 2 (E₂ × E₂),
      ‖gradient (jointLoss emp2dLoss) p₁ - gradient (jointLoss emp2dLoss) p₂‖ ≤ 2 * ‖p₁ - p₂‖ := by
    intro p₁ p₂
    rw [emp2dLoss_gradient, emp2dLoss_gradient,
      withLp2_eq_of_parts (p := WithLp.toLp 2 (emp2dGradX p₁.fst, emp2dGradZ p₁.snd) -
          WithLp.toLp 2 (emp2dGradX p₂.fst, emp2dGradZ p₂.snd))
        (q := WithLp.toLp 2 (emp2dGradX p₁.fst - emp2dGradX p₂.fst,
          emp2dGradZ p₁.snd - emp2dGradZ p₂.snd)) (by simp) (by simp)]
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hx_sub : ‖emp2dGradX p₁.fst - emp2dGradX p₂.fst‖ ^ 2 ≤ 4 * ‖p₁.fst - p₂.fst‖ ^ 2 := by
      have heq : emp2dGradX p₁.fst - emp2dGradX p₂.fst =
          vecE₂ (2 * (Real.sin (p₁.fst 0) - Real.sin (p₂.fst 0)))
            (2 * (Real.sin (p₁.fst 1) - Real.sin (p₂.fst 1))) := by
        ext i; fin_cases i <;> simp [emp2dGradX, vecE₂] <;> ring
      rw [heq, norm_sq_vecE₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |Real.sin (p₁.fst 0) - Real.sin (p₂.fst 0)| ≤ |p₁.fst 0 - p₂.fst 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (p₁.fst 0) (p₂.fst 0)
      have h1 : |Real.sin (p₁.fst 1) - Real.sin (p₂.fst 1)| ≤ |p₁.fst 1 - p₂.fst 1| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (p₁.fst 1) (p₂.fst 1)
      have hsq0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simp only [sq_abs, PiLp.sub_apply, Real.norm_eq_abs] at hsq0 hsq1 ⊢
      nlinarith
    have hz_sub : ‖emp2dGradZ p₁.snd - emp2dGradZ p₂.snd‖ ^ 2 ≤
        (1 / 16 : ℝ) * ‖p₁.snd - p₂.snd‖ ^ 2 := by
      have heq : emp2dGradZ p₁.snd - emp2dGradZ p₂.snd =
          vecE₂ ((1 / 4 : ℝ) * (Real.sin (p₁.snd 0) - Real.sin (p₂.snd 0)))
            ((1 / 4 : ℝ) * (Real.sin (p₁.snd 1) - Real.sin (p₂.snd 1))) := by
        ext i; fin_cases i <;> simp [emp2dGradZ, vecE₂] <;> ring
      rw [heq, norm_sq_vecE₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |Real.sin (p₁.snd 0) - Real.sin (p₂.snd 0)| ≤ |p₁.snd 0 - p₂.snd 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (p₁.snd 0) (p₂.snd 0)
      have h1 : |Real.sin (p₁.snd 1) - Real.sin (p₂.snd 1)| ≤ |p₁.snd 1 - p₂.snd 1| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (p₁.snd 1) (p₂.snd 1)
      have hsq0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simp only [sq_abs, PiLp.sub_apply, Real.norm_eq_abs] at hsq0 hsq1 ⊢
      nlinarith
    have htot : ‖emp2dGradX p₁.fst - emp2dGradX p₂.fst‖ ^ 2 +
        ‖emp2dGradZ p₁.snd - emp2dGradZ p₂.snd‖ ^ 2 ≤ (2 * ‖p₁ - p₂‖) ^ 2 := by
      have hnorm : ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 := by
        have hp : p₁ - p₂ = WithLp.toLp 2 (p₁.fst - p₂.fst, p₁.snd - p₂.snd) :=
          WithLp.ofLp_injective 2 rfl
        rw [hp, WithLp.prod_norm_sq_eq_of_L2]
        simp
      nlinarith [sq_nonneg ‖p₁.snd - p₂.snd‖]
    calc Real.sqrt (‖emp2dGradX p₁.fst - emp2dGradX p₂.fst‖ ^ 2 +
          ‖emp2dGradZ p₁.snd - emp2dGradZ p₂.snd‖ ^ 2)
        ≤ Real.sqrt ((2 * ‖p₁ - p₂‖) ^ 2) := Real.sqrt_le_sqrt htot
      _ = 2 * ‖p₁ - p₂‖ := Real.sqrt_sq (by positivity)
  have hsc : ∀ z : E₂, StrongConvexOn emp2dX 1 (fun x : E₂ ↦ emp2dLoss x z) := by
    intro z
    rw [strongConvexOn_iff_convex]
    have hmem_coord : ∀ (i : Fin 2) {x : E₂}, x ∈ emp2dX → x i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i x hx
      rw [emp2dX, Metric.mem_closedBall, dist_zero_right] at hx
      have hi : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact abs_le.mp (hi.trans hx)
    have hcomp (i : Fin 2) : ConvexOn ℝ emp2dX
        (fun x : E₂ ↦ 2 * (1 - Real.cos (x i)) - (1 / 2 : ℝ) * (x i) ^ 2) := by
      refine ⟨emp2dX_isDecisionSet.convex, fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hconv := convexOn_two_sub_cos_sub_half_sq.2 (hmem_coord i hu) (hmem_coord i hv) ha hb hab
      simpa [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] using hconv
    have hsum := ((hcomp 0).add (hcomp 1)).add (convexOn_const
      ((1 / 4 : ℝ) * ((1 - Real.cos (z 0)) + (1 - Real.cos (z 1)))) emp2dX_isDecisionSet.convex)
    refine hsum.congr fun x _ ↦ ?_
    have hn : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [Pi.add_apply, emp2dLoss, hn]
    ring
  have hW : ∀ x x' : E₂, wasserstein1 (emp2dD x) (emp2dD x') ≤ (1 / 16 : ℝ) * ‖x - x'‖ := by
    intro x x'
    calc wasserstein1 (emp2dD x) (emp2dD x') ≤ ‖emp2dA‖ * ‖x - x'‖ :=
          wasserstein1_locationScale_le emp2d_isLocationScale x x'
      _ = (1 / 16 : ℝ) * ‖x - x'‖ := by rw [norm_emp2dA]
  rw [standingAssumptions_iff]
  exact ⟨emp2dLoss_contDiff 1, ⟨by norm_num, hL⟩, ⟨by norm_num, hβ⟩, ⟨zero_lt_one, hsc⟩,
    ⟨by norm_num, fun x ↦ isFiniteFirstMomentProb_of_isLocationScaleFamily
      emp2d_isLocationScale x, fun x _ x' _ ↦ hW x x'⟩⟩

/-- Mixture dominance (`IsMixtureDominant`) for the 2D continuous witness `(emp2dX, emp2dLoss,
emp2dD)` using the box support `[-9/16, 9/16]^2 ⊆ [-1, 1]^2`. -/
theorem emp2d_isMixtureDominant : IsMixtureDominant emp2dX emp2dLoss emp2dD := by
  have hintD : ∀ x ∈ emp2dX, ∀ y ∈ emp2dX, Integrable (emp2dLoss x) (emp2dD y) :=
    fun x _ y _ ↦ emp2d_standing.integrable_loss x (emp2d_standing.prob_D y)
  rw [isMixtureDominant_iff_linear hintD]
  intro x _ v hv w hw s hs₀ hs₁
  have hmeas : ∀ y : E₂, AEMeasurable (fun ζ : E₂ ↦ ζ + emp2dA y) emp2dP :=
    fun y ↦ (measurable_id.add_const (emp2dA y)).aemeasurable
  have hcont : Continuous (emp2dLoss x) := by
    unfold emp2dLoss
    refine continuous_const.add (continuous_const.mul ((continuous_const.sub
      (Real.continuous_cos.comp (projE₂ 0).continuous)).add (continuous_const.sub
      (Real.continuous_cos.comp (projE₂ 1).continuous))))
  have hmap : ∀ y : E₂, ∫ z, emp2dLoss x z ∂(emp2dD y) =
      ∫ ζ, emp2dLoss x (ζ + emp2dA y) ∂emp2dP := fun y ↦ by
    rw [emp2dD, integral_map (hmeas y) hcont.aestronglyMeasurable]
  have hintP : ∀ y : E₂, Integrable (fun ζ : E₂ ↦ emp2dLoss x (ζ + emp2dA y)) emp2dP :=
    fun y ↦ (integrable_map_measure hcont.aestronglyMeasurable (hmeas y)).mp
      (emp2d_standing.integrable_loss x (emp2d_standing.prob_D y))
  rw [hmap, hmap, hmap, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hintP v).const_mul s) ((hintP w).const_mul (1 - s))]
  refine integral_mono_ae (hintP (s • v + (1 - s) • w))
    (((hintP v).const_mul s).add ((hintP w).const_mul (1 - s))) ?_
  refine ae_emp2dP_mem_box.mono fun ζ hζ ↦ ?_
  have hbox_pt : ∀ (i : Fin 2) {u : E₂}, u ∈ emp2dX → (ζ + emp2dA u) i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i u hu
    rw [emp2dX, Metric.mem_closedBall, dist_zero_right] at hu
    have hui : |u i| ≤ 1 := (show |u i| ≤ ‖u‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i).trans hu
    have hζi' : -(1 / 2 : ℝ) ≤ ζ i ∧ ζ i ≤ 1 / 2 := by
      have h := hζ i; norm_num at h; exact h
    have hζi : |ζ i| ≤ 1 / 2 := abs_le.mpr hζi'
    have hsum : |(ζ + emp2dA u) i| ≤ 9 / 16 := by
      simp only [PiLp.add_apply, emp2dA, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul]
      calc |ζ i + (1 / 16 : ℝ) * u i| ≤ |ζ i| + |(1 / 16 : ℝ) * u i| := abs_add_le _ _
        _ ≤ 1 / 2 + (1 / 16 : ℝ) * 1 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
            have hmul : (1 / 16 : ℝ) * |u i| ≤ (1 / 16 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hui (by norm_num)
            linarith [hmul, hζi]
        _ = 9 / 16 := by norm_num
    exact abs_le.mp (hsum.trans (by norm_num))
  have hc0 := convexOn_one_sub_cos_Icc.2 (hbox_pt 0 hv) (hbox_pt 0 hw) hs₀.le
    (sub_nonneg.mpr hs₁.le) (add_sub_cancel s 1)
  have hc1 := convexOn_one_sub_cos_Icc.2 (hbox_pt 1 hv) (hbox_pt 1 hw) hs₀.le
    (sub_nonneg.mpr hs₁.le) (add_sub_cancel s 1)
  have hlin0 : (ζ + emp2dA (s • v + (1 - s) • w)) 0 =
      s * (ζ + emp2dA v) 0 + (1 - s) * (ζ + emp2dA w) 0 := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlin1 : (ζ + emp2dA (s • v + (1 - s) • w)) 1 =
      s * (ζ + emp2dA v) 1 + (1 - s) * (ζ + emp2dA w) 1 := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [emp2dLoss, hlin0, hlin1]
  simp only [smul_eq_mul] at hc0 hc1
  linarith

/-- Smoothness of `performativeRisk emp2dLoss emp2dD` via
`isSmoothPerformativeRisk_of_isLocationScaleFamily`. -/
theorem emp2d_isSmoothPerformativeRisk :
    IsSmoothPerformativeRisk emp2dLoss emp2dD
      (2 * (1 + ‖emp2dA‖ ^ 2)) (2 * (1 + ‖emp2dA‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  refine isSmoothPerformativeRisk_of_isLocationScaleFamily emp2d_standing emp2d_isLocationScale
    (emp2dLoss_contDiff 2) zero_le_two fun p₁ p₂ ↦ ?_
  rw [fderiv_emp2dLoss_grad p₁, fderiv_emp2dLoss_grad p₂, ContinuousLinearMap.opNorm_le_iff
    (mul_nonneg zero_le_two (norm_nonneg _))]
  intro q
  have hsq : ‖(emp2dHess p₁.fst p₁.snd - emp2dHess p₂.fst p₂.snd) q‖ ^ 2 ≤
      (2 * ‖p₁ - p₂‖ * ‖q‖) ^ 2 := by
    let dx := q.fst
    let dz := q.snd
    have hq_sq : ‖dx‖ ^ 2 + ‖dz‖ ^ 2 = ‖q‖ ^ 2 := by
      have heq : q = WithLp.toLp 2 (dx, dz) := WithLp.ofLp_injective 2 rfl
      rw [heq, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have heq : (emp2dHess p₁.fst p₁.snd - emp2dHess p₂.fst p₂.snd) q =
        WithLp.toLp 2
          (vecE₂ (2 * (Real.cos (p₁.fst 0) - Real.cos (p₂.fst 0)) * dx 0)
              (2 * (Real.cos (p₁.fst 1) - Real.cos (p₂.fst 1)) * dx 1),
            vecE₂ ((1 / 4 : ℝ) * (Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)) * dz 0)
              ((1 / 4 : ℝ) * (Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)) * dz 1)) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> ext i <;> fin_cases i <;>
        simp [emp2dHess, projE₂_apply, vecE₂, dx, dz] <;> ring
    rw [heq, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_sq_vecE₂]
    have hc (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
    have hp_sq : ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 := by
      have hp : p₁ - p₂ = WithLp.toLp 2 (p₁.fst - p₂.fst, p₁.snd - p₂.snd) :=
        WithLp.ofLp_injective 2 rfl
      rw [hp, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hfst_le : ‖p₁.fst - p₂.fst‖ ≤ ‖p₁ - p₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (p₁ - p₂))]
      exact Real.sqrt_le_sqrt (by rw [hp_sq]; linarith [sq_nonneg ‖p₁.snd - p₂.snd‖])
    have hsnd_le : ‖p₁.snd - p₂.snd‖ ≤ ‖p₁ - p₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (p₁ - p₂))]
      exact Real.sqrt_le_sqrt (by rw [hp_sq]; linarith [sq_nonneg ‖p₁.fst - p₂.fst‖])
    have hx0 : |Real.cos (p₁.fst 0) - Real.cos (p₂.fst 0)| ≤ ‖p₁ - p₂‖ :=
      (hc _ _).trans ((show |p₁.fst 0 - p₂.fst 0| ≤ ‖p₁.fst - p₂.fst‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁.fst - p₂.fst) 0).trans hfst_le)
    have hx1 : |Real.cos (p₁.fst 1) - Real.cos (p₂.fst 1)| ≤ ‖p₁ - p₂‖ :=
      (hc _ _).trans ((show |p₁.fst 1 - p₂.fst 1| ≤ ‖p₁.fst - p₂.fst‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁.fst - p₂.fst) 1).trans hfst_le)
    have hz0 : |Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)| ≤ ‖p₁ - p₂‖ :=
      (hc _ _).trans ((show |p₁.snd 0 - p₂.snd 0| ≤ ‖p₁.snd - p₂.snd‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁.snd - p₂.snd) 0).trans hsnd_le)
    have hz1 : |Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)| ≤ ‖p₁ - p₂‖ :=
      (hc _ _).trans ((show |p₁.snd 1 - p₂.snd 1| ≤ ‖p₁.snd - p₂.snd‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁.snd - p₂.snd) 1).trans hsnd_le)
    have hdx_sq : dx 0 ^ 2 + dx 1 ^ 2 = ‖dx‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hdz_sq : dz 0 ^ 2 + dz 1 ^ 2 = ‖dz‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsx0 : (Real.cos (p₁.fst 0) - Real.cos (p₂.fst 0)) ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have hsx1 : (Real.cos (p₁.fst 1) - Real.cos (p₂.fst 1)) ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx1 2
    have hsz0 : (Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)) ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz0 2
    have hsz1 : (Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)) ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz1 2
    calc (2 * (Real.cos (p₁.fst 0) - Real.cos (p₂.fst 0)) * dx 0) ^ 2 +
            (2 * (Real.cos (p₁.fst 1) - Real.cos (p₂.fst 1)) * dx 1) ^ 2 +
          (((1 / 4 : ℝ) * (Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)) * dz 0) ^ 2 +
            ((1 / 4 : ℝ) * (Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)) * dz 1) ^ 2)
        = 4 * (Real.cos (p₁.fst 0) - Real.cos (p₂.fst 0)) ^ 2 * dx 0 ^ 2 +
            4 * (Real.cos (p₁.fst 1) - Real.cos (p₂.fst 1)) ^ 2 * dx 1 ^ 2 +
          ((1 / 16 : ℝ) * (Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)) ^ 2 * dz 0 ^ 2 +
            (1 / 16 : ℝ) * (Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)) ^ 2 * dz 1 ^ 2) := by
          ring
      _ ≤ 4 * ‖p₁ - p₂‖ ^ 2 * dx 0 ^ 2 + 4 * ‖p₁ - p₂‖ ^ 2 * dx 1 ^ 2 +
            (4 * ‖p₁ - p₂‖ ^ 2 * dz 0 ^ 2 + 4 * ‖p₁ - p₂‖ ^ 2 * dz 1 ^ 2) := by
          have ha0 : (1 / 16 : ℝ) * (Real.cos (p₁.snd 0) - Real.cos (p₂.snd 0)) ^ 2 ≤
              4 * ‖p₁ - p₂‖ ^ 2 := by linarith [hsz0, sq_nonneg ‖p₁ - p₂‖]
          have ha1 : (1 / 16 : ℝ) * (Real.cos (p₁.snd 1) - Real.cos (p₂.snd 1)) ^ 2 ≤
              4 * ‖p₁ - p₂‖ ^ 2 := by linarith [hsz1, sq_nonneg ‖p₁ - p₂‖]
          nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dz 0), sq_nonneg (dz 1)]
      _ = 4 * ‖p₁ - p₂‖ ^ 2 * ((dx 0 ^ 2 + dx 1 ^ 2) + (dz 0 ^ 2 + dz 1 ^ 2)) := by ring
      _ = (2 * ‖p₁ - p₂‖ * ‖q‖) ^ 2 := by rw [hdx_sq, hdz_sq, hq_sq]; ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform loss bound `|emp2dLoss x z| ≤ 9` for all `x ∈ emp2dX` and `z : E₂`. -/
theorem emp2dLoss_abs_le_nine : ∀ x ∈ emp2dX, ∀ z : E₂, |emp2dLoss x z| ≤ 9 := by
  intro x _ z
  have h1 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ 2 := fun t ↦
    ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩
  have hnn : 0 ≤ emp2dLoss x z := by
    dsimp [emp2dLoss]
    linarith [(h1 (x 0)).1, (h1 (x 1)).1, (h1 (z 0)).1, (h1 (z 1)).1]
  have hub : emp2dLoss x z ≤ 9 := by
    dsimp [emp2dLoss]
    linarith [(h1 (x 0)).2, (h1 (x 1)).2, (h1 (z 0)).2, (h1 (z 1)).2]
  rw [abs_of_nonneg hnn]
  exact hub

/-- Finite gradient variance for `(emp2dX, 1 / 2, emp2dD, emp2dA, emp2dLoss)` via
`hasFiniteGradVariance_of_standingAssumptions`. -/
theorem emp2d_hasFiniteGradVariance (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : E₂) {p₀ : Measure E₂}
    (hp₀ : IsFiniteFirstMomentProb p₀) :
    HasFiniteGradVariance emp2dX (1 / 2) emp2dD emp2dA emp2dLoss η n x₁ p₀
      (Real.sqrt (2 * ((3 : ℝ) ^ 2 + ‖emp2dA‖ ^ 2 * (3 : ℝ) ^ 2))) :=
  hasFiniteGradVariance_of_standingAssumptions emp2d_standing (by norm_num) (by norm_num)
    (by norm_num) emp2dA η n x₁ hp₀

/-- **Joint 2D continuous-measure instantiation of `fo_convergence_repaired_of_log_epoch`**:
on the non-atomic continuous 2D location-scale family `(emp2dX, emp2dLoss, emp2dD, emp2dP, emp2dA)`,
Algorithm 2 achieves the one-epoch contraction bound for all `T : ℕ`. -/
theorem emp2d_fo_convergence :
    let α := (1 : ℝ) - 2 * (1 / 16 : ℝ) * 2
    let G := (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2)
    let σ := Real.sqrt (2 * ((3 : ℝ) ^ 2 + ‖emp2dA‖ ^ 2 * (3 : ℝ) ^ 2))
    let η_c := α / (4 * G ^ 2)
    let n_c := max 1 (Nat.ceil (Real.log (((2 : ℝ) * Real.sqrt (1 + ‖emp2dA‖ ^ 2) *
        (maxWasserstein1 emp2dX emp2dD emp2dP +
          (1 / 16 : ℝ) * η_c * 3 * (1 + ‖emp2dA‖) / (1 - (1 / 2 : ℝ)) ^ 2) + ‖emp2dA‖ * 3) /
        (Real.sqrt (α * η_c) * σ)) / Real.log (1 / (1 / 2 : ℝ))))
    ∀ T : ℕ,
      (∫ ω, ‖foIter emp2dX (1 / 2) emp2dD emp2dA emp2dLoss (fun _ ↦ η_c) (fun _ ↦ n_c)
            0 emp2dP (T + 1) ω - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2
          ∂foPathLaw emp2dX emp2dX_isDecisionSet.nonempty emp2dX_isDecisionSet.isClosed
            emp2dX_isDecisionSet.convex emp2dLoss emp2dD 3 2 1 (1 / 16) emp2d_standing
            (measurable_D_of_isLocationScaleFamily emp2d_isLocationScale) (1 / 2)
            (by norm_num) (by norm_num) emp2dA (fun _ ↦ η_c) (fun _ ↦ n_c) 0 emp2dP (T + 1)) ≤
        (1 / (1 + η_c * α)) *
          (∫ ω₀, ‖foIter emp2dX (1 / 2) emp2dD emp2dA emp2dLoss (fun _ ↦ η_c) (fun _ ↦ n_c)
                0 emp2dP T ω₀ - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2
            ∂foPathLaw emp2dX emp2dX_isDecisionSet.nonempty emp2dX_isDecisionSet.isClosed
              emp2dX_isDecisionSet.convex emp2dLoss emp2dD 3 2 1 (1 / 16) emp2d_standing
              (measurable_D_of_isLocationScaleFamily emp2d_isLocationScale) (1 / 2)
              (by norm_num) (by norm_num) emp2dA (fun _ ↦ η_c) (fun _ ↦ n_c) 0 emp2dP T) +
          4 * η_c ^ 2 * σ ^ 2 / (1 + η_c * α) := by
  intro α G σ η_c n_c T
  have hα : 0 < α := by dsimp [α]; norm_num
  have hp₀ : IsFiniteFirstMomentProb emp2dP := by
    rw [isFiniteFirstMomentProb_iff]
    exact ⟨instIsProbEmp2dP, TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₂)
      (isBounded_closedBall (x := (0 : E₂)) (r := 1)) (ae_emp2dP_norm_le_one.mono fun ζ hζ ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hζ)⟩
  exact fo_convergence_repaired_of_log_epoch emp2dX_isDecisionSet emp2d_standing
    emp2d_isMixtureDominant emp2d_isSmoothPerformativeRisk emp2d_isLocationScale
    hα (by norm_num) (by norm_num) emp2dX_isDecisionSet.zero_mem hp₀
    (show 0 < η_c by dsimp [η_c, α, G]; positivity) le_rfl (le_max_left 1 _)
    (emp2d_hasFiniteGradVariance (fun _ ↦ η_c) (fun _ ↦ n_c) 0 hp₀)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))) T

/-- **Joint 2D continuous-measure instantiation of repaired Corollary 2
(`fo_superEpoch_convergence_concrete`)**:
on the same non-atomic continuous 2D location-scale family, Algorithm 2 with the step-decay
super-epoch schedule attains `MSE ≤ 1 / 100` within the explicit `O((G/α)^2 log + σ^2/(α^2 ε))`
epoch budget. -/
theorem emp2d_fo_superEpoch_convergence :
    let α := (1 : ℝ) - 2 * (1 / 16 : ℝ) * 2
    let G := (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2)
    let σ := Real.sqrt (2 * ((3 : ℝ) ^ 2 + ‖emp2dA‖ ^ 2 * (3 : ℝ) ^ 2))
    let ε := (1 / 100 : ℝ)
    let R₀ := (2 : ℝ)
    let ηSup : ℕ → ℝ := fun k ↦ (α / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k
    let TSup : ℕ → ℕ := fun k ↦
      if k ≤ 1 then max 1 (Nat.ceil (2 / (α * ηSup 1) * Real.log (2 * R₀ / ε)))
      else max 1 (Nat.ceil (2 * Real.log 4 / (α * ηSup k)))
    let K := max 1 (Nat.ceil (1 + Real.logb 2 (16 * ηSup 1 * σ ^ 2 / (α * ε))))
    let nSup : ℕ → ℕ := fun k ↦
      max 1 (Nat.ceil (Real.log ((2 * Real.sqrt (1 + ‖emp2dA‖ ^ 2) *
        (maxWasserstein1 emp2dX emp2dD emp2dP +
          (1 / 16 : ℝ) * ηSup 1 * 3 * (1 + ‖emp2dA‖) / (1 - (1 / 2 : ℝ)) ^ 2) + ‖emp2dA‖ * 3) /
        (Real.sqrt (α * ηSup k) * σ)) / Real.log (1 / (1 / 2 : ℝ))))
    let η := superEpochMap ηSup TSup K
    let n := superEpochMap nSup TSup K
    (∫ ω, ‖foIter emp2dX (1 / 2) emp2dD emp2dA emp2dLoss η n 0 emp2dP
            (superEpochStart TSup K) ω - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2
        ∂foPathLaw emp2dX emp2dX_isDecisionSet.nonempty emp2dX_isDecisionSet.isClosed
          emp2dX_isDecisionSet.convex emp2dLoss emp2dD 3 2 1 (1 / 16) emp2d_standing
          (measurable_D_of_isLocationScaleFamily emp2d_isLocationScale) (1 / 2)
          (by norm_num) (by norm_num) emp2dA η n 0 emp2dP (superEpochStart TSup K)) ≤ ε ∧
    (superEpochStart TSup K : ℝ) ≤
      8 * (G / α) ^ 2 * max 0 (Real.log (2 * R₀ / ε)) +
        256 * Real.log 4 * σ ^ 2 / (α ^ 2 * ε) + 1 := by
  have hR₀ : ‖(0 : E₂) - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2 < 2 := by
    have hxStar : performativeOpt emp2dX emp2dLoss emp2dD ∈ emp2dX :=
      (performativeOpt_isPerformativelyOptimal emp2dX_isDecisionSet emp2d_standing
        emp2d_isMixtureDominant (by norm_num : (0 : ℝ) < 1 - 2 * (1 / 16) * 2)).mem
    rw [emp2dX, Metric.mem_closedBall, dist_zero_right] at hxStar
    rw [zero_sub, norm_neg]
    exact (pow_le_pow_left₀ (norm_nonneg _) hxStar 2).trans_lt (by norm_num)
  have hp₀ : IsFiniteFirstMomentProb emp2dP := by
    rw [isFiniteFirstMomentProb_iff]
    exact ⟨instIsProbEmp2dP, TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₂)
      (isBounded_closedBall (x := (0 : E₂)) (r := 1)) (ae_emp2dP_norm_le_one.mono fun ζ hζ ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hζ)⟩
  exact fo_superEpoch_convergence_concrete emp2dX_isDecisionSet emp2d_standing
    emp2d_isMixtureDominant emp2d_isSmoothPerformativeRisk emp2d_isLocationScale
    (by norm_num) (by norm_num) (by norm_num)
    emp2dX_isDecisionSet.zero_mem hp₀ (by norm_num) hR₀
    (emp2d_hasFiniteGradVariance _ _ 0 hp₀)

/-- Bounded loss `IsBoundedLossOn emp2dX emp2dLoss 9`. -/
theorem emp2d_isBoundedLossOn : IsBoundedLossOn emp2dX emp2dLoss 9 :=
  isBoundedLossOn_iff.mpr ⟨by norm_num, emp2dLoss_abs_le_nine⟩

private lemma emp2dP_isFiniteFirstMomentProb : IsFiniteFirstMomentProb emp2dP := by
  rw [isFiniteFirstMomentProb_iff]
  exact ⟨instIsProbEmp2dP, TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₂)
    (isBounded_closedBall (x := (0 : E₂)) (r := 1)) (ae_emp2dP_norm_le_one.mono fun ζ hζ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ)⟩

private lemma emp2d_H_le_three : (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ 3 := by
  rw [norm_emp2dA]
  have hrpow : (1 + (1 / 16 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + (1 / 16 : ℝ) ^ 2) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
  nlinarith

/-- **Joint 2D continuous-measure instantiation of repaired Theorem 1
(`zo_convergence_repaired`)**: on `(emp2dX, emp2dLoss, emp2dD)` (`r = R = 1`, `ℓ_* = 9`, `L = 3`,
`β = 2`, `ξ = 1`, `γ = 1 / 16`, `α = 3 / 4`), with `δ = 1 / 16`, `lam = 1 / 2`, `x₁ = 0`, and
`p₀ = emp2dP`, Algorithm 1 satisfies `zo_convergence_repaired` for every `t ≥ 1`. -/
theorem emp2d_zo_convergence :
    let α := (1 : ℝ) - 2 * (1 / 16 : ℝ) * 2
    let G := (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2)
    let δ := (1 / 16 : ℝ)
    let η : ℕ → ℝ := fun t ↦ 4 / (α * (t : ℝ))
    let n : ℕ → ℕ := fun t ↦
      max 1 (Nat.ceil (Real.log ((((Module.finrank ℝ E₂ : ℝ) / δ) *
          (maxWasserstein1On emp2dX emp2dD emp2dP +
            ((1 / 16 : ℝ) / (1 - (1 / 2 : ℝ))) *
              (4 * (Module.finrank ℝ E₂ : ℝ) * 9 / (α * δ) + 2 * δ))) /
        Real.sqrt (η t * (α / (3 : ℝ) ^ 2) *
          (9 ^ 2 * (Module.finrank ℝ E₂ : ℝ) ^ 2 / (4 * δ ^ 2)))) /
        Real.log (1 / (1 / 2 : ℝ))))
    ∀ t : ℕ, 1 ≤ t →
      (∫ w, ‖zoIter emp2dX δ η emp2dLoss 0 t w - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2
          ∂zoPathLaw emp2dX δ (1 / 2) n η emp2dP emp2dLoss emp2dD 0 t) ≤
        2 * max (α ^ 2 * δ ^ 2 * ‖(0 : E₂) - perturbedOpt emp2dX δ emp2dLoss emp2dD‖ ^ 2)
            (64 * (Module.finrank ℝ E₂ : ℝ) ^ 2 * 9 ^ 2) /
          ((t : ℝ) * α ^ 2 * δ ^ 2) +
        2 * δ ^ 2 * ((1 + G / α) * ‖performativeOpt emp2dX emp2dLoss emp2dD‖ + G / α) ^ 2 := by
  intro α G δ η n t ht
  have hx₁ : (0 : E₂) ∈ (1 - δ) • emp2dX :=
    ⟨0, emp2dX_isDecisionSet.zero_mem, smul_zero _⟩
  have hδH : (2 * (1 + ‖emp2dA‖ ^ 2) ^ ((3 : ℝ) / 2)) * δ ≤ α / 2 := by
    have h1 := emp2d_H_le_three
    have h2 : α = 3 / 4 := by dsimp [α]; norm_num
    nlinarith
  exact zo_convergence_repaired emp2dX_isDecisionSet le_rfl emp2d_standing
    emp2d_isMixtureDominant emp2d_isSmoothPerformativeRisk emp2d_isBoundedLossOn
    (by norm_num) (by dsimp [δ]; norm_num) (by dsimp [δ]; norm_num) hδH
    (by norm_num) (by norm_num) hx₁ emp2dP_isFiniteFirstMomentProb (fun _ _ ↦ rfl)
    (fun s _ ↦ le_max_left 1 _)
    (fun s _ ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))) t ht

/-- **Joint 2D continuous-measure instantiation of repaired Corollary 1
(`zo_sample_complexity_repaired`)**: for `ε = 1 / 100`, Algorithm 1 on `(emp2dX, emp2dLoss,
emp2dD)` with `x₁ = 0` and `p₀ = emp2dP` reaches `MSE ≤ 1 / 100` at the repaired threshold `t`. -/
theorem emp2d_zo_sample_complexity :
    let α := (1 : ℝ) - 2 * (1 / 16 : ℝ) * 2
    let G := (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2)
    let ε := (1 / 100 : ℝ)
    let δ := α * Real.sqrt (ε / 4) / ((α + G) * 1 + G)
    let η : ℕ → ℝ := fun t ↦ 4 / (α * (t : ℝ))
    let n : ℕ → ℕ := fun t ↦
      max 1 (Nat.ceil (Real.log ((((Module.finrank ℝ E₂ : ℝ) / δ) *
          (maxWasserstein1On emp2dX emp2dD emp2dP +
            ((1 / 16 : ℝ) / (1 - (1 / 2 : ℝ))) *
              (4 * (Module.finrank ℝ E₂ : ℝ) * 9 / (α * δ) + 2 * δ))) /
        Real.sqrt (η t * (α / (3 : ℝ) ^ 2) *
          (9 ^ 2 * (Module.finrank ℝ E₂ : ℝ) ^ 2 / (4 * δ ^ 2)))) /
        Real.log (1 / (1 / 2 : ℝ))))
    let t := max 1 (Nat.ceil (max (16 * α ^ 2 * ε * 1 ^ 2)
      (1024 * ((α + G) * 1 + G) ^ 2 * 9 ^ 2 * (Module.finrank ℝ E₂ : ℝ) ^ 2) / (α ^ 4 * ε ^ 2)))
    (∫ w, ‖zoIter emp2dX δ η emp2dLoss 0 t w - performativeOpt emp2dX emp2dLoss emp2dD‖ ^ 2
        ∂zoPathLaw emp2dX δ (1 / 2) n η emp2dP emp2dLoss emp2dD 0 t) ≤ ε := by
  intro α G ε δ η n t
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  have hG_nn : 0 ≤ G := by positivity
  have hden_pos : 0 < (α + G) * 1 + G := by linarith
  have hε₁ : ε < 4 * ((1 + G / α) * 1 + G / α) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + G / α) * 1 + G / α := by
      have : 0 ≤ G / α := div_nonneg hG_nn hα_pos.le
      linarith
    have hε_eq : ε = 1 / 100 := rfl
    nlinarith
  have hδH : (2 * (1 + ‖emp2dA‖ ^ 2) ^ ((3 : ℝ) / 2)) * δ ≤ α / 2 := by
    have hsqrt : Real.sqrt (ε / 4) = 1 / 20 := by
      rw [show ε / 4 = (1 / 20 : ℝ) ^ 2 by dsimp [ε]; norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hden_ge : α ≤ (α + G) * 1 + G := by linarith
    have hδ_le : δ ≤ 1 / 20 := by
      dsimp [δ]; rw [hsqrt, div_le_iff₀ hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    have hH_nn : 0 ≤ (2 : ℝ) * (1 + ‖emp2dA‖ ^ 2) ^ ((3 : ℝ) / 2) := by positivity
    have hα_eq : α = 3 / 4 := by dsimp [α]; norm_num
    nlinarith [emp2d_H_le_three]
  have hx₁ : (0 : E₂) ∈ (1 - δ) • emp2dX :=
    ⟨0, emp2dX_isDecisionSet.zero_mem, smul_zero _⟩
  exact zo_sample_complexity_repaired emp2dX_isDecisionSet le_rfl emp2d_standing
    emp2d_isMixtureDominant emp2d_isSmoothPerformativeRisk emp2d_isBoundedLossOn
    hα_pos (by dsimp [ε]; norm_num) hε₁ rfl hδH (by norm_num) (by norm_num) hx₁
    emp2dP_isFiniteFirstMomentProb (fun _ _ ↦ rfl) (fun _ _ ↦ le_max_left 1 _)
    (fun _ _ ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))

end ContinuousWitness2D

end Papers.arxiv_2204_08281
