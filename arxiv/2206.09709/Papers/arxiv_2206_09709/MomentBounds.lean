module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.PowerWeightedPinsker
public import Papers.arxiv_2206_09709.GaussianMoments
public import Papers.arxiv_2206_09709.L0L1Smoothness
public import Papers.arxiv_2206_09709.SteinDynamics

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Wasserstein Moment Bridges, Expected Gradient Bounds, and Step-Size Estimates

This module connects `p`-Wasserstein distances on `EuclideanSpace ℝ (Fin d)` to potential
gradient integrability and expectation bounds under polynomial gradient growth
(`HasPolyGradGrowth`), both in the exponential-moment regime (`HasExpMoment`, via
Bolley–Villani) and in the power transportation–entropy regime (`HasPowerTransportEntropy`).
It also defines the MSVGD step-size envelope `stepSizeBound` (`\mathcal{M}(x)`), proves its
antitonicity, cleared descent-condition implications, and dimension-free linear reciprocal
bound when `B₂ * d ≤ c_B`, and establishes strict positivity of the Bolley–Villani
transportation constant on `ℝ^d` (`d > 0`).

## Main declarations

* Wasserstein moment & gradient bridges: `measurable_edist_euclidean`,
  `integrable_norm_rpow_of_wassersteinEDist_ne_top`,
  `integral_norm_rpow_eq_wassersteinEDist_rpow`,
  `integrable_norm_gradient_of_wassersteinEDist_ne_top`,
  `integral_norm_gradient_le_of_wassersteinEDist_ne_top`,
  `wassersteinEDist_dirac_zero_le_three`.
* Expected gradient bounds under `HasExpMoment`: `integrable_norm_gradient_of_hasExpMoment`,
  `integral_norm_gradient_le_of_hasExpMoment`,
  `integrable_norm_gradient_msvgdIter_of_hasExpMoment`,
  `integral_norm_gradient_msvgdIter_le_of_hasExpMoment`.
* Expected gradient bounds under `HasPowerTransportEntropy`:
  `integrable_norm_gradient_of_hasPowerTransportEntropy`,
  `integral_norm_gradient_le_of_hasPowerTransportEntropy`,
  `integrable_norm_gradient_msvgdIter_of_hasPowerTransportEntropy`,
  `integral_norm_gradient_msvgdIter_le_of_hasPowerTransportEntropy`.
* Step-size envelope & complexity helpers: `stepSizeBound`, `stepSizeBound_def`,
  `stepSizeBound_apply`, `stepSizeBound_nonneg`, `stepSizeBound_pos`,
  `antitoneOn_stepSizeBound`, `stepSizeBound_anti`, `stepSizeBound_implies_descent_bounds`,
  `stepSizeInvConst`, `stepSizeInvConst_def`, `stepSizeInvConst_apply`, `stepSizeInvConst_pos`,
  `stepSizeInvConst_mono_cB`, `inv_stepSizeBound_le`,
  `bolleyVillaniConst_pos_of_unnormGibbsMeasure`, `bolleyVillaniConst_pos_of_gibbsMeasure`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.09709v1`):
* `\label{lem:exp-grad}`, `\label{eq:muupper}`: `integrable_norm_gradient_of_hasExpMoment`,
  `integral_norm_gradient_le_of_hasExpMoment`,
  `integral_norm_gradient_msvgdIter_le_of_hasExpMoment`.
* `\label{mlem:exp-grad}`, `\label{meq:muupper}`:
  `integrable_norm_gradient_of_hasPowerTransportEntropy`,
  `integral_norm_gradient_le_of_hasPowerTransportEntropy`,
  `integral_norm_gradient_msvgdIter_le_of_hasPowerTransportEntropy`.
* `\label{thm:mainl}`,
  `\label{meq:gamma-final-condl}`: `stepSizeBound`, `antitoneOn_stepSizeBound`,
  `stepSizeBound_implies_descent_bounds`.
* `\label{cor:convergence}`, `\label{eq:gang}`: `stepSizeInvConst`, `stepSizeInvConst_mono_cB`,
  `inv_stepSizeBound_le`, `bolleyVillaniConst_pos_of_unnormGibbsMeasure`,
  `bolleyVillaniConst_pos_of_gibbsMeasure`.

## Implementation notes

* `\label{lem:exp-grad}` and `\label{mlem:exp-grad}` list `(L₀, L₁)`-smoothness in their prose
  statements, while their proofs depend only on polynomial
  gradient growth, the transportation inequality
  (`\label{Tpl-assumption}` or `\label{asp:Tp}`), and mirror-map KL invariance. The formalized
  theorems omit the unused `IsL0L1Smooth` hypothesis so that every explicit assumption is used.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Gradient InnerProductSpace

/-! ### Section 1: Wasserstein Moment and Gradient Integrability Bridge -/

section WassersteinBridge

variable {d : ℕ}

/-- The extended distance on `EuclideanSpace ℝ (Fin d)` is jointly measurable. -/
theorem measurable_edist_euclidean :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) :=
  continuous_edist.measurable

private lemma lintegral_edist_zero_rpow_eq_wassersteinEDist_rpow
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), edist x 0 ^ p ∂μBar =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have h := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p) hp0 ENNReal.ofReal_ne_top
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0) (μ := μBar)
    measurable_edist_left.aemeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le] at h
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist_euclidean, h]

/-- For a probability measure `μBar` on `EuclideanSpace ℝ (Fin d)` and `1 ≤ p`, finiteness of
the `p`-Wasserstein distance to `Measure.dirac 0` implies integrability of `x ↦ ‖x‖ ^ p`. -/
theorem integrable_norm_rpow_of_wassersteinEDist_ne_top
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {p : ℝ} (hp : 1 ≤ p)
    (hw : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≠ ⊤) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μBar := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) :=
    (Real.continuous_rpow_const hp_pos.le).comp continuous_norm
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖‖x‖ ^ p‖ₑ) = fun x ↦ edist x 0 ^ p := by
    ext x
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) p), edist_dist, dist_zero_right,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp_pos.le]
  rw [hasFiniteIntegral_def, hcongr, lintegral_edist_zero_rpow_eq_wassersteinEDist_rpow hp]
  exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hw

/-- When `W_p(μBar, δ_0) ≠ ⊤` (`1 ≤ p`), the `p`-th radial moment `∫ x, ‖x‖ ^ p ∂μBar` equals
`(W_p(μBar, δ_0)).toReal ^ p`. -/
theorem integral_norm_rpow_eq_wassersteinEDist_rpow
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {p : ℝ} (hp : 1 ≤ p)
    (hw : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≠ ⊤) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ p ∂μBar =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0)).toReal ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint := integrable_norm_rpow_of_wassersteinEDist_ne_top hp hw
  have hofReal : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ p ∂μBar) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p),
      ← lintegral_edist_zero_rpow_eq_wassersteinEDist_rpow hp]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp_pos.le]
  have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ p ∂μBar :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p
  rw [← ENNReal.toReal_ofReal hnn, hofReal, ENNReal.toReal_rpow]

/-- Under polynomial gradient growth `HasPolyGradGrowth p C_p V`, finiteness of `W_p(μBar, δ_0)`
for a probability measure `μBar` implies Bochner integrability of `x ↦ ‖gradient V x‖`. -/
theorem integrable_norm_gradient_of_wassersteinEDist_ne_top
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ} (hpoly : HasPolyGradGrowth p C_p V)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    (hw : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≠ ⊤) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient V x‖) μBar := by
  have hint_p := integrable_norm_rpow_of_wassersteinEDist_ne_top hpoly.one_le_p hw
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient V x‖) :=
    continuous_norm.measurable.comp (TauCeti.measurable_gradient V)
  refine ((hint_p.add (integrable_const 1)).const_mul C_p).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hpoly.norm_gradient_le x

/-- Under `HasPolyGradGrowth p C_p V` and `W_p(μBar, δ_0) ≠ ⊤` for a probability measure `μBar`,
`∫ x, ‖gradient V x‖ ∂μBar ≤ C_p * (W_p(μBar, δ_0)).toReal ^ p + C_p`. -/
theorem integral_norm_gradient_le_of_wassersteinEDist_ne_top
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ} (hpoly : HasPolyGradGrowth p C_p V)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    (hw : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≠ ⊤) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖gradient V x‖ ∂μBar ≤
      C_p * (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0)).toReal ^ p +
        C_p := by
  have hint_g := integrable_norm_gradient_of_wassersteinEDist_ne_top hpoly hw
  have hint_p := integrable_norm_rpow_of_wassersteinEDist_ne_top hpoly.one_le_p hw
  calc ∫ x : EuclideanSpace ℝ (Fin d), ‖gradient V x‖ ∂μBar
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), (C_p * ‖x‖ ^ p + C_p) ∂μBar :=
        integral_mono hint_g ((hint_p.const_mul C_p).add (integrable_const C_p))
          fun x ↦ by linarith [hpoly.norm_gradient_le x]
    _ = C_p * (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0)).toReal ^ p +
          C_p := by
        rw [integral_add (hint_p.const_mul C_p) (integrable_const C_p), integral_const_mul,
          integral_const, probReal_univ, one_smul,
          integral_norm_rpow_eq_wassersteinEDist_rpow hpoly.one_le_p hw]

/-- Three-step `p`-Wasserstein triangle inequality from `μBar` to `Measure.dirac 0` via `πBar`
and `μBar₀`. -/
theorem wassersteinEDist_dirac_zero_le_three
    {p : ℝ} (hp : 1 ≤ p) (μBar μBar₀ πBar : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μBar₀] [IsFiniteMeasure πBar] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar πBar +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) πBar μBar₀ +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ (Measure.dirac 0) := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have h1 := TauCeti.wassersteinEDist_triangle measurable_edist_euclidean hp' μBar πBar
    (Measure.dirac 0)
  have h2 := TauCeti.wassersteinEDist_triangle measurable_edist_euclidean hp' πBar μBar₀
    (Measure.dirac 0)
  exact h1.trans ((add_le_add_right h2 _).trans_eq (by ac_rfl))

end WassersteinBridge

/-! ### Section 2 & 3: Expected Gradient Bounds under Transportation Inequalities -/

section GradientMomentBounds

variable {d : ℕ}

private lemma isProbabilityMeasure_map_measurable
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma hasPolyGradGrowth_add_const {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ}
    (hpoly : HasPolyGradGrowth p C_p V) (a : ℝ) :
    HasPolyGradGrowth p C_p (fun x ↦ V x + a) := by
  rw [hasPolyGradGrowth_iff]
  refine ⟨hpoly.one_le_p, hpoly.differentiable.add_const a, fun x ↦ ?_⟩
  have hg : HasGradientAt (fun y ↦ V y + a) (gradient V x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr
      (by simpa using (hpoly.differentiable x).hasGradientAt.hasFDerivAt.add_const a)
  rw [hg.gradient]; exact hpoly.norm_gradient_le x

private lemma klDiv_map_gradient_eq_primal
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (interior Ω)ᶜ = 0) :
    klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) = klDiv μ (primalGibbsMeasure ΨStar V) := by
  have : IsProbabilityMeasure (primalGibbsMeasure ΨStar V) :=
    isProbabilityMeasure_primalGibbsMeasure ΨStar hZ
  rw [← map_gradient_primalGibbsMeasure hΨ V]
  exact hΨ.klDiv_map_eq hμ (primalGibbsMeasure_compl_interior_eq_zero hΨ V)

private lemma integral_norm_gradient_le_of_dual_bounds
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p B₁ B₂ : ℝ} (hpoly : HasPolyGradGrowth p C_p V)
    {μBar μBar₀ πBar : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μBar] [IsProbabilityMeasure μBar₀] [IsProbabilityMeasure πBar]
    (hw₁ : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar πBar ≠ ⊤)
    (hw₂ : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ πBar ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ (Measure.dirac 0) ≠ ⊤)
    (hb₁ : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar πBar).toReal ≤ B₁)
    (hb₂ : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ πBar).toReal ≤ B₂) :
    ∫ x, ‖gradient V x‖ ∂μBar ≤
      C_p * (B₁ + B₂ +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ (Measure.dirac 0)).toReal) ^ p +
        C_p := by
  have hp : 1 ≤ p := hpoly.one_le_p
  have hw₂_comm : TauCeti.wassersteinEDist (ENNReal.ofReal p) πBar μBar₀ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ πBar :=
    TauCeti.wassersteinEDist_comm measurable_edist_euclidean _ _ _
  have hw₂' : TauCeti.wassersteinEDist (ENNReal.ofReal p) πBar μBar₀ ≠ ⊤ := hw₂_comm.symm ▸ hw₂
  have htri := wassersteinEDist_dirac_zero_le_three hp μBar μBar₀ πBar
  have hrhs_ne : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar πBar +
      TauCeti.wassersteinEDist (ENNReal.ofReal p) πBar μBar₀ +
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ (Measure.dirac 0) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hw₁, hw₂'⟩, hw₀⟩
  have hw_μ0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0) ≠ ⊤ :=
    (htri.trans_lt hrhs_ne.lt_top).ne
  have hW_le : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar (Measure.dirac 0)).toReal ≤
      B₁ + B₂ +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μBar₀ (Measure.dirac 0)).toReal := by
    have htr := ENNReal.toReal_mono hrhs_ne htri
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hw₁, hw₂'⟩) hw₀,
      ENNReal.toReal_add hw₁ hw₂', hw₂_comm] at htr
    linarith
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hW_le (zero_lt_one.trans_le hp).le
  refine (integral_norm_gradient_le_of_wassersteinEDist_ne_top hpoly hw_μ0).trans ?_
  linarith [mul_le_mul_of_nonneg_left hpow hpoly.nonneg_const]

private lemma wassersteinEDist_dirac_zero_ne_top_of_hasExpMoment
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) (hexp : HasExpMoment p ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) ν (Measure.dirac 0) ≠ ⊤ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨x₀, s, hs, hint⟩ := hasExpMoment_iff.mp hexp
  have hdist_int : Integrable (fun x ↦ dist x₀ x ^ p) ν := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ dist x₀ x ^ p) :=
      (Real.continuous_rpow_const hp_pos.le).comp (continuous_const.dist continuous_id)
    refine (hint.const_mul s⁻¹).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
    have hexp_ge : s * dist x₀ x ^ p ≤ Real.exp (s * dist x₀ x ^ p) := by
      linarith [Real.add_one_le_exp (s * dist x₀ x ^ p)]
    calc dist x₀ x ^ p = s⁻¹ * (s * dist x₀ x ^ p) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * Real.exp (s * dist x₀ x ^ p) :=
          mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hs.le)
  have hwx₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (Measure.dirac x₀) ν ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist_euclidean,
      TauCeti.eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top
        measurable_edist_right.aemeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hlint : ∫⁻ y, edist x₀ y ^ p ∂ν = ENNReal.ofReal (∫ y, dist x₀ y ^ p ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdist_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)]
      exact lintegral_congr fun _ ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
    rw [hlint]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have hw0 := TauCeti.wassersteinEDist_dirac_left_ne_top measurable_edist_euclidean
    (edist_ne_top 0 x₀) ν hwx₀
  rwa [TauCeti.wassersteinEDist_comm measurable_edist_euclidean]

/-- Under `IsMirrorMap Ω Ψ ΨStar K`, normalizable `V` with `HasExpMoment p (gibbsMeasure V)` and
`HasPolyGradGrowth p C_p V`, and a probability measure `μ` on `interior Ω` with
`klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤`, `‖gradient V‖` is integrable under
`μ.map (gradient Ψ)`. -/
theorem integrable_norm_gradient_of_hasExpMoment
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hexp : HasExpMoment p (gibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (interior Ω)ᶜ = 0) (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤) :
    Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ)) := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ
  have hkl_bar : klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := by
    rwa [klDiv_map_gradient_eq_primal hΨ hZ hμ]
  have hw_μπ := wassersteinEDist_ne_top_of_hasExpMoment
    measurable_edist_euclidean hpoly.one_le_p hexp hkl_bar
  have hw_π0 := wassersteinEDist_dirac_zero_ne_top_of_hasExpMoment hpoly.one_le_p hexp
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist_euclidean
    (ENNReal.one_le_ofReal.mpr hpoly.one_le_p)
    (μ.map (gradient Ψ)) (gibbsMeasure V) (Measure.dirac 0)
  exact integrable_norm_gradient_of_wassersteinEDist_ne_top hpoly
    (htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hw_μπ.lt_top, hw_π0.lt_top⟩)).ne

/-- Expected potential gradient norm bound under `HasExpMoment p (gibbsMeasure V)` and
`HasPolyGradGrowth p C_p V`: bounds `∫ x, ‖gradient V x‖ ∂(μ.map (gradient Ψ))` in terms of
`klDiv μ π`, `klDiv μ₀ π`, and `W_p(μ₀.map (gradient Ψ), δ_0)`. -/
theorem integral_norm_gradient_le_of_hasExpMoment
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hexp : HasExpMoment p (gibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    {μ μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hμ : μ (interior Ω)ᶜ = 0) (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤) :
    ∫ x, ‖gradient V x‖ ∂(μ.map (gradient Ψ)) ≤
      C_p * (bolleyVillaniConst p (gibbsMeasure V) *
        (bolleyVillaniRate p (klDiv μ (primalGibbsMeasure ΨStar V)).toReal +
          bolleyVillaniRate p (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ
  have : IsProbabilityMeasure (μ₀.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ₀
  have hkl_eq := klDiv_map_gradient_eq_primal hΨ hZ hμ
  have hkl₀_eq := klDiv_map_gradient_eq_primal hΨ hZ hμ₀
  have hkl_bar : klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := hkl_eq.symm ▸ hkl
  have hkl₀_bar : klDiv (μ₀.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := hkl₀_eq.symm ▸ hkl₀
  have hbv₁ := wassersteinEDist_toReal_le_bolleyVillaniConst
    measurable_edist_euclidean hpoly.one_le_p hexp hkl_bar
  have hbv₂ := wassersteinEDist_toReal_le_bolleyVillaniConst
    measurable_edist_euclidean hpoly.one_le_p hexp hkl₀_bar
  rw [hkl_eq] at hbv₁; rw [hkl₀_eq] at hbv₂
  simpa only [mul_add] using integral_norm_gradient_le_of_dual_bounds hpoly
    (wassersteinEDist_ne_top_of_hasExpMoment measurable_edist_euclidean
      hpoly.one_le_p hexp hkl_bar)
    (wassersteinEDist_ne_top_of_hasExpMoment measurable_edist_euclidean
      hpoly.one_le_p hexp hkl₀_bar)
    hw₀ hbv₁ hbv₂

/-- Specialization of `integrable_norm_gradient_of_hasExpMoment` along `msvgdIter`. -/
theorem integrable_norm_gradient_msvgdIter_of_hasExpMoment
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hexp : HasExpMoment p (gibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (γ : ℝ) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤) :
    Integrable (fun x ↦ ‖gradient V x‖)
      ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) := by
  have := isProbabilityMeasure_msvgdIter (H₀ := H₀) Ψ ΨStar V γ μ₀ n
  exact integrable_norm_gradient_of_hasExpMoment hΨ hZ hexp hpoly
    (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n) hkl_n

/-- Specialization of `integral_norm_gradient_le_of_hasExpMoment` along `msvgdIter`. -/
theorem integral_norm_gradient_msvgdIter_le_of_hasExpMoment
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hexp : HasExpMoment p (gibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (γ : ℝ) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤) :
    ∫ x, ‖gradient V x‖ ∂((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) ≤
      C_p * (bolleyVillaniConst p (gibbsMeasure V) *
        (bolleyVillaniRate p
            (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal +
          bolleyVillaniRate p (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by
  have := isProbabilityMeasure_msvgdIter (H₀ := H₀) Ψ ΨStar V γ μ₀ n
  exact integral_norm_gradient_le_of_hasExpMoment hΨ hZ hexp hpoly
    (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n) hμ₀ hkl_n hkl₀ hw₀

private lemma wassersteinEDist_ne_top_of_hasPowerTransportEntropy
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {p : ℝ} {c : ℝ≥0} (hTp : HasPowerTransportEntropy p ν c) (hkl : klDiv μ ν ≠ ⊤) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ := by
  have hsq := hTp.wassersteinEDist_sq_le μ hkl
  have hrhs : 2 * (c : ℝ≥0∞) * klDiv μ ν < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top) hkl.lt_top
  intro htop
  rw [htop, sq, ENNReal.top_mul_top] at hsq
  exact (hsq.trans_lt hrhs).ne rfl

private lemma wassersteinEDist_gibbsMeasure_dirac_zero_ne_top_of_hasPowerTransportEntropy
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ} {c : ℝ≥0}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) c) (hpoly : HasPolyGradGrowth p C_p V) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (gibbsMeasure V) (Measure.dirac 0) ≠ ⊤ := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have hp : 1 ≤ p := hpoly.one_le_p
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfn : (fun x : EuclideanSpace ℝ (Fin 0) ↦ edist x 0) = 0 :=
      funext fun x ↦ by simp [Subsingleton.elim x 0]
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist_euclidean, hfn, eLpNorm_zero]
    exact ENNReal.zero_ne_top
  · have hpoly' := hasPolyGradGrowth_add_const hpoly (Real.log (∫ y, Real.exp (-V y)))
    have hkl_std : klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (gibbsMeasure V) ≠ ⊤ := by
      rw [gibbsMeasure_eq_unnormGibbsMeasure_add_log hZ, unnormGibbsMeasure_def]
      exact klDiv_stdGaussian_withDensity_exp_ne_top hd hpoly'.differentiable hp
        hpoly'.norm_gradient_le
    have hw_π_std : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (gibbsMeasure V) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist_euclidean]
      exact wassersteinEDist_ne_top_of_hasPowerTransportEntropy hTp hkl_std
    have hw_std_0 : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0) ≠ ⊤ := by
      rw [wassersteinEDist_stdGaussian_dirac_zero hd hp]; exact ENNReal.ofReal_ne_top
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist_euclidean
      (ENNReal.one_le_ofReal.mpr hp) (gibbsMeasure V)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0)
    exact (htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hw_π_std.lt_top, hw_std_0.lt_top⟩)).ne

/-- Under `IsMirrorMap Ω Ψ ΨStar K`, normalizable `V` with
`HasPowerTransportEntropy p (gibbsMeasure V) c` and `HasPolyGradGrowth p C_p V`, and a
probability measure `μ` on `interior Ω` with `klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤`,
`‖gradient V‖` is `μ.map (gradient Ψ)`-integrable. -/
theorem integrable_norm_gradient_of_hasPowerTransportEntropy
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} {c : ℝ≥0} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) c) (hpoly : HasPolyGradGrowth p C_p V)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (interior Ω)ᶜ = 0) (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤) :
    Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ)) := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ
  have hkl_bar : klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := by
    rwa [klDiv_map_gradient_eq_primal hΨ hZ hμ]
  have hw_μπ := wassersteinEDist_ne_top_of_hasPowerTransportEntropy hTp hkl_bar
  have hw_π0 :=
    wassersteinEDist_gibbsMeasure_dirac_zero_ne_top_of_hasPowerTransportEntropy hZ hTp hpoly
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist_euclidean
    (ENNReal.one_le_ofReal.mpr hpoly.one_le_p)
    (μ.map (gradient Ψ)) (gibbsMeasure V) (Measure.dirac 0)
  exact integrable_norm_gradient_of_wassersteinEDist_ne_top hpoly
    (htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hw_μπ.lt_top, hw_π0.lt_top⟩)).ne

/-- Expected potential gradient norm bound under Talagrand's `T_p(1 / lam)` inequality
(`0 < lam`) and `HasPolyGradGrowth p C_p V`: bounds `∫ x, ‖gradient V x‖ ∂(μ.map (gradient Ψ))`
in terms of `√(2 * klDiv μ π / lam)`, `√(2 * klDiv μ₀ π / lam)`, and
`W_p(μ₀.map (gradient Ψ), δ_0)`. -/
theorem integral_norm_gradient_le_of_hasPowerTransportEntropy
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p lam : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V)
    {μ μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hμ : μ (interior Ω)ᶜ = 0) (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤) :
    ∫ x, ‖gradient V x‖ ∂(μ.map (gradient Ψ)) ≤
      C_p * (Real.sqrt (2 * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ
  have : IsProbabilityMeasure (μ₀.map (gradient Ψ)) :=
    isProbabilityMeasure_map_measurable (TauCeti.measurable_gradient Ψ) μ₀
  have hkl_eq := klDiv_map_gradient_eq_primal hΨ hZ hμ
  have hkl₀_eq := klDiv_map_gradient_eq_primal hΨ hZ hμ₀
  have hkl_bar : klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := hkl_eq.symm ▸ hkl
  have hkl₀_bar : klDiv (μ₀.map (gradient Ψ)) (gibbsMeasure V) ≠ ⊤ := hkl₀_eq.symm ▸ hkl₀
  have hcoe : ((Real.toNNReal lam⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ :=
    Real.coe_toNNReal lam⁻¹ (inv_nonneg.mpr hlam.le)
  have htp₁ := hTp.toReal_wassersteinEDist_le_sqrt (μ.map (gradient Ψ)) hkl_bar
  have htp₂ := hTp.toReal_wassersteinEDist_le_sqrt (μ₀.map (gradient Ψ)) hkl₀_bar
  rw [hcoe, hkl_eq, show 2 * lam⁻¹ * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal =
      2 * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal / lam by ring] at htp₁
  rw [hcoe, hkl₀_eq, show 2 * lam⁻¹ * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal =
      2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam by ring] at htp₂
  exact integral_norm_gradient_le_of_dual_bounds hpoly
    (wassersteinEDist_ne_top_of_hasPowerTransportEntropy hTp hkl_bar)
    (wassersteinEDist_ne_top_of_hasPowerTransportEntropy hTp hkl₀_bar) hw₀ htp₁ htp₂

/-- Specialization of `integrable_norm_gradient_of_hasPowerTransportEntropy` along `msvgdIter`.
-/
theorem integrable_norm_gradient_msvgdIter_of_hasPowerTransportEntropy
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p : ℝ} {c : ℝ≥0} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) c) (hpoly : HasPolyGradGrowth p C_p V)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (γ : ℝ) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤) :
    Integrable (fun x ↦ ‖gradient V x‖)
      ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) := by
  have := isProbabilityMeasure_msvgdIter (H₀ := H₀) Ψ ΨStar V γ μ₀ n
  exact integrable_norm_gradient_of_hasPowerTransportEntropy hΨ hZ hTp hpoly
    (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n) hkl_n

/-- Specialization of `integral_norm_gradient_le_of_hasPowerTransportEntropy` along `msvgdIter`.
-/
theorem integral_norm_gradient_msvgdIter_le_of_hasPowerTransportEntropy
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p lam : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (γ : ℝ) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤) :
    ∫ x, ‖gradient V x‖ ∂((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) ≤
      C_p * (Real.sqrt (2 *
          (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal / lam) +
        Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by
  have := isProbabilityMeasure_msvgdIter (H₀ := H₀) Ψ ΨStar V γ μ₀ n
  exact integral_norm_gradient_le_of_hasPowerTransportEntropy hΨ hZ hlam hTp hpoly
    (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n) hμ₀ hkl_n hkl₀ hw₀

end GradientMomentBounds

/-! ### Section 4: Step-Size Envelope `stepSizeBound` and Complexity Estimate Helpers -/

section StepSizeAndComplexity

/-- The step-size envelope function `\mathcal{M}(x)` governing single-step MSVGD KL descent:
`min (min (1 / (B₁ * L₁)) ((α - 1) * K / (α * B₂ * d)) * (K / (K * B₁ * x + B₂ * d)))
  (K ^ 2 / (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (exp 1 - 1) * (L₁ * x + L₀)))`. -/
def stepSizeBound (α K B₁ B₂ L₀ L₁ : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  min (min (1 / (B₁ * L₁)) ((α - 1) * K / (α * B₂ * d)) * (K / (K * B₁ * x + B₂ * d)))
    (K ^ 2 / (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀)))

theorem stepSizeBound_def (α K B₁ B₂ L₀ L₁ : ℝ) (d : ℕ) (x : ℝ) :
    stepSizeBound α K B₁ B₂ L₀ L₁ d x =
      min (min (1 / (B₁ * L₁)) ((α - 1) * K / (α * B₂ * d)) * (K / (K * B₁ * x + B₂ * d)))
        (K ^ 2 /
          (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀))) := by
  rfl

@[simp, grind =]
theorem stepSizeBound_apply (α K B₁ B₂ L₀ L₁ : ℝ) (d : ℕ) (x : ℝ) :
    stepSizeBound α K B₁ B₂ L₀ L₁ d x =
      min (min (1 / (B₁ * L₁)) ((α - 1) * K / (α * B₂ * d)) * (K / (K * B₁ * x + B₂ * d)))
        (K ^ 2 /
          (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀))) := by
  rfl

/-- `stepSizeBound α K B₁ B₂ L₀ L₁ d x` is nonnegative whenever `1 < α`, `0 < K`, `0 < B₁`,
`0 < B₂`, `0 ≤ L₀`, `0 ≤ L₁`, and `0 ≤ x`. -/
theorem stepSizeBound_nonneg {α K B₁ B₂ L₀ L₁ : ℝ} (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d x := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [stepSizeBound_apply]
  refine le_min (mul_nonneg (le_min (div_nonneg zero_le_one (mul_nonneg hB₁.le hL₁))
    (div_nonneg (mul_nonneg hα1.le hK.le)
      (mul_nonneg (mul_nonneg hα0.le hB₂.le) (Nat.cast_nonneg d))))
    (div_nonneg hK.le (add_nonneg (mul_nonneg (mul_nonneg hK.le hB₁.le) hx)
      (mul_nonneg hB₂.le (Nat.cast_nonneg d))))) ?_
  exact div_nonneg (sq_nonneg K)
    (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hL₁ hx) hL₀)))

/-- `stepSizeBound α K B₁ B₂ L₀ L₁ d x` is strictly positive when `1 < α`, `0 < K`, `0 < B₁`,
`0 < B₂`, `0 ≤ L₀`, `0 < L₁`, `0 < d`, and `0 ≤ x`. -/
theorem stepSizeBound_pos {α K B₁ B₂ L₀ L₁ : ℝ} (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    0 < stepSizeBound α K B₁ B₂ L₀ L₁ d x := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hlin : 0 ≤ L₁ * x + L₀ := add_nonneg (mul_nonneg hL₁.le hx) hL₀
  rw [stepSizeBound_apply]
  refine lt_min ?_ (div_pos (sq_pos_of_pos hK)
    (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) hlin)))
  exact mul_pos (lt_min (by positivity) (by positivity))
    (div_pos hK (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hK.le hB₁.le) hx)
      (mul_pos hB₂ hd0)))

private lemma stepSizeBound_zero_dim_eq_zero {α K B₁ B₂ L₀ L₁ x : ℝ}
    (hB₁ : 0 < B₁) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hx : 0 ≤ x) :
    stepSizeBound α K B₁ B₂ L₀ L₁ 0 x = 0 := by
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1 : 0 ≤ 1 / (B₁ * L₁) := div_nonneg zero_le_one (mul_nonneg hB₁.le hL₁)
  have h2 : 0 ≤ K ^ 2 / (K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀)) :=
    div_nonneg (sq_nonneg K) (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hL₁ hx) hL₀))
  simp only [stepSizeBound_apply, Nat.cast_zero, mul_zero, div_zero, zero_pow two_ne_zero,
    zero_add, min_eq_right h1, zero_mul, min_eq_left h2]

/-- `x ↦ stepSizeBound α K B₁ B₂ L₀ L₁ d x` is antitone on `[0, ∞)` whenever `1 < α`, `0 < K`,
`0 < B₁`, `0 < B₂`, `0 ≤ L₀`, and `0 ≤ L₁`. -/
theorem antitoneOn_stepSizeBound {α K B₁ B₂ L₀ L₁ : ℝ} (hα : 1 < α) (hK : 0 < K)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (d : ℕ) :
    AntitoneOn (stepSizeBound α K B₁ B₂ L₀ L₁ d) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [stepSizeBound_zero_dim_eq_zero hB₁ hL₀ hL₁ hx0,
      stepSizeBound_zero_dim_eq_zero hB₁ hL₀ hL₁ hy0]
  · have hα0 : 0 < α := zero_lt_one.trans hα
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hpref : 0 ≤ min (1 / (B₁ * L₁)) ((α - 1) * K / (α * B₂ * d)) :=
      le_min (div_nonneg zero_le_one (mul_nonneg hB₁.le hL₁)) (by positivity)
    have hden1_pos : 0 < K * B₁ * x + B₂ * d :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hK.le hB₁.le) hx0) (mul_pos hB₂ hd0)
    have hden2_pos : 0 < α ^ 2 * B₂ ^ 2 * d ^ 2 +
        K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀) :=
      add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hL₁ hx0) hL₀))
    rw [stepSizeBound_apply, stepSizeBound_apply]
    exact min_le_min
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hK.le hden1_pos (by nlinarith [mul_pos hK hB₁])) hpref)
      (div_le_div_of_nonneg_left (sq_nonneg K) hden2_pos
        (by nlinarith [show 0 ≤ K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * L₁ by positivity]))

/-- Pointwise antitonicity of `stepSizeBound α K B₁ B₂ L₀ L₁ d` on nonnegative inputs. -/
theorem stepSizeBound_anti {α K B₁ B₂ L₀ L₁ : ℝ} (hα : 1 < α) (hK : 0 < K)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (d : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stepSizeBound α K B₁ B₂ L₀ L₁ d y ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d x :=
  antitoneOn_stepSizeBound hα hK hB₁ hB₂ hL₀ hL₁ d hx (hx.trans hxy) hxy

/-- Whenever `0 ≤ I_sqrt ≤ B₁ * m + B₂ * d / K`, `0 ≤ m ≤ x`, and
`0 ≤ γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d x`, all three cleared-denominator step-size
inequalities required by the single-step MSVGD descent lemma hold (including the degenerate
cases `L₁ = 0` or `d = 0`). -/
theorem stepSizeBound_implies_descent_bounds
    {α K B₁ B₂ L₀ L₁ : ℝ} (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) {d : ℕ} {I_sqrt m x γ : ℝ}
    (hI : 0 ≤ I_sqrt) (hm : 0 ≤ m) (hmx : m ≤ x)
    (hI_le : I_sqrt ≤ B₁ * m + B₂ * d / K)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d x) :
    γ * (α * B₂ * d * I_sqrt) ≤ (α - 1) * K ∧
      γ * (B₁ * I_sqrt * L₁) ≤ 1 ∧
      γ * (α ^ 2 * B₂ ^ 2 * d ^ 2 +
        K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 * (L₀ + L₁ * m)) ≤ K ^ 2 := by
  have hx0 : 0 ≤ x := hm.trans hmx
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hγ_eq0 := le_antisymm
      (hγ.trans_eq (stepSizeBound_zero_dim_eq_zero hB₁ hL₀ hL₁ hx0)) hγ0
    rw [hγ_eq0, zero_mul, zero_mul, zero_mul]
    exact ⟨by positivity, zero_le_one, sq_nonneg K⟩
  · rcases hL₁.eq_or_lt with rfl | hL₁_pos
    · have hsb0 : stepSizeBound α K B₁ B₂ L₀ 0 d x = 0 := by
        have h1 : 0 ≤ (α - 1) * K / (α * B₂ * d) := by positivity
        have h2 : 0 ≤ K ^ 2 /
            (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (0 * x + L₀)) :=
          div_nonneg (sq_nonneg K) (add_nonneg (by positivity) (by positivity))
        rw [stepSizeBound_apply, mul_zero, div_zero, min_eq_left h1, zero_mul, min_eq_left h2]
      rw [le_antisymm (hγ.trans_eq hsb0) hγ0, zero_mul, zero_mul, zero_mul]
      exact ⟨by positivity, zero_le_one, sq_nonneg K⟩
    · have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      set D₁ : ℝ := K * B₁ * x + B₂ * d
      have hD₁_pos : 0 < D₁ :=
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hK.le hB₁.le) hx0) (mul_pos hB₂ hd0)
      have hratio : K * I_sqrt / D₁ ≤ 1 := by
        rw [div_le_one hD₁_pos]
        have h1 := mul_le_mul_of_nonneg_left hI_le hK.le
        have h2 : K * (B₁ * m + B₂ * d / K) = K * B₁ * m + B₂ * d := by field_simp [hK.ne']
        nlinarith [mul_pos hK hB₁]
      rw [stepSizeBound_apply] at hγ
      have hγ1 := hγ.trans (min_le_left _ _)
      have hγ2 := hγ.trans (min_le_right _ _)
      refine ⟨?_, ?_, ?_⟩
      · have hγ1b := hγ1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        have hαBd : α * B₂ * (d : ℝ) ≠ 0 := (mul_pos (mul_pos hα0 hB₂) hd0).ne'
        calc γ * (α * B₂ * d * I_sqrt)
            ≤ ((α - 1) * K / (α * B₂ * d)) * (K / D₁) * (α * B₂ * d * I_sqrt) :=
              mul_le_mul_of_nonneg_right hγ1b (by positivity)
          _ = (α - 1) * K * (K * I_sqrt / D₁) := by field_simp [hαBd, hD₁_pos.ne']
          _ ≤ (α - 1) * K := by nlinarith [mul_pos hα1 hK]
      · have hγ1a := hγ1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        have hBL : B₁ * L₁ ≠ 0 := (mul_pos hB₁ hL₁_pos).ne'
        calc γ * (B₁ * I_sqrt * L₁)
            ≤ (1 / (B₁ * L₁)) * (K / D₁) * (B₁ * I_sqrt * L₁) :=
              mul_le_mul_of_nonneg_right hγ1a (by positivity)
          _ = K * I_sqrt / D₁ := by field_simp [hBL, hD₁_pos.ne']
          _ ≤ 1 := hratio
      · set D₂x : ℝ :=
          α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀)
        have hD₂x_pos : 0 < D₂x :=
          add_pos_of_pos_of_nonneg (by positivity)
            (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hL₁_pos.le hx0) hL₀))
        have hD₂_le : α ^ 2 * B₂ ^ 2 * d ^ 2 +
            K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 * (L₀ + L₁ * m) ≤ D₂x := by
          dsimp only [D₂x]
          nlinarith [show 0 ≤ K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * L₁ by positivity]
        calc γ * (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 * (L₀ + L₁ * m))
            ≤ γ * D₂x := mul_le_mul_of_nonneg_left hD₂_le hγ0
          _ ≤ (K ^ 2 / D₂x) * D₂x := mul_le_mul_of_nonneg_right hγ2 hD₂x_pos.le
          _ = K ^ 2 := div_mul_cancel₀ (K ^ 2) hD₂x_pos.ne'

/-- Dimension-free constant governing `(stepSizeBound ...)⁻¹ ≤ C * (x + 1)` when `B₂ * d ≤ c_B`.
-/
def stepSizeInvConst (α K B₁ c_B L₀ L₁ : ℝ) : ℝ :=
  max (max (B₁ * L₁) (α * c_B / ((α - 1) * K)) * max B₁ (c_B / K))
    (max (α ^ 2 * c_B ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀)
      (B₁ ^ 2 * (Real.exp 1 - 1) * L₁))

theorem stepSizeInvConst_def (α K B₁ c_B L₀ L₁ : ℝ) :
    stepSizeInvConst α K B₁ c_B L₀ L₁ =
      max (max (B₁ * L₁) (α * c_B / ((α - 1) * K)) * max B₁ (c_B / K))
        (max (α ^ 2 * c_B ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀)
          (B₁ ^ 2 * (Real.exp 1 - 1) * L₁)) := by rfl

@[simp, grind =]
theorem stepSizeInvConst_apply (α K B₁ c_B L₀ L₁ : ℝ) :
    stepSizeInvConst α K B₁ c_B L₀ L₁ =
      max (max (B₁ * L₁) (α * c_B / ((α - 1) * K)) * max B₁ (c_B / K))
        (max (α ^ 2 * c_B ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀)
          (B₁ ^ 2 * (Real.exp 1 - 1) * L₁)) := by rfl

/-- `stepSizeInvConst α K B₁ c_B L₀ L₁` is strictly positive whenever `0 < B₁` and `0 < L₁`. -/
theorem stepSizeInvConst_pos {α K B₁ c_B L₀ L₁ : ℝ} (hB₁ : 0 < B₁) (hL₁ : 0 < L₁) :
    0 < stepSizeInvConst α K B₁ c_B L₀ L₁ := by
  rw [stepSizeInvConst_apply]
  exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (mul_pos hB₁ hL₁) (le_max_left _ _))
    (lt_of_lt_of_le hB₁ (le_max_left _ _))) (le_max_left _ _)

/-- Monotonicity of `stepSizeInvConst α K B₁ · L₀ L₁` on `[0, ∞)` when `1 < α`, `0 < K`, and
`0 < B₁`. -/
theorem stepSizeInvConst_mono_cB {α K B₁ c₁ c₂ L₀ L₁ : ℝ}
    (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    stepSizeInvConst α K B₁ c₁ L₀ L₁ ≤ stepSizeInvConst α K B₁ c₂ L₀ L₁ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  rw [stepSizeInvConst_apply, stepSizeInvConst_apply]
  refine max_le_max ?_ (max_le_max ?_ le_rfl)
  · refine mul_le_mul (max_le_max le_rfl ?_) (max_le_max le_rfl ?_)
      (lt_of_lt_of_le hB₁ (le_max_left _ _)).le
      (le_trans (by positivity) (le_max_right _ _))
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hα0.le) (by positivity)
    · exact div_le_div_of_nonneg_right hc hK.le
  · have hsq : c₁ ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ hc₁ hc 2
    gcongr

private theorem inv_stepSizeBound_le_of_mul_le {α K B₁ B₂ c_B L₀ L₁ : ℝ}
    (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    {d : ℕ} (hd : 0 < d) (hBd : B₂ * (d : ℝ) ≤ c_B) {x : ℝ} (hx : 0 ≤ x) :
    (stepSizeBound α K B₁ B₂ L₀ L₁ d x)⁻¹ ≤
      stepSizeInvConst α K B₁ c_B L₀ L₁ * (x + 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hBd_pos : 0 < B₂ * (d : ℝ) := mul_pos hB₂ hd0
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  set A₁ : ℝ := 1 / (B₁ * L₁)
  set A₂ : ℝ := (α - 1) * K / (α * B₂ * d)
  set F : ℝ := K / (K * B₁ * x + B₂ * d)
  set T₁ : ℝ := min A₁ A₂ * F
  set T₂ : ℝ :=
    K ^ 2 / (α ^ 2 * B₂ ^ 2 * d ^ 2 + K ^ 2 * B₁ ^ 2 * (Real.exp 1 - 1) * (L₁ * x + L₀))
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hF_pos : 0 < F := div_pos hK (add_pos_of_nonneg_of_pos (by positivity) hBd_pos)
  have hT₁_pos : 0 < T₁ := mul_pos (lt_min hA₁_pos hA₂_pos) hF_pos
  have hT₂_pos : 0 < T₂ := div_pos (sq_pos_of_pos hK)
    (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hL₁.le hx) hL₀)))
  have hmin_inv : ∀ {u v : ℝ}, 0 < u → 0 < v → (min u v)⁻¹ = max u⁻¹ v⁻¹ := fun {u v} hu hv ↦ by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_left (inv_anti₀ hu h)]
    · rw [min_eq_right h, max_eq_right (inv_anti₀ hv h)]
  change (min T₁ T₂)⁻¹ ≤ stepSizeInvConst α K B₁ c_B L₀ L₁ * (x + 1)
  rw [hmin_inv hT₁_pos hT₂_pos, stepSizeInvConst_apply, max_mul_of_nonneg _ _ (by positivity)]
  refine max_le_max ?_ ?_
  · rw [show T₁⁻¹ = (min A₁ A₂)⁻¹ * F⁻¹ from mul_inv _ _, hmin_inv hA₁_pos hA₂_pos]
    have hA₂_inv : A₂⁻¹ ≤ α * c_B / ((α - 1) * K) := by
      rw [show A₂⁻¹ = α * (B₂ * d) / ((α - 1) * K) by simp only [A₂]; field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBd hα0.le) (by positivity)
    have hmax1 : max A₁⁻¹ A₂⁻¹ ≤ max (B₁ * L₁) (α * c_B / ((α - 1) * K)) := by
      rw [show A₁⁻¹ = B₁ * L₁ by simp [A₁]]; exact max_le_max le_rfl hA₂_inv
    have hF_inv : F⁻¹ ≤ max B₁ (c_B / K) * (x + 1) := by
      have h1 : F⁻¹ = B₁ * x + (B₂ * d) / K := by simp only [F, inv_div]; field_simp [hK.ne']
      have h2 : (B₂ * d) / K ≤ c_B / K := div_le_div_of_nonneg_right hBd hK.le
      have h3 : B₁ * x ≤ max B₁ (c_B / K) * x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hx
      linarith [le_max_right B₁ (c_B / K)]
    calc max A₁⁻¹ A₂⁻¹ * F⁻¹
        ≤ max (B₁ * L₁) (α * c_B / ((α - 1) * K)) * (max B₁ (c_B / K) * (x + 1)) :=
          mul_le_mul hmax1 hF_inv (inv_nonneg.mpr hF_pos.le)
            (le_trans (by positivity) (le_max_left _ _))
      _ = max (B₁ * L₁) (α * c_B / ((α - 1) * K)) * max B₁ (c_B / K) * (x + 1) := by ring
  · have hT₂_inv : T₂⁻¹ =
        (α ^ 2 * (B₂ * d) ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀) +
          (B₁ ^ 2 * (Real.exp 1 - 1) * L₁) * x := by
      simp only [T₂, inv_div]; field_simp [hK.ne']; ring
    have hBd_sq : (B₂ * (d : ℝ)) ^ 2 ≤ c_B ^ 2 := pow_le_pow_left₀ hBd_pos.le hBd 2
    have hc0_le : α ^ 2 * (B₂ * d) ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀ ≤
        α ^ 2 * c_B ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀ := by gcongr
    set M₀ : ℝ := α ^ 2 * c_B ^ 2 / K ^ 2 + B₁ ^ 2 * (Real.exp 1 - 1) * L₀
    set M₁ : ℝ := B₁ ^ 2 * (Real.exp 1 - 1) * L₁
    have hM₁ : M₁ * x ≤ max M₀ M₁ * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx
    rw [hT₂_inv]; linarith [le_max_left M₀ M₁]

/-- Explicit linear upper bound on `(stepSizeBound α K B₁ B₂ L₀ L₁ d x)⁻¹` depending on `(B₂, d)`
only through `B₂ * d`:
`(stepSizeBound α K B₁ B₂ L₀ L₁ d x)⁻¹ ≤ stepSizeInvConst α K B₁ (B₂ * d) L₀ L₁ * (x + 1)`. -/
theorem inv_stepSizeBound_le {α K B₁ B₂ L₀ L₁ : ℝ}
    (hα : 1 < α) (hK : 0 < K) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (stepSizeBound α K B₁ B₂ L₀ L₁ d x)⁻¹ ≤
      stepSizeInvConst α K B₁ (B₂ * d) L₀ L₁ * (x + 1) :=
  inv_stepSizeBound_le_of_mul_le hα hK hB₁ hB₂ hL₀ hL₁ hd le_rfl hx

/-! ### Strict Positivity of `bolleyVillaniConst` for Gibbs Measures on `ℝ^d` (`d > 0`) -/

private lemma add_one_rpow_le_two_rpow_mul {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (a + 1) ^ p ≤ 2 ^ p * (a ^ p + 1) := by
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have h1 : a + 1 ≤ 2 * max a 1 := by
    rcases le_total a 1 with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  have hmax : (max a 1) ^ p ≤ a ^ p + 1 := by
    rcases le_total a 1 with h | h
    · rw [max_eq_right h, Real.one_rpow]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + 1) ^ p
      ≤ (2 * max a 1) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * (max a 1) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a 1))
    _ ≤ 2 ^ p * (a ^ p + 1) := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two p)

private lemma map_add_right_unnormGibbsMeasure_shift {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V) (v₀ : EuclideanSpace ℝ (Fin d)) :
    (unnormGibbsMeasure (fun x ↦ V (x + v₀))).map (fun x ↦ x + v₀) = unnormGibbsMeasure V := by
  have hmeas_add : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v₀) :=
    measurable_id.add_const v₀
  set f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  have hf : Measurable f := (Real.continuous_exp.measurable.comp hV.neg).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hmeas_add hs, unnormGibbsMeasure_def, unnormGibbsMeasure_def,
    withDensity_apply _ (hs.preimage hmeas_add), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hmeas_add), ← lintegral_indicator hs]
  have hind : ((fun x ↦ x + v₀) ⁻¹' s).indicator (fun x ↦ f (x + v₀)) =
      fun x ↦ s.indicator f (x + v₀) := by
    ext x; by_cases hx : x + v₀ ∈ s <;> simp [hx]
  rw [hind, ← lintegral_map (hf.indicator hs) hmeas_add, map_add_right_eq_self volume v₀]

/-- For `0 < d` and any differentiable potential `V` on `EuclideanSpace ℝ (Fin d)` satisfying
`HasPolyGradGrowth p C_p V` whose Gibbs measure `unnormGibbsMeasure V` is a probability measure
satisfying `HasExpMoment p (unnormGibbsMeasure V)`, the Bolley–Villani transportation constant
`bolleyVillaniConst p (unnormGibbsMeasure V)` is strictly positive. -/
theorem bolleyVillaniConst_pos_of_unnormGibbsMeasure {d : ℕ} (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ} (hpoly : HasPolyGradGrowth p C_p V)
    [IsProbabilityMeasure (unnormGibbsMeasure V)]
    (hexp : HasExpMoment p (unnormGibbsMeasure V)) :
    0 < bolleyVillaniConst p (unnormGibbsMeasure V) := by
  have hp : 1 ≤ p := hpoly.one_le_p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rcases (bolleyVillaniConst_nonneg p (unnormGibbsMeasure V)).eq_or_lt with hzero | hpos
  · exfalso
    have heq_gibbs : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ],
        klDiv μ (unnormGibbsMeasure V) ≠ ⊤ → μ = unnormGibbsMeasure V := fun {μ} _ hkl ↦ by
      have hb := wassersteinEDist_le_ofReal_bolleyVillaniConst
        measurable_edist_euclidean hp hexp hkl
      rw [← hzero, zero_mul, ENNReal.ofReal_zero] at hb
      exact TauCeti.eq_of_wassersteinEDist_eq_zero hp0 μ _ (nonpos_iff_eq_zero.mp hb)
    let i₀ : Fin d := ⟨0, hd⟩
    let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i₀
    have hv₀_norm : ‖v₀‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀
    have hv₀_coord : v₀ i₀ = 1 := by simp [v₀, EuclideanSpace.basisFun_apply]
    let μ₁ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μ₂ := μ₁.map (fun x ↦ x + v₀)
    have hmeas_add : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v₀) :=
      measurable_id.add_const v₀
    have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_map_measurable hmeas_add μ₁
    have hkl₁ : klDiv μ₁ (unnormGibbsMeasure V) ≠ ⊤ := by
      rw [unnormGibbsMeasure_def]
      exact klDiv_stdGaussian_withDensity_exp_ne_top hd hpoly.differentiable hp
        hpoly.norm_gradient_le
    let V₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ V (x + v₀)
    have hV₂_diff : Differentiable ℝ V₂ :=
      hpoly.differentiable.comp (differentiable_id.add_const v₀)
    have hV₂_grad : ∀ x, ‖gradient V₂ x‖ ≤ C_p * (2 ^ p + 1) * (‖x‖ ^ p + 1) := fun x ↦ by
      have hg : HasGradientAt V₂ (gradient V (x + v₀)) x := by
        rw [hasGradientAt_iff_tendsto]
        have h1 := hasGradientAt_iff_tendsto.mp (hpoly.differentiable (x + v₀)).hasGradientAt
        have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y + v₀) := by fun_prop
        refine (h1.comp (hcont.continuousAt (x := x))).congr fun y ↦ ?_
        dsimp only [Function.comp_apply, V₂]; rw [add_sub_add_right_eq_sub]
      rw [hg.gradient]
      have htri : ‖x + v₀‖ ≤ ‖x‖ + 1 := by rw [← hv₀_norm]; exact norm_add_le x v₀
      have hrpow : ‖x + v₀‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + 1) :=
        (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
          (add_one_rpow_le_two_rpow_mul (norm_nonneg x) hp_pos.le)
      calc ‖gradient V (x + v₀)‖
          ≤ C_p * (‖x + v₀‖ ^ p + 1) := hpoly.norm_gradient_le (x + v₀)
        _ ≤ C_p * (2 ^ p * (‖x‖ ^ p + 1) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hpoly.nonneg_const
        _ ≤ C_p * (2 ^ p + 1) * (‖x‖ ^ p + 1) := by
            nlinarith [hpoly.nonneg_const, Real.rpow_nonneg (norm_nonneg x) p]
    have hshift :=
      map_add_right_unnormGibbsMeasure_shift hpoly.differentiable.continuous.measurable v₀
    have : IsFiniteMeasure (unnormGibbsMeasure V₂) := ⟨by
      rw [show unnormGibbsMeasure V₂ univ = unnormGibbsMeasure V univ by
        rw [← hshift, Measure.map_apply hmeas_add MeasurableSet.univ, preimage_univ],
        measure_univ]
      exact ENNReal.one_lt_top⟩
    have hkl₂_pre : klDiv μ₁ (unnormGibbsMeasure V₂) ≠ ⊤ := by
      rw [unnormGibbsMeasure_def]
      exact klDiv_stdGaussian_withDensity_exp_ne_top hd hV₂_diff hp hV₂_grad
    have hkl₂ : klDiv μ₂ (unnormGibbsMeasure V) ≠ ⊤ := by
      have hle : klDiv μ₂ (unnormGibbsMeasure V) ≤ klDiv μ₁ (unnormGibbsMeasure V₂) := by
        rw [← hshift]; exact klDiv_map_le μ₁ (unnormGibbsMeasure V₂) hmeas_add
      exact (hle.trans_lt hkl₂_pre.lt_top).ne
    have hμ_eq : μ₁ = μ₂ := (heq_gibbs hkl₁).trans (heq_gibbs hkl₂).symm
    have hcoord_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) :=
      PiLp.continuous_apply 2 _ i₀
    have hcoord_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) μ₁ := by
      have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hn1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ₁ := by
        simpa only [Real.rpow_one] using
          integrable_norm_rpow_stdGaussian hd (q := 1) (by linarith)
      exact hn1.mono' hcoord_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ PiLp.norm_apply_le x i₀)
    have hint_eq : ∫ x, x i₀ ∂μ₂ = (∫ x, x i₀ ∂μ₁) + 1 := by
      rw [integral_map hmeas_add.aemeasurable hcoord_cont.aestronglyMeasurable]
      have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x + v₀) i₀) = fun x ↦ x i₀ + 1 := by
        ext x; simp [hv₀_coord]
      rw [hfn, integral_add hcoord_int (integrable_const 1), integral_const, probReal_univ,
        one_smul]
    rw [← hμ_eq] at hint_eq; linarith
  · exact hpos

/-- Strict positivity of `bolleyVillaniConst p (gibbsMeasure V)` for `0 < d`, normalizable `V`,
`HasPolyGradGrowth p C_p V`, and `HasExpMoment p (gibbsMeasure V)`. -/
theorem bolleyVillaniConst_pos_of_gibbsMeasure {d : ℕ} (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {p C_p : ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hpoly : HasPolyGradGrowth p C_p V) (hexp : HasExpMoment p (gibbsMeasure V)) :
    0 < bolleyVillaniConst p (gibbsMeasure V) := by
  have hshift := gibbsMeasure_eq_unnormGibbsMeasure_add_log hZ
  have : IsProbabilityMeasure
      (unnormGibbsMeasure (fun x ↦ V x + Real.log (∫ y, Real.exp (-V y)))) :=
    hshift ▸ isProbabilityMeasure_gibbsMeasure hZ
  have hexp' : HasExpMoment p
      (unnormGibbsMeasure (fun x ↦ V x + Real.log (∫ y, Real.exp (-V y)))) := hshift ▸ hexp
  rw [hshift]
  exact bolleyVillaniConst_pos_of_unnormGibbsMeasure hd
    (hasPolyGradGrowth_add_const hpoly _) hexp'

end StepSizeAndComplexity

end Papers.arxiv_2206_09709

end
