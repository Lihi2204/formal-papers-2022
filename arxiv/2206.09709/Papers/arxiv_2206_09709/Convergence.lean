module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09709.DescentLemma
public import Papers.arxiv_2206_09709.MomentBounds
public import Papers.arxiv_2206_09709.Witnesses

import PaperLib.InformationTheory.KullbackLeibler.Transport
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Trajectory-Independent Descent, Complexity Bounds, and Simplex Non-Vacuity for MSVGD

Main convergence and iteration-complexity theorems for population-limit Mirrored Stein Variational
Gradient Descent (MSVGD) under `(L₀, L₁)`-smoothness and polynomial gradient growth, following
Lukang Sun and Peter Richtárik (`arXiv:2206.09709v1`, Section 4, Section 4.1, Appendix C, and
Appendix D), together with a joint arbitrary-dimension non-vacuity instantiation on the
`d`-dimensional probability simplex.

## Main declarations

* `HasExpMoment` regime: `expMomentInitGradBound`,
  `klDiv_msvgdIter_ne_top_and_le_init_of_hasExpMoment`, `klDiv_msvgdIter_ne_top_of_hasExpMoment`,
  `klDiv_msvgdIter_le_init_of_hasExpMoment`, `klDiv_msvgdIter_succ_sub_le_of_hasExpMoment`,
  `avg_mirroredSteinInfo_le_of_hasExpMoment`, `avg_mirroredSteinInfo_le_eps_of_hasExpMoment`,
  `expMomentComplexityConst`, `expMomentComplexityConst_pos`,
  `complexity_bound_stdGaussian_of_hasExpMoment`, `isTheta_expMoment_gamma_factor`,
  `expMomentDimComplexityConst`, `expMomentDimComplexityConst_pos`,
  `complexity_bound_stdGaussian_dim_of_hasExpMoment`.
* `HasPowerTransportEntropy` regime: `tpStepGradBound`, `tpInitGradBound`,
  `klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy_step`,
  `klDiv_msvgdIter_ne_top_and_le_init_of_hasPowerTransportEntropy`,
  `klDiv_msvgdIter_ne_top_of_hasPowerTransportEntropy`,
  `klDiv_msvgdIter_le_init_of_hasPowerTransportEntropy`,
  `klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy`,
  `avg_mirroredSteinInfo_le_of_hasPowerTransportEntropy`,
  `avg_mirroredSteinInfo_le_eps_of_hasPowerTransportEntropy`, `tpComplexityConst`,
  `tpComplexityConst_pos`, `complexity_bound_stdGaussian_of_hasPowerTransportEntropy`,
  `tp_dim_exponent_le`, `tp_dim_exponent_lt`.
* Simplex joint non-vacuity: `simplexShiftedGaussianPotential`,
  `isL0L1Smooth_simplexShiftedGaussianPotential`,
  `hasPolyGradGrowth_simplexShiftedGaussianPotential`,
  `unnormGibbsMeasure_simplexShiftedGaussianPotential`,
  `isProbabilityMeasure_unnormGibbsMeasure_simplexShiftedGaussianPotential`,
  `hasExpMoment_simplexShiftedGaussianPotential`,
  `hasPowerTransportEntropy_simplexShiftedGaussianPotential`, `joint_nonvacuity_simplex_msvgd`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.09709v1`):
* `\label{thm:mainl}`, `\label{eq:thm-main}` (lines 549–563,
  1116–1156): `expMomentInitGradBound`, `klDiv_msvgdIter_succ_sub_le_of_hasExpMoment`.
* `\label{cor:convergence}`, `\label{eq:firstdimbound}` (lines 565–579,
  1231–1275): `avg_mirroredSteinInfo_le_of_hasExpMoment`,
  `complexity_bound_stdGaussian_of_hasExpMoment`, `isTheta_expMoment_gamma_factor`,
  `complexity_bound_stdGaussian_dim_of_hasExpMoment`.
* `\label{mthm:mainl}`, `\label{meq:gamma-final-condl}` (lines 595–609, 1376–1378):
  `tpStepGradBound`, `tpInitGradBound`,
  `klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy_step`,
  `klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy`.
* `\label{mcor:convergence}`, `\label{eq:iteration bound}` (lines 612–627, 1395–1432):
  `avg_mirroredSteinInfo_le_of_hasPowerTransportEntropy`,
  `complexity_bound_stdGaussian_of_hasPowerTransportEntropy`, `tp_dim_exponent_le`,
  `tp_dim_exponent_lt`.

## Implementation notes

* `\label{mthm:mainl}` (lines 597–598) leaves `\label{asp:Tp}` tacit in its prose assumption list
  (the displayed condition `\label{meq:gamma-final-condl}` references `λ` and line 1377 invokes
  `\label{mlem:exp-grad}`); `HasPowerTransportEntropy` is included explicitly, and both the
  step-dependent bound (`tpStepGradBound`) and constant-step bound (`tpInitGradBound`, line 1415)
  are formalized.
* In the Gaussian-initialization complexity theorems, `(B₂, d)` enters the prefactor only through
  `B₂ * d` (bounded under `B₂ = O(1 / d)` via `stepSizeInvConst_mono_cB`), and the algebraic
  estimates hold for all `1 ≤ p`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Asymptotics
open scoped ENNReal NNReal Gradient InnerProductSpace BigOperators

section SharedHelpers

variable {d : ℕ}

private lemma klDiv_msvgdIter_succ_of_integral_grad_le
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ L₀ L₁ α γ M : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)))
    (hM : ∫ x, ‖gradient V x‖ ∂((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) ≤ M)
    (hα : 1 < α) (hγ0 : 0 ≤ γ) (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d M) :
    klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V) ≠ ⊤ ∧
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V)).toReal -
        (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
        -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  have : IsProbabilityMeasure (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) :=
    isProbabilityMeasure_msvgdIter Ψ ΨStar V γ μ₀ n
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := stepSizeBound_implies_descent_bounds hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂
    hV.nonneg_L0 hV.nonneg_L1 (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _) hM
    (sqrt_mirroredSteinInfo_msvgdIter_le hΨ hk γ n hV_int) hγ0 hγ
  refine ⟨?_, klDiv_msvgdIter_succ_sub_le hΨ hk hV hZ hμ₀ n hkl_n hV_int hα hγ0 hγ₁ hγ₂
    (by rwa [pathSmoothnessConst_apply])⟩
  rw [msvgdIter_succ]
  exact klDiv_msvgdStep_ne_top hΨ hk hV hZ (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n)
    hkl_n hV_int hα hγ0 hγ₁

private lemma cesaro_avg_le_of_step_descent {f I : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {n : ℕ} (hn : 0 < n) (hfn : 0 ≤ f n) (hstep : ∀ k, f (k + 1) - f k ≤ -(γ / 2) * I k) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, I k) ≤ 2 * f 0 / ((n : ℝ) * γ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : f n - f 0 ≤ -(γ / 2) * ∑ k ∈ Finset.range n, I k :=
    (Finset.sum_range_sub f n).symm.trans_le
      ((Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.mul_sum _ _ _).symm)
  rw [inv_mul_eq_div, div_le_div_iff₀ hn_pos (mul_pos hn_pos hγ)]; nlinarith

private lemma cesaro_avg_le_eps_of_bound {avg D₀ γ ε : ℝ} {n : ℕ} (hγ : 0 < γ) (hε : 0 < ε)
    (hn : 0 < n) (havg : avg ≤ 2 * D₀ / ((n : ℝ) * γ)) (hn_ge : 2 * D₀ / (γ * ε) ≤ (n : ℝ)) :
    avg ≤ ε := by
  refine havg.trans ((div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hγ)).mpr ?_)
  nlinarith [(div_le_iff₀ (mul_pos hγ hε)).mp hn_ge]

private lemma integrable_exp_neg_of_isProb_unnormGibbs {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) [IsProbabilityMeasure (unnormGibbsMeasure V)] :
    Integrable (fun x ↦ Real.exp (-V x)) volume := by
  refine ⟨(Real.continuous_exp.comp hV_cont.neg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, show (fun x ↦ ‖Real.exp (-V x)‖ₑ) =
    fun x ↦ ENNReal.ofReal (Real.exp (-V x)) from funext fun x ↦
      Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  have huniv : ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume = unnormGibbsMeasure V Set.univ := by
    rw [unnormGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [huniv, measure_univ]; exact ENNReal.one_lt_top

private def stdGaussianKlPrefactor (p C_p V₀ : ℝ) : ℝ :=
  V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
    ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)

private def stdGaussianWassPrefactor (p : ℝ) : ℝ :=
  (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹

private lemma one_le_stdGaussianKlPrefactor {p C_p V₀ : ℝ}
    (hp : 1 ≤ p) (hCp : 0 ≤ C_p) (hV₀ : 0 ≤ V₀) : 1 ≤ stdGaussianKlPrefactor p C_p V₀ := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < (2 + p) / 2 := by linarith
  have h1 : 0 ≤ (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
      ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6) := by positivity
  dsimp [stdGaussianKlPrefactor]; linarith

private lemma stdGaussian_mirror_init_bounds
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
    {K p C_p V₀ : ℝ} (hd : 0 < d) (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hpoly : HasPolyGradGrowth p C_p V) [IsProbabilityMeasure (unnormGibbsMeasure V)]
    (hV₀_nn : 0 ≤ V₀) (hV0 : (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0 ≤ V₀) :
    let μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient ΨStar)
    IsProbabilityMeasure μ₀ ∧ μ₀ (interior Ω)ᶜ = 0 ∧
      μ₀.map (gradient Ψ) = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤ ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤ ∧
      (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal ≤
        stdGaussianKlPrefactor p C_p V₀ * (d : ℝ) ^ ((p + 1) / 2) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal ≤
        stdGaussianWassPrefactor p * (d : ℝ) ^ (1 / 2 : ℝ) := by
  intro μ₀
  have hp := hpoly.one_le_p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < p + 1 := by linarith
  have hCp := hpoly.nonneg_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hZ := integrable_exp_neg_of_isProb_unnormGibbs hpoly.differentiable.continuous
  have hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply (TauCeti.measurable_gradient ΨStar) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (primalGibbsMeasure ΨStar V) :=
    isProbabilityMeasure_primalGibbsMeasure ΨStar hZ
  have hcompl := hΨ.map_gradient_psiStar_compl_interior_eq_zero (stdGaussian _)
  have hmap := hΨ.map_gradient_psi_map_gradient_psiStar (stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hkl_eq : klDiv μ₀ (primalGibbsMeasure ΨStar V) =
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (unnormGibbsMeasure V) := by
    rw [← hΨ.klDiv_map_eq hcompl (primalGibbsMeasure_compl_interior_eq_zero hΨ V),
      hmap, map_gradient_primalGibbsMeasure hΨ V, gibbsMeasure_eq_unnormGibbsMeasure V]
  have hkl_ne : klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (unnormGibbsMeasure V) ≠ ⊤ := by
    rw [unnormGibbsMeasure_def]
    exact klDiv_stdGaussian_withDensity_exp_ne_top hd hpoly.differentiable hp hpoly.norm_gradient_le
  have hw_ne : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤ := by
    rw [hmap, wassersteinEDist_stdGaussian_dirac_zero hd hp]; exact ENNReal.ofReal_ne_top
  have hkl_le : (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal ≤
      stdGaussianKlPrefactor p C_p V₀ * (d : ℝ) ^ ((p + 1) / 2) := by
    rw [hkl_eq, unnormGibbsMeasure_def]
    have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
      rwa [← unnormGibbsMeasure_def]
    have hraw := toReal_klDiv_stdGaussian_le hd hpoly.differentiable hp hpoly.norm_gradient_le
    have hgp1 : Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2) ≤
        Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) * (d : ℝ) ^ ((p + 1) / 2) := by
      simpa only [show (p + 1 + (d : ℝ)) / 2 = (p + (d : ℝ) + 1) / 2 by ring,
        show (1 + (p + 1)) / 2 = (2 + p) / 2 by ring] using
        gamma_ratio_le_mul_rpow (q := p + 1) (by linarith) hd
    have hg1 : Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2) ≤
        Real.exp (1 / 6) * (d : ℝ) ^ ((p + 1) / 2) := by
      have h := gamma_ratio_le_mul_rpow (q := 1) zero_le_one hd
      rw [show (1 + (d : ℝ)) / 2 = ((d : ℝ) + 1) / 2 by ring,
        show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.one_rpow, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)) (Real.exp_pos _).le)
    have hV₀_le : V₀ ≤ (V₀ + 1) * (d : ℝ) ^ ((p + 1) / 2) := by
      nlinarith [Real.one_le_rpow hd_ge1 (by positivity : 0 ≤ (p + 1) / 2)]
    have hrew : (C_p / (p + 1)) * (2 ^ ((p + 1) / 2) * Real.Gamma ((p + d + 1) / 2) /
        Real.Gamma ((d : ℝ) / 2) + (p + 1) * Real.sqrt 2 *
        Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) =
        (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) *
          (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) +
          C_p * Real.sqrt 2 * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
      field_simp [hp1.ne']
    calc (klDiv (stdGaussian _) _).toReal
        ≤ V₀ + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) *
            (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) +
            C_p * Real.sqrt 2 *
              (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
          linarith [hraw, hV0, hrew]
      _ ≤ (V₀ + 1) * (d : ℝ) ^ ((p + 1) / 2) +
            (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) *
              (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) * (d : ℝ) ^ ((p + 1) / 2)) +
            C_p * Real.sqrt 2 * (Real.exp (1 / 6) * (d : ℝ) ^ ((p + 1) / 2)) := by gcongr
      _ = stdGaussianKlPrefactor p C_p V₀ * (d : ℝ) ^ ((p + 1) / 2) := by
          dsimp [stdGaussianKlPrefactor]; ring
  have hw_le : (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal ≤
      stdGaussianWassPrefactor p * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hmap, toReal_wassersteinEDist_stdGaussian_dirac_zero hd hp]
    have hbase : 2 ^ (p / 2) * Real.Gamma ((p + d) / 2) / Real.Gamma ((d : ℝ) / 2) ≤
        (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) * (d : ℝ) ^ (p / 2) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (gamma_ratio_le_mul_rpow hp_pos.le hd)
        (by positivity)).trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (by positivity) hbase (inv_nonneg.mpr hp_pos.le)
    have hdp : ((d : ℝ) ^ (p / 2)) ^ p⁻¹ = (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hd_pos.le, show p / 2 * p⁻¹ = 1 / 2 by field_simp [hp_pos.ne']]
    have hpos1p : 0 < (1 + p) / 2 := by linarith
    rwa [Real.mul_rpow (by positivity) (by positivity), hdp] at hrpow
  exact ⟨hprob_μ₀, hcompl, hmap, hkl_eq.symm ▸ hkl_ne, hw_ne, hkl_le, hw_le⟩

end SharedHelpers

/-! ## Section 1: Trajectory-Independent Descent under `HasExpMoment` -/

section ExpMomentDescent

variable {d : ℕ}

/-- Initial-distribution upper bound on the expected potential gradient norm along `msvgdIter`
under `InformationTheory.HasExpMoment` and `HasPolyGradGrowth`. -/
def expMomentInitGradBound (p C_p : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  C_p * (2 * bolleyVillaniConst p (gibbsMeasure V) *
    bolleyVillaniRate p (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal +
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p

theorem expMomentInitGradBound_def (p C_p : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) :
    expMomentInitGradBound p C_p Ψ ΨStar V = fun μ₀ ↦
      C_p * (2 * bolleyVillaniConst p (gibbsMeasure V) *
        bolleyVillaniRate p (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

@[simp, grind =]
theorem expMomentInitGradBound_apply (p C_p : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    expMomentInitGradBound p C_p Ψ ΨStar V μ₀ =
      C_p * (2 * bolleyVillaniConst p (gibbsMeasure V) *
        bolleyVillaniRate p (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

private lemma expMomentInitGradBound_nonneg {p C_p : ℝ}
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hpoly : HasPolyGradGrowth p C_p V)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ expMomentInitGradBound p C_p Ψ ΨStar V μ₀ := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have hbv := bolleyVillaniConst_nonneg p (gibbsMeasure V)
  have hrate := bolleyVillaniRate_nonneg p
    (ENNReal.toReal_nonneg (a := klDiv μ₀ (primalGibbsMeasure ΨStar V)))
  have hCp := hpoly.nonneg_const
  rw [expMomentInitGradBound_apply]; positivity

section Trajectory

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
  {K B₁ B₂ L₀ L₁ p C_p α γ : ℝ}

private lemma integral_grad_le_expMomentInitGradBound
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    (hexp : HasExpMoment p (gibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hle : (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal) :
    ∫ x, ‖gradient V x‖ ∂((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)) ≤
      expMomentInitGradBound p C_p Ψ ΨStar V μ₀ := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have hp_pos : 0 < p := zero_lt_one.trans_le hpoly.one_le_p
  have hbv_nn := bolleyVillaniConst_nonneg p (gibbsMeasure V)
  have hrate_n_nn := bolleyVillaniRate_nonneg p (ENNReal.toReal_nonneg
    (a := klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)))
  have hrate₀_nn := bolleyVillaniRate_nonneg p
    (ENNReal.toReal_nonneg (a := klDiv μ₀ (primalGibbsMeasure ΨStar V)))
  have hrate_le := bolleyVillaniRate_mono hp_pos ENNReal.toReal_nonneg hle
  have hCp := hpoly.nonneg_const
  refine (integral_norm_gradient_msvgdIter_le_of_hasExpMoment (H₀ := H₀)
    hΨ hZ hexp hpoly hμ₀ γ n hkl_n hkl₀ hw₀).trans ?_
  rw [expMomentInitGradBound_apply, mul_assoc 2, mul_left_comm 2]
  gcongr
  linarith

/-- Inductive finiteness and monotonicity bound for `klDiv` along `msvgdIter` under
`InformationTheory.HasExpMoment`. -/
theorem klDiv_msvgdIter_ne_top_and_le_init_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    (n : ℕ) :
    klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤ ∧
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
        (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal := by
  induction n with
  | zero => simp [hkl₀]
  | succ k ih =>
    have hV_int := integrable_norm_gradient_msvgdIter_of_hasExpMoment (H₀ := H₀)
      hΨ hZ hexp hpoly hμ₀ γ k ih.1
    have hM := integral_grad_le_expMomentInitGradBound hΨ hZ hexp hpoly hμ₀ k ih.1 hkl₀ hw₀ ih.2
    obtain ⟨hkl_succ, hdesc⟩ := klDiv_msvgdIter_succ_of_integral_grad_le hΨ hk hV hZ hμ₀ k
      ih.1 hV_int hM hα hγ0 hγ
    have hI_nn := mirroredSteinInfo_nonneg (H₀ := H₀) Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)
    exact ⟨hkl_succ, by nlinarith [ih.2]⟩

/-- Finiteness `klDiv μ_n π ≠ ⊤` for all `n : ℕ` under `InformationTheory.HasExpMoment`. -/
theorem klDiv_msvgdIter_ne_top_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    (n : ℕ) :
    klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤ :=
  (klDiv_msvgdIter_ne_top_and_le_init_of_hasExpMoment hΨ hk hV hZ hexp hpoly hμ₀ hkl₀ hw₀
    hα hγ0 hγ n).1

/-- Monotonicity `(klDiv μ_n π).toReal ≤ (klDiv μ₀ π).toReal` under `HasExpMoment`. -/
theorem klDiv_msvgdIter_le_init_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    (n : ℕ) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal :=
  (klDiv_msvgdIter_ne_top_and_le_init_of_hasExpMoment hΨ hk hV hZ hexp hpoly hμ₀ hkl₀ hw₀
    hα hγ0 hγ n).2

/-- Trajectory-independent MSVGD KL descent bound under `InformationTheory.HasExpMoment` and
`HasPolyGradGrowth`. -/
theorem klDiv_msvgdIter_succ_sub_le_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    (n : ℕ) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  obtain ⟨hkl_n, hle_n⟩ := klDiv_msvgdIter_ne_top_and_le_init_of_hasExpMoment hΨ hk hV hZ hexp
    hpoly hμ₀ hkl₀ hw₀ hα hγ0 hγ n
  exact (klDiv_msvgdIter_succ_of_integral_grad_le hΨ hk hV hZ hμ₀ n hkl_n
    (integrable_norm_gradient_msvgdIter_of_hasExpMoment (H₀ := H₀) hΨ hZ hexp hpoly hμ₀ γ n hkl_n)
    (integral_grad_le_expMomentInitGradBound hΨ hZ hexp hpoly hμ₀ n hkl_n hkl₀ hw₀ hle_n)
    hα hγ0 hγ).2

/-- Cesàro average convergence bound for `mirroredSteinInfo` under `HasExpMoment`. -/
theorem avg_mirroredSteinInfo_le_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ_pos : 0 < γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤
      2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / ((n : ℝ) * γ) := by
  simpa only [msvgdIter_zero] using cesaro_avg_le_of_step_descent
    (f := fun k ↦ (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ k) (primalGibbsMeasure ΨStar V)).toReal)
    hγ_pos hn ENNReal.toReal_nonneg fun k ↦
      klDiv_msvgdIter_succ_sub_le_of_hasExpMoment hΨ hk hV hZ hexp hpoly hμ₀ hkl₀ hw₀ hα
        hγ_pos.le hγ k

/-- `ε`-accuracy guarantee for the Cesàro average of `mirroredSteinInfo` under `HasExpMoment`. -/
theorem avg_mirroredSteinInfo_le_eps_of_hasExpMoment
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hexp : HasExpMoment p (gibbsMeasure V))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ_pos : 0 < γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀))
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hn_ge : 2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / (γ * ε) ≤ (n : ℝ)) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε :=
  cesaro_avg_le_eps_of_bound hγ_pos hε hn
    (avg_mirroredSteinInfo_le_of_hasExpMoment hΨ hk hV hZ hexp hpoly hμ₀ hkl₀ hw₀ hα hγ_pos hγ hn)
    hn_ge

end Trajectory

end ExpMomentDescent

/-! ## Section 2: Mirrored Gaussian Complexity Bounds under `HasExpMoment` -/

section ExpMomentComplexity

variable {d : ℕ}

private def gammaRatioLowerConst (p : ℝ) : ℝ :=
  Real.exp (-((p + 1) / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ ((p + 1) / 2) / (p + 1)

private lemma gammaRatioLowerConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < gammaRatioLowerConst p := by
  dsimp [gammaRatioLowerConst]; positivity

private lemma gammaRatioLowerConst_mul_rpow_le {p : ℝ} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d) :
    gammaRatioLowerConst p * (d : ℝ) ^ ((p + 1) / 2) ≤
      Real.Gamma ((p + d + 1) / 2) / ((p + 1) * Real.Gamma ((d : ℝ) / 2)) := by
  have hlo := mul_rpow_le_gamma_ratio (q := p + 1) (by linarith) hd
  rw [show (p + 1 + (d : ℝ)) / 2 = (p + (d : ℝ) + 1) / 2 by ring] at hlo
  calc gammaRatioLowerConst p * (d : ℝ) ^ ((p + 1) / 2)
      = (Real.exp (-((p + 1) / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ ((p + 1) / 2) *
          (d : ℝ) ^ ((p + 1) / 2)) / (p + 1) := by dsimp [gammaRatioLowerConst]; ring
    _ ≤ (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) / (p + 1) :=
        div_le_div_of_nonneg_right hlo (by linarith)
    _ = Real.Gamma ((p + d + 1) / 2) / ((p + 1) * Real.Gamma ((d : ℝ) / 2)) := by
        rw [div_div, mul_comm (Real.Gamma ((d : ℝ) / 2)) (p + 1)]

/-- Dimension- and potential-independent complexity prefactor for MSVGD under `HasExpMoment`. -/
def expMomentComplexityConst (α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ) : ℝ :=
  let r₀ := Real.exp (-((p + 1) / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ ((p + 1) / 2) / (p + 1)
  let K_kl := (V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
    ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)) / r₀
  let A_grad := 4 * K_kl ^ p⁻¹ +
    (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ / (r₀ ^ p⁻¹ * c₀)
  2 * K_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ * (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) /
    8 ^ p

theorem expMomentComplexityConst_def (α K B₁ c_B L₀ L₁ p C_p V₀ : ℝ) :
    expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ = fun c₀ ↦
      let r₀ := Real.exp (-((p + 1) / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ ((p + 1) / 2) / (p + 1)
      let K_kl := (V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
        ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)) / r₀
      let A_grad := 4 * K_kl ^ p⁻¹ +
        (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ / (r₀ ^ p⁻¹ * c₀)
      2 * K_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ *
        (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) / 8 ^ p := by rfl

@[simp, grind =]
theorem expMomentComplexityConst_apply (α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ) :
    expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ =
      let r₀ := Real.exp (-((p + 1) / 2 + 1 / 6)) * (1 / 2 : ℝ) ^ ((p + 1) / 2) / (p + 1)
      let K_kl := (V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
        ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)) / r₀
      let A_grad := 4 * K_kl ^ p⁻¹ +
        (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ / (r₀ ^ p⁻¹ * c₀)
      2 * K_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ *
        (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) / 8 ^ p := by rfl

/-- Strict positivity of `expMomentComplexityConst`. -/
theorem expMomentComplexityConst_pos {α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ}
    (hB₁ : 0 < B₁) (hL₁ : 0 < L₁) (hp : 1 ≤ p) (hCp : 0 ≤ C_p) (hV₀ : 0 ≤ V₀) (hc₀ : 0 < c₀) :
    0 < expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ := by
  have hr₀ := gammaRatioLowerConst_pos hp
  have hMkl := zero_lt_one.trans_le (one_le_stdGaussianKlPrefactor hp hCp hV₀)
  have hMW : 0 < stdGaussianWassPrefactor p := by
    have : 0 < (1 + p) / 2 := by linarith
    dsimp [stdGaussianWassPrefactor]; positivity
  have hinv := stepSizeInvConst_pos (α := α) (K := K) (c_B := c_B) (L₀ := L₀) hB₁ hL₁
  change 0 < 2 * (stdGaussianKlPrefactor p C_p V₀ / gammaRatioLowerConst p) *
      stepSizeInvConst α K B₁ c_B L₀ L₁ *
      (C_p * (4 * (stdGaussianKlPrefactor p C_p V₀ / gammaRatioLowerConst p) ^ p⁻¹ +
        stdGaussianWassPrefactor p / (gammaRatioLowerConst p ^ p⁻¹ * c₀)) ^ p +
        (C_p + 1) / (c₀ ^ p * gammaRatioLowerConst p)) / 8 ^ p
  positivity

/-- Non-asymptotic iteration-complexity bound for MSVGD initialized from the mirrored standard
Gaussian `(stdGaussian ℝ^d).map (gradient ΨStar)` under `InformationTheory.HasExpMoment`
(with `(B₂, d)` entering `C_exp` only through `B₂ * d`). -/
theorem complexity_bound_stdGaussian_of_hasExpMoment
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ L₀ L₁ p C_p α : ℝ} (hd : 0 < d)
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    (hV : IsL0L1Smooth L₀ L₁ V) (hL₁ : 0 < L₁) [IsProbabilityMeasure (unnormGibbsMeasure V)]
    (hexp : HasExpMoment p (unnormGibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    (hα : 1 < α) :
    let μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient ΨStar)
    let γ := stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀)
    let V₀ := max ((d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0) 0
    let c₀ := min (bolleyVillaniConst p (unnormGibbsMeasure V)) 1
    let C_exp := expMomentComplexityConst α K B₁ (B₂ * d) L₀ L₁ p C_p V₀ c₀
    0 < γ ∧
      2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / γ ≤
        C_exp * (8 ^ p * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p *
          Real.Gamma ((p + d + 1) / 2) ^ 2 / ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 0 < n →
        C_exp * (8 ^ p * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p *
          Real.Gamma ((p + d + 1) / 2) ^ 2 / ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2 * ε)) ≤
          (n : ℝ) →
        (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
          mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε := by
  intro μ₀ γ V₀ c₀ C_exp
  have hV₀_nn : 0 ≤ V₀ := le_max_right _ _
  have hV0 : (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0 ≤ V₀ := le_max_left _ _
  have hc₀_pos : 0 < c₀ :=
    lt_min (bolleyVillaniConst_pos_of_unnormGibbsMeasure hd hpoly hexp) zero_lt_one
  have hc₀ : c₀ ≤ bolleyVillaniConst p (unnormGibbsMeasure V) := min_le_left _ _
  have hp := hpoly.one_le_p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hCp := hpoly.nonneg_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hZ := integrable_exp_neg_of_isProb_unnormGibbs hpoly.differentiable.continuous
  have hπ_eq : gibbsMeasure V = unnormGibbsMeasure V := gibbsMeasure_eq_unnormGibbsMeasure V
  obtain ⟨_, hcompl, _, hkl₀, hw₀, hD₀_rpow, hW₀_rpow⟩ :=
    stdGaussian_mirror_init_bounds hd hΨ hpoly hV₀_nn hV0
  have hx₀_nn := expMomentInitGradBound_nonneg Ψ ΨStar hZ hpoly μ₀
  have hγ_pos := stepSizeBound_pos hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂ hV.nonneg_L0 hL₁ hd hx₀_nn
  set R : ℝ := Real.Gamma ((p + d + 1) / 2) / ((p + 1) * Real.Gamma ((d : ℝ) / 2))
  set r₀ : ℝ := gammaRatioLowerConst p
  have hr₀_pos : 0 < r₀ := gammaRatioLowerConst_pos hp
  have hdp_le : (d : ℝ) ^ ((p + 1) / 2) ≤ R / r₀ :=
    (le_div_iff₀' hr₀_pos).mpr (gammaRatioLowerConst_mul_rpow_le hp hd)
  have h1_le_Rr : 1 ≤ R / r₀ := (Real.one_le_rpow hd_ge1 (by positivity)).trans hdp_le
  have hR_pos : 0 < R := (mul_pos hr₀_pos (by positivity)).trans_le
    (gammaRatioLowerConst_mul_rpow_le hp hd)
  set D₀ : ℝ := (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal
  set K_kl : ℝ := stdGaussianKlPrefactor p C_p V₀ / r₀
  have hMkl_ge1 := one_le_stdGaussianKlPrefactor hp hCp hV₀_nn
  have hKkl_pos : 0 < K_kl := div_pos (zero_lt_one.trans_le hMkl_ge1) hr₀_pos
  have hD₀_le : D₀ ≤ K_kl * R := hD₀_rpow.trans
    ((mul_le_mul_of_nonneg_left hdp_le (by linarith)).trans_eq (by dsimp [K_kl]; ring))
  have h1_le_KklR : 1 ≤ K_kl * R := (one_mul (1 : ℝ)).symm.trans_le
    ((mul_le_mul hMkl_ge1 h1_le_Rr zero_le_one (by linarith)).trans_eq (by dsimp [K_kl]; ring))
  have hrate_le : bolleyVillaniRate p D₀ ≤ 2 * K_kl ^ p⁻¹ * R ^ p⁻¹ := by
    rw [bolleyVillaniRate_apply, mul_assoc, ← Real.mul_rpow hKkl_pos.le hR_pos.le]
    have ht1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hD₀_le (inv_nonneg.mpr hp_pos.le)
    have ht2 := (Real.rpow_le_rpow (by positivity) (by linarith : D₀ / 2 ≤ K_kl * R)
      (by positivity : 0 ≤ (2 * p)⁻¹)).trans (Real.rpow_le_rpow_of_exponent_le h1_le_KklR
      (inv_anti₀ hp_pos (by linarith)))
    linarith
  set C_BV : ℝ := bolleyVillaniConst p (unnormGibbsMeasure V)
  have hCBV_pos : 0 < C_BV := hc₀_pos.trans_le hc₀
  have h1_le_CBV : 1 ≤ C_BV / c₀ := (one_le_div hc₀_pos).mpr hc₀
  have hMW_nn : 0 ≤ stdGaussianWassPrefactor p := by
    have : 0 < (1 + p) / 2 := by linarith
    dsimp [stdGaussianWassPrefactor]; positivity
  have hW₀_le : (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal ≤
      (stdGaussianWassPrefactor p / (r₀ ^ p⁻¹ * c₀)) * C_BV * R ^ p⁻¹ := by
    have hd_half : (d : ℝ) ^ (1 / 2 : ℝ) ≤ R ^ p⁻¹ / r₀ ^ p⁻¹ := by
      have hexp_le : (1 / 2 : ℝ) ≤ (p + 1) / 2 * p⁻¹ := by rw [le_mul_inv_iff₀ hp_pos]; linarith
      calc (d : ℝ) ^ (1 / 2 : ℝ)
          ≤ (d : ℝ) ^ ((p + 1) / 2 * p⁻¹) := Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp_le
        _ = ((d : ℝ) ^ ((p + 1) / 2)) ^ p⁻¹ := Real.rpow_mul hd_pos.le _ _
        _ ≤ (R / r₀) ^ p⁻¹ := Real.rpow_le_rpow (by positivity) hdp_le (by positivity)
        _ = R ^ p⁻¹ / r₀ ^ p⁻¹ := Real.div_rpow hR_pos.le hr₀_pos.le _
    exact hW₀_rpow.trans ((mul_le_mul_of_nonneg_left hd_half hMW_nn).trans
      ((le_mul_of_one_le_left (by positivity) h1_le_CBV).trans_eq (by ring)))
  set A_grad : ℝ := 4 * K_kl ^ p⁻¹ + stdGaussianWassPrefactor p / (r₀ ^ p⁻¹ * c₀)
  have hpow_grad : (2 * bolleyVillaniConst p (gibbsMeasure V) * bolleyVillaniRate p D₀ +
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p ≤ A_grad ^ p * C_BV ^ p * R := by
    rw [hπ_eq]
    have hsum : 2 * C_BV * bolleyVillaniRate p D₀ +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal ≤ (A_grad * C_BV) * R ^ p⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hrate_le (by positivity : 0 ≤ 2 * C_BV)
      dsimp only [A_grad]; linarith
    have hrate_nn : 0 ≤ bolleyVillaniRate p D₀ := bolleyVillaniRate_nonneg p ENNReal.toReal_nonneg
    refine (Real.rpow_le_rpow (by positivity) hsum hp_pos.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hCBV_pos.le, ← Real.rpow_mul hR_pos.le,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have h1_le_CBVpR : 1 ≤ (1 / (c₀ ^ p * r₀)) * (C_BV ^ p * R) := by
    have hcp : 1 ≤ C_BV ^ p / c₀ ^ p := by
      rw [← Real.div_rpow hCBV_pos.le hc₀_pos.le]; exact Real.one_le_rpow h1_le_CBV hp_pos.le
    simpa only [one_mul, div_mul_div_comm, one_div_mul_eq_div] using
      mul_le_mul hcp h1_le_Rr zero_le_one (by positivity)
  have hx₀_add1 : expMomentInitGradBound p C_p Ψ ΨStar V μ₀ + 1 ≤
      (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) * (C_BV ^ p * R) := by
    change C_p * (2 * bolleyVillaniConst p (gibbsMeasure V) * bolleyVillaniRate p D₀ +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p + 1 ≤ _
    linarith [mul_le_mul_of_nonneg_left hpow_grad hCp,
      mul_le_mul_of_nonneg_left h1_le_CBVpR (by positivity : 0 ≤ C_p + 1),
      show C_p * (A_grad ^ p * C_BV ^ p * R) + (C_p + 1) * ((1 / (c₀ ^ p * r₀)) * (C_BV ^ p * R)) =
        (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) * (C_BV ^ p * R) by ring]
  have hinv_γ := (inv_stepSizeBound_le hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂ hV.nonneg_L0 hL₁ hd
    hx₀_nn).trans (mul_le_mul_of_nonneg_left hx₀_add1 (stepSizeInvConst_pos hk.pos_B₁ hL₁).le)
  have hmain_bound : 2 * D₀ / γ ≤ C_exp * (8 ^ p * C_BV ^ p * Real.Gamma ((p + d + 1) / 2) ^ 2 /
      ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)) := by
    rw [div_eq_mul_inv]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hD₀_le zero_le_two) hinv_γ
      (inv_nonneg.mpr hγ_pos.le) (by positivity)
    have hR2 : R ^ 2 = Real.Gamma ((p + d + 1) / 2) ^ 2 /
        ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2) := by dsimp [R]; rw [div_pow, mul_pow]
    refine hprod.trans_eq ?_
    rw [mul_div_assoc (8 ^ p * C_BV ^ p), ← hR2]
    change _ = (2 * K_kl * stepSizeInvConst α K B₁ (B₂ * d) L₀ L₁ *
      (C_p * A_grad ^ p + (C_p + 1) / (c₀ ^ p * r₀)) / 8 ^ p) * _
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) p).ne']
  refine ⟨hγ_pos, hmain_bound, fun {ε} hε {n} hn hn_ge ↦ ?_⟩
  refine avg_mirroredSteinInfo_le_eps_of_hasExpMoment hΨ hk hV hZ (hπ_eq ▸ hexp) hpoly hcompl
    hkl₀ hw₀ hα hγ_pos le_rfl hε hn (le_trans ?_ hn_ge)
  simpa only [div_div, mul_div_assoc] using div_le_div_of_nonneg_right hmain_bound hε.le

/-- Asymptotic `(d : ℝ) ^ (p + 1)` dimension scaling of the Gamma-ratio complexity factor. -/
theorem isTheta_expMoment_gamma_factor {p : ℝ} (hp : 1 ≤ p) :
    (fun d : ℕ ↦ 8 ^ p * Real.Gamma ((p + d + 1) / 2) ^ 2 /
      ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)) =Θ[atTop] (fun d : ℕ ↦ (d : ℝ) ^ (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  have hc : (8 : ℝ) ^ p / (p + 1) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 8 ^ p / (p + 1) ^ 2).ne'
  have htheta := (isTheta_gamma_ratio_sq_add_one hp).const_mul_left hc
  have heq : (fun d : ℕ ↦ 8 ^ p / (p + 1) ^ 2 *
      (Real.Gamma ((p + d + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) ^ 2) =ᶠ[atTop]
      (fun d : ℕ ↦ 8 ^ p * Real.Gamma ((p + d + 1) / 2) ^ 2 /
        ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)) :=
    Eventually.of_forall fun _ ↦ by dsimp only; rw [div_pow, div_mul_div_comm]
  exact ⟨htheta.1.congr' heq EventuallyEq.rfl, htheta.2.congr' EventuallyEq.rfl heq⟩

/-- Dimension-free constant for the polynomial `(d : ℝ) ^ (p + 1)` complexity bound under
`InformationTheory.HasExpMoment`. -/
def expMomentDimComplexityConst (α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ) : ℝ :=
  expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ * 8 ^ p *
    (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) / (p + 1)) ^ 2

theorem expMomentDimComplexityConst_def (α K B₁ c_B L₀ L₁ p C_p V₀ : ℝ) :
    expMomentDimComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ = fun c₀ ↦
      expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ * 8 ^ p *
        (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) / (p + 1)) ^ 2 := by rfl

@[simp, grind =]
theorem expMomentDimComplexityConst_apply (α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ) :
    expMomentDimComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ =
      expMomentComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ * 8 ^ p *
        (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) / (p + 1)) ^ 2 := by rfl

/-- Strict positivity of `expMomentDimComplexityConst`. -/
theorem expMomentDimComplexityConst_pos {α K B₁ c_B L₀ L₁ p C_p V₀ c₀ : ℝ}
    (hB₁ : 0 < B₁) (hL₁ : 0 < L₁) (hp : 1 ≤ p) (hCp : 0 ≤ C_p) (hV₀ : 0 ≤ V₀) (hc₀ : 0 < c₀) :
    0 < expMomentDimComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ c₀ := by
  have h1 := expMomentComplexityConst_pos (α := α) (K := K) (c_B := c_B) (L₀ := L₀)
    hB₁ hL₁ hp hCp hV₀ hc₀
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < (2 + p) / 2 := by linarith
  rw [expMomentDimComplexityConst_apply]; positivity

/-- Explicit `(d : ℝ) ^ (p + 1)` polynomial dimension-dependence corollary of
`complexity_bound_stdGaussian_of_hasExpMoment`. -/
theorem complexity_bound_stdGaussian_dim_of_hasExpMoment
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ L₀ L₁ p C_p α : ℝ} (hd : 0 < d)
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    (hV : IsL0L1Smooth L₀ L₁ V) (hL₁ : 0 < L₁) [IsProbabilityMeasure (unnormGibbsMeasure V)]
    (hexp : HasExpMoment p (unnormGibbsMeasure V)) (hpoly : HasPolyGradGrowth p C_p V)
    (hα : 1 < α) :
    let μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient ΨStar)
    let γ := stepSizeBound α K B₁ B₂ L₀ L₁ d (expMomentInitGradBound p C_p Ψ ΨStar V μ₀)
    let V₀ := max ((d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0) 0
    let c₀ := min (bolleyVillaniConst p (unnormGibbsMeasure V)) 1
    let C_dim := expMomentDimComplexityConst α K B₁ (B₂ * d) L₀ L₁ p C_p V₀ c₀
    2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / γ ≤
      C_dim * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p * (d : ℝ) ^ (p + 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 0 < n →
      C_dim * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p * (d : ℝ) ^ (p + 1) / ε ≤ (n : ℝ) →
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
        mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε := by
  intro μ₀ γ V₀ c₀ C_dim
  have hp := hpoly.one_le_p
  have hp1 : 0 < p + 1 := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hV₀_nn : 0 ≤ V₀ := le_max_right _ _
  have hc₀_pos : 0 < c₀ :=
    lt_min (bolleyVillaniConst_pos_of_unnormGibbsMeasure hd hpoly hexp) zero_lt_one
  have hc₀ : c₀ ≤ bolleyVillaniConst p (unnormGibbsMeasure V) := min_le_left _ _
  obtain ⟨_, hmain, hiter⟩ := complexity_bound_stdGaussian_of_hasExpMoment hd hΨ hk hV hL₁ hexp
    hpoly hα
  have hgrat : Real.Gamma ((p + d + 1) / 2) / ((p + 1) * Real.Gamma ((d : ℝ) / 2)) ≤
      (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) / (p + 1)) * (d : ℝ) ^ ((p + 1) / 2) := by
    have h := gamma_ratio_le_mul_rpow (q := p + 1) (by linarith) hd
    rw [show (p + 1 + (d : ℝ)) / 2 = (p + (d : ℝ) + 1) / 2 by ring,
      show (1 + (p + 1)) / 2 = (2 + p) / 2 by ring] at h
    simpa only [div_div, mul_comm (Real.Gamma ((d : ℝ) / 2)) (p + 1), mul_div_right_comm] using
      div_le_div_of_nonneg_right h hp1.le
  have hg_nn : 0 ≤ Real.Gamma ((p + d + 1) / 2) / ((p + 1) * Real.Gamma ((d : ℝ) / 2)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg hp1.le (Real.Gamma_pos_of_pos (by positivity)).le)
  have hsq : Real.Gamma ((p + d + 1) / 2) ^ 2 / ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2) ≤
      (Real.exp (1 / 6) * ((2 + p) / 2) ^ ((p + 1) / 2) / (p + 1)) ^ 2 * (d : ℝ) ^ (p + 1) := by
    have hdp2 : ((d : ℝ) ^ ((p + 1) / 2)) ^ 2 = (d : ℝ) ^ (p + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num
    simpa only [div_pow, mul_pow, hdp2] using pow_le_pow_left₀ hg_nn hgrat 2
  have hCexp_pos := expMomentComplexityConst_pos (α := α) (K := K) (c_B := B₂ * d) (L₀ := L₀)
    hk.pos_B₁ hL₁ hp hpoly.nonneg_const hV₀_nn hc₀_pos
  have hCBV_pos : 0 < bolleyVillaniConst p (unnormGibbsMeasure V) := hc₀_pos.trans_le hc₀
  have hfac_le : expMomentComplexityConst α K B₁ (B₂ * d) L₀ L₁ p C_p V₀ c₀ *
      (8 ^ p * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p *
        Real.Gamma ((p + d + 1) / 2) ^ 2 / ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)) ≤
      C_dim * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p * (d : ℝ) ^ (p + 1) := by
    refine (Eq.le (by ring : _ = expMomentComplexityConst α K B₁ (B₂ * d) L₀ L₁ p C_p V₀ c₀ *
      8 ^ p * bolleyVillaniConst p (unnormGibbsMeasure V) ^ p *
      (Real.Gamma ((p + d + 1) / 2) ^ 2 / ((p + 1) ^ 2 * Real.Gamma ((d : ℝ) / 2) ^ 2)))).trans ?_
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
      (by dsimp only [C_dim, expMomentDimComplexityConst]; ring)
  refine ⟨hmain.trans hfac_le, fun {ε} hε {n} hn hn_ge ↦ hiter hε hn (le_trans ?_ hn_ge)⟩
  rw [← mul_div_assoc, div_mul_eq_div_div, mul_div_assoc]
  exact div_le_div_of_nonneg_right hfac_le hε.le

end ExpMomentComplexity

/-! ## Section 3: Better Descent & Complexity under `HasPowerTransportEntropy` -/

section PowerTransportEntropy

variable {d : ℕ}

/-- Step-dependent upper bound on the expected potential gradient norm at `μ` relative to `μ₀`
under Talagrand's `T_p(1 / lam)` inequality. -/
def tpStepGradBound (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  C_p * (Real.sqrt (2 * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal / lam) +
    Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p

theorem tpStepGradBound_def (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) :
    tpStepGradBound p C_p lam Ψ ΨStar V = fun μ μ₀ ↦
      C_p * (Real.sqrt (2 * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

@[simp, grind =]
theorem tpStepGradBound_apply (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    tpStepGradBound p C_p lam Ψ ΨStar V μ μ₀ =
      C_p * (Real.sqrt (2 * (klDiv μ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

/-- Trajectory-independent upper bound on the expected potential gradient norm under Talagrand's
`T_p(1 / lam)` inequality. -/
def tpInitGradBound (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  C_p * (2 * Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p

theorem tpInitGradBound_def (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ) :
    tpInitGradBound p C_p lam Ψ ΨStar V = fun μ₀ ↦
      C_p * (2 * Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

@[simp, grind =]
theorem tpInitGradBound_apply (p C_p lam : ℝ) (Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    tpInitGradBound p C_p lam Ψ ΨStar V μ₀ =
      C_p * (2 * Real.sqrt (2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / lam) +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p + C_p := by rfl

private lemma tpInitGradBound_nonneg {p C_p : ℝ} (lam : ℝ)
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpoly : HasPolyGradGrowth p C_p V) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ tpInitGradBound p C_p lam Ψ ΨStar V μ₀ := by
  have hCp := hpoly.nonneg_const
  rw [tpInitGradBound_apply]; positivity

section TrajectoryTp

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
  {K B₁ B₂ L₀ L₁ p C_p lam α γ : ℝ}

/-- Single-step MSVGD KL descent at iterate `n` under `HasPowerTransportEntropy` when `γ` is
bounded via `tpStepGradBound`. -/
theorem klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy_step
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0) (n : ℕ)
    (hkl_n : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d
      (tpStepGradBound p C_p lam Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) μ₀)) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  have hM := integral_norm_gradient_msvgdIter_le_of_hasPowerTransportEntropy (H₀ := H₀)
    hΨ hZ hlam hTp hpoly hμ₀ γ n hkl_n hkl₀ hw₀
  rw [← tpStepGradBound_apply] at hM
  exact (klDiv_msvgdIter_succ_of_integral_grad_le hΨ hk hV hZ hμ₀ n hkl_n
    (integrable_norm_gradient_msvgdIter_of_hasPowerTransportEntropy (H₀ := H₀)
      hΨ hZ hTp hpoly hμ₀ γ n hkl_n) hM hα hγ0 hγ).2

private lemma tpStepGradBound_le_tpInitGradBound
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (hlam : 0 < lam) (hpoly : HasPolyGradGrowth p C_p V)
    {μ μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hle : (klDiv μ (primalGibbsMeasure ΨStar V)).toReal ≤
      (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal) :
    tpStepGradBound p C_p lam Ψ ΨStar V μ μ₀ ≤ tpInitGradBound p C_p lam Ψ ΨStar V μ₀ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hpoly.one_le_p
  have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle zero_le_two) hlam.le)
  have hCp := hpoly.nonneg_const
  rw [tpStepGradBound_apply, tpInitGradBound_apply]; gcongr; linarith

/-- Inductive finiteness and monotonicity bound for `klDiv` along `msvgdIter` under
`InformationTheory.HasPowerTransportEntropy`. -/
theorem klDiv_msvgdIter_ne_top_and_le_init_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀)) (n : ℕ) :
    klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤ ∧
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
        (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal := by
  induction n with
  | zero => simp [hkl₀]
  | succ k ih =>
    have hstep := tpStepGradBound_le_tpInitGradBound Ψ ΨStar hlam hpoly ih.2
    rw [tpStepGradBound_apply] at hstep
    obtain ⟨hkl_succ, hdesc⟩ := klDiv_msvgdIter_succ_of_integral_grad_le hΨ hk hV hZ hμ₀ k ih.1
      (integrable_norm_gradient_msvgdIter_of_hasPowerTransportEntropy (H₀ := H₀)
        hΨ hZ hTp hpoly hμ₀ γ k ih.1)
      ((integral_norm_gradient_msvgdIter_le_of_hasPowerTransportEntropy (H₀ := H₀)
        hΨ hZ hlam hTp hpoly hμ₀ γ k ih.1 hkl₀ hw₀).trans hstep) hα hγ0 hγ
    have hI_nn := mirroredSteinInfo_nonneg (H₀ := H₀) Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)
    exact ⟨hkl_succ, by nlinarith [ih.2]⟩

/-- Finiteness `klDiv μ_n π ≠ ⊤` for all `n : ℕ` under `HasPowerTransportEntropy`. -/
theorem klDiv_msvgdIter_ne_top_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀)) (n : ℕ) :
    klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤ :=
  (klDiv_msvgdIter_ne_top_and_le_init_of_hasPowerTransportEntropy hΨ hk hV hZ hlam hTp hpoly
    hμ₀ hkl₀ hw₀ hα hγ0 hγ n).1

/-- Monotonicity `(klDiv μ_n π).toReal ≤ (klDiv μ₀ π).toReal` under `HasPowerTransportEntropy`. -/
theorem klDiv_msvgdIter_le_init_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀)) (n : ℕ) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal :=
  (klDiv_msvgdIter_ne_top_and_le_init_of_hasPowerTransportEntropy hΨ hk hV hZ hlam hTp hpoly
    hμ₀ hkl₀ hw₀ hα hγ0 hγ n).2

/-- Trajectory-independent MSVGD KL descent bound for all `n : ℕ` under `HasPowerTransportEntropy`.
-/
theorem klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀)) (n : ℕ) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  obtain ⟨hkl_n, hle_n⟩ := klDiv_msvgdIter_ne_top_and_le_init_of_hasPowerTransportEntropy
    hΨ hk hV hZ hlam hTp hpoly hμ₀ hkl₀ hw₀ hα hγ0 hγ n
  have hstep_nn : 0 ≤ tpStepGradBound p C_p lam Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) μ₀ := by
    have := hpoly.nonneg_const
    rw [tpStepGradBound_apply]; positivity
  exact klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy_step hΨ hk hV hZ hlam hTp hpoly
    hμ₀ n hkl_n hkl₀ hw₀ hα hγ0 (hγ.trans (stepSizeBound_anti hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂
      hV.nonneg_L0 hV.nonneg_L1 d hstep_nn (tpStepGradBound_le_tpInitGradBound Ψ ΨStar hlam hpoly
        hle_n)))

/-- Cesàro average convergence bound for `mirroredSteinInfo` under `HasPowerTransportEntropy`. -/
theorem avg_mirroredSteinInfo_le_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ_pos : 0 < γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀))
    {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤
      2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / ((n : ℝ) * γ) := by
  simpa only [msvgdIter_zero] using cesaro_avg_le_of_step_descent
    (f := fun k ↦ (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ k) (primalGibbsMeasure ΨStar V)).toReal)
    hγ_pos hn ENNReal.toReal_nonneg fun k ↦
      klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy hΨ hk hV hZ hlam hTp hpoly hμ₀
        hkl₀ hw₀ hα hγ_pos.le hγ k

/-- `ε`-accuracy guarantee for the Cesàro average of `mirroredSteinInfo` under
`HasPowerTransportEntropy`. -/
theorem avg_mirroredSteinInfo_le_eps_of_hasPowerTransportEntropy
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (interior Ω)ᶜ = 0)
    (hkl₀ : klDiv μ₀ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hw₀ : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ₀.map (gradient Ψ)) (Measure.dirac 0) ≠ ⊤)
    (hα : 1 < α) (hγ_pos : 0 < γ)
    (hγ : γ ≤ stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀))
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hn_ge : 2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / (γ * ε) ≤ (n : ℝ)) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε :=
  cesaro_avg_le_eps_of_bound hγ_pos hε hn
    (avg_mirroredSteinInfo_le_of_hasPowerTransportEntropy hΨ hk hV hZ hlam hTp hpoly hμ₀
      hkl₀ hw₀ hα hγ_pos hγ hn) hn_ge

end TrajectoryTp

/-- Dimension- and potential-independent complexity prefactor for MSVGD under
`InformationTheory.HasPowerTransportEntropy`. -/
def tpComplexityConst (α K B₁ c_B L₀ L₁ p C_p V₀ lam_max : ℝ) : ℝ :=
  let M_kl := V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
    ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)
  let B_grad := 2 * Real.sqrt (2 * M_kl) +
    (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ * Real.sqrt lam_max
  2 * M_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ * (C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2))

theorem tpComplexityConst_def (α K B₁ c_B L₀ L₁ p C_p V₀ : ℝ) :
    tpComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ = fun lam_max ↦
      let M_kl := V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
        ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)
      let B_grad := 2 * Real.sqrt (2 * M_kl) +
        (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ * Real.sqrt lam_max
      2 * M_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ *
        (C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2)) := by rfl

@[simp, grind =]
theorem tpComplexityConst_apply (α K B₁ c_B L₀ L₁ p C_p V₀ lam_max : ℝ) :
    tpComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ lam_max =
      let M_kl := V₀ + 1 + (C_p / (p + 1)) * 2 ^ ((p + 1) / 2) * Real.exp (1 / 6) *
        ((2 + p) / 2) ^ ((p + 1) / 2) + C_p * Real.sqrt 2 * Real.exp (1 / 6)
      let B_grad := 2 * Real.sqrt (2 * M_kl) +
        (2 ^ (p / 2) * Real.exp (1 / 6) * ((1 + p) / 2) ^ (p / 2)) ^ p⁻¹ * Real.sqrt lam_max
      2 * M_kl * stepSizeInvConst α K B₁ c_B L₀ L₁ *
        (C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2)) := by rfl

/-- Strict positivity of `tpComplexityConst`. -/
theorem tpComplexityConst_pos {α K B₁ c_B L₀ L₁ p C_p V₀ lam_max : ℝ}
    (hB₁ : 0 < B₁) (hL₁ : 0 < L₁) (hp : 1 ≤ p) (hCp : 0 ≤ C_p) (hV₀ : 0 ≤ V₀)
    (hlam_max : 0 < lam_max) :
    0 < tpComplexityConst α K B₁ c_B L₀ L₁ p C_p V₀ lam_max := by
  have hMkl := zero_lt_one.trans_le (one_le_stdGaussianKlPrefactor hp hCp hV₀)
  have hMW : 0 < stdGaussianWassPrefactor p := by
    have : 0 < (1 + p) / 2 := by linarith
    dsimp [stdGaussianWassPrefactor]; positivity
  have hinv := stepSizeInvConst_pos (α := α) (K := K) (c_B := c_B) (L₀ := L₀) hB₁ hL₁
  change 0 < 2 * stdGaussianKlPrefactor p C_p V₀ * stepSizeInvConst α K B₁ c_B L₀ L₁ *
      (C_p * (2 * Real.sqrt (2 * stdGaussianKlPrefactor p C_p V₀) +
        stdGaussianWassPrefactor p * Real.sqrt lam_max) ^ p + (C_p + 1) * lam_max ^ (p / 2))
  positivity

/-- Non-asymptotic `(d : ℝ) ^ ((p + 2) * (p + 1) / 4) / lam ^ (p / 2)` complexity bound for MSVGD
initialized from `(stdGaussian ℝ^d).map (gradient ΨStar)` under `HasPowerTransportEntropy`
(with `(B₂, d)` entering `C_tp` only through `B₂ * d`). -/
theorem complexity_bound_stdGaussian_of_hasPowerTransportEntropy
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ L₀ L₁ p C_p lam α : ℝ}
    (hd : 0 < d) (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    (hV : IsL0L1Smooth L₀ L₁ V) (hL₁ : 0 < L₁)
    [IsProbabilityMeasure (unnormGibbsMeasure V)] (hlam : 0 < lam)
    (hTp : HasPowerTransportEntropy p (unnormGibbsMeasure V) (Real.toNNReal lam⁻¹))
    (hpoly : HasPolyGradGrowth p C_p V) (hα : 1 < α) :
    let μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient ΨStar)
    let γ := stepSizeBound α K B₁ B₂ L₀ L₁ d (tpInitGradBound p C_p lam Ψ ΨStar V μ₀)
    let V₀ := max ((d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0) 0
    let lam_max := max lam 1
    let C_tp := tpComplexityConst α K B₁ (B₂ * d) L₀ L₁ p C_p V₀ lam_max
    0 < γ ∧
      2 * (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal / γ ≤
        C_tp * ((d : ℝ) ^ ((p + 2) * (p + 1) / 4) / lam ^ (p / 2)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 0 < n →
        C_tp * ((d : ℝ) ^ ((p + 2) * (p + 1) / 4) / (lam ^ (p / 2) * ε)) ≤ (n : ℝ) →
        (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
          mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε := by
  intro μ₀ γ V₀ lam_max C_tp
  have hV₀_nn : 0 ≤ V₀ := le_max_right _ _
  have hV0 : (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0 ≤ V₀ := le_max_left _ _
  have hlam_max : lam ≤ lam_max := le_max_left _ _
  have hp := hpoly.one_le_p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hCp := hpoly.nonneg_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlam_max_pos : 0 < lam_max := hlam.trans_le hlam_max
  have hZ := integrable_exp_neg_of_isProb_unnormGibbs hpoly.differentiable.continuous
  have hTp_gibbs : HasPowerTransportEntropy p (gibbsMeasure V) (Real.toNNReal lam⁻¹) :=
    (gibbsMeasure_eq_unnormGibbsMeasure V).symm ▸ hTp
  obtain ⟨_, hcompl, _, hkl₀, hw₀, hD₀_le, hW₀_rpow⟩ :=
    stdGaussian_mirror_init_bounds hd hΨ hpoly hV₀_nn hV0
  have hx₀_nn := tpInitGradBound_nonneg lam Ψ ΨStar hpoly μ₀
  have hγ_pos := stepSizeBound_pos hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂ hV.nonneg_L0 hL₁ hd hx₀_nn
  set D₀ : ℝ := (klDiv μ₀ (primalGibbsMeasure ΨStar V)).toReal
  set M_kl : ℝ := stdGaussianKlPrefactor p C_p V₀
  have hMkl_pos : 0 < M_kl := zero_lt_one.trans_le (one_le_stdGaussianKlPrefactor hp hCp hV₀_nn)
  have hsqrt_D : Real.sqrt (2 * D₀ / lam) ≤
      (Real.sqrt (2 * M_kl) / Real.sqrt lam) * (d : ℝ) ^ ((p + 1) / 4) := by
    have h1 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD₀_le zero_le_two) hlam.le)
    have hdsq : Real.sqrt ((d : ℝ) ^ ((p + 1) / 2)) = (d : ℝ) ^ ((p + 1) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
    refine h1.trans_eq ?_
    rw [show 2 * (M_kl * (d : ℝ) ^ ((p + 1) / 2)) / lam =
        (2 * M_kl / lam) * (d : ℝ) ^ ((p + 1) / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), hdsq]
  set M_W : ℝ := stdGaussianWassPrefactor p
  have hMW_nn : 0 ≤ M_W := by
    have : 0 < (1 + p) / 2 := by linarith
    dsimp [M_W, stdGaussianWassPrefactor]; positivity
  have hW₀_le : (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal ≤
      (M_W * Real.sqrt lam_max / Real.sqrt lam) * (d : ℝ) ^ ((p + 1) / 4) := by
    have hlam_rat : 1 ≤ Real.sqrt lam_max / Real.sqrt lam :=
      (one_le_div (Real.sqrt_pos.mpr hlam)).mpr (Real.sqrt_le_sqrt hlam_max)
    have hd_exp : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ ((p + 1) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
    exact hW₀_rpow.trans ((mul_le_mul (le_mul_of_one_le_right hMW_nn hlam_rat) hd_exp
      (by positivity) (by positivity)).trans_eq (by ring))
  set B_grad : ℝ := 2 * Real.sqrt (2 * M_kl) + M_W * Real.sqrt lam_max
  have hpow_tp : (2 * Real.sqrt (2 * D₀ / lam) +
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal) ^ p ≤
      B_grad ^ p * ((d : ℝ) ^ (p * (p + 1) / 4) / lam ^ (p / 2)) := by
    have hw_nn : 0 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (gradient Ψ)) (Measure.dirac 0)).toReal := ENNReal.toReal_nonneg
    have hsum := (add_le_add (mul_le_mul_of_nonneg_left hsqrt_D zero_le_two) hW₀_le).trans_eq
      (by dsimp [B_grad]; ring : _ = B_grad * ((d : ℝ) ^ ((p + 1) / 4) / Real.sqrt lam))
    refine (Real.rpow_le_rpow (by positivity) hsum hp_pos.le).trans_eq ?_
    have hsqrt_p : (Real.sqrt lam) ^ p = lam ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; congr 1; ring
    have hdp : ((d : ℝ) ^ ((p + 1) / 4)) ^ p = (d : ℝ) ^ (p * (p + 1) / 4) := by
      rw [← Real.rpow_mul hd_pos.le]; congr 1; ring
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity), hdp, hsqrt_p]
  have h1_le_tp : 1 ≤ lam_max ^ (p / 2) * ((d : ℝ) ^ (p * (p + 1) / 4) / lam ^ (p / 2)) := by
    have hlam_p : 1 ≤ lam_max ^ (p / 2) / lam ^ (p / 2) :=
      (one_le_div (Real.rpow_pos_of_pos hlam (p / 2))).mpr
        (Real.rpow_le_rpow hlam.le hlam_max (by positivity))
    have hd_p : 1 ≤ (d : ℝ) ^ (p * (p + 1) / 4) := Real.one_le_rpow hd_ge1 (by positivity)
    exact (one_mul (1 : ℝ)).symm.trans_le
      ((mul_le_mul hlam_p hd_p zero_le_one (by positivity)).trans_eq (by ring))
  have hx₀_add1 : tpInitGradBound p C_p lam Ψ ΨStar V μ₀ + 1 ≤
      (C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2)) *
        ((d : ℝ) ^ (p * (p + 1) / 4) / lam ^ (p / 2)) := by
    rw [tpInitGradBound_apply]
    nlinarith [mul_le_mul_of_nonneg_left hpow_tp hCp,
      mul_le_mul_of_nonneg_left h1_le_tp (by positivity : 0 ≤ C_p + 1)]
  have hinv_γ := (inv_stepSizeBound_le hα hΨ.pos_K hk.pos_B₁ hk.pos_B₂ hV.nonneg_L0 hL₁ hd
    hx₀_nn).trans (mul_le_mul_of_nonneg_left hx₀_add1 (stepSizeInvConst_pos hk.pos_B₁ hL₁).le)
  have hmain_bound : 2 * D₀ / γ ≤
      C_tp * ((d : ℝ) ^ ((p + 2) * (p + 1) / 4) / lam ^ (p / 2)) := by
    rw [div_eq_mul_inv]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hD₀_le zero_le_two) hinv_γ
      (inv_nonneg.mpr hγ_pos.le) (by positivity)
    have hexp_sum : (d : ℝ) ^ ((p + 1) / 2) * (d : ℝ) ^ (p * (p + 1) / 4) =
        (d : ℝ) ^ ((p + 2) * (p + 1) / 4) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
    refine hprod.trans_eq ?_
    rw [show 2 * (M_kl * (d : ℝ) ^ ((p + 1) / 2)) * (stepSizeInvConst α K B₁ (B₂ * d) L₀ L₁ *
          ((C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2)) *
            ((d : ℝ) ^ (p * (p + 1) / 4) / lam ^ (p / 2)))) =
        C_tp * (((d : ℝ) ^ ((p + 1) / 2) * (d : ℝ) ^ (p * (p + 1) / 4)) / lam ^ (p / 2)) by
      change _ = (2 * M_kl * stepSizeInvConst α K B₁ (B₂ * d) L₀ L₁ *
        (C_p * B_grad ^ p + (C_p + 1) * lam_max ^ (p / 2))) * _; ring, hexp_sum]
  refine ⟨hγ_pos, hmain_bound, fun {ε} hε {n} hn hn_ge ↦ ?_⟩
  refine avg_mirroredSteinInfo_le_eps_of_hasPowerTransportEntropy hΨ hk hV hZ hlam hTp_gibbs
    hpoly hcompl hkl₀ hw₀ hα hγ_pos le_rfl hε hn (le_trans ?_ hn_ge)
  simpa only [div_div, mul_div_assoc] using div_le_div_of_nonneg_right hmain_bound hε.le

/-- For `1 ≤ p ≤ 2`, `(p + 2) * (p + 1) / 4 ≤ p + 1`. -/
theorem tp_dim_exponent_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (p + 2) * (p + 1) / 4 ≤ p + 1 := by nlinarith

/-- For `1 ≤ p < 2`, `(p + 2) * (p + 1) / 4 < p + 1`. -/
theorem tp_dim_exponent_lt {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    (p + 2) * (p + 1) / 4 < p + 1 := by nlinarith

end PowerTransportEntropy

/-! ## Section 4: Joint Non-Vacuity on the `d`-Dimensional Probability Simplex -/

section SimplexNonVacuity

/-- Normalized shifted-Gaussian dual potential
`V(x) = ‖x - e₀‖² / 2 + (d / 2) * log (2 * π)` on `ℝ^d` (`0 < d`), centered at `e₀`. -/
def simplexShiftedGaussianPotential (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩‖ ^ 2 / 2 + (d : ℝ) / 2 * Real.log (2 * Real.pi)

theorem simplexShiftedGaussianPotential_def (d : ℕ) (hd : 0 < d) :
    simplexShiftedGaussianPotential d hd = fun x ↦
      ‖x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩‖ ^ 2 / 2 +
        (d : ℝ) / 2 * Real.log (2 * Real.pi) := by rfl

@[simp, grind =]
theorem simplexShiftedGaussianPotential_apply (d : ℕ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexShiftedGaussianPotential d hd x =
      ‖x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩‖ ^ 2 / 2 +
        (d : ℝ) / 2 * Real.log (2 * Real.pi) := by rfl

private lemma hasGradientAt_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (simplexShiftedGaussianPotential d hd)
      (x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩) x := by
  set e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hfd := ((TauCeti.hasGradientAt_norm_sq_sub e₀ x).hasFDerivAt.const_smul
    (1 / 2 : ℝ)).add_const ((d : ℝ) / 2 * Real.log (2 * Real.pi))
  have hfn : ((1 / 2 : ℝ) • fun y ↦ ‖y - e₀‖ ^ 2) = fun y ↦ ‖y - e₀‖ ^ 2 / 2 :=
    funext fun y ↦ by simp [div_eq_inv_mul]
  have hclm : (1 / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      ((2 : ℝ) • (x - e₀)) = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - e₀) := by
    rw [← map_smul, smul_smul]; norm_num
  rw [hfn, hclm] at hfd; exact hasGradientAt_iff_hasFDerivAt.mpr hfd

private lemma gradient_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    gradient (simplexShiftedGaussianPotential d hd) =
      fun x ↦ x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩ :=
  funext fun x ↦ (hasGradientAt_simplexShiftedGaussianPotential hd x).gradient

/-- `simplexShiftedGaussianPotential d hd` satisfies `IsL0L1Smooth 1 1`. -/
theorem isL0L1Smooth_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    IsL0L1Smooth 1 1 (simplexShiftedGaussianPotential d hd) := by
  rw [isL0L1Smooth_iff, Optimization.isGeneralizedSmooth_iff]
  refine ⟨zero_le_one, zero_le_one, ?_, fun x ↦ ?_⟩
  · rw [simplexShiftedGaussianPotential_def]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).add contDiff_const
  · rw [gradient_simplexShiftedGaussianPotential hd]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        y - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
      simpa using (hasFDerivAt_id x).sub_const (EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩)
    rw [hfd.fderiv]
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)),
      norm_nonneg (x - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩)]

/-- `simplexShiftedGaussianPotential d hd` satisfies `HasPolyGradGrowth 1 1`. -/
theorem hasPolyGradGrowth_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    HasPolyGradGrowth 1 1 (simplexShiftedGaussianPotential d hd) := by
  rw [hasPolyGradGrowth_iff]
  refine ⟨le_rfl, fun x ↦ (hasGradientAt_simplexShiftedGaussianPotential hd x).differentiableAt,
    fun x ↦ ?_⟩
  rw [gradient_simplexShiftedGaussianPotential hd, Real.rpow_one, one_mul]
  exact (norm_sub_le x _).trans_eq (by rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _])

/-- `unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)` equals `stdGaussian` translated by
`e₀`. -/
theorem unnormGibbsMeasure_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    unnormGibbsMeasure (simplexShiftedGaussianPotential d hd) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun y ↦ y + EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩) := by
  set e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2 / 2 + (d : ℝ) / 2 * Real.log (2 * Real.pi))))) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    refine withDensity_congr_ae (Eventually.of_forall fun y ↦ congrArg ENNReal.ofReal ?_)
    simp only [Fintype.card_fin, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      ← Real.exp_add]; congr 1; ring
  have hmeas_add : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y + e₀) := measurable_add_const e₀
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-simplexShiftedGaussianPotential d hd x))
  have hg : Measurable g := (Real.continuous_exp.comp
    (isL0L1Smooth_simplexShiftedGaussianPotential hd).contDiff.continuous.neg).measurable
    |>.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hmeas_add hs, hstd, unnormGibbsMeasure_def,
    withDensity_apply _ (hs.preimage hmeas_add), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hmeas_add), ← lintegral_indicator hs]
  have hind : ((fun y ↦ y + e₀) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal
      (Real.exp (-(‖y‖ ^ 2 / 2 + (d : ℝ) / 2 * Real.log (2 * Real.pi))))) =
      fun y ↦ s.indicator g (y + e₀) := by
    ext y; by_cases hy : y + e₀ ∈ s
    · simp only [mem_preimage, hy, indicator_of_mem, g, simplexShiftedGaussianPotential_apply]
      rw [show y + e₀ - EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩ = y from add_sub_cancel_right y _]
    · simp only [mem_preimage, hy, not_false_eq_true, indicator_of_notMem]
  rw [hind, ← lintegral_map (hg.indicator hs) hmeas_add, map_add_right_eq_self volume e₀]

/-- `unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)` is a probability measure. -/
theorem isProbabilityMeasure_unnormGibbsMeasure_simplexShiftedGaussianPotential
    {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)) := by
  rw [unnormGibbsMeasure_simplexShiftedGaussianPotential hd]
  exact ⟨by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Exponential moment witness `HasExpMoment 1` for `simplexShiftedGaussianPotential d hd`. -/
theorem hasExpMoment_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    HasExpMoment 1 (unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)) := by
  set e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnorm_sq_map : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun y ↦ ‖y‖ ^ 2) =
      gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    have h1 := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
    simp only [finrank_euclideanSpace_fin] at h1
    have h2 := TauCeti.Probability.chiMeasure_map_sq (k := (d : ℝ)) zero_lt_one
    simp only [one_pow, one_mul, Measure.map_id'] at h2
    change ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      ((fun x : ℝ ↦ x ^ 2) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)) = _
    rw [← Measure.map_map (continuous_pow 2).measurable continuous_norm.measurable, h1, h2,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos]
  have hgamma_int : Integrable (fun u : ℝ ↦ Real.exp ((1 / 4 : ℝ) * u))
      (gammaMeasure ((d : ℝ) / 2) (1 / 2)) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by positivity) (by norm_num)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  rw [← hnorm_sq_map] at hgamma_int
  have hquad_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp ((1 / 4) * ‖y‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_map_measure (g := fun u : ℝ ↦ Real.exp ((1 / 4 : ℝ) * u))
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (by fun_prop) (by fun_prop)).mp hgamma_int
  have hlin_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (1 * dist e₀ (y + e₀) ^ (1 : ℝ))) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine (hquad_int.const_mul (Real.exp 1)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, dist_eq_norm,
      show e₀ - (y + e₀) = -y by abel, norm_neg, Real.rpow_one, one_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖y‖ - 2)])
  rw [hasExpMoment_iff, unnormGibbsMeasure_simplexShiftedGaussianPotential hd]
  exact ⟨e₀, 1, zero_lt_one,
    (integrable_map_measure (by fun_prop) (measurable_add_const e₀).aemeasurable).mpr hlin_int⟩

/-- Talagrand `T_1(1)` witness for `unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)`. -/
theorem hasPowerTransportEntropy_simplexShiftedGaussianPotential {d : ℕ} (hd : 0 < d) :
    HasPowerTransportEntropy 1
      (unnormGibbsMeasure (simplexShiftedGaussianPotential d hd)) (Real.toNNReal (1 : ℝ)⁻¹) := by
  set e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have hLip : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y + e₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm]
  have hT1 := (ProbabilityTheory.hasTransportEntropy_stdGaussian
    (E := EuclideanSpace ℝ (Fin d))).map measurable_edist_euclidean (measurable_add_const e₀) hLip
  simp only [one_pow, one_mul] at hT1
  rw [hasPowerTransportEntropy_iff, unnormGibbsMeasure_simplexShiftedGaussianPotential hd]
  intro μ hμ hkl
  simpa only [ENNReal.ofReal_one, inv_one, Real.toNNReal_one, ENNReal.coe_one] using
    (hasTransportEntropy_iff.mp hT1) μ hμ hkl

/-- Joint arbitrary-dimension non-vacuity theorem on the `d`-dimensional probability simplex
(`1 ≤ d`): with `(simplexNegEntropy d, simplexLogSumExp d)`, the `1 / d`-rescaled rational RKHS,
`simplexShiftedGaussianPotential d hd`, and mirrored standard Gaussian initialization `μ₀`, the
initial state satisfies `μ₀ ≠ π`, `0 < (klDiv μ₀ π).toReal`, and `klDiv μ₀ π ≠ ⊤`, and a single
`γ > 0` simultaneously satisfies both the `HasExpMoment` and `HasPowerTransportEntropy` regimes and
drives the `N`-step Cesàro average of `mirroredSteinInfo` below every `ε > 0`. -/
theorem joint_nonvacuity_simplex_msvgd {d : ℕ} (hd : 1 ≤ d) :
    let Ψ := simplexNegEntropy d
    let ΨStar := simplexLogSumExp d
    let H₀ := RKHS.OfKernel (RKHS.outerKernel ℝ (rescaledRationalFeature d))
    let V := simplexShiftedGaussianPotential d hd
    let μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient ΨStar)
    let π := primalGibbsMeasure ΨStar V
    ∃ γ > 0,
      γ ≤ stepSizeBound 2 1 1 (2 / d) 1 1 d (expMomentInitGradBound 1 1 Ψ ΨStar V μ₀) ∧
      γ ≤ stepSizeBound 2 1 1 (2 / d) 1 1 d (tpInitGradBound 1 1 1 Ψ ΨStar V μ₀) ∧
      μ₀ ≠ π ∧ 0 < (klDiv μ₀ π).toReal ∧ klDiv μ₀ π ≠ ⊤ ∧
      (∀ n : ℕ, klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) π ≠ ⊤ ∧
        (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) π).toReal -
          (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) π).toReal ≤
          -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n)) ∧
      (∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N,
          mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ k)) ≤ ε) := by
  intro Ψ ΨStar H₀ V μ₀ π
  have hΨ := isMirrorMap_simplexNegEntropy d
  have hk := isKernelBounded_rescaledRationalOuter hd (probabilitySimplexSub d)
  have hV := isL0L1Smooth_simplexShiftedGaussianPotential hd
  have hpoly := hasPolyGradGrowth_simplexShiftedGaussianPotential hd
  have : IsProbabilityMeasure (unnormGibbsMeasure V) :=
    isProbabilityMeasure_unnormGibbsMeasure_simplexShiftedGaussianPotential hd
  have hZ := integrable_exp_neg_of_isProb_unnormGibbs hV.contDiff.continuous
  have hexp := hasExpMoment_simplexShiftedGaussianPotential hd
  have hexp_gibbs : HasExpMoment 1 (gibbsMeasure V) :=
    (gibbsMeasure_eq_unnormGibbsMeasure V).symm ▸ hexp
  have hTp_gibbs : HasPowerTransportEntropy 1 (gibbsMeasure V) (Real.toNNReal (1 : ℝ)⁻¹) :=
    (gibbsMeasure_eq_unnormGibbsMeasure V).symm ▸
      hasPowerTransportEntropy_simplexShiftedGaussianPotential hd
  have : IsProbabilityMeasure π := isProbabilityMeasure_primalGibbsMeasure ΨStar hZ
  have hV0_bound : (d : ℝ) / 2 * Real.log (1 / (2 * Real.pi * Real.exp 1)) + V 0 ≤ 1 / 2 := by
    have he₀ : ‖EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩‖ = 1 :=
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
    have hV0_eq : V 0 = 1 / 2 + (d : ℝ) / 2 * Real.log (2 * Real.pi) := by
      simp only [V, simplexShiftedGaussianPotential_apply, zero_sub, norm_neg, he₀, one_pow]
    have hlog : Real.log (1 / (2 * Real.pi * Real.exp 1)) = -Real.log (2 * Real.pi) - 1 := by
      rw [one_div, Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hV0_eq, hlog]; linarith
  obtain ⟨_, hcompl, hmap, hkl₀, hw₀, _, _⟩ :=
    stdGaussian_mirror_init_bounds hd hΨ hpoly (by norm_num : (0 : ℝ) ≤ 1 / 2) hV0_bound
  obtain ⟨hγ1_pos, _, _⟩ :=
    complexity_bound_stdGaussian_of_hasExpMoment (α := 2) hd hΨ hk hV zero_lt_one hexp hpoly
      one_lt_two
  obtain ⟨hγ2_pos, _, _⟩ :=
    complexity_bound_stdGaussian_of_hasPowerTransportEntropy (lam := 1) (α := 2) hd hΨ hk hV
      zero_lt_one zero_lt_one (hasPowerTransportEntropy_simplexShiftedGaussianPotential hd) hpoly
      one_lt_two
  set γ := min (stepSizeBound 2 1 1 (2 / d) 1 1 d (expMomentInitGradBound 1 1 Ψ ΨStar V μ₀))
    (stepSizeBound 2 1 1 (2 / d) 1 1 d (tpInitGradBound 1 1 1 Ψ ΨStar V μ₀))
  have hγ_pos : 0 < γ := lt_min hγ1_pos hγ2_pos
  have hne : μ₀ ≠ π := by
    intro heq
    have hdual : stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun y ↦ y + EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩) := by
      refine hmap.symm.trans ?_
      change μ₀.map (gradient Ψ) = _
      rw [heq, map_gradient_primalGibbsMeasure hΨ V, gibbsMeasure_eq_unnormGibbsMeasure V,
        unnormGibbsMeasure_simplexShiftedGaussianPotential hd]
    let i₀ : Fin d := ⟨0, hd⟩
    have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) :=
      PiLp.continuous_apply 2 _ i₀
    have hc_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hn1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        simpa only [Real.rpow_one] using integrable_norm_rpow_stdGaussian hd (q := 1) (by linarith)
      exact hn1.mono' hc_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ PiLp.norm_apply_le x i₀)
    have hint : ∫ x, x i₀ ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun y ↦ y + EuclideanSpace.basisFun (Fin d) ℝ i₀)) =
        (∫ x, x i₀ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) + 1 := by
      rw [integral_map (measurable_add_const _).aemeasurable hc_cont.aestronglyMeasurable]
      have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (y + EuclideanSpace.basisFun (Fin d) ℝ i₀) i₀) = fun y ↦ y i₀ + 1 := by
        ext y; simp [i₀, EuclideanSpace.basisFun_apply]
      rw [hfn, integral_add hc_int (integrable_const 1), integral_const, probReal_univ, one_smul]
    rw [← hdual] at hint; linarith
  have hkl_pos : 0 < (klDiv μ₀ π).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hne ((klDiv_eq_zero_iff (μ := μ₀) (ν := π)).mp h0)) hkl₀
  refine ⟨γ, hγ_pos, min_le_left _ _, min_le_right _ _, hne, hkl_pos, hkl₀, fun n ↦ ?_, ?_⟩
  · exact ⟨klDiv_msvgdIter_ne_top_of_hasExpMoment hΨ hk hV hZ hexp_gibbs hpoly hcompl hkl₀ hw₀
      one_lt_two hγ_pos.le (min_le_left _ _) n,
      klDiv_msvgdIter_succ_sub_le_of_hasPowerTransportEntropy hΨ hk hV hZ zero_lt_one hTp_gibbs
        hpoly hcompl hkl₀ hw₀ one_lt_two hγ_pos.le (min_le_right _ _) n⟩
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (klDiv μ₀ π).toReal / (γ * ε))
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    exact avg_mirroredSteinInfo_le_eps_of_hasPowerTransportEntropy hΨ hk hV hZ zero_lt_one
      hTp_gibbs hpoly hcompl hkl₀ hw₀ one_lt_two hγ_pos (min_le_right _ _) hε
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (hN₀.trans (Nat.cast_le.mpr (le_max_left _ _)))

end SimplexNonVacuity

end Papers.arxiv_2206_09709

end
