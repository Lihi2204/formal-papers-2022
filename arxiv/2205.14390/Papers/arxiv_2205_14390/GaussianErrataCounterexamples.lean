module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.CircleDiagram
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.IntervalDiagram
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_14390.Defs
public import Papers.arxiv_2205_14390.GaussianProcessWitness
public import Papers.arxiv_2205_14390.NoiselessEstimation
public import Papers.arxiv_2205_14390.NoisyStability

import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Grid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2205_14390.ErrataCounterexamples
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Rice Errata, `l ≤ 1` Bound, and Identifiability Counterexample (`arXiv:2205.14390v1`)

This module formalizes the remaining errata and `0 < l ≤ 1` specialization for `arXiv:2205.14390v1`
(`sn-article.tex`) under standard Lean axioms:

- **One-sided Rice upper bound failure with `1 / (2 l^2 π)` (`sn-article.tex:496, 504`)**:
  `erratum_gaussian_one_sided_rice_false` refutes the preprint's `1 / (2 l^2 π)` Rice bound for
  `Z = gpProcess 1 2` on `[0, 1]` at level `u = 0`.
- **Two-sided Gaussian supremum bound failure (`sn-article.tex:467–470, 487–490, 508`)**:
  `erratum_gaussian_sup_abs_bound_false` refutes the `1 / (l^2 π)` bound on
  `gpMeasure.real {ω | ∀ t ∈ [0, 1], |W t ω| ≤ τ / 2}` for `σ = 1, l = 10, τ = 1 / 10`.
- **Boundary-effect failure in Proposition 7 (`thm:gaussian_correctness`,
  `sn-article.tex:467–470`)**:
  `erratum_gaussian_correctness_boundary_effect` exhibits `f x = -cos (2πx)` and `γ t = 2t`
  where `N = 2` and `claimedRhs > 9 / 10` yet `gpMeasure.real {... = 2} < 1 / 10`.
- **Specialization of Proposition 7 (`thm:gaussian_correctness`) for `0 < l ≤ 1`
  (`sn-article.tex:470`)**:
  `prob_noisyDiagramGcd_eq_nat_of_gaussianCov_of_le_one` recovers the preprint's `l^2 π`
  denominator when `0 < l ≤ 1`.
- **Literal Proposition 3 (`prop:assumption_is_necessary`) non-identifiability counterexample
  (`sn-article.tex:309–313, 842`)**:
  `erratum_prop_assumption_is_necessary_literal` exhibits `f x = cos (4πx)` (`N(f) = 2`) for
  which no continuous `(1 / 2)`-periodic `g` satisfies `D(f) = 2 • D(g)`.
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology MeasureTheory ProbabilityTheory

/-! ### Private Gaussian bivariate and radial integral helpers -/

private lemma hasDerivAt_neg_exp_neg_sq_div_two (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) (r * Real.exp (-(r ^ 2) / 2)) r := by
  have hp := ((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by convert hp using 1; ring
  convert h1.exp.neg using 1; ring

private lemma tendsto_neg_exp_neg_sq_div_two_atTop :
    Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun M ↦ Filter.eventually_atTop.2
      ⟨max M 1, fun r hr ↦ by nlinarith [le_max_left M 1, le_max_right M 1]⟩
  have harg : Filter.Tendsto (fun r : ℝ ↦ -(r ^ 2) / 2) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp hsq).atBot_div_const two_pos
  simpa using (Real.tendsto_exp_atBot.comp harg).neg

private lemma integrableOn_radial_Ioi_zero :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi (0 : ℝ)) volume :=
  integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_sq_div_two r)
    (fun r hr ↦ mul_nonneg hr.out.le (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two_atTop

private lemma radial_integral_Ioi_zero :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2)) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_sq_div_two r)
    (fun r hr ↦ mul_nonneg hr.out.le (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two_atTop]
  simp

private lemma hasLaw_gaussianReal_zero_one_of_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmX : ∫ ω, X ω ∂P = 0) (hu : ∫ ω, X ω ^ 2 ∂P = 1) :
    HasLaw X (gaussianReal 0 1) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hvar : Var[X; P] = 1 := by
    rw [variance_eq_sub hX.memLp_two, hmX, zero_pow two_ne_zero, sub_zero]
    exact hu
  refine ⟨hX.aemeasurable, ?_⟩
  rw [hX.map_eq_gaussianReal, hmX, hvar, Real.toNNReal_one]

private lemma hasGaussianLaw_bivariate_gpProcess {σ l : ℝ} (hl : 0 < l) (s t : ℝ) :
    HasGaussianLaw (fun ω : ℕ → ℝ ↦ WithLp.toLp 2 ![gpProcess σ l s ω, gpProcess σ l t ω])
      gpMeasure := by
  let I : Finset ℝ := {s, t}
  let L_pair : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun f := WithLp.toLp 2 ![f ⟨s, by simp [I]⟩, f ⟨t, by simp [I]⟩]
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }
  simpa [Function.comp_def, L_pair] using
    ((isGaussianProcess_gpProcess hl).hasGaussianLaw I).map L_pair.toContinuousLinearMap

private lemma map_stdGaussian_eq_map_bivariate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hu : ∫ ω, X ω ^ 2 ∂P = 1) (hv : ∫ ω, Y ω ^ 2 ∂P = 1)
    {ρ : ℝ} (hρ_eq : ρ = ∫ ω, X ω * Y ω ∂P) {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hLLT00 : (L * L.transpose) 0 0 = 1) (hLLT01 : (L * L.transpose) 0 1 = ρ)
    (hLLT10 : (L * L.transpose) 1 0 = ρ) (hLLT11 : (L * L.transpose) 1 1 = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin =
      P.map (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let V : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hXY
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hX_g : HasGaussianLaw X P := hXY.map_fun π₀
  have hY_g : HasGaussianLaw Y P := hXY.map_fun π₁
  have hm0 : ∫ ω, V ω ∂P = 0 := by
    ext i
    rw [eval_integral_piLp (f := V) (μ := P) fun j ↦
      (hXY.memLp_two.eval_piLp j).integrable one_le_two]
    fin_cases i <;> simp [V, hmX, hmY]
  have hS_apply : ∀ i j : Fin 2, TauCeti.covMatrix (P.map V) i j =
      cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P] := fun i j ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hXY.aemeasurable]; rfl
  have hS00 : TauCeti.covMatrix (P.map V) 0 0 = 1 := by
    rw [hS_apply 0 0]; change cov[X, X; P] = 1
    rw [covariance_eq_sub hX_g.memLp_two hX_g.memLp_two, hmX, mul_zero, sub_zero, ← hu]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (sq (X ω)).symm)
  have hS11 : TauCeti.covMatrix (P.map V) 1 1 = 1 := by
    rw [hS_apply 1 1]; change cov[Y, Y; P] = 1
    rw [covariance_eq_sub hY_g.memLp_two hY_g.memLp_two, hmY, mul_zero, sub_zero, ← hv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (sq (Y ω)).symm)
  have hS01 : TauCeti.covMatrix (P.map V) 0 1 = ρ := by
    rw [hS_apply 0 1]; change cov[X, Y; P] = ρ
    rw [covariance_eq_sub hX_g.memLp_two hY_g.memLp_two, hmX, zero_mul, sub_zero, hρ_eq]; rfl
  have hS10 : TauCeti.covMatrix (P.map V) 1 0 = ρ := by rw [TauCeti.covMatrix_apply_comm, hS01]
  have hcov_eq : L * 1 * L.transpose = TauCeti.covMatrix (P.map V) := by
    rw [Matrix.mul_one]; ext i j
    fin_cases i <;> fin_cases j
    · exact hLLT00.trans hS00.symm
    · exact hLLT01.trans hS01.symm
    · exact hLLT10.trans hS10.symm
    · exact hLLT11.trans hS11.symm
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
  rw [map_zero, add_zero, hcov_eq, multivariateGaussian_zero_one] at h
  rw [hlaw.map_eq, hm0]; simpa only [add_zero] using h

private noncomputable def euclidProdEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma stdGaussian_real_eq_integral_prod {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B =
      (2 * Real.pi)⁻¹ *
        ∫ p : ℝ × ℝ, B.indicator (fun _ ↦ (1 : ℝ)) (euclidProdEquiv p) *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
  have htoReal : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B =
      ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, Measure.real_def]
  rw [htoReal, TauCeti.Probability.stdGaussian_eq_withDensity]
  simp only [Fintype.card_fin, Nat.cast_ofNat, show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
        B.indicator (fun _ ↦ (1 : ℝ)) z) =
      fun z ↦ (2 * Real.pi)⁻¹ *
        (B.indicator (fun _ ↦ (1 : ℝ)) z * Real.exp (-‖z‖ ^ 2 / 2)) :=
    funext fun z ↦ by rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have he_mp : MeasurePreserving euclidProdEquiv volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [hsmul, integral_const_mul, ← he_mp.integral_comp']
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have h0 : (euclidProdEquiv p) 0 = p.1 := rfl
  have h1 : (euclidProdEquiv p) 1 = p.2 := rfl
  have hnorm : ‖euclidProdEquiv p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
  dsimp only; rw [hnorm]

private lemma cdf_gaussianReal_zero_one_chebyshev {x : ℝ} (hx : 0 < x) :
    cdf (gaussianReal 0 1) (-x) ≤ 1 / x ^ 2 := by
  rw [cdf_eq_real]
  have hsub : Set.Iic (-x) ⊆ {y : ℝ | x ≤ |id y - (gaussianReal 0 1)[id]|} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, id_eq, integral_id_gaussianReal, sub_zero]
    exact (by linarith [Set.mem_Iic.mp hy] : x ≤ -y).trans (neg_le_abs y)
  have hcheb := (measure_mono hsub).trans (meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2) hx)
  rw [variance_id_gaussianReal, NNReal.coe_one] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Erratum 1: One-sided Rice supremum bound failure (`sn-article.tex:496, 504`) -/

/-- **One-sided Rice bound counterexample**: the Rice upper bound with factor
`1 / (2 l ^ 2 * π)` fails even for the one-sided supremum of a stationary centered unit-variance
Gaussian process `Z = gpProcess 1 2` on `[0, 1]` at threshold `u = 0`. -/
theorem erratum_gaussian_one_sided_rice_false :
    let Z : ℝ → (ℕ → ℝ) → ℝ := gpProcess 1 2
    IsGaussianProcess Z gpMeasure ∧ (∀ t, ∫ ω, Z t ω ∂gpMeasure = 0) ∧
      (∀ s t, ∫ ω, Z s ω * Z t ω ∂gpMeasure = stdGaussianKernel 2 s t) ∧
      (∀ ω, ContinuousOn (Z · ω) (Set.Icc 0 1)) ∧
      Real.exp (-(0 ^ 2 : ℝ) / 2) / (2 * 2 ^ 2 * Real.pi) + (1 - cdf (gaussianReal 0 1) 0) <
        gpMeasure.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z t ω} := by
  intro Z
  have hl : (0 : ℝ) < 2 := by norm_num
  have hZ := isGaussianProcess_gpProcess (σ := 1) hl
  have hmean := integral_gpProcess 1 2 hl
  have hcov : ∀ s t, ∫ ω, Z s ω * Z t ω ∂gpMeasure = stdGaussianKernel 2 s t := fun s t ↦ by
    simpa [Z, stdGaussianKernel_apply] using integral_mul_gpProcess 1 2 hl s t
  have hcont := continuousOn_gpProcess (σ := 1) hl
  have hZ01 := hasGaussianLaw_bivariate_gpProcess (σ := 1) hl 0 1
  have hu0 : ∫ ω, Z 0 ω ^ 2 ∂gpMeasure = 1 := by
    have h := hcov 0 0; rw [stdGaussianKernel_self] at h; simpa only [sq] using h
  have hu1 : ∫ ω, Z 1 ω ^ 2 ∂gpMeasure = 1 := by
    have h := hcov 1 1; rw [stdGaussianKernel_self] at h; simpa only [sq] using h
  let A₀ : Set (ℕ → ℝ) := {ω | 0 < Z 0 ω}
  let A₁ : Set (ℕ → ℝ) := {ω | Z 0 ω ≤ 0 ∧ 0 < Z 1 ω}
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ not_le_of_gt h0 h1.1
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_le (measurable_gpProcess 1 2 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_gpProcess 1 2 1))
  have hsub : A₀ ∪ A₁ ⊆ {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z t ω} := by
    rintro ω (h0 | ⟨_, h1⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hprob0 : gpMeasure.real A₀ = 1 - cdf (gaussianReal 0 1) 0 := by
    have hlaw := hasLaw_gaussianReal_zero_one_of_unit (hZ.hasGaussianLaw_eval 0) (hmean 0) hu0
    have hpre : A₀ = Z 0 ⁻¹' Set.Ioi 0 := by ext ω; simp [A₀]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
      hlaw.map_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0]
    simp; norm_num
  let ρ : ℝ := Real.exp (-1 / 8)
  have hρ_eq : ρ = ∫ ω, Z 0 ω * Z 1 ω ∂gpMeasure := by
    dsimp [ρ]; rw [hcov 0 1, stdGaussianKernel_apply]; congr 1; norm_num
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt_one : ρ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let θ₀ : ℝ := Real.arccos ρ / 2
  have hθ₀_pos : 0 < θ₀ := half_pos (Real.arccos_pos.2 hρ_lt_one)
  have hθ₀_lt : θ₀ < Real.pi / 4 := by
    have hlt : Real.arccos ρ < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hρ_pos
    dsimp [θ₀]; linarith
  have hcos_2θ : Real.cos (2 * θ₀) = ρ := by
    dsimp [θ₀]; rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos (by linarith) hρ_lt_one.le]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ₀ | 0, 1 => -Real.sin θ₀
    | 1, 0 => Real.cos θ₀ | 1, 1 => Real.sin θ₀
  have hmap_S : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin =
      gpMeasure.map (fun ω ↦ WithLp.toLp 2 ![Z 0 ω, Z 1 ω]) := by
    refine map_stdGaussian_eq_map_bivariate hZ01 (hmean 0) (hmean 1) hu0 hu1 hρ_eq ?_ ?_ ?_ ?_ <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply]
    · linear_combination Real.cos_sq_add_sin_sq θ₀
    · rw [← hcos_2θ, two_mul, Real.cos_add]; ring
    · rw [← hcos_2θ, two_mul, Real.cos_add]; ring
    · linear_combination Real.cos_sq_add_sin_sq θ₀
  let S_tgt : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0 ∧ 0 < p 1}
  have hS_meas : MeasurableSet S_tgt :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurableSet
  let B : Set (EuclideanSpace ℝ (Fin 2)) := L.toEuclideanLin ⁻¹' S_tgt
  have hB_meas : MeasurableSet B := hS_meas.preimage (by fun_prop)
  have hPA₁_eq : gpMeasure.real A₁ = (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B := by
    have hpre : A₁ = (fun ω ↦ WithLp.toLp 2 ![Z 0 ω, Z 1 ω]) ⁻¹' S_tgt := by
      ext ω; simp [A₁, S_tgt]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hZ01.aemeasurable hS_meas, ← hmap_S,
      map_measureReal_apply (by fun_prop) hS_meas]
  let g_pol : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (-(p.1 ^ 2) / 2) *
    (if p.1 * Real.cos (p.2 + θ₀) ≤ 0 ∧ 0 < p.1 * Real.cos (p.2 - θ₀) then (1 : ℝ) else 0)
  have hB_int_eq : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B =
      (2 * Real.pi)⁻¹ * ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, g_pol p := by
    rw [stdGaussian_real_eq_integral_prod hB_meas, ← integral_comp_polarCoord_symm,
      polarCoord_target]
    congr 1; refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, α⟩ ⟨_, _⟩; dsimp at *
    have h0 : (euclidProdEquiv (polarCoord.symm (r, α))) 0 = r * Real.cos α := rfl
    have h1 : (euclidProdEquiv (polarCoord.symm (r, α))) 1 = r * Real.sin α := rfl
    have hL0 : (L.toEuclideanLin (euclidProdEquiv (polarCoord.symm (r, α)))) 0 =
        r * Real.cos (α + θ₀) := by
      simp only [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, h0, h1, Real.cos_add]; ring
    have hL1 : (L.toEuclideanLin (euclidProdEquiv (polarCoord.symm (r, α)))) 1 =
        r * Real.cos (α - θ₀) := by
      simp only [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, h0, h1, Real.cos_sub]; ring
    have hmem : euclidProdEquiv (polarCoord.symm (r, α)) ∈ B ↔
        r * Real.cos (α + θ₀) ≤ 0 ∧ 0 < r * Real.cos (α - θ₀) := by
      simp only [B, Set.mem_preimage, S_tgt, Set.mem_ofPred_eq, hL0, hL1]
    have hnorm : ((polarCoord.symm (r, α)).1 ^ 2 + (polarCoord.symm (r, α)).2 ^ 2) = r ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2
          = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    dsimp [g_pol]; rw [hnorm]
    split_ifs with hm
    · rw [Set.indicator_of_mem (hmem.2 hm)]; ring
    · rw [Set.indicator_of_notMem (mt hmem.1 hm)]; ring
  let sec : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo (Real.pi / 2 - θ₀) (Real.pi / 2 + θ₀)
  have hg_maj : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(p.1 ^ 2) / 2)) * (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
    exact integrableOn_radial_Ioi_zero.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hS_pol_meas : MeasurableSet
      {p : ℝ × ℝ | p.1 * Real.cos (p.2 + θ₀) ≤ 0 ∧ 0 < p.1 * Real.cos (p.2 - θ₀)} :=
    (isClosed_le
      (continuous_fst.mul (Real.continuous_cos.comp (continuous_snd.add continuous_const)))
      continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (continuous_fst.mul
        (Real.continuous_cos.comp (continuous_snd.sub continuous_const)))).measurableSet
  have hg_meas : Measurable g_pol :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * Real.exp (-(p.1 ^ 2) / 2)).mul
      (measurable_const.piecewise hS_pol_meas measurable_const)
  have hg_int : IntegrableOn g_pol (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine hg_maj.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)),
      mul_one]
    split_ifs <;> simp [mul_nonneg hp.1.out.le (Real.exp_nonneg _)]
  have hsec_sub : sec ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono_right (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hg_nn : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi),
      0 ≤ g_pol p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    refine mul_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)) ?_
    split_ifs <;> norm_num
  have hsec_eq : Set.EqOn g_pol (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(p.1 ^ 2) / 2)) * (1 : ℝ))
      sec := fun ⟨r, α⟩ ⟨hr, hα⟩ ↦ by
    have hc1 : Real.cos (α + θ₀) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [hα.1]) (by linarith [hα.2, hθ₀_lt, Real.pi_pos])
    have hc2 : 0 < Real.cos (α - θ₀) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hα.1, hθ₀_lt, Real.pi_pos], by linarith [hα.2]⟩
    have hcond : r * Real.cos (α + θ₀) ≤ 0 ∧ 0 < r * Real.cos (α - θ₀) :=
      ⟨(mul_neg_of_pos_of_neg hr hc1).le, mul_pos hr hc2⟩
    simp [g_pol, hcond]
  have hsec_int : (∫ p in sec, g_pol p) = Real.arccos ρ := by
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hsec_eq,
      Measure.volume_eq_prod,
      setIntegral_prod_mul (f := fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2))
        (g := fun _ : ℝ ↦ (1 : ℝ)),
      radial_integral_Ioi_zero, one_mul, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo, max_eq_left (by linarith [hθ₀_pos])]
    dsimp [θ₀]; ring
  have hPA₁_ge : Real.arccos ρ / (2 * Real.pi) ≤ gpMeasure.real A₁ := by
    rw [hPA₁_eq, hB_int_eq, ← hsec_int, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int hg_nn hsec_sub.eventuallySubset)
      (by positivity)
  have hexp_le : ρ ^ 2 ≤ 4 / 5 := by
    have hsq : ρ ^ 2 = Real.exp (-1 / 4) := by dsimp [ρ]; rw [← Real.exp_nat_mul]; norm_num
    have hexp_pos : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
    rw [hsq, show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have harccos_gt : 1 / 4 < Real.arccos ρ := by
    have hsin_le := Real.sin_le (Real.arccos_nonneg ρ)
    rw [Real.sin_arccos] at hsin_le
    have hsqrt_gt : (1 / 4 : ℝ) < √(1 - ρ ^ 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith))
    exact hsqrt_gt.trans_le hsin_le
  have hA₁_gt : Real.exp (-(0 ^ 2 : ℝ) / 2) / (2 * 2 ^ 2 * Real.pi) < gpMeasure.real A₁ := by
    rw [show Real.exp (-(0 ^ 2 : ℝ) / 2) / (2 * 2 ^ 2 * Real.pi) = (1 / 4) / (2 * Real.pi) by
      simp; ring]
    exact (div_lt_div_of_pos_right harccos_gt (by positivity)).trans_le hPA₁_ge
  have hunion : gpMeasure.real A₀ + gpMeasure.real A₁ = gpMeasure.real (A₀ ∪ A₁) :=
    (measureReal_union hdisj hA₁_meas).symm
  have hmono := measureReal_mono (μ := gpMeasure) hsub
  exact ⟨hZ, hmean, hcov, hcont, by linarith⟩

/-! ### Erratum 2: Two-sided supremum bound failure (`sn-article.tex:467–470, 487–490, 508`) -/

/-- **Two-sided Gaussian supremum bound counterexample**: the `1 / (l ^ 2 * π)`
two-sided supremum lower bound fails strictly for `W = gpProcess 1 10`
(`σ = 1, l = 10, τ = 1 / 10`), even though `0 < claimedRhs`. -/
theorem erratum_gaussian_sup_abs_bound_false :
    let σ : ℝ := 1
    let l : ℝ := 10
    let τ : ℝ := 1 / 10
    let κ : ℝ := τ / (2 * σ)
    let W : ℝ → (ℕ → ℝ) → ℝ := gpProcess σ l
    let claimedRhs : ℝ :=
      1 - (Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) + 2 * cdf (gaussianReal 0 1) (-κ))
    0 < σ ∧ 0 < l ∧ 0 < τ ∧ IsGaussianProcess W gpMeasure ∧
      (∀ t, ∫ ω, W t ω ∂gpMeasure = 0) ∧
      (∀ s t, ∫ ω, W s ω * W t ω ∂gpMeasure = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2))) ∧
      (∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) ∧
      0 < claimedRhs ∧
      gpMeasure.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t ω| ≤ τ / 2} < claimedRhs := by
  intro σ l τ κ W claimedRhs
  have hσ : 0 < σ := by norm_num [σ]
  have hl : 0 < l := by norm_num [l]
  have hτ : 0 < τ := by norm_num [τ]
  have hW := isGaussianProcess_gpProcess (σ := σ) hl
  have hmean := integral_gpProcess σ l hl
  have hcov := integral_mul_gpProcess σ l hl
  have hcont := continuousOn_gpProcess (σ := σ) hl
  have hW01 := hasGaussianLaw_bivariate_gpProcess (σ := σ) hl 0 1
  have hu0 : ∫ ω, W 0 ω ^ 2 ∂gpMeasure = 1 := by
    have h := hcov 0 0; dsimp [σ, l] at h; norm_num at h; simpa only [sq] using h
  have hu1 : ∫ ω, W 1 ω ^ 2 ∂gpMeasure = 1 := by
    have h := hcov 1 1; dsimp [σ, l] at h; norm_num at h; simpa only [sq] using h
  have hκ_eq : κ = 1 / 20 := by norm_num [κ, τ, σ]
  have hτ2_eq : τ / 2 = 1 / 20 := by norm_num [τ]
  let E : Set (ℕ → ℝ) := {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t ω| ≤ 1 / 20}
  let E₀ : Set (ℕ → ℝ) := {ω | |W 0 ω| ≤ 1 / 20}
  let E₁ : Set (ℕ → ℝ) := {ω | |W 0 ω| ≤ 1 / 20 ∧ 1 / 20 < |W 1 ω|}
  have hE_sub : E ⊆ E₀ \ E₁ := fun ω hω ↦
    ⟨hω 0 ⟨le_rfl, zero_le_one⟩, fun h1 ↦ not_le_of_gt h1.2 (hω 1 ⟨zero_le_one, le_rfl⟩)⟩
  have hE₁_sub : E₁ ⊆ E₀ := fun _ h ↦ h.1
  have hE₁_meas : MeasurableSet E₁ :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_gpProcess σ l 0))
      measurable_const).inter
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_gpProcess σ l 1)))
  have hW0_law := hasLaw_gaussianReal_zero_one_of_unit (hW.hasGaussianLaw_eval 0) (hmean 0) hu0
  have hE₀_eq : gpMeasure.real E₀ = (gaussianReal 0 1).real (Set.Icc (-1 / 20) (1 / 20)) := by
    have hpre : E₀ = W 0 ⁻¹' Set.Icc (-1 / 20) (1 / 20) := by
      ext ω; simp only [E₀, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hW0_law.aemeasurable measurableSet_Icc,
      hW0_law.map_eq]
  have hE₀_cdf : gpMeasure.real E₀ = 1 - 2 * cdf (gaussianReal 0 1) (-κ) := by
    rw [hE₀_eq, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by norm_num) Set.Ioo_subset_Icc_self le_rfl,
      hκ_eq, show (1 / 20 - 0) / √((1 : NNReal) : ℝ) = 1 / 20 by simp,
      show (-1 / 20 - 0) / √((1 : NNReal) : ℝ) = -(1 / 20) by simp; ring]
    linarith [TauCeti.Probability.cdf_gaussianReal_zero_one_neg (1 / 20)]
  have hE₀_pos : Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) < gpMeasure.real E₀ := by
    rw [hE₀_eq, Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg _ _ _)]
    have hpdf_ge : ∀ x ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20),
        (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 800) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
      rw [gaussianPDFReal_def]; dsimp only; simp only [sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hxabs : |x| ≤ 1 / 20 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hxsq : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
      linarith
    have hint_ge : (1 / 10 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-1 / 800)) ≤
        ∫ x in Set.Icc (-1 / 20 : ℝ) (1 / 20), gaussianPDFReal 0 1 x := by
      have hmono := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact
          ENNReal.ofReal_ne_top))
        (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf_ge
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at hmono
      simpa only [show (1 / 20 : ℝ) - (-1 / 20) = 1 / 10 by norm_num,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 10)] using hmono
    have hsqrt_lt : √(2 * Real.pi) < 10 * Real.pi := by
      have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
      have h1 : √(2 * Real.pi) < 3 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3))
      linarith
    have hexp_pos : 0 < Real.exp (-1 / 800) := Real.exp_pos _
    have hlt_lhs : Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) <
        (1 / 10 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-1 / 800)) := by
      rw [hκ_eq, show -((1 / 20 : ℝ) ^ 2) / 2 = -1 / 800 by norm_num,
        show l ^ 2 * Real.pi = 100 * Real.pi by norm_num [l],
        div_eq_mul_inv, show (100 * Real.pi)⁻¹ = (1 / 10 : ℝ) * (10 * Real.pi)⁻¹ by ring]
      have hinv_lt : (10 * Real.pi)⁻¹ < (√(2 * Real.pi))⁻¹ :=
        (inv_lt_inv₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt_lt
      nlinarith
    exact hlt_lhs.trans_le hint_ge
  let ρ : ℝ := Real.exp (-1 / 200)
  have hρ_eq : ρ = ∫ ω, W 0 ω * W 1 ω ∂gpMeasure := by
    dsimp [ρ, W]; rw [hcov 0 1]; dsimp [σ, l]; norm_num
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_sq : ρ ^ 2 ≤ 100 / 101 := by
    have hsq : ρ ^ 2 = Real.exp (-1 / 100) := by dsimp [ρ]; rw [← Real.exp_nat_mul]; norm_num
    have hexp : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
      have := Real.add_one_le_exp (1 / 100 : ℝ); linarith
    rw [hsq, show (-1 / 100 : ℝ) = -(1 / 100) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_gt : (1 / 11 : ℝ) < s :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 11)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith))
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => ρ | 1, 1 => s
  have hmap_S : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin =
      gpMeasure.map (fun ω ↦ WithLp.toLp 2 ![W 0 ω, W 1 ω]) := by
    refine map_stdGaussian_eq_map_bivariate hW01 (hmean 0) (hmean 1) hu0 hu1 hρ_eq ?_ ?_ ?_ ?_ <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply]
    · ring
    · ring
    · ring
    · dsimp [s]; rw [Real.mul_self_sqrt (by linarith)]; ring
  let A_tgt : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 0| ≤ 1 / 20 ∧ 1 / 20 < |p 1|}
  have hA_meas : MeasurableSet A_tgt :=
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      continuous_const).measurableSet.inter
      (isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).measurableSet
  let B : Set (EuclideanSpace ℝ (Fin 2)) := L.toEuclideanLin ⁻¹' A_tgt
  have hB_meas : MeasurableSet B := hA_meas.preimage (by fun_prop)
  let g_prod : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
  have hB_int_eq : gpMeasure.real E₁ =
      (2 * Real.pi)⁻¹ * ∫ p in euclidProdEquiv ⁻¹' B, g_prod p := by
    have hpre : E₁ = (fun ω ↦ WithLp.toLp 2 ![W 0 ω, W 1 ω]) ⁻¹' A_tgt := by
      ext ω; simp [E₁, A_tgt]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hW01.aemeasurable hA_meas, ← hmap_S,
      map_measureReal_apply (by fun_prop) hA_meas]
    change (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B = _
    rw [stdGaussian_real_eq_integral_prod hB_meas,
      ← integral_indicator (hB_meas.preimage euclidProdEquiv.measurable)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    by_cases hp : p ∈ euclidProdEquiv ⁻¹' B
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_preimage.mp hp), one_mul]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (Set.mem_preimage.not.mp hp),
        zero_mul]
  let R₁ : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) (1 / 20) ×ˢ Set.Ioc (11 / 20 : ℝ) (21 / 20)
  let R₂ : Set (ℝ × ℝ) := Set.Ico (-1 / 20 : ℝ) 0 ×ˢ Set.Ico (-21 / 20 : ℝ) (-11 / 20)
  have hR₁_sub : R₁ ⊆ euclidProdEquiv ⁻¹' B := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    have h0 : (euclidProdEquiv (x, y)) 0 = x := rfl
    have h1 : (euclidProdEquiv (x, y)) 1 = y := rfl
    simp only [Set.mem_preimage, B, A_tgt, Set.mem_ofPred_eq, L, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, h0, h1, one_mul,
      zero_mul, add_zero]
    refine ⟨abs_le.mpr ⟨by linarith [hx.1], hx.2⟩, ?_⟩
    have hsy : 1 / 20 < s * y := by nlinarith [hy.1, hs_gt]
    have hρx : 0 < ρ * x := mul_pos hρ_pos hx.1
    exact (by linarith : 1 / 20 < ρ * x + s * y).trans_le (le_abs_self _)
  have hR₂_sub : R₂ ⊆ euclidProdEquiv ⁻¹' B := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    have h0 : (euclidProdEquiv (x, y)) 0 = x := rfl
    have h1 : (euclidProdEquiv (x, y)) 1 = y := rfl
    simp only [Set.mem_preimage, B, A_tgt, Set.mem_ofPred_eq, L, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, h0, h1, one_mul,
      zero_mul, add_zero]
    refine ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    have hsy : s * y < -1 / 20 := by nlinarith [hy.2, hs_gt]
    have hρx : ρ * x < 0 := mul_neg_of_pos_of_neg hρ_pos hx.2
    exact (by linarith : 1 / 20 < -(ρ * x + s * y)).trans_le (neg_le_abs _)
  have hdisj_R : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦
    by linarith [h1.1.1, h2.1.2]
  have hg_int_all : Integrable g_prod volume := by
    have h1d : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    rw [Measure.volume_eq_prod]
    exact (h1d.mul_prod h1d).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp [g_prod]; rw [← Real.exp_add]; congr 1; ring)
  have hg_ge_R : ∀ p ∈ R₁ ∪ R₂, Real.exp (-1 / 800) * Real.exp (-441 / 800) ≤ g_prod p := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
      · dsimp [g_prod]; rw [show -(x ^ 2 + y ^ 2) / 2 = -(x ^ 2 / 2) + -(y ^ 2 / 2) by ring,
          Real.exp_add]
        have hxabs : |x| ≤ 1 / 20 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hxsq : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        have hyabs : |y| ≤ 21 / 20 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hysq : y ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hR₁_vol : volume.real R₁ = 1 / 40 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, Real.volume_real_Ioc, Real.volume_real_Ioc]
    norm_num
  have hR₂_vol : volume.real R₂ = 1 / 40 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, Real.volume_real_Ico, Real.volume_real_Ico]
    norm_num
  have hE₁_ge_prod : (1 / 20 : ℝ) * (Real.exp (-1 / 800) * Real.exp (-441 / 800)) ≤
      ∫ p in euclidProdEquiv ⁻¹' B, g_prod p := by
    have h1 := setIntegral_mono_on (integrableOn_const (by
        rw [measure_union hdisj_R (measurableSet_Ico.prod measurableSet_Ico)]
        refine (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩).ne <;>
          [rw [Measure.volume_eq_prod, Measure.prod_prod];
           rw [Measure.volume_eq_prod, Measure.prod_prod]] <;>
          exact ENNReal.mul_lt_top (by first | exact measure_Ioc_lt_top | exact measure_Ico_lt_top)
            (by first | exact measure_Ioc_lt_top | exact measure_Ico_lt_top)))
      hg_int_all.integrableOn
      ((measurableSet_Ioc.prod measurableSet_Ioc).union (measurableSet_Ico.prod measurableSet_Ico))
      hg_ge_R
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      measure_union hdisj_R (measurableSet_Ico.prod measurableSet_Ico),
      ENNReal.toReal_add (by rw [Measure.volume_eq_prod, Measure.prod_prod]
                             exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
        (by rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne),
      ← Measure.real_def, ← Measure.real_def, hR₁_vol, hR₂_vol] at h1
    have h2 := setIntegral_mono_set hg_int_all.integrableOn
      (Filter.Eventually.of_forall fun p ↦ Real.exp_nonneg _)
      (Filter.EventuallySubset.of_subset (Set.union_subset hR₁_sub hR₂_sub))
    linarith [h1.trans h2]
  have hexp_441 : (359 / 800 : ℝ) ≤ Real.exp (-441 / 800) := by
    have h := Real.add_one_le_exp (-441 / 800 : ℝ); linarith
  have hE₁_gt : Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) < gpMeasure.real E₁ := by
    rw [hB_int_eq]
    have hpi := Real.pi_pos; have hexp_pos : 0 < Real.exp (-1 / 800) := Real.exp_pos _
    have hlt_320 : Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) <
        (359 / 320 : ℝ) * (Real.exp (-1 / 800) / (100 * Real.pi)) := by
      rw [hκ_eq, show -((1 / 20 : ℝ) ^ 2) / 2 = -1 / 800 by norm_num,
        show l ^ 2 * Real.pi = 100 * Real.pi by norm_num [l]]
      nlinarith [div_pos hexp_pos (by positivity : (0 : ℝ) < 100 * Real.pi)]
    have hle_320 : (359 / 320 : ℝ) * (Real.exp (-1 / 800) / (100 * Real.pi)) ≤
        (2 * Real.pi)⁻¹ * ((1 / 20 : ℝ) * (Real.exp (-1 / 800) * Real.exp (-441 / 800))) := by
      rw [← show (2 * Real.pi)⁻¹ * ((1 / 20 : ℝ) * (Real.exp (-1 / 800) * (359 / 800))) =
          (359 / 320 : ℝ) * (Real.exp (-1 / 800) / (100 * Real.pi)) by ring]
      gcongr
    exact hlt_320.trans_le (hle_320.trans (mul_le_mul_of_nonneg_left hE₁_ge_prod (by positivity)))
  have hclaimed_eq : claimedRhs =
      gpMeasure.real E₀ - Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) := by
    dsimp [claimedRhs]; rw [hE₀_cdf]; ring
  have hE_lt : gpMeasure.real E < claimedRhs := by
    have h1 := (measureReal_mono (μ := gpMeasure) hE_sub).trans_eq
      (measureReal_sdiff (μ := gpMeasure) hE₁_sub hE₁_meas)
    rw [hclaimed_eq]; linarith [hE₁_gt]
  have hclaimed_pos : 0 < claimedRhs := by rw [hclaimed_eq, sub_pos]; exact hE₀_pos
  refine ⟨hσ, hl, hτ, hW, hmean, hcov, hcont, hclaimed_pos, ?_⟩
  simpa only [E, hτ2_eq] using hE_lt

/-! ### Erratum 3: Boundary effect in Proposition 7
(`thm:gaussian_correctness`, `sn-article.tex:467–470`) -/

/-- **Gaussian correctness boundary-effect counterexample**: without `∀ x, f x ≤ f 0`, the `[0, 1]`
recovery lower bound fails catastrophically even for `f x = -cos (2πx)`, `γ t = 2t` (`N = 2`),
`σ = 1 / 100`, `l = 1`, `τ = 1 / 3`: the claimed lower bound exceeds `9 / 10`, whereas the actual
recovery probability is less than `1 / 10`. -/
theorem erratum_gaussian_correctness_boundary_effect :
    let f : ℝ → ℝ := fun x ↦ -Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let δ : ℝ := 1
    let σ : ℝ := 1 / 100
    let l : ℝ := 1
    let τ : ℝ := 1 / 3
    let κ : ℝ := τ / (2 * σ)
    let W : ℝ → (ℕ → ℝ) → ℝ := gpProcess σ l
    let claimedRhs : ℝ :=
      1 - (Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) + 2 * cdf (gaussianReal 0 1) (-κ))
    Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      diagramGcd (circleSublevelDiagram f) = 1 ∧ IsReparametrization γ N ∧
      δ ≤ diagramSeparation (circleSublevelDiagram f) ∧
      0 < σ ∧ 0 < l ∧ 0 < τ ∧ τ ≤ δ / 3 ∧
      IsGaussianProcess W gpMeasure ∧
      (∀ t, ∫ ω, W t ω ∂gpMeasure = 0) ∧
      (∀ s t, ∫ ω, W s ω * W t ω ∂gpMeasure = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2))) ∧
      (∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) ∧
      gpMeasure.real
        {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} <
          1 / 10 ∧
      (9 : ℝ) / 10 < claimedRhs := by
  intro f γ N δ σ l τ κ W claimedRhs
  obtain ⟨hf_per, hf_cont, hf_fin, hnd, hγ, _, _, hsub_fg, hgcd_fg, _, _⟩ :=
    erratum_prop_N_boundary_effect
  have hnondeg : diagramGcd (circleSublevelDiagram f) = 1 := (isNonDegeneratePeriodic_iff f).mp hnd
  have hf_shift : f = fun x ↦ Real.cos (2 * Real.pi * (x + 1 / 2)) := by
    ext x
    rw [show 2 * Real.pi * (x + 1 / 2) = 2 * Real.pi * x + Real.pi by ring, Real.cos_add_pi]
  have hcos_per : Function.Periodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 1 := fun x ↦ by
    dsimp only; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hcirc_eq : circleSublevelDiagram f =
      circleSublevelDiagram (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) := by
    rw [hf_shift]
    exact circleSublevelDiagram_comp_add_right hcos_per (by fun_prop) (1 / 2)
  have hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f) := by
    rw [hcirc_eq, diagramSeparation_circleSublevelDiagram_cos_two_pi]
  have hδ_fg : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := by
    rw [hsub_fg, diagramSeparation_smul_nat (by norm_num), ← circleSublevelDiagram_cos_two_pi,
      diagramSeparation_circleSublevelDiagram_cos_two_pi]
  have hσ : 0 < σ := by norm_num [σ]
  have hl : 0 < l := by norm_num [l]
  have hτ : 0 < τ := by norm_num [τ]
  have hτδ : τ ≤ δ / 3 := by norm_num [τ, δ]
  have hW := isGaussianProcess_gpProcess (σ := σ) hl
  have hmean := integral_gpProcess σ l hl
  have hcov := integral_mul_gpProcess σ l hl
  have hcont := continuousOn_gpProcess (σ := σ) hl
  let G : Set (ℕ → ℝ) := {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t ω| ≤ τ / 2}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = ⋂ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        {ω | |W (q.1 : ℝ) ω| ≤ τ / 2} := by
      ext ω; simp only [G, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h q ↦ h q.1 q.2, fun h t ht ↦ ?_⟩
      by_contra hgt; push Not at hgt
      obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.1 (hcont ω) t ht (|W t ω| - τ / 2)
        (sub_pos.2 hgt)
      have h_lt : max (0 : ℝ) (t - η) < min 1 (t + η) :=
        lt_min (max_lt zero_lt_one (by linarith [ht.2]))
          (max_lt (by linarith [ht.1]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h_lt
      have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
      have hq_dist : dist (q : ℝ) t < η := by
        have hq_lo : t - η < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        have hq_hi : (q : ℝ) < t + η := lt_of_lt_of_le hq2 (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hw_dist := hball (q : ℝ) hq_mem hq_dist
      rw [Real.dist_eq] at hw_dist
      have habs_diff : |W t ω| - |W (q : ℝ) ω| ≤ |W (q : ℝ) ω - W t ω| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [h ⟨q, hq_mem⟩]
    rw [hG_eq]
    exact MeasurableSet.iInter fun q ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_gpProcess σ l (q.1 : ℝ)))
        measurable_const
  have hsub_compl :
      {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} ⊆
        Gᶜ := fun ω hω_eq hG ↦ by
    have hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) :=
      hf_cont.comp_continuousOn hγ.continuousOn
    have hgcd := noisyDiagramGcd_sublevelDiagram_noisySignal_eq hfγ_cont (hcont ω)
      (by norm_num [τ]) hG hδ_fg hτ (by norm_num [τ]) hτδ
    rw [Set.mem_ofPred_eq] at hω_eq
    dsimp [N] at hω_eq
    rw [hgcd, hgcd_fg] at hω_eq
    norm_num at hω_eq
  have hsup_ge := prob_sup_abs_le_of_gaussianCov hσ hl hW hmean hcov hcont τ
  have hclaimed_eq : claimedRhs = 1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
      2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ)))) := by
    dsimp [claimedRhs, κ, l]; norm_num
  have hκ_eq : κ = 50 / 3 := by norm_num [κ, τ, σ]
  have hexp_lt : Real.exp (-(κ ^ 2) / 2) < 1 / 100 := by
    rw [hκ_eq, show -((50 / 3 : ℝ) ^ 2) / 2 = -(1250 / 9) by norm_num, Real.exp_neg,
      show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by
      linarith [Real.add_one_le_exp (1250 / 9 : ℝ)])
  have hcdf_le : cdf (gaussianReal 0 1) (-κ) ≤ 9 / 2500 := by
    rw [hκ_eq]
    exact (cdf_gaussianReal_zero_one_chebyshev (by norm_num)).trans_eq (by norm_num)
  have hclaimed_gt : (9 : ℝ) / 10 < claimedRhs := by
    have hpi3 := Real.pi_gt_three
    have hterm1 : Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi) < 1 / 300 := by
      have hden : (3 : ℝ) < l ^ 2 * Real.pi := by simpa [l] using hpi3
      calc Real.exp (-(κ ^ 2) / 2) / (l ^ 2 * Real.pi)
          < (1 / 100 : ℝ) / (l ^ 2 * Real.pi) := div_lt_div_of_pos_right hexp_lt (by positivity)
        _ < (1 / 100 : ℝ) / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
        _ = 1 / 300 := by norm_num
    dsimp [claimedRhs]; linarith
  have hprob_lt : gpMeasure.real
      {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} <
      1 / 10 := by
    have : IsProbabilityMeasure gpMeasure := hW.isProbabilityMeasure
    have hG_ge : (9 : ℝ) / 10 < gpMeasure.real G := by
      change (9 : ℝ) / 10 < gpMeasure.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t ω| ≤ τ / 2}
      linarith [hsup_ge, hclaimed_eq, hclaimed_gt]
    have h1 := measureReal_mono (μ := gpMeasure) hsub_compl
    rw [measureReal_compl hG_meas, probReal_univ] at h1
    linarith
  exact ⟨hf_per, hf_cont, hf_fin, hnondeg, hγ, hδ_le, hσ, hl, hτ, hτδ, hW, hmean, hcov, hcont,
    hprob_lt, hclaimed_gt⟩

/-! ### Specialization of Proposition 7 (`thm:gaussian_correctness`) for `0 < l ≤ 1`
(`sn-article.tex:470`) -/

/-- **Relaxed Gaussian correctness bound for `0 < l ≤ 1`**: when `0 < l ≤ 1`,
`l ^ 2 ≤ l` implies the `1 / (l ^ 2 * π)` lower bound holds as a valid relaxation of
`prob_noisyDiagramGcd_eq_nat_of_gaussianCov`. -/
theorem prob_noisyDiagramGcd_eq_nat_of_gaussianCov_of_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f γ : ℝ → ℝ} {N : ℕ} {W : ℝ → Ω → ℝ} {δ σ l τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hnondeg : diagramGcd (circleSublevelDiagram f) = 1) (hγ : IsReparametrization γ N)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f))
    (hσ : 0 < σ) (hl : 0 < l) (hl_le : l ≤ 1) (hτ_pos : 0 < τ) (hτδ : τ ≤ δ / 3)
    (hW : IsGaussianProcess W P) (hmean : ∀ t, ∫ ω, W t ω ∂P = 0)
    (hcov : ∀ s t, ∫ ω, W s ω * W t ω ∂P = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)))
    (hcont : ∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) :
    1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l ^ 2 * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ)))) ≤
      P.real {ω | noisyDiagramGcd
        (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} := by
  have hrep := prob_noisyDiagramGcd_eq_nat_of_gaussianCov hf_per hf_cont h0 hnondeg hγ hδ_le
    hσ hl hτ_pos hτδ hW hmean hcov hcont
  have hl2_le : l ^ 2 ≤ l := by nlinarith
  have hdiv_le : Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) ≤
      Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l ^ 2 * Real.pi) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos (sq_pos_of_pos hl) Real.pi_pos)
      (mul_le_mul_of_nonneg_right hl2_le Real.pi_pos.le)
  linarith

/-! ### Erratum 4: Literal Proposition 3 (`prop:assumption_is_necessary`) non-identifiability
counterexample (`sn-article.tex:309–313, 842`) -/

private lemma two_le_gridRectCount_of_alternating {m : ℕ} (v : Fin (m + 1) → ℝ) {r s : ℝ}
    (hrs : r < s) {i₁ j₁ i₂ : Fin (m + 1)} (hi₁j₁ : i₁ < j₁) (hj₁i₂ : j₁ < i₂)
    (hi₁ : v i₁ ≤ r) (hj₁ : s < v j₁) (hi₂ : v i₂ ≤ r) :
    2 ≤ gridRectCount v r s := by
  classical
  have hsup : s < Finset.univ.sup' Finset.univ_nonempty v :=
    hj₁.trans_le (Finset.le_sup' v (Finset.mem_univ j₁))
  rw [gridRectCount_eq, ite_eq_left_iff.mpr fun h ↦ absurd hsup h]
  let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun p ↦
    p ≤ i₁ ∧ ∀ q, p ≤ q → q ≤ i₁ → v q ≤ s
  have hi₁_mem : i₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun q h1 h2 ↦ by
    rw [le_antisymm h2 h1]; exact hi₁.trans hrs.le⟩
  let l₁ := S₁.min' ⟨i₁, hi₁_mem⟩
  have hl₁_mem := Finset.mem_filter.mp (S₁.min'_mem ⟨i₁, hi₁_mem⟩)
  have hl₁_le : l₁ ≤ i₁ := hl₁_mem.2.1
  have hl₁_meet : IsLeftEndMeeting v r s l₁ := by
    rw [isLeftEndMeeting_iff]
    refine ⟨fun hl ↦ ?_, i₁, hl₁_le, hl₁_mem.2.2, hi₁⟩
    by_contra hle; push Not at hle
    have hl_pos : 0 < l₁.1 := hl
    have hprev : (⟨l₁.1 - 1, by omega⟩ : Fin (m + 1)) ∈ S₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Fin.mk_le_mk.mpr (Nat.sub_le _ 1)) hl₁_le, fun q h1 h2 ↦ ?_⟩
      change l₁.1 - 1 ≤ q.1 at h1
      by_cases hq : q.1 = l₁.1 - 1
      · exact (Fin.ext hq : q = ⟨l₁.1 - 1, by omega⟩) ▸ hle
      · exact hl₁_mem.2.2 q
          (Fin.mk_le_mk.mpr (Nat.le_of_pred_lt (lt_of_le_of_ne h1 (Ne.symm hq)))) h2
    have hmin_le : l₁ ≤ ⟨l₁.1 - 1, by omega⟩ := Finset.min'_le S₁ _ hprev
    have : l₁.1 ≤ l₁.1 - 1 := hmin_le
    omega
  let S₂ : Finset (Fin (m + 1)) := Finset.univ.filter fun p ↦
    j₁ < p ∧ p ≤ i₂ ∧ ∀ q, p ≤ q → q ≤ i₂ → v q ≤ s
  have hi₂_mem : i₂ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁i₂, le_rfl,
    fun q h1 h2 ↦ by rw [le_antisymm h2 h1]; exact hi₂.trans hrs.le⟩
  let l₂ := S₂.min' ⟨i₂, hi₂_mem⟩
  have hl₂_mem := Finset.mem_filter.mp (S₂.min'_mem ⟨i₂, hi₂_mem⟩)
  have hj₁_lt_l₂ : j₁ < l₂ := hl₂_mem.2.1
  have hl₂_meet : IsLeftEndMeeting v r s l₂ := by
    rw [isLeftEndMeeting_iff]
    refine ⟨fun hl ↦ ?_, i₂, hl₂_mem.2.2.1, hl₂_mem.2.2.2, hi₂⟩
    by_contra hle; push Not at hle
    have hj₁_lt_val : j₁.1 < l₂.1 := hj₁_lt_l₂
    have hl₂_pos : 0 < l₂.1 := lt_of_le_of_lt (Nat.zero_le _) hj₁_lt_val
    by_cases hprev_eq : l₂.1 - 1 = j₁.1
    · have hj₁_eq : (⟨l₂.1 - 1, by omega⟩ : Fin (m + 1)) = j₁ := Fin.ext hprev_eq
      rw [hj₁_eq] at hle; linarith
    · have hprev : (⟨l₂.1 - 1, by omega⟩ : Fin (m + 1)) ∈ S₂ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega),
          le_trans (Fin.mk_le_mk.mpr (Nat.sub_le _ 1)) hl₂_mem.2.2.1, fun q h1 h2 ↦ ?_⟩
        change l₂.1 - 1 ≤ q.1 at h1
        by_cases hq : q.1 = l₂.1 - 1
        · exact (Fin.ext hq : q = ⟨l₂.1 - 1, by omega⟩) ▸ hle
        · exact hl₂_mem.2.2.2 q
            (Fin.mk_le_mk.mpr (Nat.le_of_pred_lt (lt_of_le_of_ne h1 (Ne.symm hq)))) h2
      have hmin_le : l₂ ≤ ⟨l₂.1 - 1, by omega⟩ := Finset.min'_le S₂ _ hprev
      have : l₂.1 ≤ l₂.1 - 1 := hmin_le
      omega
  have hl₁₂ : l₁ ≠ l₂ := fun heq ↦ by
    have h1 : l₁ < j₁ := hl₁_le.trans_lt hi₁j₁
    rw [heq] at h1
    exact lt_irrefl _ (h1.trans hj₁_lt_l₂)
  have hne_sub : (⟨l₁, hl₁_meet⟩ : {l : Fin (m + 1) // IsLeftEndMeeting v r s l}) ≠
      ⟨l₂, hl₂_meet⟩ := fun h ↦ hl₁₂ (congrArg Subtype.val h)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_pair hne_sub).symm.trans_le (Finset.card_le_card (Finset.subset_univ _))

/-- **Same-period multiplicity-scaling counterexample**: for `f x = cos (4πx)`, `f` is continuous,
`1`-periodic, has finitely many local extrema on `[0, 1]`, and satisfies `f x ≤ f 0` and
`N(f) = 2`, yet no continuous `(1 / 2)`-periodic function `g` satisfies either
`circleSublevelDiagram f = 2 • circleSublevelDiagram g` or
`sublevelDiagram 0 1 f = 2 • sublevelDiagram 0 1 g`. -/
theorem erratum_prop_assumption_is_necessary_literal :
    let f : ℝ → ℝ := fun x ↦ Real.cos (4 * Real.pi * x)
    Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      (∀ x, f x ≤ f 0) ∧
      circleSublevelDiagram f = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      sublevelDiagram 0 1 f = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      diagramGcd (circleSublevelDiagram f) = 2 ∧
      diagramGcd (sublevelDiagram 0 1 f) = 2 ∧
      ∀ g : ℝ → ℝ, Function.Periodic g (1 / 2) → Continuous g →
        circleSublevelDiagram f ≠ 2 • circleSublevelDiagram g ∧
          sublevelDiagram 0 1 f ≠ 2 • sublevelDiagram 0 1 g := by
  intro f
  let c : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hc_per : Function.Periodic c 1 := fun x ↦ by
    dsimp [c]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hc_cont : Continuous c := by fun_prop
  have hf_eq : f = fun x ↦ c ((2 : ℕ) * x) := by ext x; dsimp [f, c]; ring_nf
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    rw [hf_eq]; dsimp only; simpa [mul_add] using (hc_per.nat_mul 2) (2 * x)
  have hf_cont : Continuous f := by fun_prop
  have hf_fin : HasFiniteLocalExtremaOn 0 1 f := by
    have hfin_neg := (erratum_prop_N_boundary_effect).2.2.1
    have hfin_c : HasFiniteLocalExtremaOn 0 1 c := by
      rw [hasFiniteLocalExtremaOn_iff] at hfin_neg ⊢
      refine hfin_neg.subset fun x ⟨hx, hex⟩ ↦ ⟨hx, ?_⟩
      rcases hex with hmin | hmax
      · exact Or.inr (by simpa [c, IsLocalMaxOn, IsMaxFilter, IsLocalMinOn, IsMinFilter] using hmin)
      · exact Or.inl (by simpa [c, IsLocalMaxOn, IsMaxFilter, IsLocalMinOn, IsMinFilter] using hmax)
    rw [hf_eq]
    exact hfin_c.comp_mul_nat hc_per (by norm_num)
  have hf0 : ∀ x, f x ≤ f 0 := fun x ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  have hcircle_f : circleSublevelDiagram f =
      2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    rw [hf_eq, circleSublevelDiagram_mul_nat hc_per hc_cont 2, circleSublevelDiagram_cos_two_pi]
  have hsub_f : sublevelDiagram 0 1 f =
      2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    rw [← circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont fun x _ ↦ hf0 x,
      hcircle_f]
  have hgcd_circle : diagramGcd (circleSublevelDiagram f) = 2 := by
    rw [hcircle_f, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  have hgcd_sub : diagramGcd (sublevelDiagram 0 1 f) = 2 := by
    rw [hsub_f, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  refine ⟨hf_per, hf_cont, hf_fin, hf0, hcircle_f, hsub_f, hgcd_circle, hgcd_sub, ?_⟩
  intro g hg_per hg_cont
  constructor
  · intro h_eq
    let h : ℝ → ℝ := fun u ↦ g (u / 2)
    have hh_per : Function.Periodic h 1 := fun u ↦ by
      dsimp [h]; rw [add_div]; exact hg_per (u / 2)
    have hg_eq : g = fun x ↦ h ((2 : ℕ) * x) := by ext x; dsimp [h]; norm_num
    have hcirc_g : circleSublevelDiagram g = 2 • circleSublevelDiagram h := by
      rw [hg_eq, circleSublevelDiagram_mul_nat hh_per (by fun_prop) 2]
    have hm := congrArg (fun D : LocallyFiniteDiagram ↦ D.mult (-1, 1)) h_eq
    rw [hcircle_f, hcirc_g, LocallyFiniteDiagram.smul_nat_mult, LocallyFiniteDiagram.smul_nat_mult,
      LocallyFiniteDiagram.smul_nat_mult, LocallyFiniteDiagram.single_mult] at hm
    simp at hm
  · intro h_eq
    have hg_sub : sublevelDiagram 0 1 g = LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
      ext p; have hm := congrArg (fun D : LocallyFiniteDiagram ↦ D.mult p) h_eq
      rw [hsub_f, LocallyFiniteDiagram.smul_nat_mult, LocallyFiniteDiagram.smul_nat_mult] at hm
      omega
    have hlt_img : sInf (g '' Set.Icc 0 1) < sSup (g '' Set.Icc 0 1) := by
      have hle : sInf (g '' Set.Icc 0 1) ≤ sSup (g '' Set.Icc 0 1) :=
        (csInf_le (isCompact_Icc.bddBelow_image hg_cont.continuousOn) ⟨0, ⟨le_rfl, zero_le_one⟩,
          rfl⟩).trans
          (le_csSup (isCompact_Icc.bddAbove_image hg_cont.continuousOn) ⟨0, ⟨le_rfl, zero_le_one⟩,
            rfl⟩)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hconst : Set.EqOn g (fun _ ↦ sInf (g '' Set.Icc 0 1)) (Set.Icc 0 1) := fun x hx ↦
        le_antisymm
          ((le_csSup (isCompact_Icc.bddAbove_image hg_cont.continuousOn) ⟨x, hx, rfl⟩).trans_eq
            heq.symm)
          (csInf_le (isCompact_Icc.bddBelow_image hg_cont.continuousOn) ⟨x, hx, rfl⟩)
      have h0 : sublevelDiagram 0 1 g = 0 := by
        rw [sublevelDiagram_congr hconst, sublevelDiagram_const]
      have hm := congrArg (fun D : LocallyFiniteDiagram ↦ D.mult (-1, 1)) (h0.symm.trans hg_sub)
      simp at hm
    have hmem := min_max_mem_supp_sublevelDiagram zero_le_one hg_cont.continuousOn hlt_img
    rw [hg_sub, LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
    have hg_xmin : g xmin = -1 := by
      have hinf_eq : g xmin = sInf (g '' Set.Icc 0 1) := le_antisymm
        (le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image g) fun _ ⟨y, hy, hyeq⟩ ↦
          hyeq ▸ hxmin_min hy)
        (csInf_le (isCompact_Icc.bddBelow_image hg_cont.continuousOn) ⟨xmin, hxmin_mem, rfl⟩)
      linarith [hmem.1]
    have hg_xmax : g xmax = 1 := by
      have hsup_eq : g xmax = sSup (g '' Set.Icc 0 1) := le_antisymm
        (le_csSup (isCompact_Icc.bddAbove_image hg_cont.continuousOn) ⟨xmax, hxmax_mem, rfl⟩)
        (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image g) fun _ ⟨y, hy, hyeq⟩ ↦
          hyeq ▸ hxmax_max hy)
      linarith [hmem.2]
    have hshift_half : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
        ∃ y ∈ Set.Ico (0 : ℝ) (1 / 2), g y = g x := fun {x} hx ↦ by
      rcases lt_or_ge x (1 / 2) with hlt | _
      · exact ⟨x, ⟨hx.1, hlt⟩, rfl⟩
      · rcases lt_or_eq_of_le hx.2 with _ | rfl
        · refine ⟨x - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
          have h := hg_per (x - 1 / 2); rw [sub_add_cancel] at h; exact h.symm
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          have h1 := hg_per (1 / 2); have h2 := hg_per 0
          rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h1; rw [zero_add] at h2
          exact h2.symm.trans h1.symm
    obtain ⟨u, hu_mem, hu_eq⟩ := hshift_half hxmin_mem
    obtain ⟨v, hv_mem, hv_eq⟩ := hshift_half hxmax_mem
    have hgu : g u = -1 := hu_eq.trans hg_xmin
    have hgv : g v = 1 := hv_eq.trans hg_xmax
    have huv_ne : u ≠ v := fun heq ↦ by linarith [heq ▸ hgu]
    let a₁ : ℝ := u
    let b₁ : ℝ := if u < v then v else v + 1 / 2
    let a₂ : ℝ := u + 1 / 2
    have ha₁b₁ : a₁ < b₁ := by
      dsimp [a₁, b₁]; split_ifs with huv <;> [exact huv; linarith [hu_mem.2, hv_mem.1]]
    have hb₁a₂ : b₁ < a₂ := by
      dsimp [b₁, a₂]; split_ifs with huv
      · linarith [hv_mem.2, hu_mem.1]
      · push Not at huv; have : v < u := lt_of_le_of_ne huv huv_ne.symm; linarith
    have ha₁_Icc : a₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_mem.1, hu_mem.2.le.trans (by norm_num)⟩
    have hb₁_Icc : b₁ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [b₁]; split_ifs
      · exact ⟨hv_mem.1, hv_mem.2.le.trans (by norm_num)⟩
      · exact ⟨by linarith [hv_mem.1], by linarith [hv_mem.2]⟩
    have ha₂_lt1 : a₂ < 1 := by dsimp [a₂]; linarith [hu_mem.2]
    have ha₂_Icc : a₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [a₂]; linarith [hu_mem.1], ha₂_lt1.le⟩
    have ha₁_lt1 : a₁ < 1 := ha₁b₁.trans (hb₁a₂.trans ha₂_lt1)
    have hb₁_lt1 : b₁ < 1 := hb₁a₂.trans ha₂_lt1
    have hga₁ : g a₁ = -1 := hgu
    have hgb₁ : g b₁ = 1 := by
      dsimp [b₁]; split_ifs <;> [exact hgv; (rw [hg_per v, hgv])]
    have hga₂ : g a₂ = -1 := by dsimp [a₂]; rw [hg_per u, hgu]
    obtain ⟨η_uc, hη_uc, huc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) (1 / 4) (by norm_num)
    let η : ℝ := min η_uc (min (b₁ - a₁) (a₂ - b₁))
    have hη_pos : 0 < η := lt_min hη_uc (lt_min (sub_pos.2 ha₁b₁) (sub_pos.2 hb₁a₂))
    obtain ⟨δ, hδ_pos, hδ_lim, hm⟩ := exists_tendsto_dyadic_sublevelDiagram zero_le_one
      hg_cont.continuousOn
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hδ_lim).2 (1 / 8)
      (by norm_num))
    obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hη_pos (by norm_num : (1 / 2 : ℝ) < 1)
    let k := max k₀ k₁
    have hpow_lt : 1 / (2 ^ k : ℝ) < η := by
      simpa [one_div_pow] using (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_max_right k₀ k₁)).trans_lt hk₁
    have hδ_lt : δ k < 1 / 8 := hk₀ k (le_max_left k₀ k₁)
    have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    let idxOf (x : ℝ) (hx : x < 1) (hx0 : 0 ≤ x) : Fin (2 ^ k + 1) :=
      ⟨⌊x * (2 ^ k : ℝ)⌋₊, Nat.lt_succ_of_lt ((Nat.floor_lt (mul_nonneg hx0 hpow_pos.le)).2
        (by exact_mod_cast mul_lt_of_lt_one_left hpow_pos hx))⟩
    have hsnap : ∀ (x : ℝ) (hx : x < 1) (hx0 : 0 ≤ x),
        |dyadicVec 0 1 g k (idxOf x hx hx0) - g x| < 1 / 4 := fun x hx hx0 ↦ by
      have hfl1 : ((idxOf x hx hx0).1 : ℝ) ≤ x * (2 ^ k : ℝ) :=
        Nat.floor_le (mul_nonneg hx0 hpow_pos.le)
      have hfl2 : x * (2 ^ k : ℝ) < ((idxOf x hx hx0).1 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv_le : ((idxOf x hx hx0).1 : ℝ) / (2 ^ k : ℝ) ≤ x := (div_le_iff₀ hpow_pos).2 hfl1
      have hmem_pt : ((idxOf x hx hx0).1 : ℝ) / (2 ^ k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, hdiv_le.trans hx.le⟩
      have hdist : dist (((idxOf x hx hx0).1 : ℝ) / (2 ^ k : ℝ)) x < η_uc := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hdiv_le), neg_sub]
        have hlt_sub : x - ((idxOf x hx hx0).1 : ℝ) / (2 ^ k : ℝ) < 1 / (2 ^ k : ℝ) := by
          rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hpow_pos]; linarith
        exact hlt_sub.trans (hpow_lt.trans_le (min_le_left _ _))
      have hval : dyadicVec 0 1 g k (idxOf x hx hx0) =
          g (((idxOf x hx hx0).1 : ℝ) / (2 ^ k : ℝ)) := by rw [dyadicVec_apply]; simp
      rw [hval, ← Real.dist_eq]
      exact huc _ hmem_pt x ⟨hx0, hx.le⟩ hdist
    let i₁ := idxOf a₁ ha₁_lt1 ha₁_Icc.1
    let j₁ := idxOf b₁ hb₁_lt1 hb₁_Icc.1
    let i₂ := idxOf a₂ ha₂_lt1 ha₂_Icc.1
    have hi₁_lt_j₁ : i₁ < j₁ := by
      have hstep : 1 < (b₁ - a₁) * (2 ^ k : ℝ) := (div_lt_iff₀ hpow_pos).1
        (hpow_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hfl1 : (i₁.1 : ℝ) ≤ a₁ * (2 ^ k : ℝ) := Nat.floor_le (mul_nonneg ha₁_Icc.1 hpow_pos.le)
      have hfl2 : b₁ * (2 ^ k : ℝ) < (j₁.1 : ℝ) + 1 := Nat.lt_floor_add_one _
      exact Nat.cast_lt (α := ℝ) |>.1 (by nlinarith)
    have hj₁_lt_i₂ : j₁ < i₂ := by
      have hstep : 1 < (a₂ - b₁) * (2 ^ k : ℝ) := (div_lt_iff₀ hpow_pos).1
        (hpow_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hfl1 : (j₁.1 : ℝ) ≤ b₁ * (2 ^ k : ℝ) := Nat.floor_le (mul_nonneg hb₁_Icc.1 hpow_pos.le)
      have hfl2 : a₂ * (2 ^ k : ℝ) < (i₂.1 : ℝ) + 1 := Nat.lt_floor_add_one _
      exact Nat.cast_lt (α := ℝ) |>.1 (by nlinarith)
    have hi₁_val : dyadicVec 0 1 g k i₁ ≤ -3 / 4 := by
      have hd := abs_lt.1 (hsnap a₁ ha₁_lt1 ha₁_Icc.1); linarith
    have hj₁_val : 3 / 4 < dyadicVec 0 1 g k j₁ := by
      have hd := abs_lt.1 (hsnap b₁ hb₁_lt1 hb₁_Icc.1); linarith
    have hi₂_val : dyadicVec 0 1 g k i₂ ≤ -3 / 4 := by
      have hd := abs_lt.1 (hsnap a₂ ha₂_lt1 ha₂_Icc.1); linarith
    have hrect_ge : 2 ≤ (gridDiagram (dyadicVec 0 1 g k)).rectCount (-3 / 4) (3 / 4) := by
      rw [rectCount_gridDiagram _ (by norm_num)]
      exact two_le_gridRectCount_of_alternating (dyadicVec 0 1 g k) (by norm_num)
        hi₁_lt_j₁ hj₁_lt_i₂ hi₁_val hj₁_val hi₂_val
    have hrect_le := rectCount_le_of_isBottleneckMatched (hm k)
      (r := -3 / 4) (s := 3 / 4) (by linarith)
    rw [hg_sub, LocallyFiniteDiagram.rectCount_single (by norm_num) (by linarith)] at hrect_le
    split_ifs at hrect_le <;> omega

end Papers.arxiv_2205_14390
