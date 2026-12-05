module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2209_11850.SphericalHeatKernel
public import Papers.arxiv_2209_11850.SphericalHeatNormAsymptotic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Small-Time Generator Consistency on Spherical Harmonics

Building on `SphericalHeatKernel.lean` and the small-time normalization asymptotic in
`SphericalHeatNormAsymptotic.lean`, we formalize the small-time generator consistency of
Ira Herbst, *Griffiths inequalities for non-interacting rotors* (`arXiv:2209.11850v1`,
Section 2, lines 444–464):

Via orthogonal alignment to the north pole $e_0$, second-order Taylor expansion in
$\mathbb{R}^{d+1}$, coordinate reflection and permutation symmetries of `rotorSphereMeasure`,
and the Euler radial derivative and harmonicity identities for homogeneous harmonic
polynomials, we prove uniform and $L^2$ convergence $t^{-1}(U(t) Y - Y) \to \Delta_{\mathbb{S}^d} Y$
as $t \to 0^+$ for every spherical harmonic $Y$.

## Main declarations

- `tendstoUniformly_sphericalHeatKernelOp_generator`,
  `tendsto_sphericalHeatKernelCLM_generator_of_mem_sphericalHarmonicSubmodule`:
  uniform and $L^2$ small-time generator consistency on spherical harmonics (lines 444–464).

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 444–464):
  - Second-order Taylor expansion and small-time convergence $(U(t) - I)t^{-1} f \to \Delta_0 f$
    (lines 444–464): `tendstoUniformly_sphericalHeatKernelOp_generator`,
    `tendsto_sphericalHeatKernelCLM_generator_of_mem_sphericalHarmonicSubmodule`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Laplacian ContDiff Manifold

namespace Papers.arxiv_2209_11850

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma coe_northPole (d : ℕ) :
    (northPole d : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1 := rfl

/-! ### 2. Small-Time Generator Consistency on Spherical Harmonics ($d \ge 1$) -/

private lemma tendsto_gaussian_norm_cube_ball (d : ℕ) :
    Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 ≤ r → r ^ 3 * Real.exp (-r ^ 2) ≤ M := by
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 1 zero_lt_one
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) 1 zero_lt_one)
    let K : ℝ := max (max R 0) 1
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 3 * Real.exp (-r ^ 2)) (Icc 0 K) := by fun_prop
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M₀ 1, by positivity, fun r hr ↦ ?_⟩
    by_cases hrK : r ≤ K
    · exact (le_abs_self _).trans ((hM₀ r ⟨hr, hrK⟩).trans (le_max_left _ _))
    · push Not at hrK
      have hrR : R ≤ r := (le_max_left R 0).trans ((le_max_left _ 1).trans hrK.le)
      have hr1 : 1 ≤ r := (le_max_right _ 1).trans hrK.le
      have h1 := hR r hrR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      simp only [neg_one_mul] at h1
      have h1' : r ^ 3 * Real.exp (-r) < 1 := by simpa using h1
      have hsq : r ≤ r ^ 2 := by nlinarith
      calc r ^ 3 * Real.exp (-r ^ 2) ≤ r ^ 3 * Real.exp (-r) := by gcongr
        _ ≤ 1 := h1'.le
        _ ≤ max M₀ 1 := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hlim0 : Tendsto (fun t : ℝ ↦
      (8 ^ (3 / 2 : ℝ) * M) * t ^ (1 / 2 : ℝ) *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t)))) (𝓝[>] 0) (𝓝 0) := by
    have ht12 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ) (Or.inr (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hg0 := tendsto_gaussian_norm_pow_ball d 0 (Or.inl rfl)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [gaussMomentLimit_zero] using (ht12.const_mul (8 ^ (3 / 2 : ℝ) * M)).mul hg0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    exact mul_nonneg (by positivity) (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by
      positivity)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) (Metric.ball 0 (1 / 2)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) =
          fun x ↦ ‖x‖ ^ 3 * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by ext x; congr 2; ring
      rw [heq]
      exact (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d 3
        (by positivity)).integrableOn
    have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t))) (Metric.ball 0 (1 / 2)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t))) =
          fun x ↦ ‖x‖ ^ 0 * Real.exp (-((1 / 2) / (4 * t)) * ‖x‖ ^ 2) := by
        ext x; simp; ring
      rw [heq]
      exact (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d 0
        (by positivity)).integrableOn
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) ≤
          (8 ^ (3 / 2 : ℝ) * M * t ^ (3 / 2 : ℝ)) * Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t)) := by
      intro x
      let s := Real.sqrt (8 * t)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs3 : s ^ 3 = 8 ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
        dsimp only [s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by norm_num) ht.le]
        norm_num
      have hscale : ‖x‖ ^ 3 * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
          s ^ 3 * ((‖x‖ / s) ^ 3 * Real.exp (-(‖x‖ / s) ^ 2)) := by
        have hsq : (‖x‖ / s) ^ 2 = ‖x‖ ^ 2 / (8 * t) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
        rw [hsq]; field_simp
      have hexp_split : Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) =
          Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, ← mul_assoc, hscale, hs3, mul_right_comm (8 ^ (3 / 2 : ℝ)) M]
      have hM_le := mul_le_mul_of_nonneg_left (hM (‖x‖ / s) (by positivity))
        (by positivity : 0 ≤ 8 ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ))
      exact mul_le_mul_of_nonneg_right hM_le (Real.exp_nonneg _)
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))
        ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              (8 ^ (3 / 2 : ℝ) * M * t ^ (3 / 2 : ℝ)) *
                Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint1 (hint2.const_mul _) isOpen_ball.measurableSet
              fun x _ ↦ hpt x) (by positivity)
      _ = (8 ^ (3 / 2 : ℝ) * M) * (t⁻¹ * t ^ (3 / 2 : ℝ)) *
            ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
              ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
                Real.exp (-(1 / 2) * ‖x‖ ^ 2 / (4 * t))) := by
          rw [integral_const_mul]; ring
      _ = _ := by
          congr 2; rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num

private lemma tendsto_heatKernelNormConst_mul_div_integral_norm_cube (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 0) := by
  let e₀ := northPole d
  let C_in : ℝ := (5 / 4 : ℝ) ^ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ (-(1 : ℝ) / 2)
  have h_inner : Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun t : ℝ ↦ C_in * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_gaussian_norm_cube_ball d).const_mul C_in
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      refine mul_nonneg (by positivity) (setIntegral_nonneg isOpen_ball.measurableSet fun x hx ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg
          (by have : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx; nlinarith [norm_nonneg x]) _))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hint_b := (integrableOn_hemisphere_norm_pow_kernel_weight d 3 e₀ ht).mono_set
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      have hint_g : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) =
            fun x ↦ ‖x‖ ^ 3 * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by ext x; congr 2; ring
        rw [heq]
        exact (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d 3
          (by positivity)).integrableOn
      have hbound : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
          Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
          (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) ≤
          C_in * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_b (hint_g.const_mul _) isOpen_ball.measurableSet
          fun x hx ↦ ?_
        obtain ⟨_, hchord_le, _, hexp_le, _, hw_le⟩ :=
          hemisphere_integrand_bounds d (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) ht hx
        have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by
          have : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx; nlinarith [norm_nonneg x]
        have hchord_le' : ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ (5 / 4 : ℝ) * ‖x‖ ^ 2 := by
          linarith [show (1 + (1 / 2 : ℝ) ^ 2) * ‖x‖ ^ 2 = (5 / 4 : ℝ) * ‖x‖ ^ 2 by ring]
        have hw_le' : (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) ≤ (3 / 4 : ℝ) ^ (-(1 : ℝ) / 2) := by
          linarith [show (1 - (1 / 2 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) =
            (3 / 4 : ℝ) ^ (-(1 : ℝ) / 2) by norm_num]
        have hpow3 : ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 ≤
            (5 / 4 : ℝ) ^ (3 / 2 : ℝ) * ‖x‖ ^ 3 := by
          have hnorm_le : ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
              (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ Real.sqrt (5 / 4 : ℝ) * ‖x‖ := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
              ← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt hchord_le'
          calc _ ≤ (Real.sqrt (5 / 4 : ℝ) * ‖x‖) ^ 3 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
            _ = Real.sqrt (5 / 4 : ℝ) ^ 3 * ‖x‖ ^ 3 := mul_pow _ _ 3
            _ = (5 / 4 : ℝ) ^ (3 / 2 : ℝ) * ‖x‖ ^ 3 := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
        calc _ ≤ ((5 / 4 : ℝ) ^ (3 / 2 : ℝ) * ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) *
                (3 / 4 : ℝ) ^ (-(1 : ℝ) / 2) :=
              mul_le_mul (mul_le_mul hpow3 hexp_le (Real.exp_nonneg _) (by positivity))
                hw_le' (Real.rpow_nonneg h1x _) (by positivity)
          _ = C_in * (‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) := by dsimp only [C_in]; ring
      calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ * _
          ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
              (C_in * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
                ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = C_in * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
              ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
                ‖x‖ ^ 3 * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) := by ring
  have h1 : Tendsto (fun t : ℝ ↦ sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
      ∫ τ : RotorSphere (d + 1),
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
        heatKernelUnnorm d t e₀ τ ∂rotorSphereMeasure (d + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (h_inner.add (tendsto_hemisphere_annulus_norm_pow d 3 (-1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))).add
      (tendsto_sphere_compl_norm_pow d 3 (-1))
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsp := sphere_integral_norm_pow_eq d 3 (by norm_num : (1 / 2 : ℝ) < 1) ht
    have htr : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    simp only [htr] at hsp ⊢
    dsimp only [e₀]
    have h1' : sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) =
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹) *
          (sphereArea d * ∫ τ : RotorSphere (d + 1),
            ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
              (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
            heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) := by ring
    rw [h1', hsp]; ring
  have hprod := (tendsto_inv_sphereArea_mul_heatKernelNormConst_mul d hd).mul h1
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hpow : (4 * Real.pi * t) ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t), neg_div, add_neg_cancel,
      Real.rpow_zero]
  set I := ∫ τ : RotorSphere (d + 1),
    ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
    heatKernelUnnorm d t e₀ τ ∂rotorSphereMeasure (d + 1)
  calc (sphereArea d)⁻¹ * heatKernelNormConst d t * (4 * Real.pi * t) ^ ((d : ℝ) / 2) *
        (sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ * I)
      = ((sphereArea d)⁻¹ * sphereArea d) *
          ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) *
          (heatKernelNormConst d t * t⁻¹ * I) := by ring
    _ = heatKernelNormConst d t * t⁻¹ * I := by
        rw [inv_mul_cancel₀ (sphereArea_pos d).ne', hpow, one_mul, one_mul]


private lemma tendsto_heatKernelNormConst_mul_div_integral_norm_sq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 (2 * (d : ℝ))) := by
  have h0 := tendsto_sphereArea_mul_integral_norm_pow_heatKernelUnnorm d 2 hd (Or.inr rfl)
  simp only [gaussMomentLimit_two] at h0
  have hprod := (tendsto_inv_sphereArea_mul_heatKernelNormConst_mul d hd).mul h0
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hpow : (4 * Real.pi * t) ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t), neg_div, add_neg_cancel,
      Real.rpow_zero]
  have ht2 : t ^ (-((2 : ℕ) : ℝ) / 2) = t⁻¹ := by norm_num; exact Real.rpow_neg_one t
  set I := ∫ τ : RotorSphere (d + 1),
    ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
      (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 *
    heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)
  rw [ht2]
  calc (sphereArea d)⁻¹ * heatKernelNormConst d t * (4 * Real.pi * t) ^ ((d : ℝ) / 2) *
        (sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ * I)
      = ((sphereArea d)⁻¹ * sphereArea d) *
          ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) *
          (heatKernelNormConst d t * t⁻¹ * I) := by ring
    _ = heatKernelNormConst d t * t⁻¹ * I := by
        rw [inv_mul_cancel₀ (sphereArea_pos d).ne', hpow, one_mul, one_mul]

private lemma tendsto_heatKernelNormConst_mul_div_integral_coord0_sub_one (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 (-(d : ℝ))) := by
  have h := (tendsto_heatKernelNormConst_mul_div_integral_norm_sq d hd).const_mul (-(1 / 2 : ℝ))
  have hval : -(1 / 2 : ℝ) * (2 * (d : ℝ)) = -(d : ℝ) := by ring
  rw [hval] at h
  refine h.congr fun t ↦ ?_
  rw [← mul_assoc, mul_comm (-(1 / 2 : ℝ)), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have hsq : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
      (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      2 - 2 * (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere τ, norm_eq_of_mem_sphere (northPole d),
      PiLp.inner_apply, Fin.sum_univ_succ, coe_northPole]
    simp; ring
  rw [hsq]; ring

private lemma tendsto_heatKernelNormConst_mul_div_integral_coord0_sub_one_sq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim0 := (tendsto_heatKernelNormConst_mul_div_integral_norm_cube d hd).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    have hc_pos : 0 < heatKernelNormConst d t := heatKernelNormConst_pos d t
    exact mul_nonneg (by positivity) (integral_nonneg fun τ ↦
      mul_nonneg (sq_nonneg _) (heatKernelUnnorm_nonneg d t _ _))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hc_pos : 0 < heatKernelNormConst d t := heatKernelNormConst_pos d t
    have hrew : (1 / 2 : ℝ) * (heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) =
        heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          (1 / 2 : ℝ) * (‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 *
          heatKernelUnnorm d t (northPole d) τ) ∂rotorSphereMeasure (d + 1) := by
      rw [integral_const_mul]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (heatKernelUnnorm_nonneg d t _ _))
      ((integrable_sphere_mul_heatKernelUnnorm d t
        (g := fun τ : RotorSphere (d + 1) ↦
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3) (by fun_prop)).const_mul
        (1 / 2 : ℝ))
      (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    have hsq : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
        2 * (1 - (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0) := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere τ, norm_eq_of_mem_sphere (northPole d),
        PiLp.inner_apply, Fin.sum_univ_succ, coe_northPole]
      simp; ring
    have hle2 : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 := by
      calc _ ≤ ‖(τ : EuclideanSpace ℝ (Fin (d + 1)))‖ +
              ‖(northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere τ, norm_eq_of_mem_sphere (northPole d)]; norm_num
    have h4 : ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 ≤
        (1 / 2 : ℝ) * ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3 := by
      set r := ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖
      have hsq' : ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 = (1 / 4 : ℝ) * r ^ 4 := by
        have : (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1 = -(1 / 2 : ℝ) * r ^ 2 := by
          linarith
        rw [this]; ring
      rw [hsq']
      calc (1 / 4 : ℝ) * r ^ 4 = ((1 / 4 : ℝ) * r) * r ^ 3 := by ring
        _ ≤ (1 / 2 : ℝ) * r ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) 3)
    calc ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 *
          heatKernelUnnorm d t (northPole d) τ
        ≤ ((1 / 2 : ℝ) * ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 3) *
            heatKernelUnnorm d t (northPole d) τ :=
          mul_le_mul_of_nonneg_right h4 (heatKernelUnnorm_nonneg d t _ _)
      _ = _ := by ring

private lemma integral_sphere_isometry_inv (d : ℕ) (t : ℝ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hU : U (northPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      (northPole d : EuclideanSpace ℝ (Fin (d + 1))))
    {g : RotorSphere (d + 1) → ℝ} (hg : Continuous g) :
    ∫ τ : RotorSphere (d + 1),
      g (U.unitSphereEquiv τ) * heatKernelUnnorm d t (northPole d) τ
        ∂rotorSphereMeasure (d + 1) =
    ∫ τ : RotorSphere (d + 1),
      g τ * heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
  let φ : RotorSphere (d + 1) → RotorSphere (d + 1) :=
    Subtype.map U (fun x hx ↦ by simpa using hx)
  have hmap : (rotorSphereMeasure (d + 1)).map φ = rotorSphereMeasure (d + 1) := by
    rw [rotorSphereMeasure_def]; exact U.map_uniformSphereMeasure
  have hcont : Continuous (fun τ : RotorSphere (d + 1) ↦
      g τ * heatKernelUnnorm d t (northPole d) τ) := by
    simp only [heatKernelUnnorm_def]; fun_prop
  calc ∫ τ, g (U.unitSphereEquiv τ) * heatKernelUnnorm d t (northPole d) τ
          ∂rotorSphereMeasure (d + 1)
      = ∫ τ, g (φ τ) * heatKernelUnnorm d t (northPole d) (φ τ)
          ∂rotorSphereMeasure (d + 1) := by
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        have hφ_eq : φ τ = U.unitSphereEquiv τ :=
          Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U τ).symm
        have hk_eq : heatKernelUnnorm d t (northPole d) (φ τ) =
            heatKernelUnnorm d t (northPole d) τ := by
          rw [heatKernelUnnorm_def, heatKernelUnnorm_def]
          have hnorm : ‖(northPole d : EuclideanSpace ℝ (Fin (d + 1))) -
              (φ τ : EuclideanSpace ℝ (Fin (d + 1)))‖ =
              ‖(northPole d : EuclideanSpace ℝ (Fin (d + 1))) -
              (τ : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
            change ‖(northPole d : EuclideanSpace ℝ (Fin (d + 1))) -
              U (τ : EuclideanSpace ℝ (Fin (d + 1)))‖ =
              ‖(northPole d : EuclideanSpace ℝ (Fin (d + 1))) -
              (τ : EuclideanSpace ℝ (Fin (d + 1)))‖
            conv_lhs => rw [← hU]
            rw [← map_sub, LinearIsometryEquiv.norm_map]
          rw [hnorm]
        change g (U.unitSphereEquiv τ) * heatKernelUnnorm d t (northPole d) τ =
          g (φ τ) * heatKernelUnnorm d t (northPole d) (φ τ)
        rw [hk_eq, hφ_eq]
    _ = ∫ τ, g τ * heatKernelUnnorm d t (northPole d) τ
          ∂(rotorSphereMeasure (d + 1)).map φ :=
        (integral_map (U.continuous.measurable.subtype_map _).aemeasurable
          hcont.aestronglyMeasurable).symm
    _ = ∫ τ, g τ * heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
        rw [hmap]

private def coordReflectLIE (d : ℕ) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := WithLp.toLp 2 (fun i ↦ if i = k then -y.ofLp i else y.ofLp i)
  invFun y := WithLp.toLp 2 (fun i ↦ if i = k then -y.ofLp i else y.ofLp i)
  left_inv y := by ext i; by_cases h : i = k <;> simp [h]
  right_inv y := by ext i; by_cases h : i = k <;> simp [h]
  map_add' x y := by
    ext i
    by_cases h : i = k
    · simp [h]; ring
    · simp [h]
  map_smul' c x := by ext i; by_cases h : i = k <;> simp [h]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = k <;> simp [h]

private lemma integral_odd_coordReflect_heatKernelUnnorm (d : ℕ) (t : ℝ) (j : Fin d)
    {g : RotorSphere (d + 1) → ℝ} (hg_cont : Continuous g)
    (hg_odd : ∀ τ : RotorSphere (d + 1),
      g ((coordReflectLIE d j.succ).unitSphereEquiv τ) = -g τ) :
    ∫ τ : RotorSphere (d + 1),
      g τ * heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) = 0 := by
  have hR_pole : coordReflectLIE d j.succ (northPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      (northPole d : EuclideanSpace ℝ (Fin (d + 1))) := by
    ext i
    rw [coe_northPole]
    dsimp only [coordReflectLIE]
    have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    by_cases hi0 : i = 0
    · subst hi0; simp [hne]
    · simp [hi0]
  have hinv := integral_sphere_isometry_inv d t (coordReflectLIE d j.succ) hR_pole hg_cont
  have hneg : ∫ τ : RotorSphere (d + 1),
      g ((coordReflectLIE d j.succ).unitSphereEquiv τ) * heatKernelUnnorm d t (northPole d) τ
        ∂rotorSphereMeasure (d + 1) =
      -(∫ τ : RotorSphere (d + 1),
        g τ * heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) := by
    simp_rw [hg_odd, neg_mul]
    exact integral_neg _
  linarith

private def coordSwapSuccLIE (d : ℕ) (j₁ j₂ : Fin d) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := WithLp.toLp 2 (fun i ↦ y.ofLp (Equiv.swap j₁.succ j₂.succ i))
  invFun y := WithLp.toLp 2 (fun i ↦ y.ofLp (Equiv.swap j₁.succ j₂.succ i))
  left_inv y := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (Equiv.swap j₁.succ j₂.succ) _ _ fun _ ↦ rfl

private lemma integral_coord_succ_sq_eq (d : ℕ) (t : ℝ) (j₁ j₂ : Fin d) :
    ∫ τ : RotorSphere (d + 1),
      ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₁.succ) ^ 2 *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) =
    ∫ τ : RotorSphere (d + 1),
      ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₂.succ) ^ 2 *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
  have hS_pole : coordSwapSuccLIE d j₁ j₂ (northPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      (northPole d : EuclideanSpace ℝ (Fin (d + 1))) := by
    ext i
    rw [coe_northPole]
    dsimp only [coordSwapSuccLIE]
    have h0 : Equiv.swap j₁.succ j₂.succ (0 : Fin (d + 1)) = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j₁).symm (Fin.succ_ne_zero j₂).symm
    refine Fin.cases ?_ ?_ i
    · simp [h0]
    · intro j
      have hne : Equiv.swap j₁.succ j₂.succ j.succ ≠ 0 := by
        rw [ne_eq, Equiv.swap_apply_eq_iff, h0]
        exact Fin.succ_ne_zero j
      simp [hne]
  have hinv := integral_sphere_isometry_inv d t (coordSwapSuccLIE d j₁ j₂) hS_pole
    (g := fun τ : RotorSphere (d + 1) ↦ ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₁.succ) ^ 2)
    (by fun_prop)
  rw [← hinv]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coordSwapSuccLIE]

private lemma tendsto_heatKernelNormConst_mul_div_integral_coord_succ_sq
    (d : ℕ) (hd : 1 ≤ d) (j₀ : Fin d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₀.succ) ^ 2 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiff := (tendsto_heatKernelNormConst_mul_div_integral_norm_sq d hd).sub
    (tendsto_heatKernelNormConst_mul_div_integral_coord0_sub_one_sq d hd)
  rw [sub_zero] at hdiff
  have hdiv := hdiff.div_const (d : ℝ)
  have h2 : 2 * (d : ℝ) / (d : ℝ) = 2 := mul_div_cancel_right₀ 2 hd_pos.ne'
  rw [h2] at hdiv
  refine hdiv.congr fun t ↦ ?_
  have hsum_eq : (∫ τ : RotorSphere (d + 1),
      ∑ j : Fin d, ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ) ^ 2 *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) =
      (d : ℝ) * ∫ τ : RotorSphere (d + 1),
        ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₀.succ) ^ 2 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)]
    simp_rw [integral_coord_succ_sq_eq d t _ j₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsub_int :
      (∫ τ : RotorSphere (d + 1),
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) -
      (∫ τ : RotorSphere (d + 1),
        ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) =
      ∫ τ : RotorSphere (d + 1),
        ∑ j : Fin d, ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ) ^ 2 *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
    rw [← integral_sub (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop))
      (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    have hnorm_sq : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
        ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 +
          ∑ j : Fin d, ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, coe_northPole]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, add_mul, add_sub_cancel_left, Finset.sum_mul]
  rw [← mul_sub, hsub_int, hsum_eq]
  field_simp [hd_pos.ne']

private lemma fderiv_comp_lie_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ : E → ℝ} (hF₀ : Differentiable ℝ F₀) (T : E ≃ₗᵢ[ℝ] E) (x v : E) :
    fderiv ℝ (fun y ↦ F₀ (T y)) x v = fderiv ℝ F₀ (T x) (T v) := by
  have hd : HasFDerivAt (fun y ↦ F₀ (T y))
      ((fderiv ℝ F₀ (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    (hF₀ (T x)).hasFDerivAt.comp x T.toContinuousLinearEquiv.hasFDerivAt
  rw [hd.fderiv]
  rfl

private lemma fderiv2_comp_lie_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ : E → ℝ} (hF₀ : ContDiff ℝ 2 F₀) (T : E ≃ₗᵢ[ℝ] E) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ F₀ (T y))) x v v = fderiv ℝ (fderiv ℝ F₀) (T x) (T v) (T v) := by
  have hF_diff : Differentiable ℝ F₀ := hF₀.differentiable (by norm_num)
  have hDF_diff : Differentiable ℝ (fderiv ℝ F₀) :=
    (hF₀.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hev : ∀ y : E, fderiv ℝ (fun z ↦ F₀ (T z)) y v =
      fderiv ℝ F₀ (T y) (T v) := fun y ↦ fderiv_comp_lie_apply hF_diff T y v
  have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun z ↦ F₀ (T z)) (x + s • v) v)
      (fderiv ℝ (fderiv ℝ (fun z ↦ F₀ (T z))) x v v) 0 := by
    have hF_cd : ContDiff ℝ 2 (fun z ↦ F₀ (T z)) := hF₀.comp T.contDiff
    have hDF : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ F₀ (T z))) x :=
      ((hF_cd.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    have hDF0 : HasFDerivAt (fderiv ℝ (fun z ↦ F₀ (T z)))
        (fderiv ℝ (fderiv ℝ (fun z ↦ F₀ (T z))) x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hDF.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      (hDF0.comp_hasDerivAt 0 hline)
  have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F₀ (T (x + s • v)) (T v))
      (fderiv ℝ (fderiv ℝ F₀) (T x) (T v) (T v)) 0 := by
    have hline0 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hline : HasDerivAt (fun s : ℝ ↦ T (x + s • v)) (T v) 0 := by
      simpa [Function.comp_def] using
        T.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hline0
    have hDF_T0 : HasFDerivAt (fderiv ℝ F₀)
        (fderiv ℝ (fderiv ℝ F₀) (T x)) (T (x + (0 : ℝ) • v)) := by
      simpa only [zero_smul, add_zero] using (hDF_diff (T x)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ (T v)).hasFDerivAt.comp_hasDerivAt 0
      (hDF_T0.comp_hasDerivAt 0 hline)
  simp_rw [hev] at h1
  exact h1.unique h2

private lemma taylor_second_order_bound_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F₀ : E → ℝ} (hF₀ : ContDiff ℝ 3 F₀) {C₃ : ℝ} (_hC₃0 : 0 ≤ C₃)
    (hC₃ : ∀ z ∈ Metric.closedBall (0 : E) 3,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) z‖ ≤ C₃)
    {p₀ v : E} (hp₀ : ‖p₀‖ ≤ 1) (hv : ‖v‖ ≤ 2) :
    |F₀ (p₀ + v) - (F₀ p₀ + fderiv ℝ F₀ p₀ v +
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F₀) p₀ v v)| ≤ (C₃ / 6) * ‖v‖ ^ 3 := by
  let φ : ℝ → ℝ := fun s ↦ F₀ (p₀ + s • v)
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ p₀ + r • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p₀
  have hF_diff : ∀ z : E, DifferentiableAt ℝ F₀ z := fun z ↦
    (hF₀.contDiffAt (x := z)).differentiableAt (by norm_num)
  have hDF_diff : ∀ z : E, DifferentiableAt ℝ (fderiv ℝ F₀) z := fun z ↦
    ((hF₀.contDiffAt (x := z)).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hD2F_diff : ∀ z : E, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F₀)) z := fun z ↦
    (((hF₀.contDiffAt (x := z)).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : ∀ s : ℝ, deriv φ s = fderiv ℝ F₀ (p₀ + s • v) v := fun s ↦
    ((hF_diff (p₀ + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hd2 : ∀ s : ℝ, deriv (deriv φ) s = fderiv ℝ (fderiv ℝ F₀) (p₀ + s • v) v v := fun s ↦ by
    have hfun : deriv φ = fun r : ℝ ↦ fderiv ℝ F₀ (p₀ + r • v) v := funext hd1
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ F₀ (p₀ + r • v))
        (fderiv ℝ (fderiv ℝ F₀) (p₀ + s • v) v) s :=
      (hDF_diff (p₀ + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hd3 : ∀ s : ℝ, iteratedDeriv 3 φ s =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v v v := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (deriv φ) = fun r : ℝ ↦ fderiv ℝ (fderiv ℝ F₀) (p₀ + r • v) v v :=
      funext hd2
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (fderiv ℝ F₀) (p₀ + r • v))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v) s :=
      (hD2F_diff (p₀ + s • v)).hasFDerivAt.comp_hasDerivAt s (hline s)
    have h2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (fderiv ℝ F₀) (p₀ + r • v) v)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v v) s :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp_hasDerivAt s h1
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h2).deriv
  have hφ_cd : ContDiff ℝ 3 φ :=
    hF₀.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := φ) (n := 2) (M := C₃ * ‖v‖ ^ 3)
    (x₀ := 0) (x := 1) (fun t _ ↦ hφ_cd.contDiffAt) fun s hs ↦ by
      rw [uIoo_of_le zero_le_one] at hs
      rw [hd3 s]
      have hmem : p₀ + s • v ∈ Metric.closedBall (0 : E) 3 := by
        rw [mem_closedBall, dist_zero_right]
        calc ‖p₀ + s • v‖ ≤ ‖p₀‖ + ‖s • v‖ := norm_add_le _ _
          _ = ‖p₀‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 + 1 * 2 := add_le_add hp₀ (mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
              hv (norm_nonneg v) zero_le_one)
          _ = 3 := by norm_num
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v) v‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) (p₀ + s • v)‖ * ‖v‖) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)) (norm_nonneg v)
        _ ≤ ((C₃ * ‖v‖) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hC₃ _ hmem) (norm_nonneg v))
              (norm_nonneg v)) (norm_nonneg v)
        _ = C₃ * ‖v‖ ^ 3 := by ring
  rw [TauCeti.taylorWithinEval_univ_two] at hrem
  have hφ0 : φ 0 = F₀ p₀ := by simp [φ]
  have hφ1 : φ 1 = F₀ (p₀ + v) := by simp [φ]
  rw [hφ0, hφ1, hd1 0, hd2 0] at hrem
  simp only [zero_smul, add_zero, sub_zero, one_pow, mul_one, abs_one,
    Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul] at hrem
  norm_num at hrem; linarith

private lemma expand_first_and_second_fderiv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (τ : RotorSphere (d + 1)) :
    fderiv ℝ F (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
        ((τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))) +
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
        ((τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1))))
        ((τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))) =
      ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) *
        fderiv ℝ F (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (northPole d : EuclideanSpace ℝ (Fin (d + 1))) +
      (∑ j : Fin d, (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ *
        fderiv ℝ F (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (EuclideanSpace.single j.succ 1)) +
      (1 / 2 : ℝ) * (((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) ^ 2 *
        fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))) +
      (1 / 2 : ℝ) * (∑ j : Fin d, ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 - 1) *
        (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ *
        (fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (northPole d : EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace.single j.succ 1) +
         fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (EuclideanSpace.single j.succ 1) (northPole d : EuclideanSpace ℝ (Fin (d + 1))))) +
      (1 / 2 : ℝ) * (∑ j : Fin d, ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ) ^ 2 *
        fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (EuclideanSpace.single j.succ 1) (EuclideanSpace.single j.succ 1)) +
      (1 / 2 : ℝ) * (∑ j₁ : Fin d, ∑ j₂ ∈ Finset.univ.erase j₁,
        (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₁.succ *
        (τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₂.succ *
        fderiv ℝ (fderiv ℝ F) (northPole d : EuclideanSpace ℝ (Fin (d + 1)))
          (EuclideanSpace.single j₁.succ 1) (EuclideanSpace.single j₂.succ 1)) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let np : E := (northPole d : E)
  let v : E := (τ : E) - np
  have hv_sum : v = ∑ i : Fin (d + 1), v.ofLp i • EuclideanSpace.single i 1 := by
    ext i; simp [Pi.single_apply]
  have hv0 : v.ofLp 0 = (τ : E).ofLp 0 - 1 := by
    dsimp only [v, np]; rw [coe_northPole, WithLp.ofLp_sub]; simp
  have hvj : ∀ j : Fin d, v.ofLp j.succ = (τ : E).ofLp j.succ := fun j ↦ by
    dsimp only [v, np]; rw [coe_northPole, WithLp.ofLp_sub]; simp
  have he0_eq : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = np := rfl
  have hf1 : fderiv ℝ F np v =
      ((τ : E).ofLp 0 - 1) * fderiv ℝ F np np +
      ∑ j : Fin d, (τ : E).ofLp j.succ * fderiv ℝ F np (EuclideanSpace.single j.succ 1) := by
    conv_lhs => rw [hv_sum, map_sum]
    rw [Fin.sum_univ_succ]
    simp [hv0, hvj, he0_eq, smul_eq_mul]
  have hf2 : fderiv ℝ (fderiv ℝ F) np v v =
      ((τ : E).ofLp 0 - 1) ^ 2 * fderiv ℝ (fderiv ℝ F) np np np +
      (∑ j : Fin d, ((τ : E).ofLp 0 - 1) * (τ : E).ofLp j.succ *
        (fderiv ℝ (fderiv ℝ F) np np (EuclideanSpace.single j.succ 1) +
         fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j.succ 1) np)) +
      (∑ j : Fin d, ((τ : E).ofLp j.succ) ^ 2 *
        fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j.succ 1)
          (EuclideanSpace.single j.succ 1)) +
      (∑ j₁ : Fin d, ∑ j₂ ∈ Finset.univ.erase j₁,
        (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ *
        fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j₁.succ 1)
          (EuclideanSpace.single j₂.succ 1)) := by
    conv_lhs => rw [hv_sum, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, map_sum, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [hv0, hvj, he0_eq, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [← add_assoc (((τ : E).ofLp 0 - 1) * (((τ : E).ofLp 0 - 1) *
        fderiv ℝ (fderiv ℝ F) np np np) +
      ∑ x : Fin d, ((τ : E).ofLp 0 - 1) * ((τ : E).ofLp x.succ *
        fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single x.succ 1) np))]
    rw [add_assoc (((τ : E).ofLp 0 - 1) * (((τ : E).ofLp 0 - 1) *
        fderiv ℝ (fderiv ℝ F) np np np)), ← Finset.sum_add_distrib]
    have hswap_double :
        (∑ x : Fin d, ∑ x_1 : Fin d,
          (τ : E).ofLp x.succ * ((τ : E).ofLp x_1.succ *
            fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single x_1.succ 1)
              (EuclideanSpace.single x.succ 1))) =
        ∑ j₁ : Fin d, ∑ j₂ : Fin d,
          (τ : E).ofLp j₁.succ * ((τ : E).ofLp j₂.succ *
            fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j₁.succ 1)
              (EuclideanSpace.single j₂.succ 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    rw [hswap_double]
    have hdiag : (∑ j₁ : Fin d, ∑ j₂ : Fin d,
        (τ : E).ofLp j₁.succ * ((τ : E).ofLp j₂.succ *
          fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j₁.succ 1)
            (EuclideanSpace.single j₂.succ 1))) =
        (∑ j : Fin d, ((τ : E).ofLp j.succ) ^ 2 *
          fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j.succ 1)
            (EuclideanSpace.single j.succ 1)) +
        (∑ j₁ : Fin d, ∑ j₂ ∈ Finset.univ.erase j₁,
          (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ *
          fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single j₁.succ 1)
            (EuclideanSpace.single j₂.succ 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
    rw [hdiag, Finset.sum_add_distrib]
    have hs1 : (∑ x : Fin d, ((τ : E).ofLp 0 - 1) * ((τ : E).ofLp x.succ *
          fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single x.succ 1) np)) =
        ∑ x : Fin d, ((τ : E).ofLp 0 - 1) * (τ : E).ofLp x.succ *
          fderiv ℝ (fderiv ℝ F) np (EuclideanSpace.single x.succ 1) np :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : (∑ x : Fin d, (τ : E).ofLp x.succ * (((τ : E).ofLp 0 - 1) *
          fderiv ℝ (fderiv ℝ F) np np (EuclideanSpace.single x.succ 1))) =
        ∑ x : Fin d, ((τ : E).ofLp 0 - 1) * (τ : E).ofLp x.succ *
          fderiv ℝ (fderiv ℝ F) np np (EuclideanSpace.single x.succ 1) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2]; ring
  change fderiv ℝ F np v + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) np v v = _
  rw [hf1, hf2]; ring


/-- Uniform small-time generator convergence
$t^{-1}(U(t) Y - Y) \to \Delta_{\mathbb{S}^d} Y$ as $t \to 0^+$ for every spherical harmonic
$Y \in \mathcal{Y}_\ell(\mathbb{S}^d)$ with $d \ge 1$ (Section 2, lines 444–464). -/
theorem tendstoUniformly_sphericalHeatKernelOp_generator
    {d ℓ : ℕ} (hd : 1 ≤ d)
    {Y : C(RotorSphere (d + 1), ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    TendstoUniformly
      (fun t : ℝ ↦ fun σ : RotorSphere (d + 1) ↦
        t⁻¹ * (sphericalHeatKernelOp d t Y σ - Y σ))
      (fun σ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (Y : RotorSphere (d + 1) → ℝ) σ)
      (𝓝[>] 0) := by
  classical
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  obtain ⟨hPhom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let F₀ : E → ℝ := fun y ↦ MvPolynomial.eval y.ofLp P
  have hF₀_cd : ContDiff ℝ ∞ F₀ :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap P).contDiff
  have hF₀_3 : ContDiff ℝ 3 F₀ := hF₀_cd.of_le (by simp)
  have hD3_cont : Continuous (fun z : E ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) z‖) := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ F₀) := hF₀_3.fderiv_right (by norm_num)
    have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F₀)) := h1.fderiv_right (by norm_num)
    exact continuous_norm.comp ((h2.fderiv_right (m := 0) le_rfl).continuous)
  obtain ⟨C₃₀, hC₃₀⟩ := (ProperSpace.isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn
    hD3_cont.continuousOn
  let C₃ : ℝ := max C₃₀ 0
  have hC₃ : ∀ z ∈ Metric.closedBall (0 : E) 3,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F₀)) z‖ ≤ C₃ := fun z hz ↦
    ((le_abs_self _).trans (hC₃₀ z hz)).trans (le_max_left _ _)
  let M_Y : ℝ := ‖MvPolynomial.sphereEval P‖
  let μ := rotorSphereMeasure (d + 1)
  let e₀ := northPole d
  let j₀ : Fin d := ⟨0, hd⟩
  let a₁ (t : ℝ) : ℝ :=
    |heatKernelNormConst d t * t⁻¹ *
      ∫ τ : RotorSphere (d + 1),
        ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ)|
  let a₂ (t : ℝ) : ℝ :=
    heatKernelNormConst d t * t⁻¹ *
      ∫ τ : RotorSphere (d + 1),
        ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ
  let a₃ (t : ℝ) : ℝ :=
    |heatKernelNormConst d t * t⁻¹ *
      ∫ τ : RotorSphere (d + 1),
        ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2|
  let a₄ (t : ℝ) : ℝ :=
    heatKernelNormConst d t * t⁻¹ *
      ∫ τ : RotorSphere (d + 1),
        ‖(τ : E) - (e₀ : E)‖ ^ 3 * heatKernelUnnorm d t e₀ τ ∂μ
  have ha₁ : Tendsto a₁ (𝓝[>] 0) (𝓝 0) := by
    simpa [a₁, sub_neg_eq_add] using tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr
        (tendsto_heatKernelNormConst_mul_div_integral_coord0_sub_one d hd))
  have ha₂ : Tendsto a₂ (𝓝[>] 0) (𝓝 0) :=
    tendsto_heatKernelNormConst_mul_div_integral_coord0_sub_one_sq d hd
  have ha₃ : Tendsto a₃ (𝓝[>] 0) (𝓝 0) := by
    simpa [a₃] using tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr
        (tendsto_heatKernelNormConst_mul_div_integral_coord_succ_sq d hd j₀))
  have ha₄ : Tendsto a₄ (𝓝[>] 0) (𝓝 0) :=
    tendsto_heatKernelNormConst_mul_div_integral_norm_cube d hd
  let K₁ : ℝ := (ℓ : ℝ) * M_Y
  let K₂ : ℝ := (1 / 2 : ℝ) * ((ℓ : ℝ) * |(ℓ : ℝ) - 1| * M_Y)
  let K₃ : ℝ := (1 / 2 : ℝ) * ((ℓ : ℝ) * |(ℓ : ℝ) - 1| * M_Y)
  let K₄ : ℝ := C₃ / 6
  have herr : Tendsto (fun t : ℝ ↦ K₁ * a₁ t + K₂ * a₂ t + K₃ * a₃ t + K₄ * a₄ t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ha₁.const_mul K₁).add (ha₂.const_mul K₂)).add
      (ha₃.const_mul K₃)).add (ha₄.const_mul K₄)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp herr) ε hε] with
    t (ht : 0 < t) ht_err
  intro σ
  rw [Real.dist_eq, abs_sub_comm]
  let T := poleAlign d σ
  let F : E → ℝ := fun y ↦ F₀ (T y)
  have hF_cd : ContDiff ℝ 3 F := hF₀_3.comp T.contDiff
  have hF_hom : ∀ (r : ℝ) (y : E), F (r • y) = r ^ ℓ * F y := fun r y ↦ by
    dsimp only [F, F₀]; rw [map_smul]
    change MvPolynomial.eval (r • fun i ↦ (T y).ofLp i) P = _
    simpa [smul_eq_mul] using MvPolynomial.IsHomogeneous.eval_smul hPhom r
      (fun i ↦ (T y).ofLp i)
  have hF₀_lap : Δ F₀ (σ : E) = 0 := by
    have heig1 := MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hP σ
    have heig2 := TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous
      (n := d) (F := F₀) (p := σ) (ℓ := ℓ) ((hF₀_cd.of_le (by simp)).contDiffAt)
      (fun r _ ↦ by
        change MvPolynomial.eval (r • fun i ↦ (σ : E).ofLp i) P = _
        simpa [F₀, smul_eq_mul] using MvPolynomial.IsHomogeneous.eval_smul hPhom r
          (fun i ↦ (σ : E).ofLp i))
    have hcomp_eq : F₀ ∘ Subtype.val =
        (MvPolynomial.sphereEval P : RotorSphere (d + 1) → ℝ) :=
      funext fun q ↦ (MvPolynomial.sphereEval_apply P q).symm
    rw [hcomp_eq, heig1, MvPolynomial.sphereEval_apply] at heig2
    linarith
  have hF_lap : Δ F (e₀ : E) = 0 := by
    have hcomp : Δ (F₀ ∘ T) (e₀ : E) = Δ F₀ (T (e₀ : E)) :=
      congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right T F₀) (e₀ : E)
    change Δ (F₀ ∘ T) (e₀ : E) = 0
    rw [hcomp, poleAlign_northPole d σ, hF₀_lap]
  have hF_e₀ : F (e₀ : E) = MvPolynomial.sphereEval P σ := by
    dsimp only [F, F₀]
    rw [poleAlign_northPole d σ]
    exact (MvPolynomial.sphereEval_apply P σ).symm
  have hσ_bound : |MvPolynomial.sphereEval P σ| ≤ M_Y :=
    (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm _ σ)
  have hF_eu1 : fderiv ℝ F (e₀ : E) (e₀ : E) = (ℓ : ℝ) * MvPolynomial.sphereEval P σ := by
    rw [TauCeti.fderiv_apply_self_of_homogeneous
      ((hF_cd.contDiffAt (x := (e₀ : E))).differentiableAt (by norm_num))
      (fun r _ ↦ hF_hom r (e₀ : E)), hF_e₀]
  have hF_eu2 : fderiv ℝ (fderiv ℝ F) (e₀ : E) (e₀ : E) (e₀ : E) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ := by
    rw [TauCeti.fderiv_fderiv_apply_self_of_homogeneous
      ((hF_cd.of_le (by norm_num)).contDiffAt (x := (e₀ : E)))
      (fun r _ ↦ hF_hom r (e₀ : E)), hF_e₀]
  have hF_diag_sum :
      (∑ j : Fin d, fderiv ℝ (fderiv ℝ F) (e₀ : E)
        (EuclideanSpace.single j.succ 1) (EuclideanSpace.single j.succ 1)) =
      -((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ := by
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (e₀ : E) :=
      (((hF_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := (e₀ : E))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have htr := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) hDF_diff
    have hterm : ∀ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ fderiv ℝ F y (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i)) (e₀ : E)
          (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i) =
        fderiv ℝ (fderiv ℝ F) (e₀ : E) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
      intro i
      have hb : EuclideanSpace.basisFun (Fin (d + 1)) ℝ i = EuclideanSpace.single i 1 := by
        ext k
        simp [EuclideanSpace.basisFun_apply, eq_comm]
      rw [hb]
      have hdf_i : HasFDerivAt
          (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ F)
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
            (fderiv ℝ (fderiv ℝ F) (e₀ : E))) (e₀ : E) :=
        HasFDerivAt.comp (e₀ : E)
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt
          hDF_diff.hasFDerivAt
      change (fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘
        fderiv ℝ F) (e₀ : E)) (EuclideanSpace.single i 1) = _
      rw [hdf_i.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hsum_eq : ∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ fderiv ℝ F y (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i)) (e₀ : E)
          (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i) =
        ∑ i : Fin (d + 1),
        fderiv ℝ (fderiv ℝ F) (e₀ : E) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_eq, Fin.sum_univ_succ] at htr
    have h0_eq : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = (e₀ : E) := by
      ext i; dsimp only [e₀]; rw [coe_northPole]
    rw [h0_eq, hF_lap, hF_eu2] at htr
    linarith
  let φ_T : RotorSphere (d + 1) → RotorSphere (d + 1) :=
    Subtype.map T (fun x hx ↦ by simpa using hx)
  have hmap_T : μ.map φ_T = μ := by
    dsimp only [μ]; rw [rotorSphereMeasure_def]; exact T.map_uniformSphereMeasure
  have hop_eq : t⁻¹ * (sphericalHeatKernelOp d t (MvPolynomial.sphereEval P) σ -
      MvPolynomial.sphereEval P σ) =
      heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1),
          (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ := by
    have hconst : heatKernelNormConst d t *
        ∫ σ', heatKernelUnnorm d t σ σ' * MvPolynomial.sphereEval P σ ∂μ =
        MvPolynomial.sphereEval P σ := by
      rw [integral_mul_const, ← mul_assoc, heatKernelNormConst_mul_integral_eq_one d ht σ, one_mul]
    have hint1 : Integrable (fun σ' ↦ heatKernelUnnorm d t σ σ' *
        MvPolynomial.sphereEval P σ') μ :=
      integrable_heatKernelUnnorm_mul d ht σ
        ((ContinuousMap.memLp μ ℝ (p := 1) _).integrable le_rfl)
    have hint2 : Integrable (fun σ' ↦ heatKernelUnnorm d t σ σ' *
        MvPolynomial.sphereEval P σ) μ :=
      (integrable_heatKernelUnnorm d t σ).mul_const _
    have hdiff : sphericalHeatKernelOp d t (MvPolynomial.sphereEval P) σ -
        MvPolynomial.sphereEval P σ =
        heatKernelNormConst d t *
          ∫ σ', heatKernelUnnorm d t σ σ' *
            (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ) ∂μ := by
      rw [sphericalHeatKernelOp_of_pos d ht]
      conv_lhs => rhs; rw [← hconst]
      rw [← mul_sub, ← integral_sub hint1 hint2]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
      dsimp only; ring
    have hcont : Continuous (fun σ' : RotorSphere (d + 1) ↦
        heatKernelUnnorm d t σ σ' *
          (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ)) := by
      simp only [heatKernelUnnorm_def]; fun_prop
    have hsub_int : ∫ σ', heatKernelUnnorm d t σ σ' *
        (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ) ∂μ =
        ∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ := by
      calc ∫ σ', heatKernelUnnorm d t σ σ' *
            (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ) ∂μ
          = ∫ σ', heatKernelUnnorm d t σ σ' *
              (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ) ∂μ.map φ_T :=
            congrArg (fun ν : Measure (RotorSphere (d + 1)) ↦
              ∫ σ', heatKernelUnnorm d t σ σ' *
                (MvPolynomial.sphereEval P σ' - MvPolynomial.sphereEval P σ) ∂ν) hmap_T.symm
        _ = ∫ τ, heatKernelUnnorm d t σ (φ_T τ) *
              (MvPolynomial.sphereEval P (φ_T τ) - MvPolynomial.sphereEval P σ) ∂μ :=
            integral_map (T.continuous.measurable.subtype_map _).aemeasurable
              hcont.aestronglyMeasurable
        _ = ∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
            have h1 : heatKernelUnnorm d t σ (φ_T τ) = heatKernelUnnorm d t e₀ τ := by
              rw [heatKernelUnnorm_def, heatKernelUnnorm_def]
              congr 3
              have hcoe : (φ_T τ : E) = T (τ : E) := rfl
              have hσ_eq : (σ : E) = T (e₀ : E) := (poleAlign_northPole d σ).symm
              rw [hcoe, hσ_eq, ← map_sub, LinearIsometryEquiv.norm_map]
            have h2 : MvPolynomial.sphereEval P (φ_T τ) - MvPolynomial.sphereEval P σ =
                F (τ : E) - F (e₀ : E) := by
              have hcoe : (φ_T τ : E) = T (τ : E) := rfl
              have hσ_eq : (σ : E) = T (e₀ : E) := (poleAlign_northPole d σ).symm
              simp only [MvPolynomial.sphereEval_apply, hcoe, hσ_eq]
              rfl
            change heatKernelUnnorm d t σ (φ_T τ) *
              (MvPolynomial.sphereEval P (φ_T τ) - MvPolynomial.sphereEval P σ) =
              (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ
            rw [h1, h2, mul_comm]
    rw [hdiff, hsub_int]; ring
  let Q (τ : RotorSphere (d + 1)) : ℝ :=
    fderiv ℝ F (e₀ : E) ((τ : E) - (e₀ : E)) +
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E) ((τ : E) - (e₀ : E)) ((τ : E) - (e₀ : E))
  have hQ_int :
      heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1), Q τ * heatKernelUnnorm d t e₀ τ ∂μ =
      ((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ) +
      ((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ) +
      ((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ) := by
    have hQ_exp : (fun τ : RotorSphere (d + 1) ↦ Q τ * heatKernelUnnorm d t e₀ τ) =
        fun τ : RotorSphere (d + 1) ↦
          (((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ) *
            fderiv ℝ F (e₀ : E) (e₀ : E) +
          (∑ j : Fin d, ((τ : E).ofLp j.succ * heatKernelUnnorm d t e₀ τ) *
            fderiv ℝ F (e₀ : E) (EuclideanSpace.single j.succ 1)) +
          (((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ) *
            ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E) (e₀ : E) (e₀ : E)) +
          (∑ j : Fin d, (((τ : E).ofLp 0 - 1) * (τ : E).ofLp j.succ *
            heatKernelUnnorm d t e₀ τ) * ((1 / 2 : ℝ) *
              (fderiv ℝ (fderiv ℝ F) (e₀ : E) (e₀ : E) (EuclideanSpace.single j.succ 1) +
               fderiv ℝ (fderiv ℝ F) (e₀ : E) (EuclideanSpace.single j.succ 1) (e₀ : E)))) +
          (∑ j : Fin d, (((τ : E).ofLp j.succ) ^ 2 * heatKernelUnnorm d t e₀ τ) *
            ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E)
              (EuclideanSpace.single j.succ 1) (EuclideanSpace.single j.succ 1))) +
          (∑ j₁ : Fin d, ∑ j₂ ∈ Finset.univ.erase j₁,
            ((τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ * heatKernelUnnorm d t e₀ τ) *
              ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E)
                (EuclideanSpace.single j₁.succ 1) (EuclideanSpace.single j₂.succ 1))) := by
      ext τ
      dsimp only [Q, e₀]
      rw [expand_first_and_second_fderiv F τ]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring)
          (Finset.sum_congr rfl fun j _ ↦ by ring)) (by ring))
        (Finset.sum_congr rfl fun j _ ↦ by ring))
        (Finset.sum_congr rfl fun j _ ↦ by ring))
        (Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring)
    have h_odd1 : ∀ j : Fin d,
        ∫ τ, (τ : E).ofLp j.succ * heatKernelUnnorm d t e₀ τ ∂μ = 0 := fun j ↦
      integral_odd_coordReflect_heatKernelUnnorm d t j (by fun_prop) fun τ ↦ by
        simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coordReflectLIE]
    have h_odd2 : ∀ j : Fin d,
        ∫ τ, ((τ : E).ofLp 0 - 1) * (τ : E).ofLp j.succ * heatKernelUnnorm d t e₀ τ ∂μ = 0 :=
      fun j ↦ integral_odd_coordReflect_heatKernelUnnorm d t j (by fun_prop) fun τ ↦ by
        have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coordReflectLIE, hne]
    have h_odd3 : ∀ (j₁ : Fin d) (j₂ : Fin d), j₂ ≠ j₁ →
        ∫ τ, (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ * heatKernelUnnorm d t e₀ τ ∂μ = 0 :=
      fun j₁ j₂ hne ↦ integral_odd_coordReflect_heatKernelUnnorm d t j₁ (by fun_prop) fun τ ↦ by
        have hne' : j₂.succ ≠ j₁.succ := fun h ↦ hne (Fin.succ_injective _ h)
        simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply, coordReflectLIE, hne']
    rw [hQ_exp, integral_add, integral_add, integral_add, integral_add, integral_add]
    · rw [integral_mul_const, integral_mul_const,
        integral_finsetSum Finset.univ fun j _ ↦
          (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _,
        integral_finsetSum Finset.univ fun j _ ↦
          (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _,
        integral_finsetSum Finset.univ fun j _ ↦
          (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _,
        integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum _ fun j₂ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _]
      have h_int_inner : ∀ j₁ : Fin d,
          ∫ τ : RotorSphere (d + 1),
            (∑ j₂ ∈ Finset.univ.erase j₁,
              (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ * heatKernelUnnorm d t e₀ τ *
                ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E)
                  (EuclideanSpace.single j₁.succ 1) (EuclideanSpace.single j₂.succ 1))) ∂μ =
          ∑ j₂ ∈ Finset.univ.erase j₁,
            ∫ τ : RotorSphere (d + 1),
              (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ * heatKernelUnnorm d t e₀ τ *
                ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (e₀ : E)
                  (EuclideanSpace.single j₁.succ 1) (EuclideanSpace.single j₂.succ 1)) ∂μ :=
        fun j₁ ↦ integral_finsetSum _ fun j₂ _ ↦
          (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _
      dsimp only [e₀, μ] at h_int_inner h_odd1 h_odd2 h_odd3 ⊢
      simp_rw [h_int_inner]
      simp only [integral_mul_const, h_odd1, h_odd2, zero_mul, Finset.sum_const_zero, add_zero]
      have h_off : (∑ j₁ : Fin d, ∑ j₂ ∈ Finset.univ.erase j₁,
          (∫ τ : RotorSphere (d + 1),
            (τ : E).ofLp j₁.succ * (τ : E).ofLp j₂.succ *
              heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) *
            ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (northPole d : E)
              (EuclideanSpace.single j₁.succ 1) (EuclideanSpace.single j₂.succ 1))) = 0 := by
        refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
        rw [h_odd3 j₁ j₂ (Finset.mem_erase.mp hj₂).1, zero_mul]
      rw [h_off, add_zero]
      have hsq_sum :
          (∑ j : Fin d,
            (∫ τ : RotorSphere (d + 1),
              ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.succ) ^ 2 *
                heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) *
            ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (northPole d : E)
              (EuclideanSpace.single j.succ 1) (EuclideanSpace.single j.succ 1))) =
          ∑ j : Fin d,
            (∫ τ : RotorSphere (d + 1),
              ((τ : EuclideanSpace ℝ (Fin (d + 1))).ofLp j₀.succ) ^ 2 *
                heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1)) *
            ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (northPole d : E)
              (EuclideanSpace.single j.succ 1) (EuclideanSpace.single j.succ 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [integral_coord_succ_sq_eq d t j j₀]
      rw [hsq_sum, ← Finset.mul_sum, ← Finset.mul_sum, hF_diag_sum, hF_eu1, hF_eu2]
      ring
    all_goals
      first
      | exact (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _
      | exact integrable_finsetSum _ fun _ _ ↦
          (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _
      | exact integrable_finsetSum _ fun _ _ ↦
          integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _
      | exact ((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)
      | exact (((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          ((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)
      | exact ((((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          ((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)
      | exact (((((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          ((integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)).add
          (integrable_finsetSum _ fun _ _ ↦
            (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop)).mul_const _)
  have hrem_bound :
      |heatKernelNormConst d t * t⁻¹ *
        ∫ τ : RotorSphere (d + 1), (F (τ : E) - F (e₀ : E) - Q τ) *
          heatKernelUnnorm d t e₀ τ ∂μ| ≤ K₄ * a₄ t := by
    have hc_pos : 0 < heatKernelNormConst d t * t⁻¹ :=
      mul_pos (heatKernelNormConst_pos d t) (inv_pos.mpr ht)
    rw [abs_mul, abs_of_pos hc_pos]
    have hmono : |∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ| ≤
        K₄ * ∫ τ, ‖(τ : E) - (e₀ : E)‖ ^ 3 * heatKernelUnnorm d t e₀ τ ∂μ := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono
          (integrable_sphere_mul_heatKernelUnnorm d t (by dsimp only [Q]; fun_prop)).abs
          ((integrable_sphere_mul_heatKernelUnnorm d t
            (g := fun τ : RotorSphere (d + 1) ↦ ‖(τ : E) - (e₀ : E)‖ ^ 3) (by fun_prop)).const_mul
            K₄)
          fun τ ↦ ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (heatKernelUnnorm_nonneg d t e₀ τ)]
      have htv : F (τ : E) = F₀ (T (e₀ : E) + T ((τ : E) - (e₀ : E))) := by
        dsimp only [F]; rw [← map_add, add_sub_cancel]
      have hf1_eq : fderiv ℝ F (e₀ : E) ((τ : E) - (e₀ : E)) =
          fderiv ℝ F₀ (T (e₀ : E)) (T ((τ : E) - (e₀ : E))) :=
        fderiv_comp_lie_apply (hF₀_cd.differentiable (by simp)) T (e₀ : E) ((τ : E) - (e₀ : E))
      have hf2_eq : fderiv ℝ (fderiv ℝ F) (e₀ : E) ((τ : E) - (e₀ : E)) ((τ : E) - (e₀ : E)) =
          fderiv ℝ (fderiv ℝ F₀) (T (e₀ : E)) (T ((τ : E) - (e₀ : E))) (T ((τ : E) - (e₀ : E))) :=
        fderiv2_comp_lie_apply (hF₀_cd.of_le (by simp)) T (e₀ : E) ((τ : E) - (e₀ : E))
      have htb := taylor_second_order_bound_smooth hF₀_3 (by positivity) hC₃
        (p₀ := T (e₀ : E)) (v := T ((τ : E) - (e₀ : E)))
        (by rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere e₀])
        (by
          rw [LinearIsometryEquiv.norm_map]
          calc ‖(τ : E) - (e₀ : E)‖ ≤ ‖(τ : E)‖ + ‖(e₀ : E)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_eq_of_mem_sphere τ, norm_eq_of_mem_sphere e₀]; norm_num)
      rw [LinearIsometryEquiv.norm_map] at htb
      dsimp only [Q]
      rw [htv, hf1_eq, hf2_eq]
      dsimp only [F, K₄]
      rw [sub_sub, ← add_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right htb (heatKernelUnnorm_nonneg d t e₀ τ)
    calc heatKernelNormConst d t * t⁻¹ *
          |∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ|
        ≤ heatKernelNormConst d t * t⁻¹ *
            (K₄ * ∫ τ, ‖(τ : E) - (e₀ : E)‖ ^ 3 * heatKernelUnnorm d t e₀ τ ∂μ) :=
          mul_le_mul_of_nonneg_left hmono hc_pos.le
      _ = K₄ * a₄ t := by dsimp only [a₄]; ring
  rw [hop_eq, MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hP σ]
  have hdecomp :
      heatKernelNormConst d t * t⁻¹ *
        ∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ -
      (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P σ) =
      (heatKernelNormConst d t * t⁻¹ *
        ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ) +
      ((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ)) +
      ((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ) +
      ((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2) := by
    have hsub_int :
        (∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ) -
        (∫ τ, Q τ * heatKernelUnnorm d t e₀ τ ∂μ) =
        ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ := by
      rw [← integral_sub (integrable_sphere_mul_heatKernelUnnorm d t (by fun_prop))
        (integrable_sphere_mul_heatKernelUnnorm d t (by dsimp only [Q]; fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      dsimp only; ring
    have hsplit_F :
        heatKernelNormConst d t * t⁻¹ *
          ∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ =
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ) +
        (heatKernelNormConst d t * t⁻¹ *
          ∫ τ, Q τ * heatKernelUnnorm d t e₀ τ ∂μ) := by
      rw [← mul_add, ← hsub_int, sub_add_cancel]
    rw [hsplit_F, hQ_int]; ring
  have hb1 : |((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
      (heatKernelNormConst d t * t⁻¹ *
        ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ))| ≤ K₁ * a₁ t := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ_bound (Nat.cast_nonneg ℓ)) (abs_nonneg _)
  have hb2 : |((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
      (heatKernelNormConst d t * t⁻¹ *
        ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ)| ≤ K₂ * a₂ t := by
    have ha2_nn : 0 ≤ a₂ t := mul_nonneg
      (mul_nonneg (heatKernelNormConst_pos d t).le (inv_nonneg.mpr ht.le))
      (integral_nonneg fun τ ↦ mul_nonneg (sq_nonneg _) (heatKernelUnnorm_nonneg d t _ _))
    rw [abs_mul, abs_of_nonneg ha2_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
    refine mul_le_mul_of_nonneg_right ?_ ha2_nn
    dsimp only [K₂]; gcongr
  have hb3 : |((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
      (heatKernelNormConst d t * t⁻¹ *
        ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2)| ≤ K₃ * a₃ t := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_mul, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp only [K₃]; gcongr
  have htri : |heatKernelNormConst d t * t⁻¹ *
      ∫ τ, (F (τ : E) - F (e₀ : E)) * heatKernelUnnorm d t e₀ τ ∂μ -
    (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P σ)| ≤
      K₁ * a₁ t + K₂ * a₂ t + K₃ * a₃ t + K₄ * a₄ t := by
    rw [hdecomp]
    calc _ ≤ |(heatKernelNormConst d t * t⁻¹ *
              ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ) +
            ((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ)) +
            ((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ)| +
            |((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2)| :=
          abs_add_le _ _
      _ ≤ |(heatKernelNormConst d t * t⁻¹ *
              ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ) +
            ((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ))| +
            |((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ)| +
            |((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |heatKernelNormConst d t * t⁻¹ *
              ∫ τ, (F (τ : E) - F (e₀ : E) - Q τ) * heatKernelUnnorm d t e₀ τ ∂μ| +
            |((ℓ : ℝ) * MvPolynomial.sphereEval P σ) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) * heatKernelUnnorm d t e₀ τ ∂μ + (d : ℝ))| +
            |((1 / 2 : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp 0 - 1) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ)| +
            |((1 / 2 : ℝ) * (-((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * MvPolynomial.sphereEval P σ)) *
              (heatKernelNormConst d t * t⁻¹ *
                ∫ τ, ((τ : E).ofLp j₀.succ) ^ 2 * heatKernelUnnorm d t e₀ τ ∂μ - 2)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ K₄ * a₄ t + K₁ * a₁ t + K₂ * a₂ t + K₃ * a₃ t := by linarith [hrem_bound, hb1, hb2, hb3]
      _ = K₁ * a₁ t + K₂ * a₂ t + K₃ * a₃ t + K₄ * a₄ t := by ring
  rw [Real.dist_eq, sub_zero] at ht_err
  rw [abs_of_nonneg (le_trans (abs_nonneg _) htri)] at ht_err
  exact htri.trans_lt ht_err

/-- $L^2$ small-time generator convergence
$h^{-1}(U(h) Y - Y) \to \Delta_{\mathbb{S}^d} Y$ as $h \to 0^+$ for every spherical harmonic
$Y \in \mathcal{Y}_\ell(\mathbb{S}^d)$ with $d \ge 1$ (Section 2, lines 444–464). -/
theorem tendsto_sphericalHeatKernelCLM_generator_of_mem_sphericalHarmonicSubmodule
    {d ℓ : ℕ} (hd : 1 ≤ d)
    {Y : C(RotorSphere (d + 1), ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    Tendsto
      (fun h : ℝ ↦ h⁻¹ •
        (sphericalHeatKernelCLM d h.toNNReal
          (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y) -
         ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y))
      (𝓝[>] 0)
      (𝓝 (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ
        ⟨fun σ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (Y : RotorSphere (d + 1) → ℝ) σ,
          by simp_rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY]
             fun_prop⟩)) := by
  let μ := rotorSphereMeasure (d + 1)
  let L : C(RotorSphere (d + 1), ℝ) :=
    ⟨fun σ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d) (Y : RotorSphere (d + 1) → ℝ) σ,
      by simp_rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY]; fun_prop⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_sphericalHeatKernelOp_generator hd hY))
      (ε / 2) (half_pos hε)] with h (hh : 0 < h) hunif
  rw [dist_eq_norm]
  have hh_nn : (0 : ℝ) < (h.toNNReal : ℝ) := by rwa [Real.coe_toNNReal h hh.le]
  let UhY : C(RotorSphere (d + 1), ℝ) :=
    ⟨sphericalHeatKernelOp d (h.toNNReal : ℝ) Y,
      continuous_sphericalHeatKernelOp_of_integrable d hh_nn
        ((ContinuousMap.memLp μ ℝ (p := 1) Y).integrable le_rfl)⟩
  let D_h : C(RotorSphere (d + 1), ℝ) := h⁻¹ • (UhY - Y) - L
  have heq_Lp : h⁻¹ • (sphericalHeatKernelCLM d h.toNNReal (ContinuousMap.toLp 2 μ ℝ Y) -
      ContinuousMap.toLp 2 μ ℝ Y) - ContinuousMap.toLp 2 μ ℝ L =
      ContinuousMap.toLp 2 μ ℝ D_h := by
    rw [sphericalHeatKernelCLM_toLp_of_pos d hh_nn Y]
    change h⁻¹ • (ContinuousMap.toLp 2 μ ℝ UhY - ContinuousMap.toLp 2 μ ℝ Y) -
      ContinuousMap.toLp 2 μ ℝ L = ContinuousMap.toLp 2 μ ℝ (h⁻¹ • (UhY - Y) - L)
    rw [← map_sub, ← map_smul, ← map_sub]
  rw [heq_Lp]
  have hDh_le : ∀ σ : RotorSphere (d + 1), ‖D_h σ‖ ≤ ε / 2 := fun σ ↦ by
    have hσ := hunif σ
    rw [Real.dist_eq, abs_sub_comm] at hσ
    dsimp only [D_h, UhY, L, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul]
    rw [Real.coe_toNNReal h hh.le, Real.norm_eq_abs]
    exact hσ.le
  have hLp_le : ‖ContinuousMap.toLp 2 μ ℝ D_h‖ ≤ ε / 2 := by
    have hsq : ‖ContinuousMap.toLp 2 μ ℝ D_h‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ σ, inner ℝ ((ContinuousMap.toLp 2 μ ℝ D_h : RotorSphere (d + 1) → ℝ) σ)
              ((ContinuousMap.toLp 2 μ ℝ D_h : RotorSphere (d + 1) → ℝ) σ) ∂μ
          = ∫ σ, D_h σ ^ 2 ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards
                [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) D_h] with σ hσ
              rw [hσ, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
        _ ≤ ∫ _σ : RotorSphere (d + 1), (ε / 2) ^ 2 ∂μ := by
              refine integral_mono
                ((ContinuousMap.memLp μ ℝ (p := 2) D_h).integrable_sq)
                (integrable_const _) fun σ ↦ ?_
              have h1 := hDh_le σ
              rw [Real.norm_eq_abs] at h1
              calc D_h σ ^ 2 = |D_h σ| ^ 2 := (sq_abs _).symm
                _ ≤ (ε / 2) ^ 2 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr h1
        _ = (ε / 2) ^ 2 := by simp [integral_const]
    nlinarith [norm_nonneg (ContinuousMap.toLp 2 μ ℝ D_h), half_pos hε]
  linarith

end Papers.arxiv_2209_11850
end
