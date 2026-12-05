module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.L1
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.StochasticOrder
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Statistical, Stochastic-Process, and Geometric Connections for Noncentral Distributions

This module formalizes Section 4 of Ludwig Baringhaus and Rudolf Grübel, *Mixture representations
of noncentral distributions* (`arXiv:2206.10236v1`, lines 684–835):

1. **Section 4.1 (`\label{subsec:stat}`, `\label{eq:chigen_dof}`)** — Multi-degree noncentral
   chi-squared sum-of-squares law and Poisson mixture representation for `1 ≤ k`, together with
   the multivariate normal test statistic `‖X‖²`, its rejection probability in terms of
   `noncentralChiSquaredMeasure d (‖a‖₊ ^ 2)`, and orthogonal invariance under
   `EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`.
2. **Section 4.2 (`\label{subsec:stochproc}`)** — The two-state generalized second Ray–Knight
   distributional identity linking `(1 / 2) * Y ^ 2 + ∑ j ∈ Finset.range N, E j` and
   `(1 / 2) * (Y + √(2 * η)) ^ 2`.
3. **Section 4.3 (`\label{subsec:geo}`, `\label{eq:clconv1}`, `\label{eq:clconv2}`)** — `L¹`
   density embeddings of central, noncentral, and uniform distributions; closed-convex-hull
   inclusions for degree `1` (`eq:clconv1`) and degree `k` (`eq:clconv2`); equality of the closed
   convex hulls of noncentral and central chi-squared densities for `eq:clconv2`; the
   Radon–Nikodym ratio `dχ²_{2k+1} / dχ²_1` and its double-factorial constant; completeness of
   `{dχ²_{2k+1} / dχ²_1 | k : ℕ}` in `L²(χ²_1)` via `Polynomial.laguerreHilbertBasis` (with
   parameter `α = r - 1 = -1 / 2`), alongside an explicit counterexample showing non-orthogonality
   when `α = 1 / 2`; and non-membership of every `uniformMeasure 0 θ` density (`0 < θ`) in the
   closed convex hull of odd-degree central chi-squared `L¹` densities.

## Main declarations

* `Papers.«arxiv-2206.10236».hasLaw_sum_sq_add_noncentralChiSquared`,
  `Papers.«arxiv-2206.10236».noncentralChiSquaredMeasure_eq_poisson_mixture`,
  `Papers.«arxiv-2206.10236».hasLaw_norm_sq_multivariateGaussian_one`,
  `Papers.«arxiv-2206.10236».rejectionProb_norm_sq_multivariateGaussian_one`,
  `Papers.«arxiv-2206.10236».norm_sq_linearIsometryEquiv`: Section 4.1 statistical
  laws, rejection probability, and orthogonal invariance.
* `Papers.«arxiv-2206.10236».identDistrib_twoState_rayKnight`: Section 4.2 two-state
  Ray–Knight distributional identity.
* `Papers.«arxiv-2206.10236».chiSquaredDensityL1`,
  `Papers.«arxiv-2206.10236».noncentralChiSquaredDensityL1`,
  `Papers.«arxiv-2206.10236».uniformDensityL1`: canonical `L¹(volume)` density elements.
* `Papers.«arxiv-2206.10236».noncentralChiSquaredDensityL1_mem_closure_convexHull_odd`,
  `Papers.«arxiv-2206.10236».noncentralChiSquaredDensityL1_mem_closure_convexHull`,
  `Papers.«arxiv-2206.10236».closure_convexHull_noncentralChiSquaredDensityL1_eq`:
  closed-convex-hull inclusions and equality in `L¹(volume)`.
* `Papers.«arxiv-2206.10236».chiSquaredPDFReal_odd_div_one`,
  `Papers.«arxiv-2206.10236».oddChiSquaredConst`,
  `Papers.«arxiv-2206.10236».oddChiSquaredConst_eq_inv_doubleFactorial`,
  `Papers.«arxiv-2206.10236».oddChiSquaredRatioLp`,
  `Papers.«arxiv-2206.10236».topologicalClosure_span_oddChiSquaredRatio_eq_top`,
  `Papers.«arxiv-2206.10236».integral_genLaguerre_half_zero_mul_one_chiSquared_ne_zero`:
  Radon–Nikodym density ratio, `L²(χ²_1)` completeness via Laguerre Hilbert basis (`α = -1 / 2`),
  and the `α = 1 / 2` non-orthogonality counterexample.
* `Papers.«arxiv-2206.10236».uniformDensityL1_not_mem_closure_convexHull_odd`:
  non-membership of uniform densities on `[0, θ]` (`0 < θ`) in the closed convex hull of odd
  central chi-squared densities.

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`, Section 4, lines 684–835):
  - Section 4.1 (`\label{subsec:stat}`, `\label{eq:chigen_dof}`):
    `hasLaw_sum_sq_add_noncentralChiSquared`, `noncentralChiSquaredMeasure_eq_poisson_mixture`,
    `hasLaw_norm_sq_multivariateGaussian_one`, `rejectionProb_norm_sq_multivariateGaussian_one`,
    `norm_sq_linearIsometryEquiv`.
  - Section 4.2 (`\label{subsec:stochproc}`, `\label{eq:RK}`): `identDistrib_twoState_rayKnight`.
  - Section 4.3 (`\label{subsec:geo}`, `\label{eq:clconv1}`, `\label{eq:clconv2}`):
    `chiSquaredDensityL1`, `noncentralChiSquaredDensityL1`, `uniformDensityL1`,
    `noncentralChiSquaredDensityL1_mem_closure_convexHull_odd`,
    `noncentralChiSquaredDensityL1_mem_closure_convexHull`,
    `closure_convexHull_noncentralChiSquaredDensityL1_eq`,
    `chiSquaredPDFReal_odd_div_one`, `oddChiSquaredConst_eq_inv_doubleFactorial`,
    `topologicalClosure_span_oddChiSquaredRatio_eq_top`,
    `integral_genLaguerre_half_zero_mul_one_chiSquared_ne_zero`,
    `uniformDensityL1_not_mem_closure_convexHull_odd`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Nat Topology RealInnerProductSpace

/-! ### Section 4.1: Multi-degree noncentral chi-squared and invariant test power -/

/-- The sum of squares `∑ i, (X i ω + μ i) ^ 2` of `k` independent standard normal variables
shifted by `μ : Fin k → ℝ` has law `noncentralChiSquaredMeasure k (∑ i, ‖μ i‖₊ ^ 2)`
(`arXiv:2206.10236v1`, lines 690–693, valid for all `k : ℕ`). -/
theorem hasLaw_sum_sq_add_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Fin k → Ω → ℝ} (μ : Fin k → ℝ)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ∑ i, (X i ω + μ i) ^ 2)
      (noncentralChiSquaredMeasure (k : ℝ) (∑ i, ‖μ i‖₊ ^ 2)) P := by
  have hshift_indep : iIndepFun (fun i ω ↦ X i ω + μ i) P :=
    hindep.comp (fun i x ↦ x + μ i) fun _ ↦ by fun_prop
  have hshift_law : ∀ i, HasLaw (fun ω ↦ X i ω + μ i) (gaussianReal (μ i) 1) P := by
    intro i
    have hmap : (gaussianReal 0 1).map (fun x ↦ x + μ i) = gaussianReal (μ i) 1 := by
      have h := gaussianReal_map_const_add_const_mul 0 1 (μ i) 1
      simp only [one_mul, mul_zero, add_zero, NNReal.mk_one, one_pow] at h
      simpa only [add_comm (μ i)] using h
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp (hX i)
  simpa only [Fintype.card_fin] using
    hshift_indep.hasLaw_sum_sq_gaussianReal_noncentral hshift_law

/-- Multi-degree Poisson mixture representation (`\label{eq:chigen_dof}`): for any `k : ℕ` and
`δ : ℝ`, `noncentralChiSquaredMeasure k (‖δ‖₊ ^ 2)` equals the Poisson-weighted sum
`e^{-δ²/2} ∑_{n=0}^∞ (δ^{2n} / (2^n n!)) χ²_{2n+k}`. -/
theorem noncentralChiSquaredMeasure_eq_poisson_mixture (k : ℕ) (δ : ℝ) :
    noncentralChiSquaredMeasure (k : ℝ) (‖δ‖₊ ^ 2) = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-δ ^ 2 / 2) * (δ ^ (2 * n) / (2 ^ n * (Nat.factorial n : ℝ)))) •
        chiSquaredMeasure (2 * n + k) := by
  rw [noncentralChiSquaredMeasure_eq_sum (Nat.cast_nonneg k)]
  congr 1
  funext n
  have hl : ((‖δ‖₊ ^ 2 / 2 : ℝ≥0) : ℝ) = δ ^ 2 / 2 := by
    simp [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  have hdeg : (k : ℝ) + 2 * (n : ℝ) = 2 * (n : ℝ) + k := by ring
  rw [poissonMeasure_singleton, hl, hdeg]
  congr 2
  have hd : δ ^ (2 * n) = (δ ^ 2) ^ n := pow_mul δ 2 n
  rw [hd, div_pow, neg_div]
  ring

/-- The squared Euclidean norm `‖X ω‖ ^ 2` of a `d`-variate normal vector `X ~ N(a, I_d)` has
law `noncentralChiSquaredMeasure d (‖a‖₊ ^ 2)` (`arXiv:2206.10236v1`, lines 710–719). -/
theorem hasLaw_norm_sq_multivariateGaussian_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (multivariateGaussian a (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (noncentralChiSquaredMeasure (d : ℝ) (‖a‖₊ ^ 2)) P := by
  simpa only [Fintype.card_fin] using hX.norm_sq_multivariateGaussian

/-- Power function of the invariant norm test rejecting when `c < ‖X ω‖ ^ 2`: under
`X ~ N(a, I_d)`, the rejection probability `P.real {ω | c < ‖X ω‖ ^ 2}` equals
`1 - cdf (noncentralChiSquaredMeasure d (‖a‖₊ ^ 2)) c` (`arXiv:2206.10236v1`, lines 715–720). -/
theorem rejectionProb_norm_sq_multivariateGaussian_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (multivariateGaussian a (1 : Matrix (Fin d) (Fin d) ℝ)) P) (c : ℝ) :
    P.real {ω | c < ‖X ω‖ ^ 2} =
      1 - cdf (noncentralChiSquaredMeasure (d : ℝ) (‖a‖₊ ^ 2)) c := by
  have hlaw : HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (noncentralChiSquaredMeasure (d : ℝ) (‖a‖₊ ^ 2)) P :=
    hasLaw_norm_sq_multivariateGaussian_one hX
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure (d : ℝ) (‖a‖₊ ^ 2)) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg d) (‖a‖₊ ^ 2)
  have hpre : (fun ω ↦ ‖X ω‖ ^ 2) ⁻¹' Ioi c = {ω | c < ‖X ω‖ ^ 2} := rfl
  rw [← hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
    hlaw.map_eq, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Orthogonal invariance of the squared Euclidean norm test statistic on `EuclideanSpace ℝ (Fin d)`
(`arXiv:2206.10236v1`, lines 713–716). -/
theorem norm_sq_linearIsometryEquiv {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [U.norm_map]

/-! ### Section 4.2: Two-state Ray–Knight link -/

/-- Two-state generalized second Ray–Knight distributional equality (`arXiv:2206.10236v1`, lines
753–763): if `Y ~ N(0, 1)`, `N ~ Poisson(η)`, and `E j ~ Exp(1)` are mutually independent, then
`(1 / 2) * Y ^ 2 + ∑ j ∈ Finset.range N, E j =_{\mathcal{D}} (1 / 2) * (Y + √(2 * η)) ^ 2`. -/
theorem identDistrib_twoState_rayKnight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0} {Y : Ω → ℝ} {N : Ω → ℕ} {E : ℕ → Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P)
    (hN : HasLaw N (poissonMeasure η) P)
    (hE : ∀ j, HasLaw (E j) (expMeasure 1) P)
    (hE_indep : iIndepFun E P)
    (hNE : IndepFun N (fun ω j ↦ E j ω) P)
    (hY_indep : IndepFun Y (fun ω ↦ (N ω, fun j ↦ E j ω)) P) :
    IdentDistrib (fun ω ↦ (1 / 2 : ℝ) * Y ω ^ 2 + ∑ j ∈ Finset.range (N ω), E j ω)
      (fun ω ↦ (1 / 2 : ℝ) * (Y ω + Real.sqrt (2 * (η : ℝ))) ^ 2) P P := by
  have hsum_law : HasLaw (fun ω ↦ ∑ j ∈ Finset.range (N ω), E j ω)
      ((poissonMeasure η).bind (expMeasure 1).convolutionPower) P :=
    hE_indep.hasLaw_sum_range_bind hE hN hNE
  have hY2_law : HasLaw (fun ω ↦ (1 / 2 : ℝ) * Y ω ^ 2)
      ((chiSquaredMeasure 1).map ((1 / 2 : ℝ) * ·)) P := by
    have hsq : HasLaw (fun ω ↦ Y ω ^ 2) (chiSquaredMeasure 1) P :=
      (HasLaw.mk (by fun_prop) gaussianReal_map_sq).fun_comp hY
    exact (HasLaw.mk (by fun_prop) rfl).fun_comp hsq
  have hsum_meas : Measurable fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range z.1, z.2 j :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
  have hindep_add : IndepFun (fun ω ↦ (1 / 2 : ℝ) * Y ω ^ 2)
      (fun ω ↦ ∑ j ∈ Finset.range (N ω), E j ω) P :=
    hY_indep.comp (by fun_prop : Measurable fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) hsum_meas
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ((chiSquaredMeasure 1).map ((1 / 2 : ℝ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr ‹_›
  let _ : IsProbabilityMeasure ((poissonMeasure η).bind (expMeasure 1).convolutionPower) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  have hLHS_law : HasLaw (fun ω ↦ (1 / 2 : ℝ) * Y ω ^ 2 + ∑ j ∈ Finset.range (N ω), E j ω)
      (((chiSquaredMeasure 1).map ((1 / 2 : ℝ) * ·)) ∗
        ((poissonMeasure η).bind (expMeasure 1).convolutionPower)) P :=
    hindep_add.hasLaw_add hY2_law hsum_law
  have hRHS_law : HasLaw (fun ω ↦ (1 / 2 : ℝ) * (Y ω + Real.sqrt (2 * (η : ℝ))) ^ 2)
      ((noncentralChiSquaredMeasure 1 (2 * η)).map ((1 / 2 : ℝ) * ·)) P := by
    have hshift : HasLaw (fun ω ↦ Y ω + Real.sqrt (2 * (η : ℝ)))
        (gaussianReal (Real.sqrt (2 * (η : ℝ))) 1) P := by
      have hmap : (gaussianReal 0 1).map (fun x ↦ Real.sqrt (2 * (η : ℝ)) + 1 * x) =
          gaussianReal (Real.sqrt (2 * (η : ℝ))) 1 := by
        simpa using gaussianReal_map_const_add_const_mul 0 1 (Real.sqrt (2 * (η : ℝ))) 1
      have hcomp := (HasLaw.mk (by fun_prop) hmap).fun_comp hY
      exact hcomp.congr (ae_of_all _ fun ω ↦ by ring)
    have hsq_law : HasLaw (fun ω ↦ (Y ω + Real.sqrt (2 * (η : ℝ))) ^ 2)
        (noncentralChiSquaredMeasure 1 (2 * η)) P := by
      have hnorm : ‖Real.sqrt (2 * (η : ℝ))‖₊ ^ 2 = 2 * η := by
        apply NNReal.eq
        simp only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_mul, NNReal.coe_ofNat, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * (η : ℝ))]
      have hcomp := (HasLaw.mk (by fun_prop)
        (gaussianReal_map_sq_noncentral (Real.sqrt (2 * (η : ℝ))))).fun_comp hshift
      rwa [hnorm] at hcomp
    exact (HasLaw.mk (by fun_prop) rfl).fun_comp hsq_law
  have hconv_pow : ∀ n : ℕ, (expMeasure 1).convolutionPower n =
      (chiSquaredMeasure (2 * n)).map ((1 / 2 : ℝ) * ·) := by
    intro n
    have h2 : (expMeasure 1).map (2 * ·) = chiSquaredMeasure 2 := by
      rw [expMeasure_map_const_mul two_pos, chiSquaredMeasure_two]
    have h1 : expMeasure 1 = (chiSquaredMeasure 2).map ((1 / 2 : ℝ) * ·) := by
      rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((1 / 2 : ℝ) * ·) ∘ (2 * ·) = id := by
        funext x
        simp only [Function.comp_apply, id_eq]
        ring
      rw [hid, Measure.map_id]
    induction n with
    | zero =>
        simp
    | succ k ih =>
        let _ : IsProbabilityMeasure (chiSquaredMeasure (2 * (k : ℝ))) :=
          isProbabilityMeasure_chiSquaredMeasure (by positivity)
        let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
          isProbabilityMeasure_chiSquaredMeasure zero_le_two
        rw [Measure.convolutionPower_succ, ih, h1]
        have hlin : (chiSquaredMeasure (2 * (k : ℝ))).map ((1 / 2 : ℝ) * ·) ∗
            (chiSquaredMeasure 2).map ((1 / 2 : ℝ) * ·) =
            (chiSquaredMeasure (2 * (k : ℝ)) ∗ chiSquaredMeasure 2).map ((1 / 2 : ℝ) * ·) := by
          rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
            Measure.map_map (by fun_prop) (by fun_prop), Measure.conv]
          have hfn : ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘
              Prod.map (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (fun x : ℝ ↦ (1 / 2 : ℝ) * x)) =
              ((1 / 2 : ℝ) * ·) ∘ (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
            funext z
            simp [mul_add]
          rw [hfn, ← Measure.map_map (by fun_prop) (by fun_prop)]
        rw [hlin, chiSquaredMeasure_conv_chiSquaredMeasure (by positivity) zero_le_two]
        congr 2
        push_cast
        ring
  have hbind_eq :
      (poissonMeasure η).bind (expMeasure 1).convolutionPower =
        ((poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n))).map
          ((1 / 2 : ℝ) * ·) := by
    have hη_eq : (2 * η) / 2 = η := by
      apply NNReal.eq
      simp
    rw [hη_eq, Measure.map_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
    exact Measure.bind_congr_right (ae_of_all _ hconv_pow)
  have hmeas_eq :
      ((chiSquaredMeasure 1).map ((1 / 2 : ℝ) * ·)) ∗
          ((poissonMeasure η).bind (expMeasure 1).convolutionPower) =
        (noncentralChiSquaredMeasure 1 (2 * η)).map ((1 / 2 : ℝ) * ·) := by
    let _ : IsProbabilityMeasure
        ((poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n))) :=
      isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
        (ae_of_all _ fun n ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity))
    rw [hbind_eq, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hadd_map :
        ((chiSquaredMeasure 1).prod
            ((poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n)))).map
          (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.1 + (1 / 2 : ℝ) * z.2) =
        (((chiSquaredMeasure 1).prod
            ((poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n)))).map
          (fun z : ℝ × ℝ ↦ z.1 + z.2)).map ((1 / 2 : ℝ) * ·) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hfn : ((1 / 2 : ℝ) * ·) ∘ (fun z : ℝ × ℝ ↦ z.1 + z.2) =
          fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.1 + (1 / 2 : ℝ) * z.2 := by
        funext z
        simp [mul_add]
      rw [hfn]
    have hcomp :
        ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ fun z : ℝ × ℝ ↦ ((1 / 2 : ℝ) * z.1, (1 / 2 : ℝ) * z.2)) =
        fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.1 + (1 / 2 : ℝ) * z.2 := rfl
    change (((chiSquaredMeasure 1).prod
        ((poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n)))).map
      ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ fun z ↦ ((1 / 2 : ℝ) * z.1, (1 / 2 : ℝ) * z.2))) = _
    rw [hcomp, hadd_map]
    congr 1
    have hbind_sum :
        (poissonMeasure ((2 * η) / 2)).bind (fun n : ℕ ↦ chiSquaredMeasure (2 * n)) =
          Measure.sum fun n : ℕ ↦
            poissonMeasure ((2 * η) / 2) {n} • chiSquaredMeasure (2 * n) := by
      ext s hs
      rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable',
        Measure.sum_apply _ hs]
      refine tsum_congr fun n ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, mul_comm]
    have hsfin : ∀ n : ℕ, SFinite (poissonMeasure ((2 * η) / 2) {n} •
        chiSquaredMeasure (2 * n)) := fun n ↦ by
      let _ := isProbabilityMeasure_chiSquaredMeasure (k := 2 * (n : ℝ)) (by positivity)
      infer_instance
    rw [← Measure.conv, hbind_sum, Measure.conv_sum, noncentralChiSquaredMeasure_eq_sum zero_le_one]
    congr 1
    funext n
    let _ := isProbabilityMeasure_chiSquaredMeasure (k := 2 * (n : ℝ)) (by positivity)
    have hsmul : chiSquaredMeasure 1 ∗
        (poissonMeasure ((2 * η) / 2) {n} • chiSquaredMeasure (2 * n)) =
        poissonMeasure ((2 * η) / 2) {n} • (chiSquaredMeasure 1 ∗ chiSquaredMeasure (2 * n)) := by
      rw [Measure.conv, Measure.prod_smul_right,
        Measure.map_smul _ measurable_add.aemeasurable, ← Measure.conv]
    rw [hsmul, chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one (by positivity)]
  rw [hmeas_eq] at hLHS_law
  exact hLHS_law.identDistrib hRHS_law

/-! ### Section 4.3: Geometric outlook, `L¹` closed convex hulls, and Laguerre `L²` density -/

/-- Integrability of the real central chi-squared density `chiSquaredPDFReal k` for `0 < k`. -/
private lemma integrable_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    Integrable (chiSquaredPDFReal k) volume := by
  have h := integrable_gammaPDFReal (half_pos hk) one_half_pos
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  exact (chiSquaredPDFReal_eq_gammaPDFReal k x).symm

/-- Canonical `L¹(volume)` density of the central chi-squared law with `k` degrees of freedom
(nonzero for `1 ≤ k`; equal to `0` at `k = 0`). -/
def chiSquaredDensityL1 (k : ℕ) : Lp ℝ 1 (volume : Measure ℝ) :=
  if hk : 0 < k then
    (memLp_one_iff_integrable.mpr (integrable_chiSquaredPDFReal (Nat.cast_pos.mpr hk))).toLp
      (chiSquaredPDFReal k)
  else 0

/-- Canonical `L¹(volume)` continuous density of the noncentral chi-squared law with `k` degrees
of freedom and noncentrality `l`. -/
def noncentralChiSquaredDensityL1 (k : ℕ) (l : ℝ≥0) : Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_noncentralChiSquaredPDFReal k l)).toLp
    (noncentralChiSquaredPDFReal k l)

/-- Integrability of `uniformPDFReal a b` on `(ℝ, volume)`. -/
private lemma integrable_uniformPDFReal (a b : ℝ) :
    Integrable (uniformPDFReal a b) volume := by
  have hfin : volume (Ioc a b) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hint_ind : Integrable ((Ioc a b).indicator fun _ : ℝ ↦ (b - a)⁻¹) volume :=
    (integrableOn_const hfin.ne).integrable_indicator measurableSet_Ioc
  refine hint_ind.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioc a b
  · simp [hx, Set.indicator_of_mem, uniformPDFReal_of_mem]
  · simp [hx, Set.indicator_of_notMem, uniformPDFReal_of_notMem]

/-- Canonical `L¹(volume)` density of the uniform distribution on `[0, θ]`. -/
def uniformDensityL1 (θ : ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_uniformPDFReal 0 θ)).toLp (uniformPDFReal 0 θ)

/-- At `1 ≤ k`, `chiSquaredDensityL1 k` is represented a.e. by `chiSquaredPDFReal k`. -/
theorem coeFn_chiSquaredDensityL1 {k : ℕ} (hk : 1 ≤ k) :
    ⇑(chiSquaredDensityL1 k) =ᵐ[volume] chiSquaredPDFReal k := by
  have hpos : 0 < k := hk
  rw [chiSquaredDensityL1, dite_eq_left hpos]
  exact MemLp.coeFn_toLp _

/-- `noncentralChiSquaredDensityL1 k l` is represented a.e. by `noncentralChiSquaredPDFReal k l`. -/
theorem coeFn_noncentralChiSquaredDensityL1 (k : ℕ) (l : ℝ≥0) :
    ⇑(noncentralChiSquaredDensityL1 k l) =ᵐ[volume] noncentralChiSquaredPDFReal k l :=
  MemLp.coeFn_toLp _

/-- `uniformDensityL1 θ` is represented a.e. by `uniformPDFReal 0 θ`. -/
theorem coeFn_uniformDensityL1 (θ : ℝ) :
    ⇑(uniformDensityL1 θ) =ᵐ[volume] uniformPDFReal 0 θ :=
  MemLp.coeFn_toLp _

/-- At zero noncentrality and `1 ≤ k`,
`noncentralChiSquaredDensityL1 k 0 = chiSquaredDensityL1 k`. -/
@[simp]
theorem noncentralChiSquaredDensityL1_zero {k : ℕ} (hk : 1 ≤ k) :
    noncentralChiSquaredDensityL1 k 0 = chiSquaredDensityL1 k := by
  apply Lp.ext
  filter_upwards [coeFn_noncentralChiSquaredDensityL1 k 0, coeFn_chiSquaredDensityL1 hk,
    (volume : Measure ℝ).ae_ne 0] with x hx1 hx2 hx0
  rw [hx1, hx2, noncentralChiSquaredPDFReal_zero_noncentrality]
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · simp [hx_neg.not_gt, chiSquaredPDFReal_of_neg hx_neg]
  · simp [Nat.cast_nonneg, hx_pos]

/-- Each `chiSquaredPDFReal k` (`1 ≤ k`) integrates to `1`. -/
private lemma integral_chiSquaredPDFReal_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, chiSquaredPDFReal k x = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnn : 0 ≤ᵐ[volume] chiSquaredPDFReal k :=
    ae_of_all _ (chiSquaredPDFReal_nonneg hk_pos.le)
  have hint : Integrable (chiSquaredPDFReal k) volume := integrable_chiSquaredPDFReal hk_pos
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  have heq : (fun x ↦ ENNReal.ofReal (chiSquaredPDFReal k x)) = chiSquaredPDF k := by
    funext x
    exact (chiSquaredPDF_eq_ofReal k x).symm
  rw [heq]
  have hprob := isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have hu : chiSquaredMeasure k univ = 1 := measure_univ
  rw [chiSquaredMeasure_eq_withDensity hk_pos, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hu
  rw [hu, ENNReal.toReal_one]

/-- Each `chiSquaredDensityL1 k` (`1 ≤ k`) has unit `L¹` norm. -/
private lemma norm_chiSquaredDensityL1 {k : ℕ} (hk : 1 ≤ k) :
    ‖chiSquaredDensityL1 k‖ = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpos : 0 < k := hk
  have hnn : 0 ≤ᵐ[volume] chiSquaredPDFReal k :=
    ae_of_all _ (chiSquaredPDFReal_nonneg hk_pos.le)
  have hint : Integrable (chiSquaredPDFReal k) volume := integrable_chiSquaredPDFReal hk_pos
  have h1 : ∫ x, chiSquaredPDFReal k x = 1 := integral_chiSquaredPDFReal_eq_one hk
  rw [chiSquaredDensityL1, dite_eq_left hpos, Lp.norm_toLp,
    eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have heq :
      (fun x ↦ ‖chiSquaredPDFReal k x‖ₑ) = fun x ↦ ENNReal.ofReal (chiSquaredPDFReal k x) := by
    funext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (chiSquaredPDFReal_nonneg hk_pos.le x)]
  rw [heq]
  have h2 := integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
  rw [h1] at h2
  have hlt : ∫⁻ a, ENNReal.ofReal (chiSquaredPDFReal k a) ≠ ⊤ := by
    have hlt' : eLpNorm (chiSquaredPDFReal k) 1 volume ≠ ⊤ :=
      (memLp_one_iff_integrable.mpr hint).eLpNorm_ne_top
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable, heq] at hlt'
    exact hlt'
  rw [← ENNReal.ofReal_toReal hlt, ← h2, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Every Poisson mixture of central chi-squared densities lies in the `L¹` closure of their
convex hull (proved for general `1 ≤ k` and `l : ℝ≥0`, yielding both `eq:clconv1` and
`eq:clconv2`). -/
private lemma noncentralChiSquaredDensityL1_mem_closure_convexHull_step
    {k : ℕ} (hk : 1 ≤ k) (l : ℝ≥0) :
    noncentralChiSquaredDensityL1 k l ∈
      closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ n : ℕ, f = chiSquaredDensityL1 (k + 2 * n)}) := by
  let S : Set (Lp ℝ 1 (volume : Measure ℝ)) :=
    {f | ∃ n : ℕ, f = chiSquaredDensityL1 (k + 2 * n)}
  let w : ℕ → ℝ := fun n ↦ (poissonMeasure (l / 2)).real {n}
  let g : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun n ↦ w n • chiSquaredDensityL1 (k + 2 * n)
  have hw_nn : ∀ n, 0 ≤ w n := fun _ ↦ measureReal_nonneg
  have hsum_w : HasSum w 1 := by
    have h1 := hasSum_one_poissonMeasure (l / 2)
    refine h1.congr_fun fun n ↦ ?_
    simp only [w, poissonMeasure_real_singleton, NNReal.coe_div, NNReal.coe_ofNat]
  have hnorm_g : ∀ n, ‖g n‖ = w n := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hw_nn n), norm_chiSquaredDensityL1 (by omega), mul_one]
  have hsumm_norm : Summable fun n ↦ ‖g n‖ := by
    simpa only [hnorm_g] using hsum_w.summable
  have hsumm_g : Summable g := Summable.of_norm hsumm_norm
  have htsum_enorm : ∑' n, ‖g n‖ₑ ≠ ⊤ := by
    simpa only [tsum_eNorm_ne_top_iff_summable_norm] using hsumm_norm
  have htsum_eq : ∑' n, g n = noncentralChiSquaredDensityL1 k l := by
    apply Lp.ext
    have hae_tsum := Lp.coeFn_tsum htsum_enorm
    have hae_all : ∀ᵐ x ∂volume, ∀ n, ⇑(g n) x = w n * chiSquaredPDFReal (k + 2 * n) x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (w n) (chiSquaredDensityL1 (k + 2 * n)),
        coeFn_chiSquaredDensityL1 (k := k + 2 * n) (by omega)] with x hx1 hx2
      simp only [g] at hx1 ⊢
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      push_cast
      rfl
    filter_upwards [hae_tsum, hae_all, coeFn_noncentralChiSquaredDensityL1 k l,
      (volume : Measure ℝ).ae_ne 0] with x hx_tsum hx_n hx_nc hx0
    rw [hx_tsum, hx_nc]
    simp_rw [hx_n]
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · simp only [noncentralChiSquaredPDFReal_of_nonpos hx_neg.le,
        chiSquaredPDFReal_of_neg hx_neg, mul_zero, tsum_zero]
    · rw [noncentralChiSquaredPDFReal_of_pos (Nat.cast_nonneg k) hx_pos]
  rw [← htsum_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlim_sum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, g n) atTop (𝓝 (∑' n, g n)) :=
    hsumm_g.hasSum.tendsto_sum_nat
  have hlim_w : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, w n) atTop (𝓝 1) :=
    hsum_w.tendsto_sum_nat
  have h0_pos : 0 < w 0 := by
    simp only [w, poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    exact Real.exp_pos _
  have hW_pos : ∀ N ≥ 1, 0 < ∑ n ∈ Finset.range N, w n := fun N hN ↦
    lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun i _ ↦ hw_nn i)
      (Finset.mem_range.mpr hN))
  have hlim_c : Tendsto
      (fun N ↦ (∑ n ∈ Finset.range N, w n)⁻¹ • ∑ n ∈ Finset.range N, g n)
      atTop (𝓝 ((1 : ℝ)⁻¹ • ∑' n, g n)) :=
    (hlim_w.inv₀ one_ne_zero).smul hlim_sum
  rw [inv_one, one_smul] at hlim_c
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_c ε hε
  let M := max N 1
  have hM_ge : N ≤ M := le_max_left N 1
  have hM_pos : 1 ≤ M := le_max_right N 1
  let W := ∑ n ∈ Finset.range M, w n
  have hW : 0 < W := hW_pos M hM_pos
  refine ⟨W⁻¹ • ∑ n ∈ Finset.range M, g n, ?_, ?_⟩
  · have hmem : (Finset.range M).centerMass w (fun n ↦ chiSquaredDensityL1 (k + 2 * n)) ∈
        convexHull ℝ S :=
      Finset.centerMass_mem_convexHull (Finset.range M) (fun n _ ↦ hw_nn n) hW
        fun n _ ↦ ⟨n, rfl⟩
    have hcm : (Finset.range M).centerMass w (fun n ↦ chiSquaredDensityL1 (k + 2 * n)) =
        W⁻¹ • ∑ n ∈ Finset.range M, g n := by
      rw [Finset.centerMass, Finset.smul_sum]
    exact hcm ▸ hmem
  · simpa only [dist_comm] using hN M hM_ge

/-- Closed convex hull inclusion for `k = 1` (`\label{eq:clconv1}`): for every `δ : ℝ`,
`noncentralChiSquaredDensityL1 1 (‖δ‖₊ ^ 2)` belongs to the `L¹`-closure of the convex hull of
odd-degree central chi-squared densities `{chiSquaredDensityL1 (2 * k + 1) | k : ℕ}`. -/
theorem noncentralChiSquaredDensityL1_mem_closure_convexHull_odd (δ : ℝ) :
    noncentralChiSquaredDensityL1 1 (‖δ‖₊ ^ 2) ∈
      closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ k : ℕ, f = chiSquaredDensityL1 (2 * k + 1)}) := by
  convert noncentralChiSquaredDensityL1_mem_closure_convexHull_step (k := 1) le_rfl (‖δ‖₊ ^ 2)
    using 3
  ext f
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring_nf⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring_nf⟩

/-- Closed convex hull inclusion for general `1 ≤ k` (`\label{eq:clconv2}`): for every `δ : ℝ`,
`noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2)` belongs to the `L¹`-closure of the convex hull of
all positive-degree central chi-squared densities `{chiSquaredDensityL1 m | 1 ≤ m}`. -/
theorem noncentralChiSquaredDensityL1_mem_closure_convexHull {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2) ∈
      closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ m : ℕ, 1 ≤ m ∧ f = chiSquaredDensityL1 m}) := by
  have hsub :
      {f : Lp ℝ 1 (volume : Measure ℝ) | ∃ n : ℕ, f = chiSquaredDensityL1 (k + 2 * n)} ⊆
        {f : Lp ℝ 1 (volume : Measure ℝ) | ∃ m : ℕ, 1 ≤ m ∧ f = chiSquaredDensityL1 m} := by
    rintro f ⟨n, rfl⟩
    exact ⟨k + 2 * n, by omega, rfl⟩
  exact closure_mono (convexHull_mono hsub)
    (noncentralChiSquaredDensityL1_mem_closure_convexHull_step hk (‖δ‖₊ ^ 2))

/-- For `1 ≤ k`, `noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2)` converges to `chiSquaredDensityL1 k`
in `L¹(volume)` along `δ_n = (n + 1)⁻¹`. -/
private lemma tendsto_noncentralChiSquaredDensityL1_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ noncentralChiSquaredDensityL1 k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2))
      atTop (𝓝 (chiSquaredDensityL1 k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ n : ℕ,
      ‖noncentralChiSquaredDensityL1 k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) - chiSquaredDensityL1 k‖ =
        ∫ x, |noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x -
          chiSquaredPDFReal k x| := by
    intro n
    let f := noncentralChiSquaredDensityL1 k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) - chiSquaredDensityL1 k
    have hae : ⇑f =ᵐ[volume] fun x ↦
        noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x - chiSquaredPDFReal k x := by
      filter_upwards [Lp.coeFn_sub (noncentralChiSquaredDensityL1 k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2))
          (chiSquaredDensityL1 k),
        coeFn_noncentralChiSquaredDensityL1 k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2),
        coeFn_chiSquaredDensityL1 hk] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    have heq_lint : ∫⁻ x, ‖f x‖ₑ =
        ∫⁻ x, ENNReal.ofReal
          |noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x - chiSquaredPDFReal k x| := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, Real.eNorm_eq_ofReal_abs]
    rw [heq_lint]
    have hint_diff : Integrable (fun x ↦
        |noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x - chiSquaredPDFReal k x|) :=
      ((integrable_noncentralChiSquaredPDFReal k _).sub (integrable_chiSquaredPDFReal hk_pos)).abs
    have hnn_diff : 0 ≤ᵐ[volume] fun x ↦
        |noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x - chiSquaredPDFReal k x| :=
      ae_of_all _ fun _ ↦ abs_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn_diff hint_diff.aestronglyMeasurable]
  simp_rw [hnorm_eq]
  have hbound : ∀ n : ℕ,
      ∫ x, |noncentralChiSquaredPDFReal k (‖((n : ℝ) + 1)⁻¹‖₊ ^ 2) x - chiSquaredPDFReal k x| ≤
        2 * (1 - Real.exp (-(((n : ℝ) + 1)⁻¹) ^ 2 / 2)) := by
    intro n
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    set l : ℝ≥0 := ‖δ‖₊ ^ 2
    have hl_coe : (l : ℝ) = δ ^ 2 := by
      simp [l, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
    have hsum_tail : ∀ x : ℝ, 0 < x →
        noncentralChiSquaredPDFReal k l x - chiSquaredPDFReal k x =
          -(1 - Real.exp (-δ ^ 2 / 2)) * chiSquaredPDFReal k x +
            ∑' m : ℕ, (poissonMeasure (l / 2)).real {m + 1} *
              chiSquaredPDFReal (k + 2 * (m + 1 : ℕ)) x := by
      intro x hx
      rw [noncentralChiSquaredPDFReal_of_pos (Nat.cast_nonneg k) hx,
        (summable_poisson_mul_chiSquaredPDFReal k l hx).tsum_eq_zero_add]
      have h0 : (poissonMeasure (l / 2)).real {0} = Real.exp (-δ ^ 2 / 2) := by
        rw [poissonMeasure_real_singleton, NNReal.coe_div, hl_coe]
        simp [neg_div]
      rw [Nat.cast_zero, mul_zero, add_zero, h0]
      have htsum : (∑' m : ℕ, (poissonMeasure (l / 2)).real {m + 1} *
          chiSquaredPDFReal ((k : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) x) =
          ∑' m : ℕ, (poissonMeasure (l / 2)).real {m + 1} *
            chiSquaredPDFReal (k + 2 * (m + 1 : ℕ)) x := by
        refine tsum_congr fun m ↦ ?_
        push_cast
        rfl
      rw [htsum]
      ring
    let w₁ : ℕ → ℝ := fun m ↦ (poissonMeasure (l / 2)).real {m + 1}
    let g₁ : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun m ↦ w₁ m • chiSquaredDensityL1 (k + 2 * (m + 1))
    have hw₁_nn : ∀ m, 0 ≤ w₁ m := fun _ ↦ measureReal_nonneg
    have hsum_w₁ : HasSum w₁ (1 - Real.exp (-δ ^ 2 / 2)) := by
      have h1 := hasSum_one_poissonMeasure (l / 2)
      have h1' : HasSum (fun m ↦ (poissonMeasure (l / 2)).real {m}) 1 :=
        h1.congr_fun fun m ↦ by simp [poissonMeasure_real_singleton, NNReal.coe_div]
      have hshift := (hasSum_nat_add_iff' 1).mpr h1'
      simp only [Finset.sum_range_one] at hshift
      have h0 : (poissonMeasure (l / 2)).real {0} = Real.exp (-δ ^ 2 / 2) := by
        rw [poissonMeasure_real_singleton, NNReal.coe_div, hl_coe]
        simp [neg_div]
      simpa only [w₁, add_comm, h0] using hshift
    have hnorm_g₁ : ∀ m, ‖g₁ m‖ = w₁ m := fun m ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw₁_nn m), norm_chiSquaredDensityL1 (by omega), mul_one]
    have hsumm_norm₁ : Summable fun m ↦ ‖g₁ m‖ := by
      simpa only [hnorm_g₁] using hsum_w₁.summable
    have htsum_enorm₁ : ∑' m, ‖g₁ m‖ₑ ≠ ⊤ := by
      simpa only [tsum_eNorm_ne_top_iff_summable_norm] using hsumm_norm₁
    have hdiff_tail : noncentralChiSquaredDensityL1 k l - chiSquaredDensityL1 k =
        -(1 - Real.exp (-δ ^ 2 / 2)) • chiSquaredDensityL1 k + ∑' m : ℕ, g₁ m := by
      apply Lp.ext
      have hae_tsum := Lp.coeFn_tsum htsum_enorm₁
      have hae_all : ∀ᵐ x ∂volume, ∀ m,
          ⇑(g₁ m) x = w₁ m * chiSquaredPDFReal (k + 2 * (m + 1 : ℕ)) x := by
        rw [ae_all_iff]
        intro m
        filter_upwards [Lp.coeFn_smul (w₁ m) (chiSquaredDensityL1 (k + 2 * (m + 1))),
          coeFn_chiSquaredDensityL1 (k := k + 2 * (m + 1)) (by omega)] with x hx1 hx2
        simp only [g₁] at hx1 ⊢
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        push_cast
        rfl
      filter_upwards [Lp.coeFn_sub (noncentralChiSquaredDensityL1 k l) (chiSquaredDensityL1 k),
        Lp.coeFn_add (-(1 - Real.exp (-δ ^ 2 / 2)) • chiSquaredDensityL1 k) (∑' m, g₁ m),
        Lp.coeFn_smul (-(1 - Real.exp (-δ ^ 2 / 2))) (chiSquaredDensityL1 k),
        coeFn_noncentralChiSquaredDensityL1 k l, coeFn_chiSquaredDensityL1 hk,
        hae_tsum, hae_all, (volume : Measure ℝ).ae_ne 0] with x hx_sub hx_add hx_smul hx_nc hx_c
          hx_tsum hx_m hx0
      rw [hx_sub, hx_add, Pi.sub_apply, Pi.add_apply, hx_smul, Pi.smul_apply, smul_eq_mul,
        hx_nc, hx_c, hx_tsum]
      simp_rw [hx_m]
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · simp [noncentralChiSquaredPDFReal_of_nonpos hx_neg.le, chiSquaredPDFReal_of_neg hx_neg]
      · exact hsum_tail x hx_pos
    have hnorm_tri : ‖noncentralChiSquaredDensityL1 k l - chiSquaredDensityL1 k‖ ≤
        ‖-(1 - Real.exp (-δ ^ 2 / 2)) • chiSquaredDensityL1 k‖ + ‖∑' m : ℕ, g₁ m‖ := by
      rw [hdiff_tail]
      exact norm_add_le _ _
    have hexp_le1 : 0 ≤ 1 - Real.exp (-δ ^ 2 / 2) := by
      have hle : Real.exp (-δ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ δ ^ 2 := sq_nonneg δ
        linarith)
      linarith
    have hterm1 : ‖-(1 - Real.exp (-δ ^ 2 / 2)) • chiSquaredDensityL1 k‖ =
        1 - Real.exp (-δ ^ 2 / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hexp_le1, norm_chiSquaredDensityL1 hk,
        mul_one]
    have hterm2 : ‖∑' m : ℕ, g₁ m‖ ≤ 1 - Real.exp (-δ ^ 2 / 2) :=
      tsum_of_norm_bounded hsum_w₁ (fun m ↦ le_of_eq (hnorm_g₁ m))
    rw [← hnorm_eq n]
    linarith [hnorm_tri, hterm1, hterm2]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 2 * (1 - Real.exp (-(((n : ℝ) + 1)⁻¹) ^ 2 / 2)))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have harg : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using ((hinv.pow 2).neg).div_const 2
    have hexp :
        Tendsto (fun n : ℕ ↦ Real.exp (-(((n : ℝ) + 1)⁻¹) ^ 2 / 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (Real.exp ∘ fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹) ^ 2 / 2) atTop
          (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp harg
      rw [Real.exp_zero] at h1
      exact h1
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul 2
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound hlim_rhs

/-- Equality of closed convex hulls for `\label{eq:clconv2}` (`arXiv:2206.10236v1`, lines
828–831): the closed convex hull of `{noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2) | 1 ≤ k, δ ≠ 0}`
equals the closed convex hull of `{chiSquaredDensityL1 k | 1 ≤ k}`. -/
theorem closure_convexHull_noncentralChiSquaredDensityL1_eq :
    closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ δ ≠ 0 ∧ f = noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2)}) =
      closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ k : ℕ, 1 ≤ k ∧ f = chiSquaredDensityL1 k}) := by
  let L := {f : Lp ℝ 1 (volume : Measure ℝ) |
    ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ δ ≠ 0 ∧ f = noncentralChiSquaredDensityL1 k (‖δ‖₊ ^ 2)}
  apply le_antisymm
  · rw [← closedConvexHull_eq_closure_convexHull, ← closedConvexHull_eq_closure_convexHull]
    refine closedConvexHull_min ?_ convex_closedConvexHull isClosed_closedConvexHull
    rintro f ⟨k, δ, hk, _, rfl⟩
    rw [closedConvexHull_eq_closure_convexHull]
    exact noncentralChiSquaredDensityL1_mem_closure_convexHull hk δ
  · rw [← closedConvexHull_eq_closure_convexHull, ← closedConvexHull_eq_closure_convexHull]
    refine closedConvexHull_min ?_ convex_closedConvexHull isClosed_closedConvexHull
    rintro f ⟨k, hk, rfl⟩
    rw [closedConvexHull_eq_closure_convexHull]
    refine mem_closure_of_tendsto (tendsto_noncentralChiSquaredDensityL1_zero k hk) ?_
    refine Eventually.of_forall fun n ↦ subset_convexHull ℝ L ?_
    exact ⟨k, ((n : ℝ) + 1)⁻¹, hk, inv_ne_zero (by positivity), rfl⟩

/-- The constant `c_k = 2^{-k} * Γ(1/2) / Γ(k + 1/2)` in the Radon–Nikodym ratio
`dχ²_{2k+1} / dχ²_1` (`arXiv:2206.10236v1`, lines 803–805). -/
def oddChiSquaredConst (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma ((k : ℝ) + 1 / 2)

/-- For `1 ≤ k`, `oddChiSquaredConst k = (Nat.doubleFactorial (2 * k - 1) : ℝ)⁻¹`, and
for `k = 0`, `oddChiSquaredConst 0 = 1` (`arXiv:2206.10236v1`, lines 804–805). -/
theorem oddChiSquaredConst_eq_inv_doubleFactorial (k : ℕ) :
    oddChiSquaredConst k =
      if 1 ≤ k then ((Nat.doubleFactorial (2 * k - 1) : ℝ))⁻¹ else 1 := by
  rw [oddChiSquaredConst, Real.Gamma_one_half_eq, Real.Gamma_nat_add_half k]
  have h2neg : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h2neg]
  cases k with
  | zero =>
      simp [hpi]
  | succ m =>
      have hle : 1 ≤ m + 1 := Nat.succ_le_succ m.zero_le
      rw [ite_eq_left hle]
      have hdf : ((Nat.doubleFactorial (2 * (m + 1) - 1) : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp [h2k, hpi, hdf]

/-- Radon–Nikodym density ratio of odd-degree central chi-squared distributions relative to
`χ²_1` (`arXiv:2206.10236v1`, lines 803–805): for `x > 0`,
`chiSquaredPDFReal (2 * k + 1) x / chiSquaredPDFReal 1 x = oddChiSquaredConst k * x ^ k`. -/
theorem chiSquaredPDFReal_odd_div_one (k : ℕ) {x : ℝ} (hx : 0 < x) :
    chiSquaredPDFReal (2 * k + 1) x / chiSquaredPDFReal 1 x =
      (2 : ℝ) ^ (-(k : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma ((k : ℝ) + 1 / 2) * x ^ k := by
  rw [chiSquaredPDFReal_of_nonneg hx.le, chiSquaredPDFReal_of_nonneg hx.le]
  have hdeg1 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
  have hdeg2 : (k : ℝ) + 1 / 2 - 1 = (-1 / 2 : ℝ) + (k : ℝ) := by ring
  have hdeg0 : (1 : ℝ) / 2 - 1 = (-1 / 2 : ℝ) := by ring
  rw [hdeg1, hdeg2, hdeg0, Real.rpow_add hx, Real.rpow_natCast,
    Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hx_rpow : x ^ (-1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hexp : Real.exp (-x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have h2_half : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hG0 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos one_half_pos).ne'
  have hGk : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hx_rpow, hexp, h2_half, h2k, hG0, hGk]

/-- Every odd-degree Radon–Nikodym ratio `x ↦ oddChiSquaredConst k * x ^ k` belongs to
`L²(chiSquaredMeasure 1)`. -/
private lemma memLp_oddChiSquaredRatio (k : ℕ) :
    MemLp (fun x : ℝ ↦ oddChiSquaredConst k * x ^ k) 2 (chiSquaredMeasure 1) := by
  rw [chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (gammaMeasure (1 / 2) (1 / 2)) := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    refine (integrable_exp_mul_id_gammaMeasure one_half_pos one_half_pos
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)).congr ?_
    filter_upwards [ae_pos_gammaMeasure (1 / 2) (1 / 2)] with x hx
    rw [abs_of_pos hx]
  have hmem := TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) hexp
    (Polynomial.C (oddChiSquaredConst k) * Polynomial.X ^ k)
  refine MemLp.ae_eq ?_ hmem
  filter_upwards with x
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Canonical element of `Lp ℝ 2 (chiSquaredMeasure 1)` representing the Radon–Nikodym ratio
`dχ²_{2k+1} / dχ²_1` (`x ↦ oddChiSquaredConst k * x ^ k`). -/
def oddChiSquaredRatioLp (k : ℕ) : Lp ℝ 2 (chiSquaredMeasure 1) :=
  (memLp_oddChiSquaredRatio k).toLp (fun x ↦ oddChiSquaredConst k * x ^ k)

/-- Element-level evaluation of `oddChiSquaredRatioLp k` under `chiSquaredMeasure 1`. -/
theorem coeFn_oddChiSquaredRatioLp (k : ℕ) :
    ⇑(oddChiSquaredRatioLp k) =ᵐ[chiSquaredMeasure 1] fun x ↦ oddChiSquaredConst k * x ^ k :=
  MemLp.coeFn_toLp _

/-- On `(0, ∞)`, `oddChiSquaredRatioLp k` agrees `χ²_1`-a.e. with the exact density ratio
`chiSquaredPDFReal (2 * k + 1) x / chiSquaredPDFReal 1 x`. -/
theorem coeFn_oddChiSquaredRatioLp_eq_div (k : ℕ) :
    ⇑(oddChiSquaredRatioLp k) =ᵐ[chiSquaredMeasure 1]
      fun x ↦ chiSquaredPDFReal (2 * k + 1) x / chiSquaredPDFReal 1 x := by
  filter_upwards [coeFn_oddChiSquaredRatioLp k, ae_pos_chiSquaredMeasure zero_lt_one]
    with x hx hxpos
  rw [hx, chiSquaredPDFReal_odd_div_one k hxpos, oddChiSquaredConst]

/-- Completeness of `{dχ²_{2k+1} / dχ²_1 | k : ℕ}` in `L²(chiSquaredMeasure 1)`
(`arXiv:2206.10236v1`, line 809), deduced from `Polynomial.laguerreHilbertBasis ℝ` at `r = 1 / 2`,
`rate = 1 / 2` (parameter `α = r - 1 = -1 / 2`). -/
theorem topologicalClosure_span_oddChiSquaredRatio_eq_top :
    (Submodule.span ℝ (Set.range oddChiSquaredRatioLp)).topologicalClosure = ⊤ := by
  have hchi : chiSquaredMeasure 1 = gammaMeasure (1 / 2) (1 / 2) :=
    chiSquaredMeasure_eq_gammaMeasure zero_lt_one
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hf_mem : MemLp (⇑f) 2 (gammaMeasure (1 / 2) (1 / 2)) := by
    rw [← hchi]
    exact Lp.memLp f
  let fγ : Lp ℝ 2 (gammaMeasure (1 / 2) (1 / 2)) := hf_mem.toLp (⇑f)
  have hfγ_ae : ⇑fγ =ᵐ[gammaMeasure (1 / 2) (1 / 2)] ⇑f := MemLp.coeFn_toLp hf_mem
  have hfγ_ae_chi : ⇑fγ =ᵐ[chiSquaredMeasure 1] ⇑f := by
    have : ae (chiSquaredMeasure 1) = ae (gammaMeasure (1 / 2) (1 / 2)) := congrArg ae hchi
    exact Filter.EventuallyEq.filter_mono hfγ_ae this.le
  have hinner_basis : ∀ n : ℕ,
      @inner ℝ _ _ (Polynomial.laguerreHilbertBasis ℝ one_half_pos one_half_pos n) fγ = 0 := by
    intro n
    let Q := Polynomial.orthonormalLaguerrePoly (1 / 2) (1 / 2) n
    have hck_ne : ∀ k : ℕ, oddChiSquaredConst k ≠ 0 := fun k ↦ by
      rw [oddChiSquaredConst]
      exact div_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
          (Real.Gamma_pos_of_pos one_half_pos).ne')
        (Real.Gamma_pos_of_pos (by positivity)).ne'
    let linComb : Lp ℝ 2 (chiSquaredMeasure 1) :=
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff k / oddChiSquaredConst k) • oddChiSquaredRatioLp k
    have hlin_mem : linComb ∈ Submodule.span ℝ (Set.range oddChiSquaredRatioLp) :=
      Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hlin_orth : @inner ℝ _ _ linComb f = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf linComb hlin_mem
    have hlin_ae : ⇑linComb =ᵐ[chiSquaredMeasure 1] fun x ↦ Q.eval x := by
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (Q.natDegree + 1))
          (fun k ↦ (Q.coeff k / oddChiSquaredConst k) • oddChiSquaredRatioLp k),
        ae_all_iff.2 fun k ↦ Lp.coeFn_smul (Q.coeff k / oddChiSquaredConst k)
          (oddChiSquaredRatioLp k),
        ae_all_iff.2 fun k ↦ coeFn_oddChiSquaredRatioLp k] with x hxsum hxsmul hkx
      rw [hxsum, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hxsmul k, Pi.smul_apply, smul_eq_mul, hkx k]
      have hne := hck_ne k
      field_simp [hne]
    have hbasis_ae : ⇑(Polynomial.laguerreHilbertBasis ℝ one_half_pos one_half_pos n) =ᵐ[
        gammaMeasure (1 / 2) (1 / 2)] fun x ↦ Q.eval x := by
      filter_upwards [Polynomial.coeFn_laguerreHilbertBasis ℝ one_half_pos one_half_pos n]
        with x hx
      simpa [Q] using hx
    have hlin_ae_γ : ⇑linComb =ᵐ[gammaMeasure (1 / 2) (1 / 2)] fun x ↦ Q.eval x := by
      have h_ae : ae (gammaMeasure (1 / 2) (1 / 2)) = ae (chiSquaredMeasure 1) :=
        congrArg ae hchi.symm
      exact Filter.EventuallyEq.filter_mono hlin_ae h_ae.le
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, @inner ℝ _ _
        ((Polynomial.laguerreHilbertBasis ℝ one_half_pos one_half_pos n) x) (fγ x)
        ∂(gammaMeasure (1 / 2) (1 / 2)) =
        ∫ x, @inner ℝ _ _ (linComb x) (f x) ∂(gammaMeasure (1 / 2) (1 / 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hbasis_ae, hfγ_ae, hlin_ae_γ] with x hbx hfx hlx
      rw [hbx, hfx, hlx]
    rw [hcongr, ← hchi, ← MeasureTheory.L2.inner_def, hlin_orth]
  have hfγ_orth : fγ ∈ (Submodule.span ℝ
      (Set.range (⇑(Polynomial.laguerreHilbertBasis ℝ one_half_pos one_half_pos))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨n, rfl⟩
        exact hinner_basis n
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hbot := (Submodule.topologicalClosure_eq_top_iff.mp
    (Polynomial.laguerreHilbertBasis ℝ one_half_pos one_half_pos).dense_span)
  rw [hbot, Submodule.mem_bot] at hfγ_orth
  have hf_zero : ⇑f =ᵐ[chiSquaredMeasure 1] 0 := by
    have h0 : ⇑fγ =ᵐ[gammaMeasure (1 / 2) (1 / 2)] 0 := by
      rw [hfγ_orth]
      exact Lp.coeFn_zero ℝ 2 (gammaMeasure (1 / 2) (1 / 2))
    have h_ae : ae (chiSquaredMeasure 1) = ae (gammaMeasure (1 / 2) (1 / 2)) := congrArg ae hchi
    have h0_chi : ⇑fγ =ᵐ[chiSquaredMeasure 1] 0 := Filter.EventuallyEq.filter_mono h0 h_ae.le
    exact hfγ_ae_chi.symm.trans h0_chi
  exact Lp.ext (hf_zero.trans (Lp.coeFn_zero ℝ 2 (chiSquaredMeasure 1)).symm)

/-- Non-orthogonality counterexample for the `α = 1 / 2` Laguerre parameter slip
(`arXiv:2206.10236v1`, line 799): using `α = 1 / 2` instead of `α = r - 1 = -1 / 2`, the
polynomials `L_0^{(1/2)}(x / 2) = 1` and `L_1^{(1/2)}(x / 2) = 3 / 2 - x / 2` satisfy
`∫ x, L_0^{(1/2)}(x / 2) * L_1^{(1/2)}(x / 2) ∂(chiSquaredMeasure 1) = 1 ≠ 0`. -/
theorem integral_genLaguerre_half_zero_mul_one_chiSquared_ne_zero :
    (∫ x : ℝ, (Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 0).eval (x / 2) *
        (Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 1).eval (x / 2) ∂(chiSquaredMeasure 1)) ≠ 0 := by
  have h0 : Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 0 = 1 := Polynomial.genLaguerre_zero ℝ (1 / 2)
  have h1 : Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 1 = Polynomial.C (3 / 2 : ℝ) - Polynomial.X := by
    rw [Polynomial.genLaguerre_one]
    norm_num
  have hpt : (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 0).eval (x / 2) *
      (Polynomial.genLaguerre ℝ (1 / 2 : ℝ) 1).eval (x / 2)) =
      fun x : ℝ ↦ (3 / 2 : ℝ) - (1 / 2 : ℝ) * x := by
    funext x
    rw [h0, h1]
    simp only [Polynomial.eval_one, one_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  rw [hpt]
  have hint_id : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure 1) := by
    rw [chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
    simpa using integrable_pow_gammaMeasure one_half_pos one_half_pos 1
  have hint_const : Integrable (fun _ : ℝ ↦ (3 / 2 : ℝ)) (chiSquaredMeasure 1) := by
    have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
    exact integrable_const (3 / 2 : ℝ)
  have heq : (∫ x : ℝ, (3 / 2 : ℝ) - (1 / 2 : ℝ) * x ∂(chiSquaredMeasure 1)) = 1 := by
    have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
    rw [integral_sub hint_const (hint_id.const_mul (1 / 2)), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_id_chiSquaredMeasure zero_le_one]
    norm_num
  rw [heq]
  exact one_ne_zero

/-- Tail mass lower bound for odd-degree chi-squared distributions: for every `k : ℕ` and `θ : ℝ`,
the integral of `chiSquaredPDFReal (2 * k + 1)` over `Ioi θ` is at least the positive constant
`1 - cdf (chiSquaredMeasure 1) θ`. -/
private lemma tail_integral_chiSquaredPDFReal_ge {k : ℕ} (θ : ℝ) :
    1 - cdf (chiSquaredMeasure 1) θ ≤ ∫ x in Ioi θ, chiSquaredPDFReal (2 * k + 1) x := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h1_prob := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hk_prob := isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have htail_k : ∫ x in Ioi θ, chiSquaredPDFReal (2 * k + 1) x =
      1 - cdf (chiSquaredMeasure (2 * k + 1)) θ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi θ)] chiSquaredPDFReal (2 * k + 1) :=
      ae_of_all _ (chiSquaredPDFReal_nonneg hk_pos.le)
    have hint : IntegrableOn (chiSquaredPDFReal (2 * k + 1)) (Ioi θ) volume :=
      (integrable_chiSquaredPDFReal hk_pos).integrableOn
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
      chiSquaredMeasure_eq_withDensity hk_pos, withDensity_apply _ measurableSet_Ioi,
      integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
    congr 2
    funext x
    exact (chiSquaredPDF_eq_ofReal (2 * k + 1) x).symm
  have hcdf_le : cdf (chiSquaredMeasure (2 * k + 1)) θ ≤ cdf (chiSquaredMeasure 1) θ := by
    rw [chiSquaredMeasure_eq_gammaMeasure hk_pos, chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
    have hle := cdf_gammaMeasure_le_of_shape_le one_half_pos one_half_pos
      (show (1 : ℝ) / 2 ≤ ((2 * (k : ℝ) + 1) / 2) by linarith) θ
    simpa using hle
  linarith

/-- For every `θ : ℝ`, the uniform density `uniformDensityL1 θ` does NOT belong to
`closure (convexHull ℝ {f | ∃ k : ℕ, f = chiSquaredDensityL1 (2 * k + 1)})`
(`arXiv:2206.10236v1`, lines 811–814): every element `f` of the closed convex hull satisfies
`1 - cdf (chiSquaredMeasure 1) θ ≤ ∫ x in Ioi θ, f x` (a strictly positive constant), whereas
`uniformPDFReal 0 θ` vanishes identically on `(θ, ∞)`. -/
theorem uniformDensityL1_not_mem_closure_convexHull_odd (θ : ℝ) :
    uniformDensityL1 θ ∉
      closure (convexHull ℝ {f : Lp ℝ 1 (volume : Measure ℝ) |
        ∃ k : ℕ, f = chiSquaredDensityL1 (2 * k + 1)}) := by
  let S : Set (Lp ℝ 1 (volume : Measure ℝ)) :=
    {f | ∃ k : ℕ, f = chiSquaredDensityL1 (2 * k + 1)}
  let c : ℝ := 1 - cdf (chiSquaredMeasure 1) θ
  have hc_pos : 0 < c := by
    have hlt : cdf (chiSquaredMeasure 1) θ < 1 := by
      rw [chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
      exact cdf_gammaMeasure_lt_one one_half_pos one_half_pos θ
    linarith
  let Tlin : Lp ℝ 1 (volume : Measure ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x in Ioi θ, ⇑f x
      map_add' := fun f g ↦ by
        have hf_int : IntegrableOn (⇑f) (Ioi θ) volume :=
          (memLp_one_iff_integrable.mp (Lp.memLp f)).integrableOn
        have hg_int : IntegrableOn (⇑g) (Ioi θ) volume :=
          (memLp_one_iff_integrable.mp (Lp.memLp g)).integrableOn
        rw [← integral_add hf_int hg_int]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [Lp.coeFn_add f g] with x hx _
        rw [hx, Pi.add_apply]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx _
        rw [hx, Pi.smul_apply, smul_eq_mul] }
  have hT_bound : ∀ f : Lp ℝ 1 (volume : Measure ℝ), ‖Tlin f‖ ≤ 1 * ‖f‖ := by
    intro f
    rw [one_mul, Real.norm_eq_abs]
    have h1 : |∫ x in Ioi θ, ⇑f x| ≤ ∫ x in Ioi θ, |⇑f x| :=
      abs_integral_le_integral_abs
    have h2 : ∫ x in Ioi θ, |⇑f x| ≤ ∫ x, |⇑f x| := by
      refine setIntegral_le_integral (memLp_one_iff_integrable.mp (Lp.memLp f)).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)
    have h3 : ∫ x, |⇑f x| = ‖f‖ := by
      have hf_int := (memLp_one_iff_integrable.mp (Lp.memLp f)).abs
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hf_int.aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact (Real.eNorm_eq_ofReal_abs (⇑f x)).symm
    change |∫ x in Ioi θ, ⇑f x| ≤ ‖f‖
    linarith [h1, h2, h3]
  let T : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous Tlin 1 hT_bound
  let K : Set (Lp ℝ 1 (volume : Measure ℝ)) := {f | c ≤ T f}
  have hK_convex : Convex ℝ K := by
    rintro f hf g hg a b ha hb hab
    change c ≤ T (a • f + b • g)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [show c ≤ T f from hf, show c ≤ T g from hg]
  have hK_closed : IsClosed K := isClosed_le continuous_const T.continuous
  have hS_sub : S ⊆ K := by
    rintro f ⟨k, rfl⟩
    change c ≤ ∫ x in Ioi θ, ⇑(chiSquaredDensityL1 (2 * k + 1)) x
    have hcongr : ∫ x in Ioi θ, ⇑(chiSquaredDensityL1 (2 * k + 1)) x =
        ∫ x in Ioi θ, chiSquaredPDFReal (2 * k + 1) x := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [coeFn_chiSquaredDensityL1 (k := 2 * k + 1) (by omega)] with x hx _
      rw [hx]
      push_cast
      rfl
    rw [hcongr]
    exact tail_integral_chiSquaredPDFReal_ge θ
  have hcl_sub : closure (convexHull ℝ S) ⊆ K := by
    rw [← closedConvexHull_eq_closure_convexHull]
    exact closedConvexHull_min hS_sub hK_convex hK_closed
  intro hmem
  have hc_le : c ≤ T (uniformDensityL1 θ) := hcl_sub hmem
  have hT_unif : T (uniformDensityL1 θ) = 0 := by
    change ∫ x in Ioi θ, ⇑(uniformDensityL1 θ) x = 0
    have hcongr : ∫ x in Ioi θ, ⇑(uniformDensityL1 θ) x = ∫ x in Ioi θ, (0 : ℝ) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [coeFn_uniformDensityL1 θ] with x hx hx_mem
      rw [hx, uniformPDFReal_of_notMem]
      intro hIoc
      exact not_le_of_gt hx_mem hIoc.2
    rw [hcongr, integral_zero]
  linarith

end Papers.arxiv_2206_10236
