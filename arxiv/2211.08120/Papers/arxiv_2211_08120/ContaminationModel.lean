module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration

/-!
# Contaminated Theoretical Within and Between Covariance Model

This module formalizes the single-group probabilistic contamination model and the multi-group
contaminated mixture scatter matrices under standard Lean axioms:

1. **Single-group probabilistic contamination model**: on a probability space $(\Omega, P)$, a
   contaminated random vector $\mathbf{Z} = (1 - \Omega)\mathbf{X} + \Omega\,{}^c\mathbf{X}$ driven
   by an independent $\mathrm{Bernoulli}(\varepsilon)$ indicator $\Omega$ has mean
   $(1 - \varepsilon)\boldsymbol{\mu} + \varepsilon\,{}^c\boldsymbol{\mu}$ and covariance matrix
   $\boldsymbol{\Sigma} + \varepsilon({}^c\boldsymbol{\Sigma} - \boldsymbol{\Sigma})
   + \varepsilon(1 - \varepsilon)\Delta\Delta^T$, where
   $\Delta = {}^c\boldsymbol{\mu} - \boldsymbol{\mu}$.
2. **Multi-group contaminated mixture scatter matrices**: explicit perturbation formulas for the
   contaminated overall mean $\mathbb{E}(\mathbf{Z})$, within-class covariance $\mathbf{W}_Z$, and
   between-class covariance $\mathbf{B}_Z$, together with symmetry, positive semidefiniteness, and
   the low-rank bound when ${}^c\boldsymbol{\Sigma}_j = \boldsymbol{\Sigma}_j$ for all groups.

## Main declarations

* `Papers.«arxiv-2211.08120».contaminatedRV`, `Papers.«arxiv-2211.08120».integrable_contaminatedRV`,
  `Papers.«arxiv-2211.08120».memLp_contaminatedRV`: Bernoulli-switched contaminated random vector
  and its integrability / $L^2$ membership.
* `Papers.«arxiv-2211.08120».rvCovMatrix`, `Papers.«arxiv-2211.08120».rvCovMatrix_transpose`,
  `Papers.«arxiv-2211.08120».rvCovMatrix_eq_covMatrix_map`: entrywise covariance matrix of a
  Euclidean random vector and agreement with `TauCeti.covMatrix (P.map X)`.
* `Papers.«arxiv-2211.08120».integral_contaminatedRV`,
  `Papers.«arxiv-2211.08120».integral_contaminatedRV_eq_add_smul`: expectation of a contaminated
  random vector.
* `Papers.«arxiv-2211.08120».covMatrix_contaminatedRV`,
  `Papers.«arxiv-2211.08120».covMatrix_contaminatedRV_eq_add`: covariance matrix of a contaminated
  random vector.
* `Papers.«arxiv-2211.08120».meanShift`, `Papers.«arxiv-2211.08120».avgMeanShift`,
  `Papers.«arxiv-2211.08120».groupCenterOffset`, `Papers.«arxiv-2211.08120».contamGroupMean`,
  `Papers.«arxiv-2211.08120».contamGroupCov`, `Papers.«arxiv-2211.08120».contamOverallMean`,
  `Papers.«arxiv-2211.08120».contamWithinCov`, `Papers.«arxiv-2211.08120».contamBetweenCov`:
  multi-group contaminated mixture parameters and scatter matrices.
* `Papers.«arxiv-2211.08120».contamOverallMean_eq`, `Papers.«arxiv-2211.08120».contamWithinCov_eq`,
  `Papers.«arxiv-2211.08120».rank_contamWithinCov_sub_le`,
  `Papers.«arxiv-2211.08120».contamBetweenCov_eq`: multi-group perturbation identities and
  low-rank bound.
* `Papers.«arxiv-2211.08120».isSymm_contamBetweenCov`,
  `Papers.«arxiv-2211.08120».posSemidef_contamBetweenCov`,
  `Papers.«arxiv-2211.08120».isSymm_contamWithinCov`,
  `Papers.«arxiv-2211.08120».posSemidef_contamWithinCov`: symmetry and positive semidefiniteness
  of the contaminated between-class and within-class covariance matrices.

## Source correspondence

From `arXiv:2211.08120v2` (`RobTRatios_v2.tex`, Section 3.1):

* `\label{eq:Bc_4}`: `Papers.«arxiv-2211.08120».integral_contaminatedRV`,
  `Papers.«arxiv-2211.08120».integral_contaminatedRV_eq_add_smul`.
* `\label{eq:varz1}`: `Papers.«arxiv-2211.08120».covMatrix_contaminatedRV`,
  `Papers.«arxiv-2211.08120».covMatrix_contaminatedRV_eq_add`.
* `\label{eq:Bc_5}`: `Papers.«arxiv-2211.08120».contamOverallMean_eq`.
* `\label{eq:W_contam}`: `Papers.«arxiv-2211.08120».contamWithinCov_eq`,
  `Papers.«arxiv-2211.08120».rank_contamWithinCov_sub_le`.
* `\label{eq:B_contam}`: `Papers.«arxiv-2211.08120».contamBetweenCov_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2211_08120

/-! ### Single-group probabilistic contamination model -/

section SingleGroupProbabilistic

variable {Ω : Type*} {d : ℕ}

/-- The contaminated random vector `(1 - Ωind ω) • X ω + Ωind ω • Xc ω` obtained by switching
between a clean random vector `X` and a contaminating random vector `Xc` according to a
`{0, 1}`-valued indicator `Ωind`. -/
def contaminatedRV (Ωind : Ω → ℝ) (X Xc : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - Ωind ω) • X ω + Ωind ω • Xc ω

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contaminatedRV`. -/
theorem contaminatedRV_def (Ωind : Ω → ℝ) (X Xc : Ω → EuclideanSpace ℝ (Fin d)) :
    contaminatedRV Ωind X Xc = fun ω ↦ (1 - Ωind ω) • X ω + Ωind ω • Xc ω := by rfl

@[simp, grind =] theorem contaminatedRV_apply (Ωind : Ω → ℝ)
    (X Xc : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    contaminatedRV Ωind X Xc ω = (1 - Ωind ω) • X ω + Ωind ω • Xc ω := by rfl

private lemma integrable_bernoulliIndicator [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωind : Ω → ℝ} (hΩm : Measurable Ωind)
    (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1) :
    Integrable Ωind P := by
  refine Integrable.of_bound hΩm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rcases hΩ01 ω with h | h <;> simp [h]

private lemma integral_one_sub_bernoulli [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωind : Ω → ℝ} {ε : ℝ}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hΩint : ∫ ω, Ωind ω ∂P = ε) :
    ∫ ω, (1 - Ωind ω) ∂P = 1 - ε := by
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_bernoulliIndicator hΩm hΩ01),
    integral_const, probReal_univ, one_smul, hΩint]

private lemma coord_memLp [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  simpa only [EuclideanSpace.coe_proj] using
    hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma integral_coord [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Integrable X P) (i : Fin d) :
    ∫ ω, X ω i ∂P = (∫ ω, X ω ∂P) i := by
  simpa only [EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX

private lemma memLp_contaminatedRV_aux [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ≥0∞}
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hX : MemLp X q P) (hXc : MemLp Xc q P) :
    MemLp (contaminatedRV Ωind X Xc) q P := by
  have h1 : MemLp (fun ω ↦ (1 - Ωind ω) • X ω) q P := by
    refine hX.norm.mono'
      ((measurable_const.sub hΩm).aestronglyMeasurable.smul hX.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hΩ01 ω with h | h <;> simp [h]
  have h2 : MemLp (fun ω ↦ Ωind ω • Xc ω) q P := by
    refine hXc.norm.mono' (hΩm.aestronglyMeasurable.smul hXc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hΩ01 ω with h | h <;> simp [h]
  exact h1.add h2

/-- A `{0, 1}`-switched contamination of two integrable random vectors is integrable. -/
theorem integrable_contaminatedRV [MeasurableSpace Ω] {P : Measure Ω}
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hX : Integrable X P) (hXc : Integrable Xc P) :
    Integrable (contaminatedRV Ωind X Xc) P :=
  memLp_one_iff_integrable.mp (memLp_contaminatedRV_aux hΩm hΩ01
    (memLp_one_iff_integrable.mpr hX) (memLp_one_iff_integrable.mpr hXc))

/-- A `{0, 1}`-switched contamination of two square-integrable random vectors is
square-integrable. -/
theorem memLp_contaminatedRV [MeasurableSpace Ω] {P : Measure Ω}
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hX : MemLp X 2 P) (hXc : MemLp Xc 2 P) :
    MemLp (contaminatedRV Ωind X Xc) 2 P :=
  memLp_contaminatedRV_aux hΩm hΩ01 hX hXc

/-- The entrywise covariance matrix of a Euclidean-valued random vector `X` under a measure `P`. -/
noncomputable def rvCovMatrix [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».rvCovMatrix`. -/
theorem rvCovMatrix_def [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    rvCovMatrix P X = fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by rfl

@[simp, grind =] theorem rvCovMatrix_apply [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rvCovMatrix P X i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by rfl

/-- The covariance matrix of a random vector is symmetric. -/
theorem rvCovMatrix_transpose [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    (rvCovMatrix P X)ᵀ = rvCovMatrix P X := by ext i j; exact covariance_comm _ _

/-- For any almost-everywhere measurable (in particular, measurable) random vector `X`, the
entrywise covariance matrix `rvCovMatrix P X` coincides with `TauCeti.covMatrix (P.map X)`. -/
theorem rvCovMatrix_eq_covMatrix_map [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) :
    rvCovMatrix P X = TauCeti.covMatrix (P.map X) := by
  ext i j
  simpa only [rvCovMatrix_apply, TauCeti.covMatrix_apply, EuclideanSpace.coe_proj,
    Function.comp_def] using
    (covariance_map_fun (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable hX).symm

/-- Expectation of a Bernoulli-contaminated random vector:
`E[Z] = (1 - ε) • E[X] + ε • E[Xc]`. -/
theorem integral_contaminatedRV [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hΩint : ∫ ω, Ωind ω ∂P = ε)
    (hX : Integrable X P) (hXc : Integrable Xc P)
    (hIndX : IndepFun Ωind X P) (hIndXc : IndepFun Ωind Xc P) :
    ∫ ω, contaminatedRV Ωind X Xc ω ∂P =
      (1 - ε) • (∫ ω, X ω ∂P) + ε • (∫ ω, Xc ω ∂P) := by
  have hΩ_int : Integrable Ωind P := integrable_bernoulliIndicator hΩm hΩ01
  have h1Ω_int : Integrable (fun ω ↦ 1 - Ωind ω) P := (integrable_const (1 : ℝ)).sub hΩ_int
  have hInd1X : IndepFun (fun ω ↦ 1 - Ωind ω) X P :=
    hIndX.comp (measurable_const.sub measurable_id) measurable_id
  have hterm1 : Integrable (fun ω ↦ (1 - Ωind ω) • X ω) P := hInd1X.integrable_smul h1Ω_int hX
  have hterm2 : Integrable (fun ω ↦ Ωind ω • Xc ω) P := hIndXc.integrable_smul hΩ_int hXc
  simp_rw [contaminatedRV_apply]
  rw [integral_add hterm1 hterm2,
    hInd1X.integral_fun_smul_eq_smul_integral h1Ω_int.aestronglyMeasurable hX.aestronglyMeasurable,
    hIndXc.integral_fun_smul_eq_smul_integral hΩ_int.aestronglyMeasurable hXc.aestronglyMeasurable,
    integral_one_sub_bernoulli hΩm hΩ01 hΩint, hΩint]

/-- Additive perturbation form of the expectation of a Bernoulli-contaminated random vector:
`E[Z] = E[X] + ε • (E[Xc] - E[X])`. -/
theorem integral_contaminatedRV_eq_add_smul [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hΩint : ∫ ω, Ωind ω ∂P = ε)
    (hX : Integrable X P) (hXc : Integrable Xc P)
    (hIndX : IndepFun Ωind X P) (hIndXc : IndepFun Ωind Xc P) :
    ∫ ω, contaminatedRV Ωind X Xc ω ∂P =
      (∫ ω, X ω ∂P) + ε • ((∫ ω, Xc ω ∂P) - ∫ ω, X ω ∂P) := by
  rw [integral_contaminatedRV hΩm hΩ01 hΩint hX hXc hIndX hIndXc]; module

/-- Covariance matrix of a Bernoulli-contaminated random vector:
`Var(Z) = ε • Var(Xc) + (1 - ε) • Var(X) + (ε * (1 - ε)) • Δ Δᵀ`, where `Δ = E[Xc] - E[X]`. -/
theorem covMatrix_contaminatedRV [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hΩint : ∫ ω, Ωind ω ∂P = ε)
    (hX : MemLp X 2 P) (hXc : MemLp Xc 2 P)
    (hIndX : IndepFun Ωind X P) (hIndXc : IndepFun Ωind Xc P) :
    rvCovMatrix P (contaminatedRV Ωind X Xc) =
      ε • rvCovMatrix P Xc + (1 - ε) • rvCovMatrix P X +
        (ε * (1 - ε)) • Matrix.vecMulVec
          ((∫ ω, Xc ω ∂P) - ∫ ω, X ω ∂P).ofLp ((∫ ω, Xc ω ∂P) - ∫ ω, X ω ∂P).ofLp := by
  let Z := contaminatedRV Ωind X Xc
  have hZ : MemLp Z 2 P := memLp_contaminatedRV hΩm hΩ01 hX hXc
  have hΩ_int : Integrable Ωind P := integrable_bernoulliIndicator hΩm hΩ01
  have h1Ω_int : Integrable (fun ω ↦ 1 - Ωind ω) P := (integrable_const (1 : ℝ)).sub hΩ_int
  have h1Ω_eval : ∫ ω, (1 - Ωind ω) ∂P = 1 - ε := integral_one_sub_bernoulli hΩm hΩ01 hΩint
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hXc_int : Integrable Xc P := hXc.integrable one_le_two
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hZ_mean : ∫ ω, Z ω ∂P = (1 - ε) • (∫ ω, X ω ∂P) + ε • (∫ ω, Xc ω ∂P) :=
    integral_contaminatedRV hΩm hΩ01 hΩint hX_int hXc_int hIndX hIndXc
  ext i j
  have hXij_int : Integrable (fun ω ↦ X ω i * X ω j) P :=
    (coord_memLp hX i).integrable_mul (coord_memLp hX j)
  have hXcij_int : Integrable (fun ω ↦ Xc ω i * Xc ω j) P :=
    (coord_memLp hXc i).integrable_mul (coord_memLp hXc j)
  have hprod_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable
  have hInd1 : IndepFun (fun ω ↦ 1 - Ωind ω) (fun ω ↦ X ω i * X ω j) P :=
    hIndX.comp (measurable_const.sub measurable_id) hprod_meas
  have hInd2 : IndepFun Ωind (fun ω ↦ Xc ω i * Xc ω j) P := hIndXc.comp measurable_id hprod_meas
  have hZprod_eq : (fun ω ↦ Z ω i * Z ω j) =
      fun ω ↦ (1 - Ωind ω) * (X ω i * X ω j) + Ωind ω * (Xc ω i * Xc ω j) := by
    funext ω; simp only [Z, contaminatedRV_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hΩ01 ω with h | h <;> simp [h]
  have hZprod_int : ∫ ω, Z ω i * Z ω j ∂P =
      (1 - ε) * (∫ ω, X ω i * X ω j ∂P) + ε * (∫ ω, Xc ω i * Xc ω j ∂P) := by
    have hint1 : Integrable (fun ω ↦ (1 - Ωind ω) * (X ω i * X ω j)) P :=
      hInd1.integrable_mul h1Ω_int hXij_int
    have hint2 : Integrable (fun ω ↦ Ωind ω * (Xc ω i * Xc ω j)) P :=
      hInd2.integrable_mul hΩ_int hXcij_int
    rw [hZprod_eq, integral_add hint1 hint2,
      hInd1.integral_fun_mul_eq_mul_integral h1Ω_int.aestronglyMeasurable
        hXij_int.aestronglyMeasurable,
      hInd2.integral_fun_mul_eq_mul_integral hΩ_int.aestronglyMeasurable
        hXcij_int.aestronglyMeasurable, h1Ω_eval, hΩint]
  simp only [rvCovMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
  rw [covariance_eq_sub (coord_memLp hZ i) (coord_memLp hZ j),
    covariance_eq_sub (coord_memLp hX i) (coord_memLp hX j),
    covariance_eq_sub (coord_memLp hXc i) (coord_memLp hXc j)]
  change (∫ ω, Z ω i * Z ω j ∂P) - (∫ ω, Z ω i ∂P) * (∫ ω, Z ω j ∂P) = _
  rw [hZprod_int, integral_coord hZ_int i, integral_coord hZ_int j, hZ_mean,
    integral_coord hX_int i, integral_coord hX_int j,
    integral_coord hXc_int i, integral_coord hXc_int j]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change _ = ε * ((∫ ω, Xc ω i * Xc ω j ∂P) - (∫ ω, Xc ω ∂P) i * (∫ ω, Xc ω ∂P) j) +
      (1 - ε) * ((∫ ω, X ω i * X ω j ∂P) - (∫ ω, X ω ∂P) i * (∫ ω, X ω ∂P) j) +
      ε * (1 - ε) *
        (((∫ ω, Xc ω ∂P) i - (∫ ω, X ω ∂P) i) * ((∫ ω, Xc ω ∂P) j - (∫ ω, X ω ∂P) j))
  ring

/-- Additive perturbation form of the covariance matrix of a Bernoulli-contaminated random vector:
`Var(Z) = Var(X) + ε • (Var(Xc) - Var(X)) + (ε * (1 - ε)) • Δ Δᵀ`. -/
theorem covMatrix_contaminatedRV_eq_add [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωind : Ω → ℝ} {X Xc : Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : Measurable Ωind) (hΩ01 : ∀ ω, Ωind ω = 0 ∨ Ωind ω = 1)
    (hΩint : ∫ ω, Ωind ω ∂P = ε)
    (hX : MemLp X 2 P) (hXc : MemLp Xc 2 P)
    (hIndX : IndepFun Ωind X P) (hIndXc : IndepFun Ωind Xc P) :
    rvCovMatrix P (contaminatedRV Ωind X Xc) =
      rvCovMatrix P X + ε • (rvCovMatrix P Xc - rvCovMatrix P X) +
        (ε * (1 - ε)) • Matrix.vecMulVec
          ((∫ ω, Xc ω ∂P) - ∫ ω, X ω ∂P).ofLp ((∫ ω, Xc ω ∂P) - ∫ ω, X ω ∂P).ofLp := by
  rw [covMatrix_contaminatedRV hΩm hΩ01 hΩint hX hXc hIndX hIndXc]; module

end SingleGroupProbabilistic

/-! ### Multi-group contaminated mixture scatter matrices -/

section MultiGroupContamination

variable {g d : ℕ}

private lemma posSemidef_vecMulVec_self (u : Fin d → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u

/-- Group mean shift `Δ_j = μc_j - μ_j` between the contaminating and clean group means. -/
def meanShift (μ μc : Fin g → (Fin d → ℝ)) (j : Fin g) : Fin d → ℝ :=
  μc j - μ j

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».meanShift`. -/
theorem meanShift_def (μ μc : Fin g → (Fin d → ℝ)) (j : Fin g) :
    meanShift μ μc j = μc j - μ j := by rfl

@[simp, grind =] theorem meanShift_apply (μ μc : Fin g → (Fin d → ℝ)) (j : Fin g) (i : Fin d) :
    meanShift μ μc j i = μc j i - μ j i := by rfl

@[simp, grind =] theorem meanShift_self (μ : Fin g → (Fin d → ℝ)) (j : Fin g) :
    meanShift μ μ j = 0 := sub_self (μ j)

/-- Weighted average mean shift `Δ̄ = ∑ j, w_j • (μc_j - μ_j)` across groups. -/
def avgMeanShift (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) : Fin d → ℝ :=
  ∑ j, w j • meanShift μ μc j

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».avgMeanShift`. -/
theorem avgMeanShift_def (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) :
    avgMeanShift w μ μc = ∑ j, w j • meanShift μ μc j := by rfl

@[simp, grind =] theorem avgMeanShift_apply (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (i : Fin d) :
    avgMeanShift w μ μc i = ∑ j, w j * (μc j i - μ j i) := by
  simp [avgMeanShift_def]

@[simp, grind =] theorem avgMeanShift_self (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ)) :
    avgMeanShift w μ μ = 0 := by simp [avgMeanShift_def]

/-- Group center offset `δ_j = μ_j - ∑ i, w_i • μ_i` relative to the clean overall mean. -/
def groupCenterOffset (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ)) (j : Fin g) : Fin d → ℝ :=
  μ j - ∑ i, w i • μ i

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».groupCenterOffset`. -/
theorem groupCenterOffset_def (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ)) (j : Fin g) :
    groupCenterOffset w μ j = μ j - ∑ i, w i • μ i := by rfl

@[simp, grind =] theorem groupCenterOffset_apply (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ))
    (j : Fin g) (k : Fin d) :
    groupCenterOffset w μ j k = μ j k - ∑ i, w i * μ i k := by simp [groupCenterOffset_def]

/-- Contaminated mean vector `μ_j + ε • (μc_j - μ_j)` of group `j` at contamination level `ε`. -/
def contamGroupMean (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) (j : Fin g) : Fin d → ℝ :=
  μ j + ε • (μc j - μ j)

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contamGroupMean`. -/
theorem contamGroupMean_def (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) (j : Fin g) :
    contamGroupMean μ μc ε j = μ j + ε • (μc j - μ j) := by rfl

@[simp, grind =] theorem contamGroupMean_apply (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ)
    (j : Fin g) (i : Fin d) :
    contamGroupMean μ μc ε j i = μ j i + ε * (μc j i - μ j i) := by rfl

@[simp, grind =] theorem contamGroupMean_zero (μ μc : Fin g → (Fin d → ℝ)) (j : Fin g) :
    contamGroupMean μ μc 0 j = μ j := by simp [contamGroupMean_def]

/-- Contaminated covariance matrix `S_j + ε • (Sc_j - S_j) + (ε * (1 - ε)) • Δ_j Δ_jᵀ` of
group `j` at contamination level `ε`. -/
def contamGroupCov (μ μc : Fin g → (Fin d → ℝ)) (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) (j : Fin g) : Matrix (Fin d) (Fin d) ℝ :=
  S j + ε • (Sc j - S j) + (ε * (1 - ε)) • Matrix.vecMulVec (μc j - μ j) (μc j - μ j)

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contamGroupCov`. -/
theorem contamGroupCov_def (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (j : Fin g) :
    contamGroupCov μ μc S Sc ε j =
      S j + ε • (Sc j - S j) + (ε * (1 - ε)) • Matrix.vecMulVec (μc j - μ j) (μc j - μ j) := by
  rfl

@[simp, grind =] theorem contamGroupCov_apply (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (j : Fin g) (i k : Fin d) :
    contamGroupCov μ μc S Sc ε j i k =
      S j i k + ε * (Sc j i k - S j i k) +
        (ε * (1 - ε)) * ((μc j i - μ j i) * (μc j k - μ j k)) := by rfl

@[simp, grind =] theorem contamGroupCov_zero (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j : Fin g) :
    contamGroupCov μ μc S Sc 0 j = S j := by simp [contamGroupCov_def]

/-- Contaminated overall mixture mean `∑ j, w_j • contamGroupMean μ μc ε j`. -/
def contamOverallMean (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) : Fin d → ℝ :=
  ∑ j, w j • contamGroupMean μ μc ε j

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contamOverallMean`. -/
theorem contamOverallMean_def (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    contamOverallMean w μ μc ε = ∑ j, w j • contamGroupMean μ μc ε j := by rfl

@[simp, grind =] theorem contamOverallMean_apply (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (ε : ℝ) (i : Fin d) :
    contamOverallMean w μ μc ε i = ∑ j, w j * (μ j i + ε * (μc j i - μ j i)) := by
  simp [contamOverallMean_def]

@[simp, grind =] theorem contamOverallMean_zero (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) :
    contamOverallMean w μ μc 0 = ∑ j, w j • μ j := by simp [contamOverallMean_def]

/-- Contaminated theoretical within-class covariance matrix
`W_Z = ∑ j, w_j • contamGroupCov μ μc S Sc ε j`. -/
def contamWithinCov (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, w j • contamGroupCov μ μc S Sc ε j

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contamWithinCov`. -/
theorem contamWithinCov_def (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    contamWithinCov w μ μc S Sc ε = ∑ j, w j • contamGroupCov μ μc S Sc ε j := by rfl

@[simp, grind =] theorem contamWithinCov_apply (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (i k : Fin d) :
    contamWithinCov w μ μc S Sc ε i k =
      ∑ j, w j * (S j i k + ε * (Sc j i k - S j i k) +
        (ε * (1 - ε)) * ((μc j i - μ j i) * (μc j k - μ j k))) := by
  simp only [contamWithinCov_def, Matrix.sum_apply, Matrix.smul_apply, contamGroupCov_apply,
    smul_eq_mul]

@[simp, grind =] theorem contamWithinCov_zero (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    contamWithinCov w μ μc S Sc 0 = ∑ j, w j • S j := by simp [contamWithinCov_def]

/-- Contaminated theoretical between-class covariance matrix
`B_Z = ∑ j, w_j • (μ_{Z,j} - μ_Z)(μ_{Z,j} - μ_Z)ᵀ`. -/
def contamBetweenCov (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, w j • Matrix.vecMulVec
    (contamGroupMean μ μc ε j - contamOverallMean w μ μc ε)
    (contamGroupMean μ μc ε j - contamOverallMean w μ μc ε)

/-- Definitional unfolding of `Papers.«arxiv-2211.08120».contamBetweenCov`. -/
theorem contamBetweenCov_def (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    contamBetweenCov w μ μc ε =
      ∑ j, w j • Matrix.vecMulVec
        (contamGroupMean μ μc ε j - contamOverallMean w μ μc ε)
        (contamGroupMean μ μc ε j - contamOverallMean w μ μc ε) := by rfl

@[simp, grind =] theorem contamBetweenCov_apply (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (ε : ℝ) (i k : Fin d) :
    contamBetweenCov w μ μc ε i k =
      ∑ j, w j *
        ((μ j i + ε * (μc j i - μ j i) - ∑ l, w l * (μ l i + ε * (μc l i - μ l i))) *
         (μ j k + ε * (μc j k - μ j k) - ∑ l, w l * (μ l k + ε * (μc l k - μ l k)))) := by
  simp only [contamBetweenCov_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, contamGroupMean_apply, contamOverallMean_apply, smul_eq_mul]

@[simp, grind =] theorem contamBetweenCov_zero (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) :
    contamBetweenCov w μ μc 0 =
      ∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j) := by
  simp [contamBetweenCov_def, groupCenterOffset_def]

/-- Perturbation formula for the contaminated overall mean:
`E[Z] = μ + ε • Δ̄`. -/
theorem contamOverallMean_eq (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    contamOverallMean w μ μc ε = (∑ j, w j • μ j) + ε • avgMeanShift w μ μc := by
  ext i
  simp only [contamOverallMean_apply, avgMeanShift_apply, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Perturbation formula for the contaminated theoretical within-class covariance matrix:
`W_Z = W + ε • ∑ j, w_j • (Sc_j - S_j) + (ε * (1 - ε)) • ∑ j, w_j • Δ_j Δ_jᵀ`. -/
theorem contamWithinCov_eq (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    contamWithinCov w μ μc S Sc ε =
      (∑ j, w j • S j) + ε • (∑ j, w j • (Sc j - S j)) +
        (ε * (1 - ε)) •
          (∑ j, w j • Matrix.vecMulVec (meanShift μ μc j) (meanShift μ μc j)) := by
  ext i k
  simp only [contamWithinCov_apply, meanShift_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- When every group's contaminating covariance matrix matches its clean covariance matrix
(`Sc j = S j` for all `j`), the perturbation `W_Z - W` has rank at most the number of groups `g`. -/
theorem rank_contamWithinCov_sub_le (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (hSc : ∀ j, Sc j = S j) :
    (contamWithinCov w μ μc S Sc ε - ∑ j, w j • S j).rank ≤ g := by
  let A : Matrix (Fin d) (Fin g) ℝ :=
    Matrix.of fun i j ↦ (ε * (1 - ε) * w j) * meanShift μ μc j i
  let B : Matrix (Fin g) (Fin d) ℝ := Matrix.of fun j k ↦ meanShift μ μc j k
  have hfac : contamWithinCov w μ μc S Sc ε - ∑ j, w j • S j = A * B := by
    rw [contamWithinCov_eq]
    have hzero : (∑ j, w j • (Sc j - S j)) = 0 := by simp [hSc]
    rw [hzero, smul_zero, add_zero, add_sub_cancel_left]; ext i k
    simp only [A, B, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac]; exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

private lemma vecMulVec_add_smul_self (a b : Fin d → ℝ) (ε : ℝ) :
    Matrix.vecMulVec (a + ε • b) (a + ε • b) =
      Matrix.vecMulVec a a + ε • (Matrix.vecMulVec a b + Matrix.vecMulVec b a) +
        ε ^ 2 • Matrix.vecMulVec b b := by
  ext i k
  simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Perturbation formula for the contaminated theoretical between-class covariance matrix:
`B_Z = B + ε • ∑ j, w_j • (δ_j (Δ_j - Δ̄)ᵀ + (Δ_j - Δ̄) δ_jᵀ)`
`+ ε² • ∑ j, w_j • (Δ_j - Δ̄)(Δ_j - Δ̄)ᵀ`. -/
theorem contamBetweenCov_eq (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    contamBetweenCov w μ μc ε =
      (∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j)) +
      ε • (∑ j, w j •
        (Matrix.vecMulVec (groupCenterOffset w μ j) (meanShift μ μc j - avgMeanShift w μ μc) +
         Matrix.vecMulVec (meanShift μ μc j - avgMeanShift w μ μc) (groupCenterOffset w μ j))) +
      ε ^ 2 • (∑ j, w j •
        Matrix.vecMulVec (meanShift μ μc j - avgMeanShift w μ μc)
          (meanShift μ μc j - avgMeanShift w μ μc)) := by
  rw [contamBetweenCov_def]
  have hdiff (j : Fin g) :
      contamGroupMean μ μc ε j - contamOverallMean w μ μc ε =
        groupCenterOffset w μ j + ε • (meanShift μ μc j - avgMeanShift w μ μc) := by
    rw [contamGroupMean_def, contamOverallMean_eq, groupCenterOffset_def, meanShift_def]; module
  simp_rw [hdiff, vecMulVec_add_smul_self]; ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The contaminated between-class covariance matrix is symmetric. -/
theorem isSymm_contamBetweenCov (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    (contamBetweenCov w μ μc ε).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, contamBetweenCov_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The contaminated between-class covariance matrix is positive semidefinite for nonnegative
weights. -/
theorem posSemidef_contamBetweenCov {w : Fin g → ℝ} (hw : ∀ j, 0 ≤ w j)
    (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ) :
    (contamBetweenCov w μ μc ε).PosSemidef := by
  rw [contamBetweenCov_def]
  exact Matrix.posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul (hw j)

/-- The contaminated within-class covariance matrix is symmetric when all clean and contaminating
group covariance matrices are symmetric. -/
theorem isSymm_contamWithinCov (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    {S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).IsSymm) (hSc : ∀ j, (Sc j).IsSymm) (ε : ℝ) :
    (contamWithinCov w μ μc S Sc ε).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, contamWithinCov_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show S j k i = S j i k from congr_fun₂ (hS j).eq i k,
    show Sc j k i = Sc j i k from congr_fun₂ (hSc j).eq i k]
  ring

/-- The contaminated within-class covariance matrix is positive semidefinite for nonnegative
weights, contamination fraction `ε ∈ [0, 1]`, and positive-semidefinite clean and contaminating
group covariances. -/
theorem posSemidef_contamWithinCov {w : Fin g → ℝ} (hw : ∀ j, 0 ≤ w j)
    (μ μc : Fin g → (Fin d → ℝ)) {S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosSemidef) (hSc : ∀ j, (Sc j).PosSemidef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (contamWithinCov w μ μc S Sc ε).PosSemidef := by
  rw [contamWithinCov_def]
  refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
  have hgroup : (contamGroupCov μ μc S Sc ε j).PosSemidef := by
    have hEq : contamGroupCov μ μc S Sc ε j =
        (1 - ε) • S j + ε • Sc j +
          (ε * (1 - ε)) • Matrix.vecMulVec (μc j - μ j) (μc j - μ j) := by
      rw [contamGroupCov_def]; module
    rw [hEq]
    exact (((hS j).smul (sub_nonneg.mpr hε1)).add ((hSc j).smul hε0)).add
      ((posSemidef_vecMulVec_self _).smul (mul_nonneg hε0 (sub_nonneg.mpr hε1)))
  exact hgroup.smul (hw j)

end MultiGroupContamination

end Papers.arxiv_2211_08120
