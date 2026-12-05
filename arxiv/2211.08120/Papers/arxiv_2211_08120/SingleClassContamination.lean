module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v1,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2211_08120.ContaminationModel
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Analysis.Matrix.Order
import TauCeti.Probability.Moments.Mixture

/-!
# Probabilistic Realization Bridge and Single-Class Contamination Asymptotics

This module builds on `Papers.«arxiv-2211.08120».ContaminationModel` under standard Lean axioms
to formalize:

1. **Probabilistic realization bridge**: linking group-level Bernoulli-contaminated random vectors
   and `TauCeti.Probability.finiteMixtureMeasure` to `contamOverallMean`, `contamWithinCov`, and
   `contamBetweenCov`.
2. **Single-class contamination specialization and first-order asymptotics**: exact perturbation
   formulas and $o(\varepsilon)$ expansions as $\varepsilon \to 0$ (in the spectral norm) when only
   a single group is contaminated, together with a concrete counterexample for the subscriptless
   expression in `\label{eq:cont-oneclass}`.

## Main declarations

* `Papers.«arxiv-2211.08120».integral_contaminatedRV_eq_contamGroupMean`,
  `Papers.«arxiv-2211.08120».rvCovMatrix_contaminatedRV_eq_contamGroupCov`,
  `Papers.«arxiv-2211.08120».mixtureMean_contaminatedRV_eq_contamOverallMean`,
  `Papers.«arxiv-2211.08120».mixtureWithinCov_contaminatedRV_eq_contamWithinCov`,
  `Papers.«arxiv-2211.08120».mixtureBetweenCov_contaminatedRV_eq_contamBetweenCov`,
  `Papers.«arxiv-2211.08120».integral_finiteMixtureMeasure_contaminatedRV`,
  `Papers.«arxiv-2211.08120».covMatrix_finiteMixtureMeasure_contaminatedRV`: probabilistic
  realization bridge from group-level contaminated random vectors and
  `TauCeti.Probability.finiteMixtureMeasure` to the contaminated mixture mean and covariance
  decomposition.
* `Papers.«arxiv-2211.08120».avgMeanShift_singleClass`,
  `Papers.«arxiv-2211.08120».sum_groupCenterOffset_eq_zero`,
  `Papers.«arxiv-2211.08120».sum_erase_groupCenterOffset`,
  `Papers.«arxiv-2211.08120».contamWithinCov_singleClass`,
  `Papers.«arxiv-2211.08120».contamBetweenCov_singleClass`,
  `Papers.«arxiv-2211.08120».contamWithinCov_singleClass_isLittleO`,
  `Papers.«arxiv-2211.08120».contamBetweenCov_singleClass_isLittleO`: exact and asymptotic
  $o(\varepsilon)$ single-class contamination formulas.
* `Papers.«arxiv-2211.08120».errata_contOneClass_sigma_vs_sigma1_counterexample`: counterexample
  showing that replacing the group covariance $\boldsymbol{\Sigma}_1$ by the total covariance
  $\boldsymbol{\Sigma} = \mathbf{W} + \mathbf{B}$ invalidates the $o(\varepsilon)$ expansion.

## Source correspondence

From `arXiv:2211.08120v1` (`RobTRatios_v2.tex`, Section 3.1):

* `\label{eq:Bc_5}`: `Papers.«arxiv-2211.08120».mixtureMean_contaminatedRV_eq_contamOverallMean`,
  `Papers.«arxiv-2211.08120».integral_finiteMixtureMeasure_contaminatedRV`.
* `\label{eq:W_contam}`, `\label{eq:B_contam}`:
  `Papers.«arxiv-2211.08120».mixtureWithinCov_contaminatedRV_eq_contamWithinCov`,
  `Papers.«arxiv-2211.08120».mixtureBetweenCov_contaminatedRV_eq_contamBetweenCov`,
  `Papers.«arxiv-2211.08120».covMatrix_finiteMixtureMeasure_contaminatedRV`.
* `\label{eq:cont-oneclass}` (with ${}^c\boldsymbol{\Sigma}_1 - \boldsymbol{\Sigma}_1$):
  `Papers.«arxiv-2211.08120».contamWithinCov_singleClass`,
  `Papers.«arxiv-2211.08120».contamBetweenCov_singleClass`,
  `Papers.«arxiv-2211.08120».contamWithinCov_singleClass_isLittleO`,
  `Papers.«arxiv-2211.08120».contamBetweenCov_singleClass_isLittleO`, and
  `Papers.«arxiv-2211.08120».errata_contOneClass_sigma_vs_sigma1_counterexample`.

## Formalization notes

In `arXiv:2211.08120v1` (`RobTRatios_v2.tex`, `\label{eq:cont-oneclass}`), the first-order expansion
for the single-class contaminated within-class covariance matrix writes
$({}^c\boldsymbol{\Sigma}_1 - \boldsymbol{\Sigma})$ rather than
$({}^c\boldsymbol{\Sigma}_1 - \boldsymbol{\Sigma}_1)$, omitting the subscript $1$ on the
uncontaminated covariance matrix of the contaminated group. Since $\boldsymbol{\Sigma} =
\mathbf{W} + \mathbf{B}$ denotes the total mixture covariance matrix, the two expressions differ
whenever $\boldsymbol{\Sigma} \ne \boldsymbol{\Sigma}_1$, in which case the subscriptless
expression does not agree with $\mathbf{W}_Z$ up to $o(\varepsilon)$. The statement formalized
here uses ${}^c\boldsymbol{\Sigma}_1 - \boldsymbol{\Sigma}_1$ (consistent with
`\label{eq:W_contam}`), and
`Papers.«arxiv-2211.08120».errata_contOneClass_sigma_vs_sigma1_counterexample` exhibits an
explicit non-degenerate two-group counterexample for the subscriptless expression.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2211_08120

/-! ### Probabilistic realization bridge -/

section ProbabilisticBridge

variable {Ω : Type*} [MeasurableSpace Ω] {g d : ℕ}

private lemma coord_memLp {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  simpa only [EuclideanSpace.coe_proj] using
    hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma integral_coord {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Integrable X P) (i : Fin d) :
    ∫ ω, X ω i ∂P = (∫ ω, X ω ∂P) i := by
  simpa only [EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX

/-- The expectation of each group's contaminated random vector matches `contamGroupMean`. -/
theorem integral_contaminatedRV_eq_contamGroupMean {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωind : Fin g → Ω → ℝ} {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (j : Fin g) (hΩm : Measurable (Ωind j)) (hΩ01 : ∀ ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∫ ω, Ωind j ω ∂P = ε)
    (hX : Integrable (X j) P) (hXc : Integrable (Xc j) P)
    (hIndX : IndepFun (Ωind j) (X j) P) (hIndXc : IndepFun (Ωind j) (Xc j) P) :
    (∫ ω, contaminatedRV (Ωind j) (X j) (Xc j) ω ∂P).ofLp =
      contamGroupMean (fun i ↦ (∫ ω, X i ω ∂P).ofLp) (fun i ↦ (∫ ω, Xc i ω ∂P).ofLp) ε j := by
  rw [integral_contaminatedRV_eq_add_smul hΩm hΩ01 hΩint hX hXc hIndX hIndXc,
    contamGroupMean_def, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub]

/-- The covariance matrix of each group's contaminated random vector matches `contamGroupCov`. -/
theorem rvCovMatrix_contaminatedRV_eq_contamGroupCov {P : Measure Ω} [IsProbabilityMeasure P]
    {Ωind : Fin g → Ω → ℝ} {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (j : Fin g) (hΩm : Measurable (Ωind j)) (hΩ01 : ∀ ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∫ ω, Ωind j ω ∂P = ε)
    (hX : MemLp (X j) 2 P) (hXc : MemLp (Xc j) 2 P)
    (hIndX : IndepFun (Ωind j) (X j) P) (hIndXc : IndepFun (Ωind j) (Xc j) P) :
    rvCovMatrix P (contaminatedRV (Ωind j) (X j) (Xc j)) =
      contamGroupCov (fun i ↦ (∫ ω, X i ω ∂P).ofLp) (fun i ↦ (∫ ω, Xc i ω ∂P).ofLp)
        (fun i ↦ rvCovMatrix P (X i)) (fun i ↦ rvCovMatrix P (Xc i)) ε j := by
  rw [covMatrix_contaminatedRV_eq_add hΩm hΩ01 hΩint hX hXc hIndX hIndXc, contamGroupCov_def,
    WithLp.ofLp_sub]

/-- The mixture mean of group-level contaminated random vectors agrees with `contamOverallMean`. -/
theorem mixtureMean_contaminatedRV_eq_contamOverallMean {P : Measure Ω} [IsProbabilityMeasure P]
    (w : Fin g → ℝ) {Ωind : Fin g → Ω → ℝ} {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : ∀ j, Measurable (Ωind j)) (hΩ01 : ∀ j ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∀ j, ∫ ω, Ωind j ω ∂P = ε)
    (hX : ∀ j, Integrable (X j) P) (hXc : ∀ j, Integrable (Xc j) P)
    (hIndX : ∀ j, IndepFun (Ωind j) (X j) P) (hIndXc : ∀ j, IndepFun (Ωind j) (Xc j) P) :
    ∑ j, w j • (∫ ω, contaminatedRV (Ωind j) (X j) (Xc j) ω ∂P).ofLp =
      contamOverallMean w (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp) ε := by
  rw [contamOverallMean_def]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (w j • ·)
    (integral_contaminatedRV_eq_contamGroupMean j (hΩm j) (hΩ01 j) (hΩint j) (hX j) (hXc j)
      (hIndX j) (hIndXc j))

/-- The mixture within-class covariance of group-level contaminated random vectors agrees with
`contamWithinCov`. -/
theorem mixtureWithinCov_contaminatedRV_eq_contamWithinCov {P : Measure Ω} [IsProbabilityMeasure P]
    (w : Fin g → ℝ) {Ωind : Fin g → Ω → ℝ} {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : ∀ j, Measurable (Ωind j)) (hΩ01 : ∀ j ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∀ j, ∫ ω, Ωind j ω ∂P = ε)
    (hX : ∀ j, MemLp (X j) 2 P) (hXc : ∀ j, MemLp (Xc j) 2 P)
    (hIndX : ∀ j, IndepFun (Ωind j) (X j) P) (hIndXc : ∀ j, IndepFun (Ωind j) (Xc j) P) :
    ∑ j, w j • rvCovMatrix P (contaminatedRV (Ωind j) (X j) (Xc j)) =
      contamWithinCov w (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp)
        (fun j ↦ rvCovMatrix P (X j)) (fun j ↦ rvCovMatrix P (Xc j)) ε := by
  rw [contamWithinCov_def]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (w j • ·)
    (rvCovMatrix_contaminatedRV_eq_contamGroupCov j (hΩm j) (hΩ01 j) (hΩint j) (hX j) (hXc j)
      (hIndX j) (hIndXc j))

/-- The mixture between-class covariance of group-level contaminated random vectors agrees with
`contamBetweenCov`. -/
theorem mixtureBetweenCov_contaminatedRV_eq_contamBetweenCov {P : Measure Ω}
    [IsProbabilityMeasure P] (w : Fin g → ℝ) {Ωind : Fin g → Ω → ℝ}
    {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : ∀ j, Measurable (Ωind j)) (hΩ01 : ∀ j ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∀ j, ∫ ω, Ωind j ω ∂P = ε)
    (hX : ∀ j, Integrable (X j) P) (hXc : ∀ j, Integrable (Xc j) P)
    (hIndX : ∀ j, IndepFun (Ωind j) (X j) P) (hIndXc : ∀ j, IndepFun (Ωind j) (Xc j) P) :
    ∑ j, w j • Matrix.vecMulVec
        ((∫ ω, contaminatedRV (Ωind j) (X j) (Xc j) ω ∂P).ofLp -
          ∑ i, w i • (∫ ω, contaminatedRV (Ωind i) (X i) (Xc i) ω ∂P).ofLp)
        ((∫ ω, contaminatedRV (Ωind j) (X j) (Xc j) ω ∂P).ofLp -
          ∑ i, w i • (∫ ω, contaminatedRV (Ωind i) (X i) (Xc i) ω ∂P).ofLp) =
      contamBetweenCov w (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp) ε := by
  rw [contamBetweenCov_def,
    mixtureMean_contaminatedRV_eq_contamOverallMean w hΩm hΩ01 hΩint hX hXc hIndX hIndXc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_contaminatedRV_eq_contamGroupMean j (hΩm j) (hΩ01 j) (hΩint j) (hX j) (hXc j)
    (hIndX j) (hIndXc j)]

/-- The expectation of the finite mixture `finiteMixtureMeasure p (fun j ↦ P.map (Z j))` of
group-level contaminated random vectors agrees with `contamOverallMean`. -/
theorem integral_finiteMixtureMeasure_contaminatedRV {P : Measure Ω} [IsProbabilityMeasure P]
    (p : StdSimplex ℝ≥0 (Fin g)) {Ωind : Fin g → Ω → ℝ}
    {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : ∀ j, Measurable (Ωind j)) (hΩ01 : ∀ j ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∀ j, ∫ ω, Ωind j ω ∂P = ε)
    (hX : ∀ j, Integrable (X j) P) (hXc : ∀ j, Integrable (Xc j) P)
    (hIndX : ∀ j, IndepFun (Ωind j) (X j) P) (hIndXc : ∀ j, IndepFun (Ωind j) (Xc j) P) :
    (∫ z, z ∂TauCeti.Probability.finiteMixtureMeasure p
        (fun j ↦ P.map (contaminatedRV (Ωind j) (X j) (Xc j)))).ofLp =
      contamOverallMean (fun j ↦ (p.weights j : ℝ))
        (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp) ε := by
  let Z : Fin g → Ω → EuclideanSpace ℝ (Fin d) := fun j ↦ contaminatedRV (Ωind j) (X j) (Xc j)
  have hZ (j : Fin g) : Integrable (Z j) P :=
    integrable_contaminatedRV (hΩm j) (hΩ01 j) (hX j) (hXc j)
  have hZm (j : Fin g) : AEMeasurable (Z j) P := (hZ j).aestronglyMeasurable.aemeasurable
  have hmean (j : Fin g) : ∫ z, z ∂P.map (Z j) = ∫ ω, Z j ω ∂P :=
    integral_map (hZm j) aestronglyMeasurable_id
  have hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (TauCeti.Probability.finiteMixtureMeasure p (fun j ↦ P.map (Z j))) :=
    TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun j _ ↦
      (integrable_map_measure aestronglyMeasurable_id (hZm j)).mpr (hZ j)
  rw [show (∫ z, z ∂TauCeti.Probability.finiteMixtureMeasure p (fun j ↦ P.map (Z j))) =
      ∑ j, (p.weights j : ℝ) • ∫ z, z ∂P.map (Z j) from
      TauCeti.Probability.integral_finiteMixtureMeasure hint]
  simp_rw [WithLp.ofLp_sum, WithLp.ofLp_smul, hmean]
  exact mixtureMean_contaminatedRV_eq_contamOverallMean (fun j ↦ (p.weights j : ℝ))
    hΩm hΩ01 hΩint hX hXc hIndX hIndXc

/-- The covariance matrix of the finite mixture `finiteMixtureMeasure p (fun j ↦ P.map (Z j))` of
group-level contaminated random vectors decomposes as `contamWithinCov + contamBetweenCov`. -/
theorem covMatrix_finiteMixtureMeasure_contaminatedRV {P : Measure Ω} [IsProbabilityMeasure P]
    (p : StdSimplex ℝ≥0 (Fin g)) {Ωind : Fin g → Ω → ℝ}
    {X Xc : Fin g → Ω → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hΩm : ∀ j, Measurable (Ωind j)) (hΩ01 : ∀ j ω, Ωind j ω = 0 ∨ Ωind j ω = 1)
    (hΩint : ∀ j, ∫ ω, Ωind j ω ∂P = ε)
    (hX : ∀ j, MemLp (X j) 2 P) (hXc : ∀ j, MemLp (Xc j) 2 P)
    (hIndX : ∀ j, IndepFun (Ωind j) (X j) P) (hIndXc : ∀ j, IndepFun (Ωind j) (Xc j) P) :
    TauCeti.covMatrix (TauCeti.Probability.finiteMixtureMeasure p
        (fun j ↦ P.map (contaminatedRV (Ωind j) (X j) (Xc j)))) =
      contamWithinCov (fun j ↦ (p.weights j : ℝ))
        (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp)
        (fun j ↦ rvCovMatrix P (X j)) (fun j ↦ rvCovMatrix P (Xc j)) ε +
      contamBetweenCov (fun j ↦ (p.weights j : ℝ))
        (fun j ↦ (∫ ω, X j ω ∂P).ofLp) (fun j ↦ (∫ ω, Xc j ω ∂P).ofLp) ε := by
  let Z : Fin g → Ω → EuclideanSpace ℝ (Fin d) := fun j ↦ contaminatedRV (Ωind j) (X j) (Xc j)
  let K : Fin g → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦ P.map (Z j)
  have hZ (j : Fin g) : MemLp (Z j) 2 P := memLp_contaminatedRV (hΩm j) (hΩ01 j) (hX j) (hXc j)
  have hZm (j : Fin g) : AEMeasurable (Z j) P := (hZ j).aestronglyMeasurable.aemeasurable
  have hprob (j : Fin g) : IsProbabilityMeasure (K j) :=
    ⟨by simp [K, Measure.map_apply_of_aemeasurable (hZm j)]⟩
  have hK (j : Fin g) : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (K j) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hZm j)).mpr (hZ j)
  have hmix : TauCeti.Probability.finiteMixtureMeasure p K =
      (TauCeti.Probability.categoricalMeasure p).bind K :=
    TauCeti.Probability.finiteMixtureMeasure_eq_bind p K
  have hmem_mix : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (TauCeti.Probability.finiteMixtureMeasure p K) :=
    TauCeti.Probability.memLp_finiteMixtureMeasure fun j _ ↦ hK j
  have hcoord_mix (i : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) 2
      ((TauCeti.Probability.categoricalMeasure p).bind K) := hmix ▸ coord_memLp hmem_mix i
  have hcoord_mean (j : Fin g) (i : Fin d) : ∫ z, z i ∂K j = (∫ ω, Z j ω ∂P) i := by
    rw [integral_coord (X := fun z ↦ z) ((hK j).integrable one_le_two) i,
      show ∫ z, z ∂K j = ∫ ω, Z j ω ∂P from integral_map (hZm j) aestronglyMeasurable_id]
  rw [← mixtureWithinCov_contaminatedRV_eq_contamWithinCov (fun j ↦ (p.weights j : ℝ))
      hΩm hΩ01 hΩint hX hXc hIndX hIndXc,
    ← mixtureBetweenCov_contaminatedRV_eq_contamBetweenCov (fun j ↦ (p.weights j : ℝ))
      hΩm hΩ01 hΩint (fun j ↦ (hX j).integrable one_le_two)
      (fun j ↦ (hXc j).integrable one_le_two) hIndX hIndXc]
  ext i k
  rw [TauCeti.covMatrix_apply, hmix,
    TauCeti.Probability.covariance_bind Measurable.of_discrete
      (Filter.Eventually.of_forall hprob) (hcoord_mix i) (hcoord_mix k),
    TauCeti.Probability.integral_categoricalMeasure, covariance,
    TauCeti.Probability.integral_categoricalMeasure,
    TauCeti.Probability.integral_categoricalMeasure,
    TauCeti.Probability.integral_categoricalMeasure]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoord_mean]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.covMatrix_apply (K j) i k, ← rvCovMatrix_eq_covMatrix_map (hZm j)]

end ProbabilisticBridge

/-! ### Single-class contamination specialization and first-order asymptotics -/

section SingleClassSpecialization

variable {g d : ℕ}

/-- When only group `j₀` has a shifted mean (`μc j = μ j` for `j ≠ j₀`), the average mean shift
collapses to `w j₀ • meanShift μ μc j₀`. -/
theorem avgMeanShift_singleClass (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (j₀ : Fin g)
    (hμc : ∀ j, j ≠ j₀ → μc j = μ j) :
    avgMeanShift w μ μc = w j₀ • meanShift μ μc j₀ := by
  rw [avgMeanShift_def]
  refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  rw [meanShift_def, hμc j hj, sub_self, smul_zero]

/-- When the mixing weights sum to `1`, the weighted sum of group center offsets vanishes. -/
theorem sum_groupCenterOffset_eq_zero (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ))
    (hw : ∑ j, w j = 1) :
    ∑ j, w j • groupCenterOffset w μ j = 0 := by
  simp only [groupCenterOffset_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw,
    one_smul, sub_self]

/-- The weighted sum of group center offsets over all groups other than `j₀` equals
`-(w j₀ • groupCenterOffset w μ j₀)`. -/
theorem sum_erase_groupCenterOffset (w : Fin g → ℝ) (μ : Fin g → (Fin d → ℝ))
    (hw : ∑ j, w j = 1) (j₀ : Fin g) :
    ∑ j ∈ Finset.univ.erase j₀, w j • groupCenterOffset w μ j =
      -(w j₀ • groupCenterOffset w μ j₀) := by
  have h := sum_groupCenterOffset_eq_zero w μ hw
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Exact within-class covariance matrix under single-class contamination of group `j₀`. -/
theorem contamWithinCov_singleClass (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (j₀ : Fin g)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) :
    contamWithinCov w μ μc S Sc ε =
      (∑ j, w j • S j) +
        (ε * w j₀) • ((Sc j₀ - S j₀) +
          Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀)) -
        (ε ^ 2 * w j₀) • Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) := by
  rw [contamWithinCov_eq]
  have hSsum : ∑ j, w j • (Sc j - S j) = w j₀ • (Sc j₀ - S j₀) :=
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [(hsingle j hj).2, sub_self, smul_zero])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  have hΔsum : ∑ j, w j • Matrix.vecMulVec (meanShift μ μc j) (meanShift μ μc j) =
      w j₀ • Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) :=
    Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [meanShift_def, (hsingle j hj).1, sub_self, Matrix.vecMulVec_zero,
        smul_zero])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  rw [hSsum, hΔsum]; ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma sum_vecMulVec_left (s : Finset (Fin g)) (u : Fin g → Fin d → ℝ) (v : Fin d → ℝ) :
    ∑ j ∈ s, Matrix.vecMulVec (u j) v = Matrix.vecMulVec (∑ j ∈ s, u j) v := by
  ext i k; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Finset.sum_mul]

private lemma sum_vecMulVec_right (s : Finset (Fin g)) (u : Fin d → ℝ) (v : Fin g → Fin d → ℝ) :
    ∑ j ∈ s, Matrix.vecMulVec u (v j) = Matrix.vecMulVec u (∑ j ∈ s, v j) := by
  ext i k; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Finset.mul_sum]

private lemma vecMulVec_smul_left (c : ℝ) (u v : Fin d → ℝ) :
    Matrix.vecMulVec (c • u) v = c • Matrix.vecMulVec u v := by
  ext i k; simp [Matrix.vecMulVec_apply, mul_assoc]

private lemma vecMulVec_smul_right (c : ℝ) (u v : Fin d → ℝ) :
    Matrix.vecMulVec u (c • v) = c • Matrix.vecMulVec u v := by
  ext i k; simp [Matrix.vecMulVec_apply, mul_left_comm]

/-- Exact between-class covariance matrix under single-class contamination of group `j₀`. -/
theorem contamBetweenCov_singleClass (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ)) (ε : ℝ)
    (j₀ : Fin g) (hw : ∑ j, w j = 1) (hμc : ∀ j, j ≠ j₀ → μc j = μ j) :
    contamBetweenCov w μ μc ε =
      (∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j)) +
        (ε * w j₀) • (Matrix.vecMulVec (groupCenterOffset w μ j₀) (meanShift μ μc j₀) +
          Matrix.vecMulVec (meanShift μ μc j₀) (groupCenterOffset w μ j₀)) +
        (ε ^ 2 * w j₀ * (1 - w j₀)) •
          Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀) := by
  rw [contamBetweenCov_eq, avgMeanShift_singleClass w μ μc j₀ hμc]
  set Δ₁ := meanShift μ μc j₀; set δ := groupCenterOffset w μ; set p₁ := w j₀
  have hshift_eq : Δ₁ - p₁ • Δ₁ = (1 - p₁) • Δ₁ := by module
  have hshift_ne {j : Fin g} (hj : j ≠ j₀) : meanShift μ μc j - p₁ • Δ₁ = (-p₁) • Δ₁ := by
    rw [meanShift_def, hμc j hj, sub_self]; module
  have herase_w : ∑ j ∈ Finset.univ.erase j₀, w j = 1 - p₁ := by
    have h := hw; rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)] at h; linarith
  have herase_δ : ∑ j ∈ Finset.univ.erase j₀, w j • δ j = (-p₁) • δ j₀ := by
    rw [sum_erase_groupCenterOffset w μ hw j₀]; module
  have hlin : ∑ j, w j •
      (Matrix.vecMulVec (δ j) (meanShift μ μc j - p₁ • Δ₁) +
       Matrix.vecMulVec (meanShift μ μc j - p₁ • Δ₁) (δ j)) =
      p₁ • (Matrix.vecMulVec (δ j₀) Δ₁ + Matrix.vecMulVec Δ₁ (δ j₀)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h1 : p₁ • (Matrix.vecMulVec (δ j₀) (Δ₁ - p₁ • Δ₁) +
        Matrix.vecMulVec (Δ₁ - p₁ • Δ₁) (δ j₀)) =
        (p₁ * (1 - p₁)) • (Matrix.vecMulVec (δ j₀) Δ₁ + Matrix.vecMulVec Δ₁ (δ j₀)) := by
      rw [hshift_eq, vecMulVec_smul_right, vecMulVec_smul_left, ← smul_add, smul_smul]
    have h2 : ∑ j ∈ Finset.univ.erase j₀, w j •
        (Matrix.vecMulVec (δ j) (meanShift μ μc j - p₁ • Δ₁) +
         Matrix.vecMulVec (meanShift μ μc j - p₁ • Δ₁) (δ j)) =
        (p₁ * p₁) • (Matrix.vecMulVec (δ j₀) Δ₁ + Matrix.vecMulVec Δ₁ (δ j₀)) := by
      trans (-p₁) • (Matrix.vecMulVec (∑ j ∈ Finset.univ.erase j₀, w j • δ j) Δ₁ +
          Matrix.vecMulVec Δ₁ (∑ j ∈ Finset.univ.erase j₀, w j • δ j))
      · rw [← sum_vecMulVec_left, ← sum_vecMulVec_right, smul_add, Finset.smul_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hshift_ne (Finset.ne_of_mem_erase hj), vecMulVec_smul_right, vecMulVec_smul_left,
          vecMulVec_smul_left, vecMulVec_smul_right]
        module
      · rw [herase_δ, vecMulVec_smul_left, vecMulVec_smul_right, ← smul_add, smul_smul, neg_mul_neg]
    rw [h1, h2, ← add_smul]; congr 1; ring
  have hquad : ∑ j, w j •
      Matrix.vecMulVec (meanShift μ μc j - p₁ • Δ₁) (meanShift μ μc j - p₁ • Δ₁) =
      (p₁ * (1 - p₁)) • Matrix.vecMulVec Δ₁ Δ₁ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h1 : p₁ • Matrix.vecMulVec (Δ₁ - p₁ • Δ₁) (Δ₁ - p₁ • Δ₁) =
        (p₁ * (1 - p₁) ^ 2) • Matrix.vecMulVec Δ₁ Δ₁ := by
      rw [hshift_eq, vecMulVec_smul_left, vecMulVec_smul_right, smul_smul, smul_smul]; congr 1; ring
    have h2 : ∑ j ∈ Finset.univ.erase j₀, w j •
        Matrix.vecMulVec (meanShift μ μc j - p₁ • Δ₁) (meanShift μ μc j - p₁ • Δ₁) =
        ((1 - p₁) * p₁ ^ 2) • Matrix.vecMulVec Δ₁ Δ₁ := by
      trans (∑ j ∈ Finset.univ.erase j₀, w j) • ((-p₁ * -p₁) • Matrix.vecMulVec Δ₁ Δ₁)
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hshift_ne (Finset.ne_of_mem_erase hj), vecMulVec_smul_left, vecMulVec_smul_right]
        module
      · rw [herase_w, smul_smul]; congr 1; ring
    rw [h1, h2, ← add_smul]; congr 1; ring
  rw [hlin, hquad, smul_smul, smul_smul, mul_assoc]

section Asymptotics

open scoped Matrix.Norms.L2Operator

private lemma isLittleO_sq_smul_id (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (fun ε : ℝ ↦ (ε ^ 2 * c) • M) =o[𝓝 (0 : ℝ)] id := by
  rw [Asymptotics.isLittleO_iff]
  intro C hC
  have hden : 0 < |c| * ‖M‖ + 1 := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨C / (|c| * ‖M‖ + 1), div_pos hC hden, fun ε hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, sq, id_eq, Real.norm_eq_abs]
  have hbound : |ε| * (|c| * ‖M‖) ≤ C := by
    calc |ε| * (|c| * ‖M‖)
        ≤ (C / (|c| * ‖M‖ + 1)) * (|c| * ‖M‖) :=
          mul_le_mul_of_nonneg_right hε.le (by positivity)
      _ ≤ (C / (|c| * ‖M‖ + 1)) * (|c| * ‖M‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_pos hC hden).le
      _ = C := div_mul_cancel₀ C hden.ne'
  calc |ε| * |ε| * |c| * ‖M‖ = |ε| * (|ε| * (|c| * ‖M‖)) := by ring
    _ ≤ |ε| * C := mul_le_mul_of_nonneg_left hbound (abs_nonneg ε)
    _ = C * |ε| := mul_comm _ _

/-- First-order asymptotic expansion of the within-class covariance matrix under single-class
contamination of group `j₀` (with `Sc j₀ - S j₀`). -/
theorem contamWithinCov_singleClass_isLittleO (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (S Sc : Fin g → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin g)
    (hsingle : ∀ j, j ≠ j₀ → μc j = μ j ∧ Sc j = S j) :
    (fun ε ↦ contamWithinCov w μ μc S Sc ε -
      ((∑ j, w j • S j) +
        (ε * w j₀) • ((Sc j₀ - S j₀) +
          Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀)))) =o[𝓝 0] id := by
  convert isLittleO_sq_smul_id (-w j₀)
    (Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀)) using 1
  funext ε
  rw [contamWithinCov_singleClass w μ μc S Sc ε j₀ hsingle, sub_sub_cancel_left, mul_neg, neg_smul]

/-- First-order asymptotic expansion of the between-class covariance matrix under single-class
contamination of group `j₀`. -/
theorem contamBetweenCov_singleClass_isLittleO (w : Fin g → ℝ) (μ μc : Fin g → (Fin d → ℝ))
    (j₀ : Fin g) (hw : ∑ j, w j = 1) (hμc : ∀ j, j ≠ j₀ → μc j = μ j) :
    (fun ε ↦ contamBetweenCov w μ μc ε -
      ((∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j)) +
        (ε * w j₀) • (Matrix.vecMulVec (groupCenterOffset w μ j₀) (meanShift μ μc j₀) +
          Matrix.vecMulVec (meanShift μ μc j₀) (groupCenterOffset w μ j₀)))) =o[𝓝 0] id := by
  convert isLittleO_sq_smul_id (w j₀ * (1 - w j₀))
    (Matrix.vecMulVec (meanShift μ μc j₀) (meanShift μ μc j₀)) using 1
  funext ε
  rw [contamBetweenCov_singleClass w μ μc ε j₀ hw hμc, add_sub_cancel_left, mul_assoc]

/-- Counterexample to replacing the contaminated group covariance `S 0` by the total covariance
`Σ = W + B` in the first-order single-class expansion of `W_Z`.

On a non-degenerate two-group, two-dimensional mixture with `w 0 = w 1 = 1/2`, `μ 0 = (1, 0)`,
`μ 1 = (-1, 0)`, `S 0 = S 1 = Sc 0 = Sc 1 = I₂`, and `μc = μ`, every standing assumption holds
(`w > 0`, `∑ w = 1`, all group covariances, `W = I₂`, and `Σ = W + B = diag(2, 1)` are symmetric
positive definite), `W_Z = W` for all `ε`, yet the expression with `Sc 0 - Σ` differs from `W_Z`
by `(ε / 2) • B`, which is not `o(ε)` as `ε → 0`. -/
theorem errata_contOneClass_sigma_vs_sigma1_counterexample :
    ∃ (w : Fin 2 → ℝ) (μ μc : Fin 2 → (Fin 2 → ℝ))
      (S Sc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, (S j).PosDef) ∧ (∀ j, (Sc j).PosDef) ∧
      (∀ j, j ≠ 0 → μc j = μ j ∧ Sc j = S j) ∧
      let W := ∑ j, w j • S j
      let B := ∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j)
      let totalCov := W + B
      W.PosDef ∧ totalCov.PosDef ∧ totalCov ≠ S 0 ∧
      (∀ ε, contamWithinCov w μ μc S Sc ε = W) ∧
      ¬ ((fun ε ↦ contamWithinCov w μ μc S Sc ε -
            (W + (ε * w 0) • ((Sc 0 - totalCov) +
              Matrix.vecMulVec (meanShift μ μc 0) (meanShift μ μc 0)))) =o[𝓝 0] id) := by
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let μ : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![-1, 0]]
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨w, μ, μ, S, S, fun _ ↦ by norm_num [w], by norm_num [w], fun _ ↦ Matrix.PosDef.one,
    fun _ ↦ Matrix.PosDef.one, fun _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
  dsimp only
  have hW : ∑ j, w j • S j = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i k; simp [w, S]
  have hmean : ∑ i, w i • μ i = 0 := by ext k; fin_cases k <;> simp [w, μ, Fin.sum_univ_two]
  have hδ (j : Fin 2) : groupCenterOffset w μ j = μ j := by
    rw [groupCenterOffset_def, hmean, sub_zero]
  have hB : ∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j) =
      Matrix.diagonal ![(1 : ℝ), 0] := by
    simp_rw [hδ]; ext i k; fin_cases i <;> fin_cases k <;>
      norm_num [w, μ, Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  have htot : (∑ j, w j • S j) +
      (∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j)) =
      Matrix.diagonal ![(2 : ℝ), 1] := by
    rw [hW, hB]; ext i k; fin_cases i <;> fin_cases k <;>
      norm_num [Matrix.one_apply, Matrix.diagonal_apply]
  have htot_pd : (Matrix.diagonal ![(2 : ℝ), 1]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have htot_ne : Matrix.diagonal ![(2 : ℝ), 1] ≠ S 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [S] at h00
  have hWZ (ε : ℝ) : contamWithinCov w μ μ S S ε = ∑ j, w j • S j := by
    rw [contamWithinCov_eq]; simp
  refine ⟨hW ▸ Matrix.PosDef.one, htot ▸ htot_pd, htot ▸ htot_ne, hWZ, fun ho ↦ ?_⟩
  have hB_pos : 0 < ‖Matrix.diagonal ![(1 : ℝ), 0]‖ := norm_pos_iff.mpr fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp at h00
  have hdiff : (fun ε : ℝ ↦ contamWithinCov w μ μ S S ε -
      ((∑ j, w j • S j) + (ε * w 0) •
        ((S 0 - ((∑ j, w j • S j) +
          ∑ j, w j • Matrix.vecMulVec (groupCenterOffset w μ j) (groupCenterOffset w μ j))) +
          Matrix.vecMulVec (meanShift μ μ 0) (meanShift μ μ 0)))) =
      fun ε : ℝ ↦ (ε * (1 / 2)) • Matrix.diagonal ![(1 : ℝ), 0] := by
    funext ε; rw [hWZ ε, hW, hB, meanShift_self, Matrix.vecMulVec_zero]; dsimp only [w, S]; module
  rw [hdiff, Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (ho (div_pos hB_pos (by norm_num : (0 : ℝ) < 4)))
  have hmem : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
  have hle := hδ hmem
  rw [norm_smul, Real.norm_eq_abs, id_eq, Real.norm_eq_abs,
    abs_of_pos (mul_pos (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)),
    abs_of_pos (half_pos hδ_pos)] at hle
  nlinarith

end Asymptotics

end SingleClassSpecialization

end Papers.arxiv_2211_08120
