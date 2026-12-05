module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "Analyzing XOR-Forrelation Through
   Stochastic Calculus", lipics-stacs-2022-60, DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.60.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.lipics_stacs_2022_60.Multilinear
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.Progressive

/-!
# Multivariate Filtered Brownian Motion and Dynkin's Formula

This module defines filtered multivariate Brownian motion with positive semidefinite covariance
matrix `S` on `EuclideanSpace ℝ ι` (`IsFilteredBrownian`), proves basic structural properties
(1D projections to `IsFilteredPreBrownianReal` / `IsBrownianReal`, linear matrix pushforwards,
and increment moments), and proves **Theorem 1** (Dynkin's formula) unconditionally under standard
Lean axioms:

1. `martingale_dynkin_of_hasCompactSupport`: for `f ∈ C_c²(ℝ^ι)`, the Dynkin process
   `f(X_t) - f(0) - (1/2) ∫_0^t ⟨S, Hf(X_s)⟩ ds` is a martingale (proved directly via a
   second-order integral Taylor expansion along uniform partitions and dominated convergence).
2. `dynkin_formula_of_hasCompactSupport`: Dynkin's formula for `f ∈ C_c²(ℝ^ι)` and any bounded
   stopping time `τ ≤ T` via continuous-time optional sampling.
3. `dynkin_formula_of_bounded_stopped`: Dynkin's formula for arbitrary `f ∈ C²(ℝ^ι)` whenever the
   stopped trajectory stays in a ball `‖X_s ω‖ ≤ R` for all `s ≤ τ ω` (via `ContDiffBump`).
4. `dynkin_formula_multilinear_of_bounded_stopped`: specialization to multilinear extensions of
   Boolean functions.
5. `not_integrable_exp_pow_four_gaussianReal`: compiling witness showing that dropping compact
   support / boundedness from Theorem 1 breaks integrability of `f(X_1)` for `f(x) = exp(x^4)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators Interval Matrix Nat

namespace Papers.lipics_stacs_2022_60

/-! ### Filtered multivariate Brownian motion -/

/-- A continuous-path `ι`-dimensional Brownian motion with covariance matrix `S` relative to a
filtration `ℱ` on `(Ω, P)`: adapted, continuous paths starting at `0`, with centered Gaussian
increments `X_t - X_s ~ N(0, (t - s) S)` independent of `ℱ_s`. -/
structure IsFilteredBrownian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix ι ι ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop where
  /-- Covariance matrix `S` is positive semidefinite. -/
  posSemidef : S.PosSemidef
  /-- `X` is adapted to `ℱ`. -/
  adapted : Adapted ℱ X
  /-- Every sample path `t ↦ X t ω` is continuous. -/
  continuous : ∀ ω, Continuous (fun t ↦ X t ω)
  /-- Every sample path starts at `0`. -/
  zero : ∀ ω, X 0 ω = 0
  /-- Increments over `[s, t]` have centered multivariate Gaussian law `N(0, (t - s) S)`. -/
  hasLaw_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    HasLaw (fun ω ↦ X t ω - X s ω) (multivariateGaussian 0 (((t : ℝ) - s) • S)) P
  /-- Increments after time `s` are independent of `ℱ s`. -/
  indep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (.comap (fun ω ↦ X t ω - X s ω) inferInstance) (ℱ s) P

/-- Non-vacuity witness: the constant zero process on `PUnit` is a filtered Brownian motion with
zero covariance matrix. -/
theorem isFilteredBrownian_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsFilteredBrownian (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit))
      (0 : Matrix ι ι ℝ) (fun _ _ ↦ (0 : EuclideanSpace ℝ ι)) (Measure.dirac PUnit.unit) where
  posSemidef := Matrix.PosSemidef.zero
  adapted _ := measurable_const
  continuous _ := continuous_const
  zero _ := rfl
  hasLaw_sub s t _ := by
    simp only [sub_self, smul_zero, TauCeti.Probability.multivariateGaussian_zero_right]
    exact ⟨aemeasurable_const, by simp⟩
  indep_sub s t _ := by
    rw [Indep_iff]
    intro A B hA _
    have hA_eq : A = ∅ ∨ A = Set.univ := by
      rcases hA with ⟨T, _, rfl⟩
      by_cases h : (0 : EuclideanSpace ℝ ι) ∈ T
      · right; ext x; simp [h]
      · left; ext x; simp [h]
    rcases hA_eq with rfl | rfl <;> simp

section BasicAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}

theorem IsFilteredBrownian.isProbabilityMeasure (hX : IsFilteredBrownian ℱ S X P) :
    IsProbabilityMeasure P :=
  (hX.hasLaw_sub (le_refl (0 : ℝ≥0))).isProbabilityMeasure

theorem IsFilteredBrownian.hasLaw_eval (hX : IsFilteredBrownian ℱ S X P) (t : ℝ≥0) :
    HasLaw (X t) (multivariateGaussian 0 ((t : ℝ) • S)) P := by
  have h := hX.hasLaw_sub (bot_le : (0 : ℝ≥0) ≤ t)
  simpa [hX.zero] using h

theorem IsFilteredBrownian.stronglyAdapted (hX : IsFilteredBrownian ℱ S X P) :
    StronglyAdapted ℱ X :=
  fun t ↦ (hX.adapted t).stronglyMeasurable

theorem IsFilteredBrownian.isStronglyProgressive (hX : IsFilteredBrownian ℱ S X P) :
    IsStronglyProgressive ℱ X :=
  hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω _ ↦
    (hX.continuous ω).continuousAt.continuousWithinAt

/-- Linear projection `t ↦ ⟪u, X t⟫` along a unit-variance direction `u ⬝ᵥ (S *ᵥ u) = 1` is a 1D
filtered pre-Brownian motion (`TauCeti.Probability.IsFilteredPreBrownianReal`). -/
theorem IsFilteredBrownian.isFilteredPreBrownianReal_inner (hX : IsFilteredBrownian ℱ S X P)
    (u : EuclideanSpace ℝ ι) (hu : u ⬝ᵥ (S *ᵥ u) = 1) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ ⟪u, X t ω⟫) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ u
  have hadapt : Adapted ℱ (fun t ω ↦ ⟪u, X t ω⟫) := fun t ↦ L.measurable.comp (hX.adapted t)
  refine hadapt.isFilteredPreBrownianReal
    (Filter.Eventually.of_forall fun ω ↦ by simp [hX.zero]) (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · have hlaw_sub := hX.hasLaw_sub hst
    have hsub_meas : Measurable (fun ω ↦ X t ω - X s ω) :=
      ((hX.adapted t).mono (ℱ.le t) le_rfl).sub ((hX.adapted s).mono (ℱ.le s) le_rfl)
    have hmap : HasLaw (fun ω ↦ ⟪u, X t ω⟫ - ⟪u, X s ω⟫)
        ((multivariateGaussian 0 (((t : ℝ) - s) • S)).map L) P := by
      have hcomp : L ∘ (fun ω ↦ X t ω - X s ω) = fun ω ↦ ⟪u, X t ω⟫ - ⟪u, X s ω⟫ := by
        ext ω; simp [L, inner_sub_right]
      refine ⟨(L.measurable.comp hsub_meas).aemeasurable.congr (by rw [hcomp]), ?_⟩
      rw [← hcomp, ← Measure.map_map L.measurable hsub_meas, hlaw_sub.map_eq]
    have hSt : (((t : ℝ) - s) • S).PosSemidef :=
      hX.posSemidef.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
    have hgauss : (multivariateGaussian 0 (((t : ℝ) - s) • S)).map L =
        gaussianReal 0 (t - s) := by
      rw [IsGaussian.map_eq_gaussianReal L, L.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
      congr 1
      have hvar : Var[L; multivariateGaussian 0 (((t : ℝ) - s) • S)] = (t : ℝ) - s := by
        have hcb := covarianceBilin_multivariateGaussian (μ := 0) hSt u u
        have hcov : cov[L, L; multivariateGaussian 0 (((t : ℝ) - s) • S)] =
            covarianceBilin (multivariateGaussian 0 (((t : ℝ) - s) • S)) u u :=
          (covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id u u).symm
        rw [← covariance_self L.continuous.aemeasurable, hcov, hcb]
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hu, mul_one]
      rw [hvar]
      ext
      simp [Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), NNReal.coe_sub hst]
    rw [hgauss] at hmap
    exact hmap
  · have hind := hX.indep_sub hst
    refine indep_of_indep_of_le_left hind ?_
    have heq : ((fun ω ↦ ⟪u, X t ω⟫) - (fun ω ↦ ⟪u, X s ω⟫)) =
        L ∘ (fun ω ↦ X t ω - X s ω) := by
      ext ω; simp [L, inner_sub_right]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono L.measurable.comap_le

/-- Linear projection `t ↦ ⟪u, X t⟫` along a unit-variance direction `u ⬝ᵥ (S *ᵥ u) = 1` is a 1D
Brownian motion (`ProbabilityTheory.IsBrownianReal`). -/
theorem IsFilteredBrownian.isBrownianReal_inner (hX : IsFilteredBrownian ℱ S X P)
    (u : EuclideanSpace ℝ ι) (hu : u ⬝ᵥ (S *ᵥ u) = 1) :
    IsBrownianReal (fun t ω ↦ ⟪u, X t ω⟫) P where
  toIsPreBrownianReal := (hX.isFilteredPreBrownianReal_inner u hu).toIsPreBrownianReal
  cont := Filter.Eventually.of_forall fun ω ↦
    (innerSL ℝ u).continuous.comp (hX.continuous ω)

/-- Any coordinate `i` with `S i i = 1` is a 1D filtered pre-Brownian motion. -/
theorem IsFilteredBrownian.isFilteredPreBrownianReal_coord (hX : IsFilteredBrownian ℱ S X P)
    (i : ι) (hi : S i i = 1) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ X t ω i) P := by
  have hu :
      (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (S *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) =
        1 := by
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, hi]
  convert hX.isFilteredPreBrownianReal_inner (EuclideanSpace.single i 1) hu using 2
  ext ω
  simp [PiLp.inner_apply]

/-- Rectangular matrix `A : Matrix κ ι ℝ` as a continuous linear map between Euclidean spaces. -/
def matrixToEuclideanCLM {κ : Type*} [Fintype κ]
    (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap.comp
      (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap))

omit [DecidableEq ι] in
@[simp]
theorem matrixToEuclideanCLM_apply {κ : Type*} [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (k : κ) :
    matrixToEuclideanCLM A x k = (A *ᵥ x.ofLp) k := by
  simp [matrixToEuclideanCLM]

omit [DecidableEq ι] in
private theorem posSemidef_mul_transpose {κ : Type*} [Finite κ]
    (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    (A * S * Aᵀ).PosSemidef := by
  cases nonempty_fintype κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, Matrix.mul_assoc, show Sᵀ = S from hS.1.eq]
  · have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hS).2 (Aᵀ *ᵥ x)
    rw [star_trivial, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at hx
    simpa [star_trivial] using hx

/-- Linear pushforward `A X_t` of a filtered Brownian motion with covariance `S` is a filtered
Brownian motion with covariance `A * S * Aᵀ`. -/
theorem IsFilteredBrownian.map_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hX : IsFilteredBrownian ℱ S X P) (A : Matrix κ ι ℝ) :
    IsFilteredBrownian ℱ (A * S * Aᵀ)
      (fun t ω ↦ matrixToEuclideanCLM A (X t ω)) P where
  posSemidef := posSemidef_mul_transpose hX.posSemidef A
  adapted t := (matrixToEuclideanCLM A).measurable.comp (hX.adapted t)
  continuous ω := (matrixToEuclideanCLM A).continuous.comp (hX.continuous ω)
  zero ω := by simp [hX.zero]
  hasLaw_sub s t hst := by
    let T := matrixToEuclideanCLM A
    have hlaw_sub := hX.hasLaw_sub hst
    have hsub_meas : Measurable (fun ω ↦ X t ω - X s ω) :=
      ((hX.adapted t).mono (ℱ.le t) le_rfl).sub ((hX.adapted s).mono (ℱ.le s) le_rfl)
    have hlaw : HasLaw (fun ω ↦ T (X t ω) - T (X s ω))
        ((multivariateGaussian 0 (((t : ℝ) - s) • S)).map T) P := by
      have hcomp : T ∘ (fun ω ↦ X t ω - X s ω) = fun ω ↦ T (X t ω) - T (X s ω) := by
        ext ω; simp [map_sub]
      refine ⟨(T.measurable.comp hsub_meas).aemeasurable.congr (by rw [hcomp]), ?_⟩
      rw [← hcomp, ← Measure.map_map T.measurable hsub_meas, hlaw_sub.map_eq]
    have hSt : (((t : ℝ) - s) • S).PosSemidef :=
      hX.posSemidef.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
    have hAS : (((t : ℝ) - s) • (A * S * Aᵀ)).PosSemidef :=
      (posSemidef_mul_transpose hX.posSemidef A).smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
    have hmap_eq : (multivariateGaussian 0 (((t : ℝ) - s) • S)).map T =
        multivariateGaussian 0 (((t : ℝ) - s) • (A * S * Aᵀ)) := by
      apply Measure.ext_of_charFun
      ext v
      have hchar_map : charFun ((multivariateGaussian 0 (((t : ℝ) - s) • S)).map T) v =
          charFun (multivariateGaussian 0 (((t : ℝ) - s) • S)) (matrixToEuclideanCLM Aᵀ v) := by
        rw [charFun_apply, charFun_apply, integral_map T.measurable.aemeasurable (by fun_prop)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hinner : ⟪T x, v⟫ = ⟪x, matrixToEuclideanCLM Aᵀ v⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, T,
            matrixToEuclideanCLM_apply]
          simpa [dotProduct, Matrix.mulVec_transpose] using
            (Matrix.dotProduct_mulVec v.ofLp A x.ofLp)
        simp only [hinner]
      rw [hchar_map, charFun_multivariateGaussian hSt, charFun_multivariateGaussian hAS]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
      congr 2; congr 1; congr 1
      have hvec : (matrixToEuclideanCLM Aᵀ v).ofLp = Aᵀ *ᵥ v.ofLp := rfl
      rw [hvec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul]
      congr 1
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    simpa only [hmap_eq] using hlaw
  indep_sub s t hst := by
    let T := matrixToEuclideanCLM A
    refine indep_of_indep_of_le_left (hX.indep_sub hst) ?_
    have heq : (fun ω ↦ T (X t ω) - T (X s ω)) = T ∘ (fun ω ↦ X t ω - X s ω) := by
      ext ω; simp [map_sub]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono T.measurable.comap_le

end BasicAPI

/-! ### Hessian pairing and multivariate Gaussian moments -/

/-- The Hilbert-Schmidt pairing `⟨S, Hf(x)⟩ = ∑_{i, j} S_{ij} ∂_i ∂_j f(x)` for a function
`f : EuclideanSpace ℝ ι → ℝ`. -/
def hessianPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, ∑ j : ι,
    S i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Linear expansion in the standard basis of `EuclideanSpace ℝ ι`. -/
private theorem linear_apply_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i : ι, L (EuclideanSpace.single i 1) * v i := by
  have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => arg 2; rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- Bilinear expansion in the standard basis of `EuclideanSpace ℝ ι`. -/
private theorem bilin_apply_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    B v v =
      ∑ i : ι, ∑ j : ι,
        v i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => arg 1; arg 2; rw [hv]
  rw [map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; arg 2; rw [hv]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul]
  ring

/-- Second cross-moment of a centered multivariate Gaussian equals its covariance entry. -/
private theorem integral_mul_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ v : EuclideanSpace ℝ ι, v i * v j ∂(multivariateGaussian 0 S) = S i j := by
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j
  have hi : MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 2 (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have hj : MemLp (fun v : EuclideanSpace ℝ ι ↦ v j) 2 (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id
  rw [covariance_eq_sub hi hj, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  simpa using hcov

/-- Integrability of `‖v‖²` under `N(0, S)`. -/
private theorem integrable_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) (multivariateGaussian 0 S) := by
  have hnorm : (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) = fun v ↦ ∑ i : ι, v i * v i := by
    funext v
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  rw [hnorm]
  exact integrable_finsetSum Finset.univ fun i _ ↦ by
    have hi : MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 2 (multivariateGaussian 0 S) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
    exact hi.integrable_mul hi

/-- Second moment of `‖v‖²` under `N(0, Δ • S)`. -/
private theorem integral_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 ∂(multivariateGaussian 0 (Δ • S)) =
      Δ * ∑ i : ι, S i i := by
  have hSΔ : (Δ • S).PosSemidef := hS.smul hΔ
  have hnorm : ∀ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 = ∑ i : ι, v i * v i := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  simp_rw [hnorm]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have hi : MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 2 (multivariateGaussian 0 (Δ • S)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
    exact hi.integrable_mul hi]
  simp_rw [integral_mul_coord_multivariateGaussian hSΔ, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]

private theorem norm_pow_four_le_card_mul_sum {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (v i) ^ 4 := by
  have hsq : ‖v‖ ^ 4 = (∑ i : ι, (v i) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
  rw [hsq]
  calc (∑ i : ι, (v i) ^ 2) ^ 2
      ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ((v i) ^ 2) ^ 2 := by
        simpa [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ (v i) ^ 2)
    _ = (Fintype.card ι : ℝ) * ∑ i : ι, (v i) ^ 4 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `‖v‖⁴` under `N(0, S)`. -/
private theorem integrable_norm_pow_four_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 4) (multivariateGaussian 0 S) := by
  have hcoord : ∀ i : ι,
      Integrable (fun v : EuclideanSpace ℝ ι ↦ (v i) ^ 4) (multivariateGaussian 0 S) := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS
      (i := i)
    simpa [Function.comp_def] using
      hmp.integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 _ 4)
  refine ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul _).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_pow_four_le_card_mul_sum v)

/-- Fourth-moment bound `E[‖v‖⁴] ≤ (3 |ι| ∑_i S_{ii}²) Δ²` under `N(0, Δ • S)`. -/
private theorem integral_norm_pow_four_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 4 ∂(multivariateGaussian 0 (Δ • S)) ≤
      (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) * Δ ^ 2 := by
  have hSΔ : (Δ • S).PosSemidef := hS.smul hΔ
  have hcoord_int : ∀ i : ι,
      Integrable (fun v : EuclideanSpace ℝ ι ↦ (v i) ^ 4) (multivariateGaussian 0 (Δ • S)) :=
    fun i ↦ by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hSΔ
        (i := i)
      simpa [Function.comp_def] using
        hmp.integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 _ 4)
  refine (integral_mono (integrable_norm_pow_four_multivariateGaussian hSΔ)
    ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i).const_mul _)
    norm_pow_four_le_card_mul_sum).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  have h4 : ∀ i : ι,
      ∫ v : EuclideanSpace ℝ ι, (v i) ^ 4 ∂(multivariateGaussian 0 (Δ • S)) =
        3 * (Δ * S i i) ^ 2 := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hSΔ
      (i := i)
    have hmap : (multivariateGaussian 0 (Δ • S)).map (fun v : EuclideanSpace ℝ ι ↦ v i) =
        gaussianReal 0 ((Δ • S) i i).toNNReal := by simpa using hmp.map_eq
    have hval : ∫ v : EuclideanSpace ℝ ι, (v i) ^ 4 ∂(multivariateGaussian 0 (Δ • S)) =
        ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 ((Δ • S) i i).toNNReal) := by
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
      0 (((Δ • S) i i).toNNReal) 2
    have hnn : ((((Δ • S) i i).toNNReal : ℝ≥0) : ℝ) = Δ * S i i := by
      rw [Matrix.smul_apply, smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg hΔ hS.diag_nonneg)]
    have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num
    rw [hval]
    simpa [hnn, hdf, mul_comm, max_eq_left (mul_nonneg hΔ hS.diag_nonneg)] using hmom
  simp_rw [h4, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### Second-order integral Taylor expansion -/

/-- Exact integral `∫_0^1 (1 - u) du = 1 / 2`. -/
private theorem integral_one_sub_zero_one : ∫ u in (0 : ℝ)..1, (1 - u : ℝ) = 1 / 2 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u := fun u _ ↦ by
    have h3 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - (2 * u) / 2) u :=
      (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    rwa [show (1 - (2 * u) / 2 : ℝ) = 1 - u by ring] at h3
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h; exact h

/-- Exact second-order integral Taylor identity along a line segment for `f ∈ C²(E, ℝ)`. -/
private theorem taylor_two_integral_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    f (x + v) - f x - fderiv ℝ f x v - (1 / 2) * fderiv ℝ (fderiv ℝ f) x v v =
      ∫ u in (0 : ℝ)..1,
        (1 - u) * (fderiv ℝ (fderiv ℝ f) (x + u • v) v v - fderiv ℝ (fderiv ℝ f) x v v) := by
  let g : ℝ → ℝ := fun u ↦ f (x + u • v)
  let g' : ℝ → ℝ := fun u ↦ fderiv ℝ f (x + u • v) v
  let g'' : ℝ → ℝ := fun u ↦ fderiv ℝ (fderiv ℝ f) (x + u • v) v v
  have hline : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ x + t • v) v u := fun u ↦ by
    simpa using ((hasDerivAt_id u).smul_const v).const_add x
  have hg' : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦
    ((hf.differentiable (by norm_num)).differentiableAt
      (x := x + u • v)).hasFDerivAt.comp_hasDerivAt u (hline u)
  have hg'' : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u ↦ by
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    have h1 := ((hf'.differentiable (by norm_num)).differentiableAt
      (x := x + u • v)).hasFDerivAt.comp_hasDerivAt u (hline u)
    simpa [g', g''] using h1.clm_apply (hasDerivAt_const u v)
  have hcont_g' : Continuous g' :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by norm_num))).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g'' : Continuous g'' := by
    have hf'' : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    have happ : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B v v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous
    exact (happ.comp hf'').comp (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : ∫ u in (0 : ℝ)..1, g' u = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg' u)
      (hcont_g'.intervalIntegrable 0 1)
  have hu_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 - t)) 1 u := fun u ↦ by
    have hfun : (fun t : ℝ ↦ -(1 - t)) = fun t : ℝ ↦ t - 1 := by funext t; ring
    rw [hfun]; exact (hasDerivAt_id u).sub_const 1
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun u : ℝ ↦ -(1 - u)) (u' := fun _ ↦ (1 : ℝ))
    (v := g') (v' := g'') (by fun_prop) hcont_g'.continuousOn
    (fun u _ ↦ hu_deriv u) (fun u _ ↦ hg'' u)
    (continuous_const.intervalIntegrable 0 1) (hcont_g''.intervalIntegrable 0 1)
  have hibp' : ∫ u in (0 : ℝ)..1, g' u + (-(1 - u)) * g'' u = g' 0 := by simpa [g'] using hibp
  have hsplit : ∫ u in (0 : ℝ)..1, g' u + (-(1 - u)) * g'' u =
      (∫ u in (0 : ℝ)..1, g' u) - ∫ u in (0 : ℝ)..1, (1 - u) * g'' u := by
    calc ∫ u in (0 : ℝ)..1, g' u + (-(1 - u)) * g'' u
        = ∫ u in (0 : ℝ)..1, (g' u - (1 - u) * g'' u) :=
          intervalIntegral.integral_congr fun u _ ↦ by ring
      _ = (∫ u in (0 : ℝ)..1, g' u) - ∫ u in (0 : ℝ)..1, (1 - u) * g'' u :=
          intervalIntegral.integral_sub (hcont_g'.intervalIntegrable 0 1)
            (((continuous_const.sub continuous_id).mul hcont_g'').intervalIntegrable 0 1)
  have hconst : ∫ u in (0 : ℝ)..1, (1 - u) * g'' 0 = (1 / 2) * g'' 0 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
  have hrem : ∫ u in (0 : ℝ)..1, (1 - u) * (g'' u - g'' 0) =
      (∫ u in (0 : ℝ)..1, (1 - u) * g'' u) - (1 / 2) * g'' 0 := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (f := fun u ↦ (1 - u) * g'' u) (g := fun u ↦ (1 - u) * g'' 0)
      (((continuous_const.sub continuous_id).mul hcont_g'').intervalIntegrable 0 1)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
    rw [← hconst, ← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hmain : g 1 - g 0 - g' 0 - (1 / 2) * g'' 0 =
      ∫ u in (0 : ℝ)..1, (1 - u) * (g'' u - g'' 0) := by
    rw [hrem]; linarith [hftc, hibp', hsplit]
  simpa [g, g', g''] using hmain

/-- Pointwise remainder bound from boundedness and uniform continuity of `D²f`. -/
private theorem abs_taylor_two_remainder_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {K η δ : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hbound : ∀ y : E, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (huc : ∀ x y : E, ‖y - x‖ ≤ δ → ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ η)
    (x v : E) :
    |f (x + v) - f x - fderiv ℝ f x v - (1 / 2) * fderiv ℝ (fderiv ℝ f) x v v| ≤
      (1 / 2) * η * ‖v‖ ^ 2 + (K / δ ^ 2) * ‖v‖ ^ 4 := by
  rw [taylor_two_integral_remainder hf x v]
  let M : ℝ := if ‖v‖ ≤ δ then η else 2 * K
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - u) * (fderiv ℝ (fderiv ℝ f) (x + u • v) v v - fderiv ℝ (fderiv ℝ f) x v v)‖ ≤
        (1 - u) * (M * ‖v‖ ^ 2) := fun u hu ↦ by
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hu.2)
    have hdiff_op : ‖fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
      dsimp [M]; split_ifs with hv
      · refine huc x (x + u • v) ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1.le]
        exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg v)).trans (by simpa using hv)
      · exact (norm_sub_le _ _).trans (by linarith [hbound (x + u • v), hbound x])
    have hbilin : ‖(fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 := by
      have h1 := ContinuousLinearMap.le_opNorm
        ((fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v) v
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v
      nlinarith [norm_nonneg v]
    have hsub_app : fderiv ℝ (fderiv ℝ f) (x + u • v) v v - fderiv ℝ (fderiv ℝ f) x v v =
        (fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v v := by simp
    rw [hsub_app]; exact hbilin.trans (mul_le_mul_of_nonneg_right hdiff_op (sq_nonneg _))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (0 : ℝ)) (b := 1) (by norm_num) (Filter.Eventually.of_forall hpt)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  have hlin : ∫ u in (0 : ℝ)..1, (1 - u) * (M * ‖v‖ ^ 2) = (1 / 2) * M * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]; ring
  rw [Real.norm_eq_abs, hlin] at hint_le
  refine hint_le.trans ?_
  dsimp [M]; split_ifs with hv
  · linarith [show 0 ≤ (K / δ ^ 2) * ‖v‖ ^ 4 by positivity]
  · push Not at hv
    have hdiv : 1 ≤ ‖v‖ ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ)).2 (sq_le_sq' (by linarith [norm_nonneg v]) hv.le)
    have h2 : K * ‖v‖ ^ 2 ≤ (K / δ ^ 2) * ‖v‖ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ K * ‖v‖ ^ 2)
      linarith [show K * ‖v‖ ^ 2 * (‖v‖ ^ 2 / δ ^ 2) = (K / δ ^ 2) * ‖v‖ ^ 4 by ring]
    linarith [show 0 ≤ (1 / 2) * η * ‖v‖ ^ 2 by positivity]

/-! ### Theorem 1: Dynkin's Formula -/

/-- The Dynkin martingale associated with covariance `S`, test function `f`, and process `X`:
`M_t = f(X_t) - f(0) - (1 / 2) ∫_0^t ⟨S, Hf(X_s)⟩ ds`. -/
def dynkinMartingale {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}
    (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - f 0 -
    (1 / 2) * ∫ s in (0 : ℝ)..(t : ℝ), hessianPairing S f (X s.toNNReal ω)

/-- Left Riemann sum of a continuous function on `[a, b]` converges to `∫_a^b g`. -/
private theorem tendsto_leftRiemannSum {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun n : ℕ ↦
        ((b - a) / (n + 1 : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), g (a + (k : ℝ) * ((b - a) / (n + 1 : ℝ))))
      atTop (𝓝 (∫ u in a..b, g u)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hstep_pos : ∀ n : ℕ, 0 < (b - a) / (n + 1 : ℝ) := fun n ↦
    div_pos (sub_pos.2 hlt) (by positivity)
  have hcomp_uc :=
    isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc a b) hg.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hcomp_uc
  obtain ⟨δ, hδ, huc⟩ := hcomp_uc ((ε / 2) / (b - a)) (div_pos (half_pos hε) (sub_pos.2 hlt))
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hΔ_lt : (b - a) / (n + 1 : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    linarith [(div_lt_iff₀ hδ).1 (by linarith : (b - a) / δ < (n + 1 : ℝ))]
  let Δ : ℝ := (b - a) / (n + 1 : ℝ)
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * Δ
  have ht0 : t 0 = a := by simp [t]
  have htn : t (n + 1) = b := by
    dsimp [t, Δ]
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hsplit : ∫ u in a..b, g u = ∑ k ∈ Finset.range (n + 1), ∫ u in t k..t (k + 1), g u := by
    rw [← ht0, ← htn]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hg.intervalIntegrable _ _).symm
  have hsum_eq : Δ * ∑ k ∈ Finset.range (n + 1), g (t k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _u in t k..t (k + 1), g (t k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show t (k + 1) - t k = Δ by dsimp [t]; push_cast; ring]
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(∫ _u in t k..t (k + 1), g (t k)) - ∫ u in t k..t (k + 1), g u| ≤
        Δ * ((ε / 2) / (b - a)) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hle : t k ≤ t (k + 1) := by dsimp [t]; push_cast; nlinarith [(hstep_pos n).le]
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable (t k) (t (k + 1)))
      (hg.intervalIntegrable (t k) (t (k + 1)))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u ↦ g (t k) - g u) (a := t k) (b := t (k + 1))
      (C := (ε / 2) / (b - a)) fun u hu ↦ by
        rw [Set.uIoc_of_le hle] at hu
        have htk_mem : t k ∈ Set.Icc a b := ⟨by dsimp [t]; nlinarith [(hstep_pos n).le], by
          dsimp [t, Δ]; have hkn : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk.le
          have hmul : (k : ℝ) * ((b - a) / (n + 1 : ℝ)) ≤ b - a := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
            nlinarith [sub_nonneg.2 hab]
          linarith⟩
        have hu_mem : u ∈ Set.Icc a b := ⟨htk_mem.1.trans hu.1.le, hu.2.trans (by
          dsimp [t, Δ]; have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk
          have hmul : ((k + 1 : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ)) ≤ b - a := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
            nlinarith [sub_nonneg.2 hab]
          linarith)⟩
        have hdist : dist (t k) u < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.1.le), neg_sub]
          have hdiff : t (k + 1) - t k = Δ := by dsimp [t]; push_cast; ring
          linarith [hu.2, hΔ_lt]
        simpa [Real.dist_eq, Real.norm_eq_abs] using (huc (t k) htk_mem u hu_mem hdist).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
      show t (k + 1) - t k = Δ by dsimp [t]; push_cast; ring] at hnorm
    linarith
  have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsum_val : ∑ _k ∈ Finset.range (n + 1), (Δ * ((ε / 2) / (b - a))) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [Δ]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    have : b - a ≠ 0 := (sub_pos.2 hlt).ne'; push_cast; field_simp
  linarith

/-- Continuity of the coordinatewise second derivative evaluation `B ↦ B e_i e_j`. -/
private theorem continuous_bilin_single {ι : Type*} [Finite ι] [DecidableEq ι] (i j : ι) :
    Continuous (fun B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
      B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) := by
  cases nonempty_fintype ι
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))).continuous

/-- Operator norm bound `‖B e_i e_j‖ ≤ ‖B‖` on standard basis vectors. -/
private theorem norm_bilin_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (i j : ι) :
    ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖B‖ := by
  have h1 := ContinuousLinearMap.le_opNorm (B (EuclideanSpace.single i 1))
    (EuclideanSpace.single j 1)
  have h2 := ContinuousLinearMap.le_opNorm B (EuclideanSpace.single i 1)
  have hn1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hn2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  rw [hn2, mul_one] at h1
  rw [hn1, mul_one] at h2
  exact h1.trans h2

/-- Continuity of `hessianPairing S f` for `f ∈ C²`. -/
private theorem continuous_hessianPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianPairing S f) := by
  have hf'' : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  unfold hessianPairing
  have hterm : ∀ i j : ι, Continuous (fun x : EuclideanSpace ℝ ι ↦
      S i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    fun i j ↦ continuous_const.mul ((continuous_bilin_single i j).comp hf'')
  fun_prop

/-- Compact support of `fderiv ℝ (fderiv ℝ f)` when `f` has compact support. -/
private theorem hasCompactSupport_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (fderiv ℝ (fderiv ℝ f)) :=
  (hsupp.fderiv ℝ).fderiv ℝ

/-- Compact support of `hessianPairing S f` when `f` has compact support. -/
private theorem hasCompactSupport_hessianPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (hessianPairing S f) := by
  refine (hasCompactSupport_fderiv_fderiv hsupp).mono' fun x hx ↦
    subset_tsupport _ (Function.mem_support.2 fun h0 ↦ ?_)
  exact hx (by simp [hessianPairing, h0])

/-- Adaptedness of the time-integral process `t ↦ ∫_0^t g(X_s) ds` for continuous `g`. -/
private theorem stronglyAdapted_timeIntegral {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hadapt : Adapted ℱ X) (hcont : ∀ ω, Continuous (fun t ↦ X t ω))
    {g : E → ℝ} (hg : Continuous g) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) := by
  intro t
  let seq : ℕ → Ω → ℝ := fun n ω ↦
    ((t : ℝ) / (n + 1 : ℝ)) *
      ∑ k ∈ Finset.range (n + 1),
        g (X (((k : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal) ω)
  have hmeas_seq : ∀ n : ℕ, StronglyMeasurable[ℱ t] (seq n) := fun n ↦ by
    refine StronglyMeasurable.const_mul ?_ _
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle : (((k : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal) ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      have hkn : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      nlinarith [t.coe_nonneg]
    exact hg.stronglyMeasurable.comp_measurable ((hadapt _).mono (ℱ.mono hle) le_rfl)
  refine stronglyMeasurable_of_tendsto atTop hmeas_seq ?_
  rw [tendsto_pi_nhds]
  intro ω
  have hcont_g : Continuous (fun u : ℝ ↦ g (X u.toNNReal ω)) :=
    hg.comp ((hcont ω).comp continuous_real_toNNReal)
  simpa [seq] using tendsto_leftRiemannSum hcont_g t.coe_nonneg

/-- Continuity of the time-integral path `t ↦ ∫_0^t g(X_s ω) ds`. -/
private theorem continuous_timeIntegral {E : Type*} [TopologicalSpace E]
    {Ω : Type*} {X : ℝ≥0 → Ω → E} (hcont : ∀ ω, Continuous (fun t ↦ X t ω))
    {g : E → ℝ} (hg : Continuous g) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) := by
  have hcont_g : Continuous (fun u : ℝ ↦ g (X u.toNNReal ω)) :=
    hg.comp ((hcont ω).comp continuous_real_toNNReal)
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hcont_g.intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

/-- Measurability of the stopped time integral `ω ↦ ∫_0^{τ ω} g(X_s ω) ds` for continuous `g`. -/
theorem IsFilteredBrownian.measurable_stopped_timeIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω ↦ ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), g (X s.toNNReal ω) := by
  have hadapt := stronglyAdapted_timeIntegral hX.adapted hX.continuous hg
  have hprog : IsStronglyProgressive ℱ
      (fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (X s.toNNReal ω)) :=
    hadapt.isStronglyProgressive_of_isRightContinuous fun ω _ ↦
      (continuous_timeIntegral hX.continuous hg ω).continuousAt.continuousWithinAt
  exact (measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl

/-- Single-interval Taylor error bound for a compactly supported `C²` function along `X`. -/
private theorem dynkin_step_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {Cf Cf' K η δ : ℝ}
    (hCf : ∀ x, ‖f x‖ ≤ Cf) (hCf' : ∀ x, ‖fderiv ℝ f x‖ ≤ Cf')
    (hK_bound : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K)
    (hη : 0 < η) (hδ : 0 < δ)
    (huc : ∀ x y : EuclideanSpace ℝ ι,
      ‖y - x‖ ≤ δ → ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ η)
    {tk tk1 : ℝ≥0} (htk : tk ≤ tk1) {A : Set Ω} (hA : MeasurableSet[ℱ tk] A) :
    |(∫ ω in A, (f (X tk1 ω) - f (X tk ω)) ∂P) -
      (1 / 2) * ((tk1 : ℝ) - tk) * ∫ ω in A, hessianPairing S f (X tk ω) ∂P| ≤
      (1 / 2) * η * ((tk1 : ℝ) - tk) * (∑ i : ι, S i i) +
        (K / δ ^ 2) * (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) *
          ((tk1 : ℝ) - tk) ^ 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Δ : ℝ := (tk1 : ℝ) - tk
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.2 (NNReal.coe_le_coe.2 htk)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hK_bound 0)
  have hCf'_nonneg : 0 ≤ Cf' := (norm_nonneg _).trans (hCf' 0)
  have hA_meas : MeasurableSet A := ℱ.le tk A hA
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hf''_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  let dX : Ω → EuclideanSpace ℝ ι := fun ω ↦ X tk1 ω - X tk ω
  have hlaw_dX : HasLaw dX (multivariateGaussian 0 (Δ • S)) P := hX.hasLaw_sub htk
  have hind_dX : Indep (.comap dX inferInstance) (ℱ tk) P := hX.indep_sub htk
  have hint_f1 : Integrable (fun ω ↦ f (X tk1 ω)) (P.restrict A) :=
    Integrable.of_bound
      (hf_cont.measurable.comp ((hX.adapted tk1).mono (ℱ.le tk1) le_rfl)).aestronglyMeasurable
      Cf (Filter.Eventually.of_forall fun ω ↦ hCf _)
  have hint_f0 : Integrable (fun ω ↦ f (X tk ω)) (P.restrict A) :=
    Integrable.of_bound
      (hf_cont.measurable.comp ((hX.adapted tk).mono (ℱ.le tk) le_rfl)).aestronglyMeasurable
      Cf (Filter.Eventually.of_forall fun ω ↦ hCf _)
  -- Linear term has zero integral on `A`.
  have hlin_int : Integrable (fun ω ↦ fderiv ℝ f (X tk ω) (dX ω)) (P.restrict A) := by
    have hdX_int : Integrable (fun ω ↦ ‖dX ω‖) P := by
      simpa [Function.comp_def] using hlaw_dX.integrable_comp
        (f := fun v : EuclideanSpace ℝ ι ↦ ‖v‖) IsGaussian.integrable_id.norm
    have hmeas_lin : AEStronglyMeasurable (fun ω ↦ fderiv ℝ f (X tk ω) (dX ω)) (P.restrict A) := by
      have h1 : Measurable (fun ω ↦ fderiv ℝ f (X tk ω)) :=
        hf'_cont.measurable.comp ((hX.adapted tk).mono (ℱ.le tk) le_rfl)
      have h2 : Measurable dX :=
        ((hX.adapted tk1).mono (ℱ.le tk1) le_rfl).sub ((hX.adapted tk).mono (ℱ.le tk) le_rfl)
      exact (isBoundedBilinearMap_apply.continuous.measurable.comp
        (h1.prodMk h2)).aestronglyMeasurable
    refine (hdX_int.const_mul Cf').integrableOn.mono' hmeas_lin
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCf' _) (norm_nonneg _))
  have hlin_zero : ∫ ω in A, fderiv ℝ f (X tk ω) (dX ω) ∂P = 0 := by
    have hexp1 : ∀ ω, fderiv ℝ f (X tk ω) (dX ω) =
        ∑ i : ι, fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1) * dX ω i := fun ω ↦
      linear_apply_eq_sum_basis _ _
    simp_rw [hexp1]
    have hgi_data : ∀ i : ι,
        let Gi : Ω → ℝ := A.indicator fun ω ↦ fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1)
        let Hi : Ω → ℝ := fun ω ↦ dX ω i
        Integrable Gi P ∧ Integrable Hi P ∧ IndepFun Gi Hi P := fun i ↦ by
      let Gi : Ω → ℝ := A.indicator fun ω ↦ fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1)
      let Hi : Ω → ℝ := fun ω ↦ dX ω i
      have hGi_meas : Measurable[ℱ tk] Gi :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.measurable.comp
          (hf'_cont.measurable.comp (hX.adapted tk))).indicator hA
      have hGi_int : Integrable Gi P :=
        Integrable.of_bound (hGi_meas.mono (ℱ.le tk) le_rfl).aestronglyMeasurable Cf'
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ A
            · simp only [Gi, Set.indicator_of_mem hω]
              have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ f (X tk ω))
                (EuclideanSpace.single i 1)
              have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
              rw [hn, mul_one] at h1
              exact h1.trans (hCf' _)
            · simp [Gi, hω, hCf'_nonneg])
      have hHi_int : Integrable Hi P := by
        have hproj :
            Integrable (fun v : EuclideanSpace ℝ ι ↦ v i) (multivariateGaussian 0 (Δ • S)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id
        simpa [Hi, Function.comp_def] using hlaw_dX.integrable_comp hproj
      have hind_i : IndepFun Gi Hi P := by
        refine (IndepFun_iff_Indep _ _ _).2 ?_
        have hle_H : MeasurableSpace.comap Hi inferInstance ≤
            MeasurableSpace.comap dX inferInstance := by
          have hcomp : Hi = (fun v : EuclideanSpace ℝ ι ↦ v i) ∘ dX := rfl
          rw [hcomp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comap_le
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_left hind_dX hle_H).symm
          hGi_meas.comap_le
      exact ⟨hGi_int, hHi_int, hind_i⟩
    have hint_i : ∀ i : ι,
        Integrable (fun ω ↦ fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1) * dX ω i)
          (P.restrict A) := fun i ↦ by
      obtain ⟨hG, hH, hind⟩ := hgi_data i
      change IntegrableOn _ A P
      rw [← integrable_indicator_iff hA_meas]
      refine (hind.integrable_mul hG hH).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨hG, hH, hind⟩ := hgi_data i
    have hrew : ∫ ω in A, fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1) * dX ω i ∂P =
        ∫ ω, (A.indicator (fun ω ↦ fderiv ℝ f (X tk ω) (EuclideanSpace.single i 1)) ω) *
          dX ω i ∂P := by
      rw [← integral_indicator hA_meas]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ A <;> simp [hω])
    rw [hrew]
    have hprod := hind.integral_bilin hG hH (ContinuousLinearMap.mul ℝ ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at hprod
    rw [hprod]
    have hmean : ∫ ω, dX ω i ∂P = 0 := by
      have h : ∫ ω, dX ω i ∂P =
          ∫ v : EuclideanSpace ℝ ι, v i ∂(multivariateGaussian 0 (Δ • S)) := by
        simpa [Function.comp_def] using
          hlaw_dX.integral_comp (f := fun v : EuclideanSpace ℝ ι ↦ v i) (by fun_prop)
      rw [h, TauCeti.Probability.integral_eval_multivariateGaussian]
      simp
    simp [hmean]
  -- Quadratic term equals `(1 / 2) * Δ * ∫_A ⟨S, Hf(X_tk)⟩`.
  have hquad_int :
      Integrable (fun ω ↦ (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω))
        (P.restrict A) := by
    have hdX2_int : Integrable (fun ω ↦ ‖dX ω‖ ^ 2) P := by
      simpa [Function.comp_def] using
        hlaw_dX.integrable_comp (integrable_norm_sq_multivariateGaussian (S := Δ • S))
    have hmeas_q : AEStronglyMeasurable
        (fun ω ↦ (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω)) (P.restrict A) := by
      have h1 : Measurable (fun ω ↦ fderiv ℝ (fderiv ℝ f) (X tk ω)) :=
        hf''_cont.measurable.comp ((hX.adapted tk).mono (ℱ.le tk) le_rfl)
      have h2 : Measurable dX :=
        ((hX.adapted tk1).mono (ℱ.le tk1) le_rfl).sub ((hX.adapted tk).mono (ℱ.le tk) le_rfl)
      have h3 : Measurable (fun ω ↦ fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω)) :=
        isBoundedBilinearMap_apply.continuous.measurable.comp (h1.prodMk h2)
      exact ((isBoundedBilinearMap_apply.continuous.measurable.comp
        (h3.prodMk h2)).const_mul (1 / 2)).aestronglyMeasurable
    refine (hdX2_int.const_mul ((1 / 2) * K)).integrableOn.mono' hmeas_q
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω)) (dX ω)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (X tk ω)) (dX ω)
    nlinarith [hK_bound (X tk ω), norm_nonneg (dX ω), sq_nonneg ‖dX ω‖]
  have hquad_eq :
      ∫ ω in A, (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω) ∂P =
        (1 / 2) * Δ * ∫ ω in A, hessianPairing S f (X tk ω) ∂P := by
    rw [integral_const_mul]
    have hexp : ∀ ω, fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω) =
        ∑ i : ι, ∑ j : ι,
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            (dX ω i * dX ω j) := fun ω ↦ by
      rw [bilin_apply_eq_sum_basis]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hGij_data : ∀ i j : ι,
        let Gij : Ω → ℝ := A.indicator fun ω ↦
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        let Hij : Ω → ℝ := fun ω ↦ dX ω i * dX ω j
        Integrable Gij P ∧ Integrable Hij P ∧ IndepFun Gij Hij P := fun i j ↦ by
      let Gij : Ω → ℝ := A.indicator fun ω ↦
        fderiv ℝ (fderiv ℝ f) (X tk ω)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      let Hij : Ω → ℝ := fun ω ↦ dX ω i * dX ω j
      have hGij_meas : Measurable[ℱ tk] Gij :=
        ((continuous_bilin_single i j).measurable.comp
          (hf''_cont.measurable.comp (hX.adapted tk))).indicator hA
      have hGij_int : Integrable Gij P :=
        Integrable.of_bound (hGij_meas.mono (ℱ.le tk) le_rfl).aestronglyMeasurable K
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ A
            · simp only [Gij, Set.indicator_of_mem hω]
              exact (norm_bilin_single_le _ i j).trans (hK_bound _)
            · simp [Gij, hω, hK])
      have hHij_int : Integrable Hij P := by
        have hi : MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 2 (multivariateGaussian 0 (Δ • S)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
        have hj : MemLp (fun v : EuclideanSpace ℝ ι ↦ v j) 2 (multivariateGaussian 0 (Δ • S)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id
        simpa [Hij, Function.comp_def] using hlaw_dX.integrable_comp (hi.integrable_mul hj)
      have hind_ij : IndepFun Gij Hij P := by
        refine (IndepFun_iff_Indep _ _ _).2 ?_
        have hle_H : MeasurableSpace.comap Hij inferInstance ≤
            MeasurableSpace.comap dX inferInstance := by
          have hcomp : Hij = (fun v : EuclideanSpace ℝ ι ↦ v i * v j) ∘ dX := rfl
          rw [hcomp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable.comap_le)
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_left hind_dX hle_H).symm
          hGij_meas.comap_le
      exact ⟨hGij_int, hHij_int, hind_ij⟩
    have hint_ij : ∀ i j : ι,
        Integrable (fun ω ↦
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            (dX ω i * dX ω j)) (P.restrict A) := fun i j ↦ by
      obtain ⟨hG, hH, hind⟩ := hGij_data i j
      change IntegrableOn _ A P
      rw [← integrable_indicator_iff hA_meas]
      refine (hind.integrable_mul hG hH).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j]
    have heach : ∀ i j : ι,
        ∫ ω in A,
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            (dX ω i * dX ω j) ∂P =
          (Δ * S i j) * ∫ ω in A,
            fderiv ℝ (fderiv ℝ f) (X tk ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂P := fun i j ↦ by
      obtain ⟨hG, hH, hind⟩ := hGij_data i j
      have hrew : ∫ ω in A,
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            (dX ω i * dX ω j) ∂P =
          ∫ ω, (A.indicator (fun ω ↦ fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ω) *
            (dX ω i * dX ω j) ∂P := by
        rw [← integral_indicator hA_meas]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ A <;> simp [hω])
      rw [hrew]
      have hprod := hind.integral_bilin hG hH (ContinuousLinearMap.mul ℝ ℝ)
      simp only [ContinuousLinearMap.mul_apply'] at hprod
      rw [hprod]
      have hH_val : ∫ ω, dX ω i * dX ω j ∂P = Δ * S i j := by
        have h : ∫ ω, dX ω i * dX ω j ∂P =
            ∫ v : EuclideanSpace ℝ ι, v i * v j ∂(multivariateGaussian 0 (Δ • S)) := by
          simpa [Function.comp_def] using
            hlaw_dX.integral_comp (f := fun v : EuclideanSpace ℝ ι ↦ v i * v j) (by fun_prop)
        rw [h, integral_mul_coord_multivariateGaussian (hX.posSemidef.smul hΔ_nonneg)]
        simp
      rw [hH_val, integral_indicator hA_meas, mul_comm]
    simp_rw [heach]
    have hH_int_ij : ∀ i j : ι,
        Integrable (fun ω ↦ S i j * fderiv ℝ (fderiv ℝ f) (X tk ω)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (P.restrict A) := fun i j ↦
      Integrable.of_bound
        ((((continuous_bilin_single i j).measurable.comp (hf''_cont.measurable.comp
          ((hX.adapted tk).mono (ℱ.le tk) le_rfl))).const_mul (S i j)).aestronglyMeasurable)
        (|S i j| * K) (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_eq_abs]; gcongr
          exact (norm_bilin_single_le _ i j).trans (hK_bound _))
    have hH_expand : ∫ ω in A, hessianPairing S f (X tk ω) ∂P =
        ∑ i : ι, ∑ j : ι, S i j * ∫ ω in A,
          fderiv ℝ (fderiv ℝ f) (X tk ω)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂P := by
      unfold hessianPairing
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hH_int_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hH_int_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hH_expand, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Combine via the Taylor remainder bound.
  have hadd_x : ∀ ω, X tk ω + dX ω = X tk1 ω := fun ω ↦ by simp [dX]
  have hrem_int : Integrable
      (fun ω ↦ f (X tk ω + dX ω) - f (X tk ω) - fderiv ℝ f (X tk ω) (dX ω) -
        (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω)) (P.restrict A) := by
    simp_rw [hadd_x]; exact ((hint_f1.sub hint_f0).sub hlin_int).sub hquad_int
  have hrem_eq :
      (∫ ω in A, (f (X tk1 ω) - f (X tk ω)) ∂P) -
        (1 / 2) * Δ * ∫ ω in A, hessianPairing S f (X tk ω) ∂P =
      ∫ ω in A, (f (X tk ω + dX ω) - f (X tk ω) - fderiv ℝ f (X tk ω) (dX ω) -
        (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω)) ∂P := by
    simp_rw [hadd_x]
    have h1 := integral_sub
      (f := fun ω ↦ f (X tk1 ω) - f (X tk ω) - fderiv ℝ f (X tk ω) (dX ω))
      (g := fun ω ↦ (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω))
      ((hint_f1.sub hint_f0).sub hlin_int) hquad_int
    have h2 := integral_sub (f := fun ω ↦ f (X tk1 ω) - f (X tk ω))
      (g := fun ω ↦ fderiv ℝ f (X tk ω) (dX ω)) (hint_f1.sub hint_f0) hlin_int
    rw [h1, h2, hlin_zero, sub_zero, hquad_eq]
  rw [hrem_eq]
  have hdX2_int : Integrable (fun ω ↦ ‖dX ω‖ ^ 2) P := by
    simpa [Function.comp_def] using
      hlaw_dX.integrable_comp (integrable_norm_sq_multivariateGaussian (S := Δ • S))
  have hdX4_int : Integrable (fun ω ↦ ‖dX ω‖ ^ 4) P := by
    simpa [Function.comp_def] using hlaw_dX.integrable_comp
      (integrable_norm_pow_four_multivariateGaussian (hX.posSemidef.smul hΔ_nonneg))
  have hdom_int : Integrable (fun ω ↦ (1 / 2) * η * ‖dX ω‖ ^ 2 + (K / δ ^ 2) * ‖dX ω‖ ^ 4) P :=
    (hdX2_int.const_mul _).add (hdX4_int.const_mul _)
  have hnorm_le :
      |∫ ω in A, (f (X tk ω + dX ω) - f (X tk ω) - fderiv ℝ f (X tk ω) (dX ω) -
        (1 / 2) * fderiv ℝ (fderiv ℝ f) (X tk ω) (dX ω) (dX ω)) ∂P| ≤
      ∫ ω, ((1 / 2) * η * ‖dX ω‖ ^ 2 + (K / δ ^ 2) * ‖dX ω‖ ^ 4) ∂P :=
    abs_integral_le_integral_abs.trans <|
      (integral_mono hrem_int.abs hdom_int.integrableOn fun ω ↦
        abs_taylor_two_remainder_le hf hK hη.le hδ hK_bound huc (X tk ω) (dX ω)).trans <|
      setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun ω ↦ by positivity)
  refine hnorm_le.trans ?_
  rw [integral_add (hdX2_int.const_mul _) (hdX4_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have h2_val : ∫ ω, ‖dX ω‖ ^ 2 ∂P = Δ * ∑ i : ι, S i i := by
    have h : ∫ ω, ‖dX ω‖ ^ 2 ∂P =
        ∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 ∂(multivariateGaussian 0 (Δ • S)) := by
      simpa [Function.comp_def] using
        hlaw_dX.integral_comp (f := fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) (by fun_prop)
    rw [h, integral_norm_sq_multivariateGaussian hX.posSemidef hΔ_nonneg]
  have h4_le : ∫ ω, ‖dX ω‖ ^ 4 ∂P ≤
      (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) * Δ ^ 2 := by
    have h : ∫ ω, ‖dX ω‖ ^ 4 ∂P =
        ∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 4 ∂(multivariateGaussian 0 (Δ • S)) := by
      simpa [Function.comp_def] using
        hlaw_dX.integral_comp (f := fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 4) (by fun_prop)
    rw [h]; exact integral_norm_pow_four_multivariateGaussian_le hX.posSemidef hΔ_nonneg
  rw [h2_val]
  have h4_mul := mul_le_mul_of_nonneg_left h4_le (by positivity : 0 ≤ K / δ ^ 2)
  linarith

/-- **Dynkin martingale theorem**: for `f ∈ C_c²(ℝ^ι)` and a filtered multivariate Brownian motion
`X` with covariance `S`, `dynkinMartingale S f X` is a `Martingale` relative to `ℱ`. -/
theorem martingale_dynkin_of_hasCompactSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) :
    Martingale (dynkinMartingale S f X) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hf''_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hH_cont : Continuous (hessianPairing S f) := continuous_hessianPairing S hf
  have hH_supp : HasCompactSupport (hessianPairing S f) := hasCompactSupport_hessianPairing S hsupp
  obtain ⟨Cf, hCf⟩ := hsupp.exists_bound_of_continuous hf_cont
  obtain ⟨Cf', hCf'⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous hf'_cont
  obtain ⟨K, hK_bound⟩ :=
    (hasCompactSupport_fderiv_fderiv hsupp).exists_bound_of_continuous hf''_cont
  obtain ⟨CH, hCH⟩ := hH_supp.exists_bound_of_continuous hH_cont
  have hadapt : StronglyAdapted ℱ (dynkinMartingale S f X) := fun t ↦
    ((hf_cont.stronglyMeasurable.comp_measurable (hX.adapted t)).sub stronglyMeasurable_const).sub
      ((stronglyAdapted_timeIntegral hX.adapted hX.continuous hH_cont t).const_mul (1 / 2))
  have hint : ∀ t : ℝ≥0, Integrable (dynkinMartingale S f X t) P := fun t ↦ by
    refine Integrable.of_bound ((hadapt t).mono (ℱ.le t)).aestronglyMeasurable
      (Cf + ‖f 0‖ + (1 / 2) * (t : ℝ) * CH) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hI_le : ‖∫ s in (0 : ℝ)..(t : ℝ), hessianPairing S f (X s.toNNReal ω)‖ ≤
        CH * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hCH _
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hI_le
    unfold dynkinMartingale
    calc ‖f (X t ω) - f 0 -
            (1 / 2) * ∫ s in (0 : ℝ)..(t : ℝ), hessianPairing S f (X s.toNNReal ω)‖
        ≤ ‖f (X t ω) - f 0‖ +
            ‖(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), hessianPairing S f (X s.toNNReal ω)‖ :=
          norm_sub_le _ _
      _ ≤ (‖f (X t ω)‖ + ‖f 0‖) +
            (1 / 2) * ‖∫ s in (0 : ℝ)..(t : ℝ), hessianPairing S f (X s.toNNReal ω)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ Cf + ‖f 0‖ + (1 / 2) * (t : ℝ) * CH := by nlinarith [hCf (X t ω)]
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
    (hadapt s).aestronglyMeasurable).symm
  suffices hzero : ∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P = 0 by
    have hsub := integral_sub (μ := P.restrict A) (hint t).integrableOn (hint s).integrableOn
    linarith
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  have hts_pos : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst_lt)
  have hdiff_eq : ∀ ω, dynkinMartingale S f X t ω - dynkinMartingale S f X s ω =
      (f (X t ω) - f (X s ω)) -
        (1 / 2) * ∫ u in (s : ℝ)..(t : ℝ), hessianPairing S f (X u.toNNReal ω) := fun ω ↦ by
    have hcont_H : Continuous (fun u : ℝ ↦ hessianPairing S f (X u.toNNReal ω)) :=
      hH_cont.comp ((hX.continuous ω).comp continuous_real_toNNReal)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_H.intervalIntegrable (0 : ℝ) s) (hcont_H.intervalIntegrable (s : ℝ) t)
    unfold dynkinMartingale; linarith
  suffices hbound_all : ∀ η : ℝ, 0 < η →
      |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| ≤
        (1 / 2) * η * ((t : ℝ) - s) * (∑ i : ι, S i i) by
    by_contra hne
    have hpos : 0 < |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| :=
      abs_pos.2 hne
    have htr_nonneg : 0 ≤ ∑ i : ι, S i i := Finset.sum_nonneg fun i _ ↦ hX.posSemidef.diag_nonneg
    have hden_pos : 0 < ((t : ℝ) - s) * (∑ i : ι, S i i) + 1 := by positivity
    let η : ℝ := |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| /
      (((t : ℝ) - s) * (∑ i : ι, S i i) + 1)
    have hle := hbound_all η (div_pos hpos hden_pos)
    have hratio : ((t : ℝ) - s) * (∑ i : ι, S i i) /
        (((t : ℝ) - s) * (∑ i : ι, S i i) + 1) < 1 := by rw [div_lt_one hden_pos]; linarith
    have hdiv_lt : (1 / 2) * η * ((t : ℝ) - s) * (∑ i : ι, S i i) <
        |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| := by
      dsimp only [η]
      calc (1 / 2) * (|∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| /
              (((t : ℝ) - s) * (∑ i : ι, S i i) + 1)) * ((t : ℝ) - s) * (∑ i : ι, S i i)
          = |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| *
            ((1 / 2) * (((t : ℝ) - s) * (∑ i : ι, S i i) /
              (((t : ℝ) - s) * (∑ i : ι, S i i) + 1))) := by ring
        _ < |∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P| * 1 :=
            mul_lt_mul_of_pos_left (by linarith) hpos
        _ = _ := mul_one _
    linarith
  intro η hη
  have huc_f'' := (hasCompactSupport_fderiv_fderiv hsupp).uniformContinuous_of_continuous hf''_cont
  rw [Metric.uniformContinuous_iff] at huc_f''
  obtain ⟨δ', hδ', huc'⟩ := huc_f'' η hη
  let δ : ℝ := δ' / 2
  have hδ : 0 < δ := half_pos hδ'
  have huc : ∀ x y : EuclideanSpace ℝ ι,
      ‖y - x‖ ≤ δ → ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ η := fun x y hxy ↦ by
    have hdist : dist y x < δ' := by rw [dist_eq_norm]; dsimp only [δ] at hxy; linarith
    simpa [dist_eq_norm] using (huc' hdist).le
  let Δ : ℕ → ℝ := fun n ↦ ((t : ℝ) - s) / (n + 1 : ℝ)
  let grid : ℕ → ℕ → ℝ≥0 := fun n k ↦ s + ((k : ℝ) * Δ n).toNNReal
  have hgrid_coe : ∀ n k, (grid n k : ℝ) = (s : ℝ) + (k : ℝ) * Δ n := fun n k ↦ by
    dsimp only [grid]
    rw [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg k)
      (div_nonneg hts_pos.le (by positivity)))]
  have hgrid_zero : ∀ n, grid n 0 = s := fun n ↦ by simp [grid]
  have hgrid_last : ∀ n, grid n (n + 1) = t := fun n ↦ by
    apply NNReal.coe_injective; rw [hgrid_coe]; dsimp [Δ]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hgrid_le : ∀ n k, grid n k ≤ grid n (k + 1) := fun n k ↦ by
    rw [← NNReal.coe_le_coe, hgrid_coe, hgrid_coe]; push_cast
    nlinarith [div_nonneg hts_pos.le (by positivity : (0 : ℝ) ≤ n + 1)]
  have hgrid_diff : ∀ n k, ((grid n (k + 1) : ℝ) - (grid n k : ℝ)) = Δ n := fun n k ↦ by
    rw [hgrid_coe, hgrid_coe]; push_cast; ring
  let Rsum : ℕ → Ω → ℝ := fun n ω ↦
    (1 / 2) * (Δ n * ∑ k ∈ Finset.range (n + 1), hessianPairing S f (X (grid n k) ω))
  let Itrue : Ω → ℝ := fun ω ↦
    (1 / 2) * ∫ u in (s : ℝ)..(t : ℝ), hessianPairing S f (X u.toNNReal ω)
  have hRsum_tendsto :
      Tendsto (fun n ↦ ∫ ω in A, Rsum n ω ∂P) atTop (𝓝 (∫ ω in A, Itrue ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2) * ((t : ℝ) - s) * CH)
      (fun n ↦ ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (hH_cont.measurable.comp ((hX.adapted _).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
          ).const_mul _).const_mul _)
      (integrable_const _) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · dsimp only [Rsum]
      rw [norm_mul, Real.norm_of_nonneg (by norm_num), norm_mul,
        Real.norm_of_nonneg (div_nonneg hts_pos.le (by positivity))]
      have hsum_b : ‖∑ k ∈ Finset.range (n + 1), hessianPairing S f (X (grid n k) ω)‖ ≤
          (n + 1 : ℝ) * CH :=
        (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun k _ ↦ hCH _).trans_eq (by simp)
      have hmul_b : Δ n * ‖∑ k ∈ Finset.range (n + 1), hessianPairing S f (X (grid n k) ω)‖ ≤
          ((t : ℝ) - s) * CH :=
        (mul_le_mul_of_nonneg_left hsum_b (div_nonneg hts_pos.le (by positivity))).trans_eq
          (by field_simp)
      nlinarith
    · dsimp only [Rsum, Itrue]
      refine Filter.Tendsto.const_mul (1 / 2) ?_
      have hcont_g : Continuous (fun u : ℝ ↦ hessianPairing S f (X u.toNNReal ω)) :=
        hH_cont.comp ((hX.continuous ω).comp continuous_real_toNNReal)
      refine (tendsto_leftRiemannSum hcont_g (NNReal.coe_le_coe.2 hst)).congr fun n ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; apply NNReal.coe_injective; rw [hgrid_coe, Real.coe_toNNReal]
      have hΔ : 0 ≤ Δ n := div_nonneg hts_pos.le (by positivity)
      linarith [s.coe_nonneg, mul_nonneg (Nat.cast_nonneg k) hΔ]
  have hstep_bound : ∀ n : ℕ,
      |(∫ ω in A, (f (X t ω) - f (X s ω)) ∂P) - ∫ ω in A, Rsum n ω ∂P| ≤
        (1 / 2) * η * ((t : ℝ) - s) * (∑ i : ι, S i i) +
          (K / δ ^ 2) * (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) *
            ((t : ℝ) - s) ^ 2 / (n + 1 : ℝ) := fun n ↦ by
    have htele : ∀ ω, f (X t ω) - f (X s ω) =
        ∑ k ∈ Finset.range (n + 1), (f (X (grid n (k + 1)) ω) - f (X (grid n k) ω)) := fun ω ↦ by
      rw [Finset.sum_range_sub (fun k ↦ f (X (grid n k) ω)) (n + 1), hgrid_last, hgrid_zero]
    have hint_f : ∀ k, Integrable (fun ω ↦ f (X (grid n k) ω)) (P.restrict A) := fun k ↦
      Integrable.of_bound
        (hf_cont.measurable.comp ((hX.adapted _).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
        Cf (Filter.Eventually.of_forall fun ω ↦ hCf _)
    have hint_H : ∀ k, Integrable (fun ω ↦ hessianPairing S f (X (grid n k) ω)) (P.restrict A) :=
      fun k ↦ Integrable.of_bound
        (hH_cont.measurable.comp ((hX.adapted _).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
        CH (Filter.Eventually.of_forall fun ω ↦ hCH _)
    have hLHS_eq :
        (∫ ω in A, (f (X t ω) - f (X s ω)) ∂P) - ∫ ω in A, Rsum n ω ∂P =
          ∑ k ∈ Finset.range (n + 1),
            ((∫ ω in A, (f (X (grid n (k + 1)) ω) - f (X (grid n k) ω)) ∂P) -
              (1 / 2) * Δ n * ∫ ω in A, hessianPairing S f (X (grid n k) ω) ∂P) := by
      have h1 : ∫ ω in A, (f (X t ω) - f (X s ω)) ∂P =
          ∑ k ∈ Finset.range (n + 1),
            ∫ ω in A, (f (X (grid n (k + 1)) ω) - f (X (grid n k) ω)) ∂P := by
        simp_rw [htele]; exact integral_finsetSum _ fun k _ ↦ (hint_f (k + 1)).sub (hint_f k)
      have h2 : ∫ ω in A, Rsum n ω ∂P =
          ∑ k ∈ Finset.range (n + 1),
            (1 / 2) * Δ n * ∫ ω in A, hessianPairing S f (X (grid n k) ω) ∂P := by
        dsimp only [Rsum]
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun k _ ↦ hint_H k, ← mul_assoc, Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_sub_distrib]
    rw [hLHS_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦
      (1 / 2) * η * Δ n * (∑ i : ι, S i i) +
        (K / δ ^ 2) * (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) * (Δ n) ^ 2)
      fun k _ ↦ ?_).trans_eq ?_
    · rw [← hgrid_diff n k]
      exact dynkin_step_error_le hX hf hCf hCf' hK_bound hη hδ huc (hgrid_le n k)
        (ℱ.mono (le_self_add : s ≤ grid n k) A hA)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [Δ]; have : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
  have hLHS_lim :
      Tendsto (fun n ↦ |(∫ ω in A, (f (X t ω) - f (X s ω)) ∂P) - ∫ ω in A, Rsum n ω ∂P|)
        atTop (𝓝 |(∫ ω in A, (f (X t ω) - f (X s ω)) ∂P) - ∫ ω in A, Itrue ω ∂P|) :=
    (tendsto_const_nhds.sub hRsum_tendsto).abs
  have hRHS_lim : Tendsto (fun n : ℕ ↦ (1 / 2) * η * ((t : ℝ) - s) * (∑ i : ι, S i i) +
      (K / δ ^ 2) * (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) *
        ((t : ℝ) - s) ^ 2 / (n + 1 : ℝ))
      atTop (𝓝 ((1 / 2) * η * ((t : ℝ) - s) * (∑ i : ι, S i i))) := by
    have h0 : Tendsto (fun n : ℕ ↦
        ((K / δ ^ 2) * (3 * (Fintype.card ι : ℝ) * ∑ i : ι, (S i i) ^ 2) * ((t : ℝ) - s) ^ 2) /
          ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have heq_int : ∫ ω in A, (dynkinMartingale S f X t ω - dynkinMartingale S f X s ω) ∂P =
      (∫ ω in A, (f (X t ω) - f (X s ω)) ∂P) - ∫ ω in A, Itrue ω ∂P := by
    simp_rw [hdiff_eq]
    have hI_int : Integrable Itrue (P.restrict A) := Integrable.of_bound
      ((((stronglyAdapted_timeIntegral hX.adapted hX.continuous hH_cont t).mono (ℱ.le t)).sub
        ((stronglyAdapted_timeIntegral hX.adapted hX.continuous hH_cont s).mono (ℱ.le s))
        |>.const_mul (1 / 2)).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun ω ↦ by
          have hcont_H : Continuous (fun u : ℝ ↦ hessianPairing S f (X u.toNNReal ω)) :=
            hH_cont.comp ((hX.continuous ω).comp continuous_real_toNNReal)
          have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hcont_H.intervalIntegrable (0 : ℝ) s) (hcont_H.intervalIntegrable (s : ℝ) t)
          dsimp only [Pi.sub_apply, Itrue]; linarith))
      ((1 / 2) * ((t : ℝ) - s) * CH) (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Itrue]; rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u ↦ hessianPairing S f (X u.toNNReal ω))
          (a := (s : ℝ)) (b := (t : ℝ)) fun u _ ↦ hCH _
        rw [abs_of_nonneg hts_pos.le] at hle; nlinarith)
    have hf_sub_int : Integrable (fun ω ↦ f (X t ω) - f (X s ω)) (P.restrict A) :=
      (Integrable.of_bound
        (hf_cont.measurable.comp ((hX.adapted t).mono (ℱ.le t) le_rfl)).aestronglyMeasurable
        Cf (Filter.Eventually.of_forall fun ω ↦ hCf _)).sub
      (Integrable.of_bound
        (hf_cont.measurable.comp ((hX.adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
        Cf (Filter.Eventually.of_forall fun ω ↦ hCf _))
    exact integral_sub hf_sub_int hI_int
  rw [heq_int]
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hstep_bound)

/-- **Theorem 1 (Dynkin's formula, compactly supported `f ∈ C_c²(ℝ^ι)`)**:
For any `f ∈ C_c²(ℝ^ι)` and bounded stopping time `τ ≤ T`,
`E[f(X_τ)] = f(0) + (1 / 2) * E[∫_0^τ ⟨S, Hf(X_s)⟩ ds]`. -/
theorem dynkin_formula_of_hasCompactSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, f (X (τ ω).untopA ω) ∂P = f 0 + (1 / 2) *
      ∫ ω, (∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hM := martingale_dynkin_of_hasCompactSupport hX hf hsupp
  have hf_cont : Continuous f := hf.continuous
  have hH_cont : Continuous (hessianPairing S f) := continuous_hessianPairing S hf
  have hM_rc : ∀ ω, IsRightContinuous (fun t ↦ dynkinMartingale S f X t ω) := fun ω _ ↦
    (((hf_cont.comp (hX.continuous ω)).sub continuous_const).sub (continuous_const.mul
      (continuous_timeIntegral hX.continuous hH_cont ω))).continuousAt.continuousWithinAt
  have hprog : IsStronglyProgressive ℱ (dynkinMartingale S f X) :=
    hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hM_rc
  have hstop := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    hprog (Filter.Eventually.of_forall hM_rc) hτ hb
  have hint_stop : ∫ ω, stoppedValue (dynkinMartingale S f X) τ ω ∂P = 0 := by
    rw [integral_congr_ae hstop, integral_condExp hτ.measurableSpace_le]
    have h0 := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h0; rw [← h0]
    simp [dynkinMartingale, hX.zero]
  obtain ⟨Cf, hCf⟩ := hsupp.exists_bound_of_continuous hf_cont
  obtain ⟨CH, hCH⟩ := (hasCompactSupport_hessianPairing S hsupp).exists_bound_of_continuous hH_cont
  have hCH_nonneg : 0 ≤ CH := (norm_nonneg _).trans (hCH 0)
  have hτ_le_T : ∀ ω, (τ ω).untopA ≤ T := fun ω ↦ by
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)
    cases h : τ ω with
    | top => exact absurd h hne
    | coe r => have h1 := hb ω; rw [h] at h1; exact WithTop.coe_le_coe.1 h1
  have hXτ_meas : Measurable (fun ω ↦ X (τ ω).untopA ω) :=
    (measurable_stoppedValue hX.isStronglyProgressive hτ).mono hτ.measurableSpace_le le_rfl
  have hint_fτ : Integrable (fun ω ↦ f (X (τ ω).untopA ω)) P :=
    Integrable.of_bound (hf_cont.measurable.comp hXτ_meas).aestronglyMeasurable Cf
      (Filter.Eventually.of_forall fun ω ↦ hCf _)
  have hint_Iτ : Integrable
      (fun ω ↦ ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω)) P :=
    Integrable.of_bound (hX.measurable_stopped_timeIntegral hH_cont hτ).aestronglyMeasurable
      ((T : ℝ) * CH) (Filter.Eventually.of_forall fun ω ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦ hessianPairing S f (X s.toNNReal ω))
          (a := (0 : ℝ)) (b := ((τ ω).untopA : ℝ)) fun s _ ↦ hCH _
        rw [sub_zero, abs_of_nonneg ((τ ω).untopA).coe_nonneg] at hle
        have hT : (((τ ω).untopA : ℝ)) ≤ T := NNReal.coe_le_coe.2 (hτ_le_T ω)
        nlinarith)
  have hsplit : ∫ ω, stoppedValue (dynkinMartingale S f X) τ ω ∂P =
      (∫ ω, f (X (τ ω).untopA ω) ∂P) - f 0 - (1 / 2) *
        ∫ ω, (∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω)) ∂P := by
    change ∫ ω, (f (X (τ ω).untopA ω) - f 0 -
      (1 / 2) * ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω)) ∂P = _
    have h1 := integral_sub (μ := P) (f := fun ω ↦ f (X (τ ω).untopA ω) - f 0)
      (g := fun ω ↦ (1 / 2) * ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ),
        hessianPairing S f (X s.toNNReal ω))
      (hint_fτ.sub (integrable_const (f 0))) (hint_Iτ.const_mul (1 / 2 : ℝ))
    have h2 := integral_sub (μ := P) (f := fun ω ↦ f (X (τ ω).untopA ω))
      (g := fun _ ↦ f 0) hint_fτ (integrable_const (f 0))
    rw [h1, h2, integral_const, integral_const_mul]; simp
  linarith

/-- **Theorem 1 (Dynkin's formula for arbitrary `f ∈ C²(ℝ^ι)` along bounded stopped paths)**:
If `f ∈ C²(ℝ^ι)` (with no compact-support or growth assumption) and the stopped trajectory satisfies
`‖X_s ω‖ ≤ R` for all `s ≤ τ ω` and `τ ≤ T`, then
`E[f(X_τ)] = f(0) + (1 / 2) * E[∫_0^τ ⟨S, Hf(X_s)⟩ ds]`. -/
theorem dynkin_formula_of_bounded_stopped {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T)
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ‖X s ω‖ ≤ R) :
    ∫ ω, f (X (τ ω).untopA ω) ∂P = f 0 + (1 / 2) *
      ∫ ω, (∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω)) ∂P := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ χ x * f x
  have hdyn : ∫ ω, g (X (τ ω).untopA ω) ∂P = g 0 + (1 / 2) *
      ∫ ω, (∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S g (X s.toNNReal ω)) ∂P :=
    dynkin_formula_of_hasCompactSupport hX (χ.contDiff.mul hf)
      χ.hasCompactSupport.mul_right hτ hb
  have hg_eq_on : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ R → g x = f x := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) χ.rIn := by
      simpa [χ, Metric.mem_closedBall, dist_zero_right] using (show ‖x‖ ≤ R + 1 by linarith)
    simp [g, χ.one_of_mem_closedBall hmem]
  have hH_eq_on : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ R →
      hessianPairing S g x = hessianPairing S f x := fun x hx ↦ by
    have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) χ.rIn := by
      simpa [χ, Metric.mem_ball, dist_zero_right] using (show ‖x‖ < R + 1 by linarith)
    have hev : g =ᶠ[𝓝 x] f := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hmem] with y hy; simp [g, hy]
    simp [hessianPairing, hev.fderiv.fderiv_eq]
  have hτ_coe : ∀ ω, ((τ ω).untopA : WithTop ℝ≥0) = τ ω := fun ω ↦ by
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)
    cases h : τ ω with
    | top => exact absurd h hne
    | coe r => rfl
  have h0_eq : g 0 = f 0 := hg_eq_on 0 (by simpa using hR)
  have hf_eq_pt : ∀ ω, g (X (τ ω).untopA ω) = f (X (τ ω).untopA ω) := fun ω ↦
    hg_eq_on _ (hbound ω (τ ω).untopA (by rw [hτ_coe]))
  have hI_eq_pt : ∀ ω,
      ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S g (X s.toNNReal ω) =
      ∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), hessianPairing S f (X s.toNNReal ω) := fun ω ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ((τ ω).untopA).coe_nonneg] at hs
    have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      rw [← hτ_coe]; exact WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)
    exact hH_eq_on _ (hbound ω s.toNNReal hs_le)
  simpa only [h0_eq, hf_eq_pt, hI_eq_pt] using hdyn

/-- **Theorem 1 specialized to multilinear extensions**: for any `f : (ι → Bool) → ℝ` and any
filtered Brownian motion `X` with covariance `S` whose stopped path stays in `[-r, r]^ι` up to
bounded stopping time `τ ≤ T`,
`E[f(X_τ)] = f(0) + (1 / 2) * E[∫_0^τ ∑_{i ≠ j} S_{ij} ∂_{i, j} f(X_s) ds]`. -/
theorem dynkin_formula_multilinear_of_bounded_stopped {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Matrix ι ι ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hX : IsFilteredBrownian ℱ S X P) (f : (ι → Bool) → ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T)
    {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ∀ i : ι, |X s ω i| ≤ r) :
    ∫ ω, multilinearEval f (X (τ ω).untopA ω) ∂P = multilinearEval f 0 + (1 / 2) *
      ∫ ω, (∫ s in (0 : ℝ)..((τ ω).untopA : ℝ), ∑ i : ι, ∑ j : ι,
        if i = j then (0 : ℝ)
        else S i j * multilinearPartialDeriv f {i, j} (X s.toNNReal ω)) ∂P := by
  have hnorm_bound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      ‖X s ω‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * r := fun ω s hs ↦ by
    have hsq : ‖X s ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (X s ω i)]) (hbound ω s hs i)
    have hnonneg : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * r := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hdyn := dynkin_formula_of_bounded_stopped hX
    ((contDiff_multilinearEval f).of_le (by simp)) hτ hb (by positivity) hnorm_bound
  have hH_eq : ∀ x : EuclideanSpace ℝ ι,
      hessianPairing S (fun y : EuclideanSpace ℝ ι ↦ multilinearEval f y) x =
        ∑ i : ι, ∑ j : ι,
          if i = j then (0 : ℝ) else S i j * multilinearPartialDeriv f {i, j} x := fun x ↦ by
    unfold hessianPairing
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fderiv_multilinearEval_single]; split_ifs <;> ring
  have h0 : (0 : EuclideanSpace ℝ ι).ofLp = 0 := rfl
  simpa only [hH_eq, h0] using hdyn

/-! ### Integrability witness for Theorem 1 without compact support or growth bounds -/

/-- **Counterexample witness to unguarded Theorem 1**: for the smooth function `f(x) = exp(x^4)`
on `ℝ`, `f` is not integrable against `N(0, 1)` (the law of 1D Brownian motion at `τ ≡ 1`). Hence
Dynkin's formula requires a compact-support, growth, or bounded-stopped-path hypothesis (as in
Øksendal, Theorem 7.4.1). -/
theorem not_integrable_exp_pow_four_gaussianReal :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (x ^ 4)) (gaussianReal 0 1) := by
  intro hint
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hint
  have hconst_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
      (Set.Ici (2 : ℝ)) volume := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg hconst_pos.le, gaussianPDF,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Set.mem_Ici] at hx
    have hmul : Real.exp (x ^ 4) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (x ^ 4 - x ^ 2 / 2) := by
      rw [← mul_assoc, mul_comm (Real.exp (x ^ 4)), mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hmul]
    have hexp_ge : 1 ≤ Real.exp (x ^ 4 - x ^ 2 / 2) := by
      rw [Real.one_le_exp_iff]; have hx2 : 4 ≤ x ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x ^ 2 - 2), show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hexp_ge hconst_pos.le)
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with h0 | hfin
  · rw [eNorm_eq_zero] at h0; exact hconst_pos.ne' h0
  · simp [Real.volume_Ici] at hfin

end Papers.lipics_stacs_2022_60
