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

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Moments.Covariance

import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Moments.Mixture

/-!
# Population Covariance Decomposition, Subspace Angles, and Classical Scatter Matrices

Population mixture mean and covariance decomposition, largest principal angle between orthonormal
subspace bases, and classical multigroup sample scatter matrices with rank bounds and total scatter
identity, formalized in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Main declarations
- **Population mixture**: `mixtureMean`, `mixtureWithinCov`, `mixtureBetweenCov`, `popWithinCov`,
  `popBetweenCov`, `integral_finiteMixtureMeasure_eq_mixtureMean`, `isSymm_mixtureBetweenCov`,
  `covMatrix_finiteMixtureMeasure_eq_within_add_between`, `posSemidef_mixtureBetweenCov`,
  `isSymm_mixtureWithinCov`, `posSemidef_mixtureWithinCov`, `posDef_mixtureWithinCov`.
- **Subspace angle**: `subspaceAngle`, `subspaceAngle_mem_Icc`,
  `spectralNorm_orthonormalProjMat_sub_mem_Icc`, `sin_subspaceAngle`.
- **Classical sample scatter & rank bounds**: `sampleGroupMean`, `sampleOverallMean`,
  `sampleGroupCov`, `samplePooledCov`, `classicalBetweenScatter`, `classicalWithinScatter`,
  `classicalWithinScatter_eq_smul_samplePooledCov`, `sampleOverallMean_eq_total_avg`,
  `isSymm_classicalBetweenScatter`, `posSemidef_classicalBetweenScatter`,
  `isSymm_classicalWithinScatter`, `posSemidef_classicalWithinScatter`,
  `rank_classicalBetweenScatter_le`, `rank_classicalWithinScatter_le`,
  `sum_totalScatter_eq_smul_add`.

## Source correspondence
Corresponds to `arXiv:2211.08120v1` (`RobTRatios_v2.tex`), Section 1 and Section 2:
- `\label{eq:E(X)}`, `\label{eq:Var(X)}`: `integral_finiteMixtureMeasure_eq_mixtureMean`,
  `covMatrix_finiteMixtureMeasure_eq_within_add_between`
- Section 1 (subspace angle): `subspaceAngle`, `subspaceAngle_mem_Icc`,
  `spectralNorm_orthonormalProjMat_sub_mem_Icc`, `sin_subspaceAngle`
- `\label{eq:SbSw}` & Section 2 rank bounds: `classicalBetweenScatter`, `classicalWithinScatter`,
  `classicalWithinScatter_eq_smul_samplePooledCov`, `rank_classicalBetweenScatter_le`,
  `rank_classicalWithinScatter_le`, `sum_totalScatter_eq_smul_add`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal

private lemma posSemidef_vecMulVec_self {m : ℕ} (u : Fin m → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star u

private lemma vecMulVec_mulVec_eq {m : ℕ} (u v x : Fin m → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 1. Population Mixture Mean and Covariance Decomposition -/

section PopulationMixture

variable {g d : ℕ}

/-- Weighted mixture mean `∑ j, w j • μ j` of `g` group mean vectors in `ℝ^d`. -/
def mixtureMean (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) : Fin d → ℝ := ∑ j : Fin g, w j • μ j

/-- Definitional unfolding of `mixtureMean`. -/
theorem mixtureMean_def (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) :
    mixtureMean w μ = ∑ j : Fin g, w j • μ j := by rfl

@[simp, grind =]
theorem mixtureMean_apply (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) (i : Fin d) :
    mixtureMean w μ i = ∑ j : Fin g, w j * μ j i := by simp [mixtureMean_def]

/-- Weighted within-group covariance matrix `∑ j, w j • S j`. -/
def mixtureWithinCov (w : Fin g → ℝ) (S : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := ∑ j : Fin g, w j • S j

/-- Definitional unfolding of `mixtureWithinCov`. -/
theorem mixtureWithinCov_def (w : Fin g → ℝ) (S : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    mixtureWithinCov w S = ∑ j : Fin g, w j • S j := by rfl

@[simp, grind =]
theorem mixtureWithinCov_apply (w : Fin g → ℝ) (S : Fin g → Matrix (Fin d) (Fin d) ℝ)
    (i k : Fin d) : mixtureWithinCov w S i k = ∑ j : Fin g, w j * S j i k := by
  simp [mixtureWithinCov_def, Matrix.sum_apply]

/-- Weighted between-group covariance matrix
`∑ j, w j • vecMulVec (μ j - mixtureMean w μ) (μ j - mixtureMean w μ)`. -/
def mixtureBetweenCov (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin g, w j • vecMulVec (μ j - mixtureMean w μ) (μ j - mixtureMean w μ)

/-- Definitional unfolding of `mixtureBetweenCov`. -/
theorem mixtureBetweenCov_def (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) :
    mixtureBetweenCov w μ =
      ∑ j : Fin g, w j • vecMulVec (μ j - mixtureMean w μ) (μ j - mixtureMean w μ) := by rfl

@[simp, grind =]
theorem mixtureBetweenCov_apply (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) (i k : Fin d) :
    mixtureBetweenCov w μ i k =
      ∑ j : Fin g, w j * ((μ j i - mixtureMean w μ i) * (μ j k - mixtureMean w μ k)) := by
  simp [mixtureBetweenCov_def, Matrix.sum_apply, vecMulVec_apply]

/-- The between-group covariance matrix is symmetric. -/
theorem isSymm_mixtureBetweenCov (w : Fin g → ℝ) (μ : Fin g → Fin d → ℝ) :
    (mixtureBetweenCov w μ).IsSymm := by
  ext i k; simp only [transpose_apply, mixtureBetweenCov_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The between-group covariance matrix is positive semidefinite for nonnegative weights. -/
theorem posSemidef_mixtureBetweenCov {w : Fin g → ℝ} (hw : ∀ j, 0 ≤ w j) (μ : Fin g → Fin d → ℝ) :
    (mixtureBetweenCov w μ).PosSemidef := by
  rw [mixtureBetweenCov_def]
  exact posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul (hw j)

/-- The within-group covariance matrix is symmetric when each component covariance is symmetric. -/
theorem isSymm_mixtureWithinCov (w : Fin g → ℝ) {S : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).IsSymm) : (mixtureWithinCov w S).IsSymm := by
  ext i k; simp only [transpose_apply, mixtureWithinCov_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show S j k i = S j i k from congr_fun₂ (hS j).eq i k]

/-- The within-group covariance matrix is positive semidefinite for nonnegative weights and
positive-semidefinite component covariances. -/
theorem posSemidef_mixtureWithinCov {w : Fin g → ℝ} (hw : ∀ j, 0 ≤ w j)
    {S : Fin g → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ j, (S j).PosSemidef) :
    (mixtureWithinCov w S).PosSemidef := by
  rw [mixtureWithinCov_def]; exact posSemidef_sum _ fun j _ ↦ (hS j).smul (hw j)

/-- The within-group covariance matrix is positive definite when weights are nonnegative with
positive total sum and every component covariance matrix is positive definite. -/
theorem posDef_mixtureWithinCov {w : Fin g → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : 0 < ∑ j, w j)
    {S : Fin g → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ j, (S j).PosDef) :
    (mixtureWithinCov w S).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_mixtureWithinCov w fun j ↦ (hS j).isHermitian.isSymm))
    fun v hv ↦ ?_
  obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ Finset.univ, 0 < w j₀ := by
    by_contra! h; linarith [Finset.sum_nonpos h]
  simp only [mixtureWithinCov_def, star_trivial, sum_mulVec, dotProduct_sum, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j) ?_) ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ ?_⟩
  · simpa only [star_trivial] using (hS j).posSemidef.dotProduct_mulVec_nonneg v
  · simpa only [star_trivial] using (hS j₀).dotProduct_mulVec_pos hv

/-- Population within-group covariance matrix `∑ j, p_j • covMatrix (K j)` of a finite mixture. -/
def popWithinCov (p : StdSimplex ℝ≥0 (Fin g)) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ := ∑ j : Fin g, (p.weights j : ℝ) • TauCeti.covMatrix (K j)

/-- Definitional unfolding of `popWithinCov`. -/
theorem popWithinCov_def (p : StdSimplex ℝ≥0 (Fin g))
    (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) :
    popWithinCov p K = ∑ j : Fin g, (p.weights j : ℝ) • TauCeti.covMatrix (K j) := by rfl

/-- Population between-group covariance matrix `∑ j, p_j • (μ_j - μ) (μ_j - μ)ᵀ` of a finite
mixture on `EuclideanSpace ℝ (Fin d)`. -/
def popBetweenCov (p : StdSimplex ℝ≥0 (Fin g)) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  let μ : Fin g → EuclideanSpace ℝ (Fin d) := fun j ↦ ∫ x, x ∂K j
  let μbar : EuclideanSpace ℝ (Fin d) := ∑ j : Fin g, (p.weights j : ℝ) • μ j
  ∑ j : Fin g, (p.weights j : ℝ) • vecMulVec (μ j - μbar).ofLp (μ j - μbar).ofLp

/-- Definitional unfolding of `popBetweenCov`. -/
theorem popBetweenCov_def (p : StdSimplex ℝ≥0 (Fin g))
    (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) :
    popBetweenCov p K = ∑ j : Fin g, (p.weights j : ℝ) •
      vecMulVec ((∫ x, x ∂K j) - ∑ l : Fin g, (p.weights l : ℝ) • ∫ x, x ∂K l).ofLp
        ((∫ x, x ∂K j) - ∑ l : Fin g, (p.weights l : ℝ) • ∫ x, x ∂K l).ofLp := by rfl

private lemma memLp_coord {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) 2 μ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    h.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

/-- **Population mixture expectation identity**:
`∫ x, x ∂finiteMixtureMeasure p K = ∑ j, p_j • ∫ x, x ∂K j`. -/
theorem integral_finiteMixtureMeasure_eq_mixtureMean (p : StdSimplex ℝ≥0 (Fin g))
    (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (K j)]
    (hK : ∀ j, MemLp id 2 (K j)) :
    ∫ x, x ∂TauCeti.Probability.finiteMixtureMeasure p K =
      ∑ j : Fin g, (p.weights j : ℝ) • ∫ x, x ∂K j :=
  TauCeti.Probability.integral_finiteMixtureMeasure <|
    (TauCeti.Probability.memLp_finiteMixtureMeasure fun j _ ↦ hK j).integrable one_le_two

/-- **Law of total covariance for finite mixtures**:
`covMatrix (finiteMixtureMeasure p K) = popWithinCov p K + popBetweenCov p K`. -/
theorem covMatrix_finiteMixtureMeasure_eq_within_add_between (p : StdSimplex ℝ≥0 (Fin g))
    (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (K j)]
    (hK : ∀ j, MemLp id 2 (K j)) :
    TauCeti.covMatrix (TauCeti.Probability.finiteMixtureMeasure p K) =
      popWithinCov p K + popBetweenCov p K := by
  have hmix := TauCeti.Probability.finiteMixtureMeasure_eq_bind p K
  have hmem_mix : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      ((TauCeti.Probability.categoricalMeasure p).bind K) :=
    hmix ▸ TauCeti.Probability.memLp_finiteMixtureMeasure fun j _ ↦ hK j
  have hcoord_mean (j : Fin g) (i : Fin d) : (∫ x, x ∂K j) i = ∫ x, x i ∂K j :=
    eval_integral_piLp (q := 2) (fun l ↦ (memLp_coord (hK j) l).integrable one_le_two) i
  ext i k
  rw [Matrix.add_apply, TauCeti.covMatrix_apply, hmix,
    TauCeti.Probability.covariance_bind Measurable.of_discrete
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
      (memLp_coord hmem_mix i) (memLp_coord hmem_mix k),
    TauCeti.Probability.integral_categoricalMeasure, covariance,
    TauCeti.Probability.integral_categoricalMeasure,
    TauCeti.Probability.integral_categoricalMeasure,
    TauCeti.Probability.integral_categoricalMeasure]
  simp only [popWithinCov_def, popBetweenCov_def, Matrix.sum_apply, Matrix.smul_apply,
    TauCeti.covMatrix_apply, vecMulVec_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbar (l : Fin d) : (∑ m : Fin g, (p.weights m : ℝ) • ∫ x, x ∂K m).ofLp l =
      ∑ m : Fin g, (p.weights m : ℝ) * ∫ x, x l ∂K m := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hcoord_mean]
  rw [hbar i, hbar k, ← hcoord_mean j i, ← hcoord_mean j k]

end PopulationMixture

/-! ### 2. Largest Principal Angle Between Orthonormal Subspaces -/

section SubspaceAngle

/-- The largest principal angle `arcsin ‖V Vᵀ - Vhat Vhatᵀ‖₂` between two subspaces represented by
orthonormal column bases `V` and `Vhat` (of possibly unequal dimensions). -/
def subspaceAngle {p k₁ k₂ : ℕ} (V : Matrix (Fin p) (Fin k₁) ℝ)
    (Vhat : Matrix (Fin p) (Fin k₂) ℝ) : ℝ :=
  Real.arcsin (Matrix.spectralNorm (orthonormalProjMat V - orthonormalProjMat Vhat))

/-- Definitional unfolding of `subspaceAngle`. -/
theorem subspaceAngle_def {p k₁ k₂ : ℕ} (V : Matrix (Fin p) (Fin k₁) ℝ)
    (Vhat : Matrix (Fin p) (Fin k₂) ℝ) : subspaceAngle V Vhat =
      Real.arcsin (Matrix.spectralNorm (orthonormalProjMat V - orthonormalProjMat Vhat)) := by rfl

/-- For orthonormal-column matrices `V` and `Vhat` (possibly of unequal column counts), the
spectral norm of the difference of their orthogonal projectors lies in `[0, 1]`. -/
theorem spectralNorm_orthonormalProjMat_sub_mem_Icc {p k₁ k₂ : ℕ}
    {V : Matrix (Fin p) (Fin k₁) ℝ} {Vhat : Matrix (Fin p) (Fin k₂) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin p) (Fin k₁))
    (hVhat : Vhat ∈ stiefelMatrixSet (Fin p) (Fin k₂)) :
    Matrix.spectralNorm (orthonormalProjMat V - orthonormalProjMat Vhat) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Matrix.spectralNorm_nonneg _, ?_⟩
  rw [Matrix.spectralNorm_def, map_sub, map_sub, orthonormalProjMat_def, orthonormalProjMat_def,
    Matrix.IsOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection hV,
    Matrix.IsOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection hVhat,
    ← Submodule.projectionGap_def]
  exact Submodule.projectionGap_le_one
    (LinearMap.range V.toEuclideanLin) (LinearMap.range Vhat.toEuclideanLin)

/-- For orthonormal-column matrices `V` and `Vhat`, `subspaceAngle V Vhat ∈ [0, π / 2]`. -/
theorem subspaceAngle_mem_Icc {p k₁ k₂ : ℕ} {V : Matrix (Fin p) (Fin k₁) ℝ}
    {Vhat : Matrix (Fin p) (Fin k₂) ℝ} (hV : V ∈ stiefelMatrixSet (Fin p) (Fin k₁))
    (hVhat : Vhat ∈ stiefelMatrixSet (Fin p) (Fin k₂)) :
    subspaceAngle V Vhat ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hmem := spectralNorm_orthonormalProjMat_sub_mem_Icc hV hVhat
  rw [subspaceAngle_def]; exact ⟨Real.arcsin_nonneg.mpr hmem.1, Real.arcsin_le_pi_div_two _⟩

/-- For orthonormal-column matrices `V` and `Vhat`, `sin (subspaceAngle V Vhat)` equals the
spectral norm of the difference of their orthogonal projectors. -/
theorem sin_subspaceAngle {p k₁ k₂ : ℕ} {V : Matrix (Fin p) (Fin k₁) ℝ}
    {Vhat : Matrix (Fin p) (Fin k₂) ℝ} (hV : V ∈ stiefelMatrixSet (Fin p) (Fin k₁))
    (hVhat : Vhat ∈ stiefelMatrixSet (Fin p) (Fin k₂)) :
    Real.sin (subspaceAngle V Vhat) =
      Matrix.spectralNorm (orthonormalProjMat V - orthonormalProjMat Vhat) := by
  have hmem := spectralNorm_orthonormalProjMat_sub_mem_Icc hV hVhat
  rw [subspaceAngle_def]; exact Real.sin_arcsin (by linarith [hmem.1]) hmem.2

end SubspaceAngle

/-! ### 3. Classical Multigroup Sample Scatter Matrices and Rank Bounds -/

section ClassicalScatter

variable {g p : ℕ} {n : Fin g → ℕ}

/-- Sample mean vector `x̄_j = n_j⁻¹ ∑ h, x_{jh}` of group `j`. -/
def sampleGroupMean (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (j : Fin g) : Fin p → ℝ :=
  ((n j : ℝ)⁻¹) • ∑ h : Fin (n j), x j h

/-- Definitional unfolding of `sampleGroupMean`. -/
theorem sampleGroupMean_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (j : Fin g) :
    sampleGroupMean x j = ((n j : ℝ)⁻¹) • ∑ h : Fin (n j), x j h := by rfl

@[simp, grind =]
theorem sampleGroupMean_apply (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (j : Fin g)
    (i : Fin p) : sampleGroupMean x j i = (n j : ℝ)⁻¹ * ∑ h : Fin (n j), x j h i := by
  simp [sampleGroupMean_def]

/-- Overall sample mean `x̄ = ∑ j, (n_j / N) • x̄_j`, where `N = ∑ j, n_j`. -/
def sampleOverallMean (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) : Fin p → ℝ :=
  ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) • sampleGroupMean x j

/-- Definitional unfolding of `sampleOverallMean`. -/
theorem sampleOverallMean_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    sampleOverallMean x =
      ∑ j : Fin g, ((n j : ℝ) / (∑ l : Fin g, (n l : ℝ))) • sampleGroupMean x j := by rfl

/-- Unbiased sample covariance matrix `S_j = (n_j - 1)⁻¹ ∑ h, (x_{jh} - x̄_j)(x_{jh} - x̄_j)ᵀ`. -/
def sampleGroupCov (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (j : Fin g) :
    Matrix (Fin p) (Fin p) ℝ := (((n j : ℝ) - 1)⁻¹) •
  ∑ h : Fin (n j), vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)

/-- Definitional unfolding of `sampleGroupCov`. -/
theorem sampleGroupCov_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (j : Fin g) :
    sampleGroupCov x j = (((n j : ℝ) - 1)⁻¹) • ∑ h : Fin (n j),
      vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j) := by rfl

/-- Pooled sample covariance matrix `S_pooled = ∑ j, ((n_j - 1) / (N - g)) • S_j`. -/
def samplePooledCov (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ j : Fin g, (((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) • sampleGroupCov x j

/-- Definitional unfolding of `samplePooledCov`. -/
theorem samplePooledCov_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    samplePooledCov x = ∑ j : Fin g,
      (((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) • sampleGroupCov x j := by rfl

/-- Classical between-class scatter matrix `B = N⁻¹ ∑ j, n_j • (x̄_j - x̄)(x̄_j - x̄)ᵀ`. -/
def classicalBetweenScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    Matrix (Fin p) (Fin p) ℝ := ((∑ j : Fin g, (n j : ℝ))⁻¹) • ∑ j : Fin g, (n j : ℝ) •
  vecMulVec (sampleGroupMean x j - sampleOverallMean x) (sampleGroupMean x j - sampleOverallMean x)

/-- Definitional unfolding of `classicalBetweenScatter`. -/
theorem classicalBetweenScatter_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    classicalBetweenScatter x = ((∑ j : Fin g, (n j : ℝ))⁻¹) • ∑ j : Fin g, (n j : ℝ) •
      vecMulVec (sampleGroupMean x j - sampleOverallMean x)
        (sampleGroupMean x j - sampleOverallMean x) := by rfl

/-- Classical within-class scatter matrix `W = N⁻¹ ∑ j, ∑ h, (x_{jh} - x̄_j)(x_{jh} - x̄_j)ᵀ`. -/
def classicalWithinScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    Matrix (Fin p) (Fin p) ℝ := ((∑ j : Fin g, (n j : ℝ))⁻¹) • ∑ j : Fin g, ∑ h : Fin (n j),
  vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)

/-- Definitional unfolding of `classicalWithinScatter`. -/
theorem classicalWithinScatter_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    classicalWithinScatter x = ((∑ j : Fin g, (n j : ℝ))⁻¹) • ∑ j : Fin g, ∑ h : Fin (n j),
      vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j) := by rfl

/-- When every group has at least two observations and `g > 0`, the classical within-class
scatter matrix equals `((N - g) / N) • S_pooled`. -/
theorem classicalWithinScatter_eq_smul_samplePooledCov
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 2 ≤ n j) :
    classicalWithinScatter x =
      ((((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ)) •
        samplePooledCov x := by
  have hNg_pos : 0 < ((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ) := by
    have hsum : 2 * g ≤ ∑ j : Fin g, n j := by
      calc 2 * g = ∑ _j : Fin g, 2 := by simp [mul_comm]
        _ ≤ ∑ j : Fin g, n j := Finset.sum_le_sum fun j _ ↦ hn j
    linarith [show (2 * g : ℝ) ≤ ((∑ j : Fin g, n j : ℕ) : ℝ) from by exact_mod_cast hsum,
      show (0 : ℝ) < g from by exact_mod_cast hg]
  rw [classicalWithinScatter_def, samplePooledCov_def, ← Nat.cast_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnj_ne : (n j : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n j from by exact_mod_cast hn j]
  have hNg_ne : (∑ l : Fin g, (n l : ℝ)) - (g : ℝ) ≠ 0 := by
    simpa only [Nat.cast_sum] using hNg_pos.ne'
  rw [sampleGroupCov_def, smul_smul, smul_smul]; congr 1; field_simp [hNg_ne, hnj_ne]

/-- When every group is nonempty, `sampleOverallMean x` equals `N⁻¹ ∑ j, ∑ h, x_{jh}`. -/
theorem sampleOverallMean_eq_total_avg (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hn : ∀ j, 0 < n j) :
    sampleOverallMean x =
      (((∑ j : Fin g, n j : ℕ) : ℝ)⁻¹) • ∑ j : Fin g, ∑ h : Fin (n j), x j h := by
  rw [sampleOverallMean_def, Nat.cast_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnj : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
  rw [sampleGroupMean_def, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hnj, one_div]

/-- The classical between-class scatter matrix is symmetric. -/
theorem isSymm_classicalBetweenScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    (classicalBetweenScatter x).IsSymm := by
  ext i k
  simp only [transpose_apply, classicalBetweenScatter_def, Matrix.smul_apply, Matrix.sum_apply,
    vecMulVec_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- The classical between-class scatter matrix is positive semidefinite. -/
theorem posSemidef_classicalBetweenScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    (classicalBetweenScatter x).PosSemidef := by
  rw [classicalBetweenScatter_def]
  exact (posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul
    (Nat.cast_nonneg (n j))).smul (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- The classical within-class scatter matrix is symmetric. -/
theorem isSymm_classicalWithinScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    (classicalWithinScatter x).IsSymm := by
  ext i k
  simp only [transpose_apply, classicalWithinScatter_def, Matrix.smul_apply, Matrix.sum_apply,
    vecMulVec_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- The classical within-class scatter matrix is positive semidefinite. -/
theorem posSemidef_classicalWithinScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    (classicalWithinScatter x).PosSemidef := by
  rw [classicalWithinScatter_def]
  exact (posSemidef_sum _ fun _ _ ↦ posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self _).smul
    (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

private lemma sum_centered_group (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    {j : Fin g} (hj : 0 < n j) : ∑ h : Fin (n j), (x j h - sampleGroupMean x j) = 0 := by
  have hnj : (n j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  ext i
  simp only [Finset.sum_apply, Pi.sub_apply, sampleGroupMean_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  field_simp [hnj]; ring

private lemma sum_weighted_centered_means (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hN : 0 < ∑ j : Fin g, n j) :
    ∑ j : Fin g, (n j : ℝ) • (sampleGroupMean x j - sampleOverallMean x) = 0 := by
  have hN_ne : (∑ j : Fin g, (n j : ℝ)) ≠ 0 := by rw [← Nat.cast_sum]; exact_mod_cast hN.ne'
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sampleOverallMean_def, Pi.zero_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ hN_ne, sub_self]

private lemma rank_le_finrank_span_range_of_sum_vecMulVec {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (v : ι → Fin p → ℝ) :
    (∑ a : ι, c a • vecMulVec (v a) (v a)).rank ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  change Module.finrank ℝ (LinearMap.range (∑ a : ι, c a • vecMulVec (v a) (v a)).mulVecLin) ≤ _
  refine Submodule.finrank_mono ?_; rintro y ⟨u, rfl⟩; rw [mulVecLin_apply, sum_mulVec]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [smul_mulVec, vecMulVec_mulVec_eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

private lemma rank_smul_le_self (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · change Module.finrank ℝ (LinearMap.range (c • A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.range A.mulVecLin)
    refine Submodule.finrank_mono ?_; rintro y ⟨u, rfl⟩
    exact ⟨c • u, by rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, mulVec_smul]⟩

private lemma finrank_span_range_le_pred_of_sum_smul_eq_zero {m : ℕ}
    {c : Fin m → ℝ} {v : Fin m → Fin p → ℝ} (hsum : ∑ j : Fin m, c j • v j = 0)
    (j₀ : Fin m) (hc₀ : c j₀ ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ m - 1 := by
  classical
  have hv₀ : v j₀ ∈ Submodule.span ℝ ((Finset.univ.erase j₀).image v : Set (Fin p → ℝ)) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • v j) (Finset.mem_univ j₀)
    rw [hsum] at hsplit
    rw [← one_smul ℝ (v j₀), ← inv_mul_cancel₀ hc₀, mul_smul,
      eq_neg_of_add_eq_zero_left hsplit, smul_neg]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem v hj))))
  have hspan_le : Submodule.span ℝ (Set.range v) ≤
      Submodule.span ℝ ((Finset.univ.erase j₀).image v : Set (Fin p → ℝ)) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : j = j₀
    · exact hj ▸ hv₀
    · exact Submodule.subset_span
        (Finset.mem_image_of_mem v (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  exact (Submodule.finrank_mono hspan_le).trans <| (finrank_span_finset_le_card _).trans <|
    Finset.card_image_le.trans_eq (by simp [Finset.card_erase_of_mem])

/-- **Rank bound for the classical between-class scatter matrix**:
`rank B ≤ min (g - 1) p` when `0 < ∑ j, n_j` (in particular `1 ≤ g`). -/
theorem rank_classicalBetweenScatter_le (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hN : 0 < ∑ j : Fin g, n j) : (classicalBetweenScatter x).rank ≤ min (g - 1) p := by
  refine le_min ?_ (by simpa [Fintype.card_fin] using (classicalBetweenScatter x).rank_le_height)
  obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ Finset.univ, 0 < n j₀ := by
    by_contra! h
    have h0 := Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (h j hj); omega
  rw [classicalBetweenScatter_def]
  exact (rank_smul_le_self _ _).trans <| (rank_le_finrank_span_range_of_sum_vecMulVec _ _).trans <|
    finrank_span_range_le_pred_of_sum_smul_eq_zero (sum_weighted_centered_means x hN) j₀
      (by exact_mod_cast hj₀.ne')

/-- **Rank bound for the classical within-class scatter matrix**:
`rank W ≤ min (N - g) p` when every group is nonempty (`∀ j, 1 ≤ n j`). -/
theorem rank_classicalWithinScatter_le (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hn : ∀ j, 1 ≤ n j) :
    (classicalWithinScatter x).rank ≤ min ((∑ j : Fin g, n j) - g) p := by
  refine le_min ?_ (by simpa [Fintype.card_fin] using (classicalWithinScatter x).rank_le_height)
  rw [classicalWithinScatter_def]; refine (rank_smul_le_self _ _).trans ?_
  have hsub : (∑ j : Fin g, ∑ h : Fin (n j),
        vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)).rank ≤
      ∑ j : Fin g, (∑ h : Fin (n j),
        vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)).rank := by
    induction (Finset.univ : Finset (Fin g)) using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  have hgroup (j : Fin g) : (∑ h : Fin (n j),
      vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)).rank ≤ n j - 1 := by
    have h1 : (∑ h : Fin (n j),
          vecMulVec (x j h - sampleGroupMean x j) (x j h - sampleGroupMean x j)).rank ≤
        Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun h : Fin (n j) ↦ x j h - sampleGroupMean x j)) := by
      simpa only [one_smul] using
        rank_le_finrank_span_range_of_sum_vecMulVec (fun _ : Fin (n j) ↦ (1 : ℝ))
          (fun h ↦ x j h - sampleGroupMean x j)
    exact h1.trans (finrank_span_range_le_pred_of_sum_smul_eq_zero (c := fun _ ↦ (1 : ℝ))
      (by simpa only [one_smul] using sum_centered_group x (hn j)) ⟨0, hn j⟩ one_ne_zero)
  refine hsub.trans ((Finset.sum_le_sum fun j _ ↦ hgroup j).trans_eq ?_)
  zify [show g ≤ ∑ j : Fin g, n j from by
    calc g = ∑ _j : Fin g, 1 := by simp
      _ ≤ ∑ j : Fin g, n j := Finset.sum_le_sum fun j _ ↦ hn j]
  have hcast (j : Fin g) : ((n j - 1 : ℕ) : ℤ) = (n j : ℤ) - 1 := Nat.cast_sub (hn j)
  simp [hcast]

/-- **Total scatter decomposition**:
`∑ j, ∑ h, (x_{jh} - x̄)(x_{jh} - x̄)ᵀ = N • (B + W)` when every group is nonempty. -/
theorem sum_totalScatter_eq_smul_add (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hg : 0 < g) (hn : ∀ j, 0 < n j) :
    ∑ j : Fin g, ∑ h : Fin (n j),
        vecMulVec (x j h - sampleOverallMean x) (x j h - sampleOverallMean x) =
      ((∑ j : Fin g, n j : ℕ) : ℝ) •
        (classicalBetweenScatter x + classicalWithinScatter x) := by
  let j₀ : Fin g := ⟨0, hg⟩
  have hN_ne : ((∑ j : Fin g, n j : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le (hn j₀)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))).ne'
  rw [classicalBetweenScatter_def, classicalWithinScatter_def, ← Nat.cast_sum, ← smul_add,
    smul_smul, mul_inv_cancel₀ hN_ne, one_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
    smul_eq_mul]
  have hzero (c : Fin p) : ∑ h : Fin (n j), (x j h c - sampleGroupMean x j c) = 0 := by
    simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply] using
      congrFun (sum_centered_group x (hn j)) c
  have hexpand (h : Fin (n j)) :
      (x j h a - sampleOverallMean x a) * (x j h b - sampleOverallMean x b) =
        (sampleGroupMean x j a - sampleOverallMean x a) *
          (sampleGroupMean x j b - sampleOverallMean x b) +
        (x j h a - sampleGroupMean x j a) * (x j h b - sampleGroupMean x j b) +
        (x j h a - sampleGroupMean x j a) * (sampleGroupMean x j b - sampleOverallMean x b) +
        (sampleGroupMean x j a - sampleOverallMean x a) * (x j h b - sampleGroupMean x j b) := by
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hzero, zero_mul, mul_zero, add_zero]

end ClassicalScatter

end Papers.arxiv_2211_08120
