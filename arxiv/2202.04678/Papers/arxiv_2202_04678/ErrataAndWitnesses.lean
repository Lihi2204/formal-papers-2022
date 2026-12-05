module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Firas Laakom, Jenni Raitoharju, Nikolaos
   Passalis, Alexandros Iosifidis, Moncef Gabbouj, "Non-Linear Spectral Dimensionality Reduction
   Under Uncertainty", arXiv:2202.04678 (v1), https://arxiv.org/abs/2202.04678. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04678.Rademacher

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Source Counterexamples and Non-Vacuity Witnesses

Provides compiling counterexamples on genuine `EuclideanSpace ℝ (Fin 2)` and RKHS carriers
satisfying all standing paper assumptions for every discrepancy recorded in
`Papers/arxiv_2202_04678/README.md` (`## Formalization Notes`), together with joint non-vacuity
domain witnesses for both linear and nonlinear (degree-2 polynomial Kolmogorov RKHS)
instantiations of Theorems 1–6 and Section II generalized eigenvalue stationarity.

## Main declarations

- `twoPointHalfProb`: symmetric two-point equiprobable distribution on `EuclideanSpace ℝ (Fin 2)`.
- `theorem1_unregularized_counterexample`: counterexample to the literal universal statement of
  Theorem 1 without norm regularization.
- `theorem2_identity_constraint_counterexample`,
  `theorem2_unconstrained_rkhsNorm_counterexample`: counterexamples showing why Theorem 2
  distinguishes `B = 1` (`αᵀ K² α`) from `αᵀ K α = m` (the span-restricted
  RKHS norm constraint).
- `linearKME_vs_linearAug_counterexample`, `linearKME_not_posDef_nonDirac_counterexample`,
  `linearKME_rank_lt_arbitraryGE_counterexample`: counterexamples to the linear-kernel diagonal
  variance formula at lines 743, 802, 1133, 1159 and to invertibility/rank monotonicity of pure
  linear KME when `x_i ≠ μ_i`.
- `domainDistributions`, `joint_linear_theorems_witness`, `joint_spectral_genEigenvec_witness`,
  `dirac_theorem4_tightness_witness`, `joint_nonlinear_kolmogorov_witness`: non-Dirac `N = 3,
  D = 2`, Section II spectral generalized eigenvector, Dirac tightness, and nonlinear degree-2
  polynomial RKHS witnesses jointly satisfying all theorem hypotheses with strict rank increase
  (`2 < 3`).

## Source correspondence

`my_bib.tex` (`arXiv:2202.04678v1`):
- Theorem 1 (, line 717): `theorem1_unregularized_counterexample`.
- Theorem 2 (, line 725): `theorem2_identity_constraint_counterexample`,
  `theorem2_unconstrained_rkhsNorm_counterexample`.
- Lines 743, 802, 1133, 1159 & Theorem 3 (, line 745):
  `linearKME_vs_linearAug_counterexample`, `linearKME_not_posDef_nonDirac_counterexample`,
  `linearKME_rank_lt_arbitraryGE_counterexample`.
-/

public section

namespace Papers.arxiv_2202_04678

open MeasureTheory InnerProductSpace Matrix ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace

section TwoPointDistributions

/-- Standard orthonormal basis vector `i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def basisVec2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

/-- Inner product of standard basis vectors in `EuclideanSpace ℝ (Fin 2)`. -/
lemma inner_basisVec2 (i j : Fin 2) :
    ⟪basisVec2 i, basisVec2 j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i j

/-- Unit norm of standard basis vectors in `EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_basisVec2 (i : Fin 2) : ‖basisVec2 i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

/-- The equiprobable two-point measure $\frac{1}{2}\delta_a + \frac{1}{2}\delta_b$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoPointHalfMeasure (a b : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

/-- Unfolding lemma for `twoPointHalfMeasure`. -/
lemma twoPointHalfMeasure_def (a b : EuclideanSpace ℝ (Fin 2)) :
    twoPointHalfMeasure a b =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b := by
  rfl

/-- `twoPointHalfMeasure a b` is a probability measure. -/
lemma isProbabilityMeasure_twoPointHalfMeasure (a b : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (twoPointHalfMeasure a b) := by
  refine ⟨?_⟩
  simp only [twoPointHalfMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- The equiprobable two-point distribution $\frac{1}{2}\delta_a + \frac{1}{2}\delta_b$ packaged as
a `ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def twoPointHalfProb (a b : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨twoPointHalfMeasure a b, isProbabilityMeasure_twoPointHalfMeasure a b⟩

/-- Coercion of `twoPointHalfProb a b` to `Measure`. -/
@[simp]
lemma coe_twoPointHalfProb (a b : EuclideanSpace ℝ (Fin 2)) :
    (twoPointHalfProb a b : Measure (EuclideanSpace ℝ (Fin 2))) = twoPointHalfMeasure a b := by
  rfl

private lemma integrable_twoPointHalf {E : Type*} [NormedAddCommGroup E]
    (a b : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E) :
    Integrable f (twoPointHalfMeasure a b) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  exact ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (by simp)).smul_measure hhalf)

private lemma integral_twoPointHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂twoPointHalfMeasure a b = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have ha : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  have hb : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  rw [twoPointHalfMeasure_def, integral_add_measure ha hb, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have htoReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [htoReal]

private lemma memLp_id_twoPointHalf (a b : EuclideanSpace ℝ (Fin 2)) :
    MemLp id 2 (twoPointHalfMeasure a b) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  exact ((memLp_dirac (by simp)).smul_measure hhalf).add_measure
    ((memLp_dirac (by simp)).smul_measure hhalf)

private lemma ne_dirac_twoPointHalf {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (z : EuclideanSpace ℝ (Fin 2)) :
    twoPointHalfMeasure a b ≠ Measure.dirac z := by
  intro heq
  have hval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {a}) heq
  have hsing : MeasurableSet ({a} : Set (EuclideanSpace ℝ (Fin 2))) := measurableSet_singleton a
  rw [twoPointHalfMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hsing, Measure.dirac_apply' _ hsing,
    Measure.dirac_apply' _ hsing] at hval
  have ha_mem : a ∈ ({a} : Set (EuclideanSpace ℝ (Fin 2))) := rfl
  have hb_nmem : b ∉ ({a} : Set (EuclideanSpace ℝ (Fin 2))) := fun h ↦ hab h.symm
  rw [Set.indicator_of_mem ha_mem, Pi.one_apply, Set.indicator_of_notMem hb_nmem] at hval
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hval
  by_cases haz : z = a
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr haz), Pi.one_apply] at hval
    have h1 : (1 : ℝ≥0∞).toReal = (1 / 2 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hval.symm
    norm_num at h1
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr haz)] at hval
    have h0 : (0 : ℝ≥0∞).toReal = (1 / 2 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hval.symm
    norm_num at h0

private lemma traceVariance_twoPointHalf (a b : EuclideanSpace ℝ (Fin 2)) :
    traceVariance (twoPointHalfMeasure a b) = (1 / 4 : ℝ) * ‖a - b‖ ^ 2 := by
  have hprob : IsProbabilityMeasure (twoPointHalfMeasure a b) :=
    isProbabilityMeasure_twoPointHalfMeasure a b
  rw [traceVariance_eq_integral_norm_sub_sq (memLp_id_twoPointHalf a b), integral_twoPointHalf,
    integral_twoPointHalf]
  have ha : a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = (1 / 2 : ℝ) • (a - b) := by module
  have hb : b - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = -(1 / 2 : ℝ) • (a - b) := by module
  rw [ha, hb, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonpos (by norm_num)]
  simp only [smul_eq_mul]
  ring

end TwoPointDistributions

section SourceCounterexamples

/-- Off-diagonal unit weight matrix `W_{ij} = 1 - δ_{ij}` on `Fin 2`. -/
noncomputable def completeOffDiagWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Symmetry of `completeOffDiagWeight`. -/
lemma completeOffDiagWeight_isSymm : completeOffDiagWeight.IsSymm := by
  ext i j
  simp [completeOffDiagWeight, Matrix.transpose_apply, eq_comm]

/-- Entrywise nonnegativity of `completeOffDiagWeight`. -/
lemma completeOffDiagWeight_nonneg (i j : Fin 2) : 0 ≤ completeOffDiagWeight i j := by
  simp only [completeOffDiagWeight, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma weightedLapMatrix_completeOffDiagWeight_entries :
    weightedLapMatrix completeOffDiagWeight 0 0 = 1 ∧
      weightedLapMatrix completeOffDiagWeight 0 1 = -1 ∧
      weightedLapMatrix completeOffDiagWeight 1 0 = -1 ∧
      weightedLapMatrix completeOffDiagWeight 1 1 = 1 := by
  have hout0 : completeOffDiagWeight.outWeight 0 = 1 := by
    simp [Matrix.outWeight_def, Fin.sum_univ_two, completeOffDiagWeight]
  have hout1 : completeOffDiagWeight.outWeight 1 = 1 := by
    simp [Matrix.outWeight_def, Fin.sum_univ_two, completeOffDiagWeight]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Matrix.outLaplacian completeOffDiagWeight) 0 0 = 1
    rw [Matrix.outLaplacian_diag, hout0]
    simp [completeOffDiagWeight]
  · change (Matrix.outLaplacian completeOffDiagWeight) 0 1 = -1
    rw [Matrix.outLaplacian_apply]
    simp [completeOffDiagWeight]
  · change (Matrix.outLaplacian completeOffDiagWeight) 1 0 = -1
    rw [Matrix.outLaplacian_apply]
    simp [completeOffDiagWeight]
  · change (Matrix.outLaplacian completeOffDiagWeight) 1 1 = 1
    rw [Matrix.outLaplacian_diag, hout1]
    simp [completeOffDiagWeight]

private lemma integrable_linearRKHS_dirac (a : EuclideanSpace ℝ (Fin 2)) :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1) (Measure.dirac a) := by
  intro
  simp only [linearRKHS_kerFun_one]
  exact integrable_dirac (by simp)

private lemma neg_basisVec2_zero_ne : -(basisVec2 0) ≠ basisVec2 0 := by
  intro heq
  have hnorm := congrArg (fun v ↦ ⟪v, basisVec2 0⟫_ℝ) heq
  rw [inner_neg_left, inner_basisVec2] at hnorm
  norm_num at hnorm

/-- **Formalization Note 1 counterexample (Theorem 1, )**: on
`H := EuclideanSpace ℝ (Fin 2)` equipped with `linearRKHS`, taking $N = 2$, $P_0 = \delta_{e_0}$,
$P_1 = \delta_{-e_0}$, $W_{ij} = 1 - \delta_{ij}$, $B = I$, and $m = 2$, the function
$f = e_0 + e_1$ is a feasible minimizer of the unregularized NGEU problem `\eqref{equ:NGEU2}` yet
does not lie in `ngeuSpanSubmodule H P`. -/
theorem theorem1_unregularized_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let e₁ := basisVec2 1
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0 then ⟨Measure.dirac e₀, inferInstance⟩
        else ⟨Measure.dirac (-e₀), inferInstance⟩
    let f : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    completeOffDiagWeight.IsSymm ∧
      (∀ i j, 0 ≤ completeOffDiagWeight i j) ∧
      (∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1) (P i : Measure _)) ∧
      ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P f = 2 ∧
      IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P)
        {g | ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P g = 2} f ∧
      f ∉ ngeuSpanSubmodule (EuclideanSpace ℝ (Fin 2)) P := by
  intro _ e₀ e₁ P f
  have hP0_m : (P 0 : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac e₀ := rfl
  have hP1_m : (P 1 : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac (-e₀) := rfl
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (P i : Measure _) := fun i ↦ by
    fin_cases i
    · exact integrable_linearRKHS_dirac e₀
    · exact integrable_linearRKHS_dirac (-e₀)
  have hP0 : ∀ g : EuclideanSpace ℝ (Fin 2),
      (∫ x, ⟪g, x⟫_ℝ ∂(P 0 : Measure (EuclideanSpace ℝ (Fin 2)))) = ⟪g, e₀⟫_ℝ := by
    intro g
    rw [hP0_m, integral_dirac]
  have hP1 : ∀ g : EuclideanSpace ℝ (Fin 2),
      (∫ x, ⟪g, x⟫_ℝ ∂(P 1 : Measure (EuclideanSpace ℝ (Fin 2)))) = -⟪g, e₀⟫_ℝ := by
    intro g
    rw [hP1_m, integral_dirac, inner_neg_right]
  have hcon : ∀ g : EuclideanSpace ℝ (Fin 2),
      ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P g = 2 * ⟪g, e₀⟫_ℝ ^ 2 := by
    intro g
    rw [ngeuConstraint_def]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, linearRKHS_apply, hP0 g, hP1 g]
    ring
  have hobj : ∀ g : EuclideanSpace ℝ (Fin 2),
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P g = 8 * ⟪g, e₀⟫_ℝ ^ 2 := by
    intro g
    rw [ngeuObjective_def]
    simp only [Fin.sum_univ_two, ↓reduceIte, completeOffDiagWeight, Matrix.of_apply, Fin.isValue,
      linearRKHS_apply, hP0 g, hP1 g]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]
    ring
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by dsimp [e₀]; rw [inner_basisVec2]; simp
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by dsimp [e₁, e₀]; rw [inner_basisVec2]; simp
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by dsimp [e₀, e₁]; rw [inner_basisVec2]; simp
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by dsimp [e₁]; rw [inner_basisVec2]; simp
  have hf_inner : ⟪f, e₀⟫_ℝ = 1 := by
    dsimp only [f]
    rw [inner_add_left, h00, h10]
    norm_num
  refine ⟨completeOffDiagWeight_isSymm, completeOffDiagWeight_nonneg, hint, ?_, ?_, ?_⟩
  · rw [hcon f, hf_inner]; norm_num
  · intro g hg
    change ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P f ≤
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P g
    change ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P g = 2 at hg
    rw [hcon g] at hg
    rw [hobj f, hobj g, hf_inner]
    linarith
  · intro hmem
    obtain ⟨α, hα⟩ := (mem_ngeuSpanSubmodule_iff (EuclideanSpace ℝ (Fin 2)) P f).mp hmem
    have hP_mu0 : rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (P 0 : Measure _) = e₀ := by
      rw [linearRKHS_rkhsMeanEmbedding_eq_integral, hP0_m, integral_dirac]
    have hP_mu1 : rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (P 1 : Measure _) = -e₀ := by
      rw [linearRKHS_rkhsMeanEmbedding_eq_integral, hP1_m, integral_dirac]
    have hleft : ⟪f, e₁⟫_ℝ = 1 := by
      dsimp only [f]
      rw [inner_add_left, h01, h11]
      norm_num
    have hright : ⟪ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) P α, e₁⟫_ℝ = 0 := by
      rw [ngeuSpanMap_def, Fin.sum_univ_two, hP_mu0, hP_mu1, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, inner_neg_left, h01]
      ring
    have heq := congrArg (fun v ↦ ⟪v, e₁⟫_ℝ) hα
    rw [hleft, hright] at heq
    norm_num at heq

/-- **Formalization Note 2a counterexample (Theorem 2, , $B = I$ vs
$\alpha^T K \alpha$)**:
when $B = I$, the constraint $U(f_\alpha) = \boldsymbol{\alpha}^T \mathbf{K}^2 \boldsymbol{\alpha}$
differs from the RKHS-norm constraint $\boldsymbol{\alpha}^T \mathbf{K} \boldsymbol{\alpha}$. -/
theorem theorem2_identity_constraint_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0 then ⟨Measure.dirac ((2 : ℝ) • e₀), inferInstance⟩
        else ⟨Measure.dirac 0, inferInstance⟩
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let K := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P
    ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P
        (ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) P α) = 16 ∧
      kernelQuadObjective K 1 α = 16 ∧
      kernelNormQuad K α = 4 ∧
      kernelQuadObjective K 1 α ≠ kernelNormQuad K α := by
  intro _ e₀ P α K
  have hP0_m : (P 0 : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac ((2 : ℝ) • e₀) := rfl
  have hP1_m : (P 1 : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac 0 := rfl
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (P i : Measure _) := fun i ↦ by
    fin_cases i
    · exact integrable_linearRKHS_dirac ((2 : ℝ) • e₀)
    · exact integrable_linearRKHS_dirac 0
  have hK00 : K 0 0 = 4 := by
    simp only [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, hP0_m,
      integral_dirac, e₀]
    rw [real_inner_smul_left, real_inner_smul_right, inner_basisVec2]
    norm_num
  have hK01 : K 0 1 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, hP1_m]
  have hK10 : K 1 0 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, hP1_m]
  have hK11 : K 1 1 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, hP1_m]
  have hcon : ngeuConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) P
      (ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) P α) = kernelQuadObjective K 1 α :=
    ngeuConstraint_ngeuSpanMap_eq 1 hint α
  have hquad : kernelQuadObjective K 1 α = 16 := by
    rw [kernelQuadObjective_def]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, α]
    rw [hK00, hK01, hK10, hK11]
    norm_num
  have hnorm : kernelNormQuad K α = 4 := by
    rw [kernelNormQuad_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, α]
    rw [hK00, hK01, hK10, hK11]
    norm_num
  exact ⟨hcon.trans hquad, hquad, hnorm, by linarith⟩

/-- **Formalization Note 2b counterexample (Theorem 2, , unconstrained
RKHS-norm feasible set)**: `kernelNormQuad K β = m` corresponds to minimizing over
`{g ∈ ngeuSpanSubmodule H P | ‖g‖ ^ 2 = m}`, not over all `{g : H | ‖g‖ ^ 2 = m}`, because vectors
orthogonal to `ngeuSpanSubmodule H P` can attain strictly smaller NGEU objective (`0 < 8`). -/
theorem theorem2_unconstrained_rkhsNorm_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let e₁ := basisVec2 1
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0 then ⟨Measure.dirac e₀, inferInstance⟩
        else ⟨Measure.dirac 0, inferInstance⟩
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let K := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P
    let f₀ := ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) P α
    let g_orth : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₁
    completeOffDiagWeight.IsSymm ∧
      (∀ i j, 0 ≤ completeOffDiagWeight i j) ∧
      (∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1) (P i : Measure _)) ∧
      kernelNormQuad K α = 4 ∧
      ‖f₀‖ ^ 2 = 4 ∧
      IsMinOn (kernelQuadObjective K (weightedLapMatrix completeOffDiagWeight))
        {β | kernelNormQuad K β = 4} α ∧
      ‖g_orth‖ ^ 2 = 4 ∧
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P g_orth = 0 ∧
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P f₀ = 8 ∧
      ¬ IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P)
          {g | ‖g‖ ^ 2 = 4} f₀ := by
  intro _ e₀ e₁ P α K f₀ g_orth
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (P i : Measure _) := fun i ↦ by
    fin_cases i
    · exact integrable_linearRKHS_dirac e₀
    · exact integrable_linearRKHS_dirac 0
  have hK00 : K 0 0 = 1 := by
    simp only [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, P,
      ProbabilityMeasure.coe_mk, ↓reduceIte, integral_dirac, e₀]
    rw [inner_basisVec2]
    norm_num
  have hK01 : K 0 1 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, P]
  have hK10 : K 1 0 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, P]
  have hK11 : K 1 1 = 0 := by
    simp [K, secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, P]
  have hL00 : weightedLapMatrix completeOffDiagWeight 0 0 = 1 :=
    weightedLapMatrix_completeOffDiagWeight_entries.1
  have hquad : ∀ β : Fin 2 → ℝ,
      kernelQuadObjective K (weightedLapMatrix completeOffDiagWeight) β = β 0 ^ 2 := by
    intro β
    rw [kernelQuadObjective_def]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    rw [hK00, hK01, hK10, hK11, hL00]
    ring
  have hnorm_β : ∀ β : Fin 2 → ℝ, kernelNormQuad K β = β 0 ^ 2 := by
    intro β
    rw [kernelNormQuad_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hK00, hK01, hK10, hK11]
    ring
  have hnorm_α : kernelNormQuad K α = 4 := by
    rw [hnorm_β α]
    simp only [α, ↓reduceIte]
    norm_num
  have hf0_norm : ‖f₀‖ ^ 2 = 4 := (norm_sq_ngeuSpanMap_eq P α).trans hnorm_α
  have hmin_α : IsMinOn (kernelQuadObjective K (weightedLapMatrix completeOffDiagWeight))
      {β | kernelNormQuad K β = 4} α := by
    intro β hβ
    change kernelQuadObjective K (weightedLapMatrix completeOffDiagWeight) α ≤
      kernelQuadObjective K (weightedLapMatrix completeOffDiagWeight) β
    change kernelNormQuad K β = 4 at hβ
    rw [hnorm_β] at hβ
    rw [hquad α, hquad β, hβ]
    simp only [α, ↓reduceIte]
    norm_num
  have hg_norm : ‖g_orth‖ ^ 2 = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_basisVec2 1]
    norm_num
  have hP0_g :
      (∫ x, ⟪g_orth, x⟫_ℝ ∂(P 0 : Measure (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    simp only [P, ProbabilityMeasure.coe_mk, ↓reduceIte, integral_dirac, g_orth, e₀, e₁]
    rw [real_inner_smul_left, inner_basisVec2]
    norm_num
  have hP1_g :
      (∫ x, ⟪g_orth, x⟫_ℝ ∂(P 1 : Measure (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    simp [P]
  have hg_obj : ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P g_orth = 0 := by
    rw [ngeuObjective_def]
    simp [Fin.sum_univ_two, hP0_g, hP1_g]
  have hf_μ0 : rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (P 0 : Measure _) = e₀ := by
    rw [linearRKHS_rkhsMeanEmbedding_eq_integral]
    simp [P]
  have hf0_eq : f₀ = (2 : ℝ) • e₀ := by
    simp [f₀, ngeuSpanMap_def, α, hf_μ0]
  have hf0_obj : ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P f₀ = 8 := by
    rw [ngeuObjective_def]
    simp only [Fin.sum_univ_two, ↓reduceIte, completeOffDiagWeight, Matrix.of_apply,
      linearRKHS_apply]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have heval0 : (∫ x, ⟪f₀, x⟫_ℝ ∂(P 0 : Measure (EuclideanSpace ℝ (Fin 2)))) = 2 := by
      simp only [P, ProbabilityMeasure.coe_mk, ↓reduceIte, integral_dirac, hf0_eq, e₀]
      rw [real_inner_smul_left, inner_basisVec2]
      norm_num
    have heval1 : (∫ x, ⟪f₀, x⟫_ℝ ∂(P 1 : Measure (EuclideanSpace ℝ (Fin 2)))) = 0 := by
      simp [P]
    simp only [h01, h10, ↓reduceIte, heval0, heval1]
    norm_num
  refine ⟨completeOffDiagWeight_isSymm, completeOffDiagWeight_nonneg, hint, hnorm_α, hf0_norm,
    hmin_α, hg_norm, hg_obj, hf0_obj, fun hmin ↦ ?_⟩
  have hle : ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P f₀ ≤
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) completeOffDiagWeight P g_orth :=
    hmin hg_norm
  linarith

/-- **Formalization Note 3a counterexample (lines 743, 802, 1133, 1159)**: for the symmetric
non-Dirac distribution $P_{\mathrm{rad}} = \frac{1}{2}\delta_{-e_0} + \frac{1}{2}\delta_{e_0}$,
the genuine linear KME diagonal entry $\mathcal{K}(P_{\mathrm{rad}}, P_{\mathrm{rad}})$ equals
`0`, whereas $\|\boldsymbol{\mu}\|^2 + \mathrm{Tr}(\Sigma) = 1$ (and similarly the single-draw
expectation $\int \langle x, x\rangle\,dP_{\mathrm{rad}} = 1 \neq 0 =
\langle \mu(P_{\mathrm{rad}}), \mu(P_{\mathrm{rad}})\rangle$). -/
theorem linearKME_vs_linearAug_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let P_rad := twoPointHalfProb (-e₀) e₀
    let P : Fin 1 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ P_rad
    (∀ z, (P_rad : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z) ∧
      MemLp id 2 (P_rad : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P 0 0 = 0 ∧
      (∫ x, ⟪x, x⟫_ℝ ∂(P_rad : Measure (EuclideanSpace ℝ (Fin 2)))) = 1 ∧
      linearAugKernelMatrix P 0 0 = 1 ∧
      secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P ≠ linearAugKernelMatrix P := by
  intro _ e₀ P_rad P
  have hmean : ∫ x, x ∂(P_rad : Measure (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [coe_twoPointHalfProb, integral_twoPointHalf]
    simp [smul_neg]
  have htr : traceVariance (P_rad : Measure (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [coe_twoPointHalfProb, traceVariance_twoPointHalf]
    have hdiff : -e₀ - e₀ = (-2 : ℝ) • e₀ := by
      rw [neg_smul, two_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonpos (by norm_num)]
    dsimp only [e₀]
    rw [norm_basisVec2]
    norm_num
  have hself_int : (∫ x, ⟪x, x⟫_ℝ ∂(P_rad : Measure (EuclideanSpace ℝ (Fin 2)))) = 1 := by
    rw [coe_twoPointHalfProb, integral_twoPointHalf]
    simp only [smul_eq_mul, inner_neg_left, inner_neg_right, neg_neg, e₀]
    rw [inner_basisVec2]
    norm_num
  have hKME00 : secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P 0 0 = 0 := by
    rw [secondLevelKernelMatrix_linearRKHS_eq P]
    simp [P, hmean]
  have hAug00 : linearAugKernelMatrix P 0 0 = 1 := by
    simp [linearAugKernelMatrix_apply, P, hmean, htr]
  refine ⟨ne_dirac_twoPointHalf neg_basisVec2_zero_ne, memLp_id_twoPointHalf (-e₀) e₀, hKME00,
    hself_int, hAug00, fun hmat ↦ ?_⟩
  have h00 := congrFun (congrFun hmat 0) 0
  linarith

/-- **Formalization Note 3b counterexample (Theorem 3,  proof line 1133)**: even
for non-Dirac distributions with finite second moments, the genuine linear KME matrix need not be
strictly positive definite, whereas `linearAugKernelMatrix P` is always strictly positive
definite. -/
theorem linearKME_not_posDef_nonDirac_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ twoPointHalfProb (-e₀) e₀
    (∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z) ∧
      (∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P).PosDef ∧
      (linearAugKernelMatrix P).PosDef := by
  intro _ e₀ P
  have hne : ∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z :=
    fun _ z ↦ ne_dirac_twoPointHalf neg_basisVec2_zero_ne z
  have hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin 2))) :=
    fun _ ↦ memLp_id_twoPointHalf (-e₀) e₀
  have hmean : ∀ i, ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin 2))) = 0 := fun _ ↦ by
    rw [coe_twoPointHalfProb, integral_twoPointHalf]
    simp [smul_neg]
  have hnot_pd : ¬ (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P).PosDef := by
    intro hpd
    have hv : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      norm_num at this
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hzero : secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P = 0 := by
      rw [secondLevelKernelMatrix_linearRKHS_eq P]
      ext i j
      simp [hmean]
    rw [hzero] at hpos
    simp at hpos
  exact ⟨hne, hMem, hnot_pd, posDef_linearAugKernelMatrix hMem hne⟩

/-- **Formalization Note 3c counterexample (Theorem 3,  when GE points differ from
means)**: when `P_i` are zero-mean non-Dirac distributions while the unperturbed GE points `x_i`
are nonzero, the genuine linear KME gives strictly lower rank (`0 < 1`) than GE on the symmetric
nonnegative graph Laplacian `weightedLapMatrix completeOffDiagWeight`. -/
theorem linearKME_rank_lt_arbitraryGE_counterexample :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ twoPointHalfProb (-e₀) e₀
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then e₀ else (2 : ℝ) • e₀
    let L := weightedLapMatrix completeOffDiagWeight
    let K_KME := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P
    let K_GE := linearGEKernelMatrix x
    completeOffDiagWeight.IsSymm ∧
      (∀ i j, 0 ≤ completeOffDiagWeight i j) ∧
      (∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z) ∧
      (∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (K_KME * L * K_KMEᵀ).rank = 0 ∧
      (K_GE * L * K_GEᵀ).rank = 1 ∧
      (K_KME * L * K_KMEᵀ).rank < (K_GE * L * K_GEᵀ).rank := by
  intro _ e₀ P x L K_KME K_GE
  have hne : ∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z :=
    fun _ z ↦ ne_dirac_twoPointHalf neg_basisVec2_zero_ne z
  have hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin 2))) :=
    fun _ ↦ memLp_id_twoPointHalf (-e₀) e₀
  have hmean : ∀ i, ∫ y, y ∂(P i : Measure (EuclideanSpace ℝ (Fin 2))) = 0 := fun _ ↦ by
    rw [coe_twoPointHalfProb, integral_twoPointHalf]
    simp [smul_neg]
  have hKME0 : K_KME = 0 := by
    dsimp [K_KME]
    rw [secondLevelKernelMatrix_linearRKHS_eq P]
    ext i j
    simp [hmean]
  have hr0 : (K_KME * L * K_KMEᵀ).rank = 0 := by
    rw [hKME0]
    simp
  have hx0 : x 0 = e₀ := rfl
  have hx1 : x 1 = (2 : ℝ) • e₀ := rfl
  have hee : ⟪e₀, e₀⟫_ℝ = 1 := by
    dsimp only [e₀]
    rw [inner_basisVec2]
    simp
  have hKGE00 : K_GE 0 0 = 1 := by
    dsimp only [K_GE]
    rw [linearGEKernelMatrix_apply, hx0, hee]
  have hKGE01 : K_GE 0 1 = 2 := by
    dsimp only [K_GE]
    rw [linearGEKernelMatrix_apply, hx0, hx1, real_inner_smul_right, hee]
    norm_num
  have hKGE10 : K_GE 1 0 = 2 := by
    dsimp only [K_GE]
    rw [linearGEKernelMatrix_apply, hx1, hx0, real_inner_smul_left, hee]
    norm_num
  have hKGE11 : K_GE 1 1 = 4 := by
    dsimp only [K_GE]
    rw [linearGEKernelMatrix_apply, hx1, real_inner_smul_left, real_inner_smul_right, hee]
    norm_num
  obtain ⟨hL00, hL01, hL10, hL11⟩ := weightedLapMatrix_completeOffDiagWeight_entries
  have hKGE_fac : K_GE = Matrix.of (fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 2) *
      Matrix.of (fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℝ) else 2) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [hKGE00, hKGE01, hKGE10, hKGE11]
    norm_num
  have hGE_le1 : (K_GE * L * K_GEᵀ).rank ≤ 1 := by
    calc (K_GE * L * K_GEᵀ).rank
        ≤ K_GE.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
      _ ≤ 1 := (Matrix.rank_le_iff_exists_eq_mul K_GE 1).mpr ⟨_, _, hKGE_fac⟩
  have hGE_ne0 : K_GE * L * K_GEᵀ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.zero_apply] at h00
    dsimp only [L] at h00
    rw [hKGE00, hKGE01, hL00, hL01, hL10, hL11] at h00
    norm_num at h00
  have hGE_pos : 0 < (K_GE * L * K_GEᵀ).rank := by
    by_contra h0
    have hle0 : (K_GE * L * K_GEᵀ).rank ≤ 0 := by omega
    obtain ⟨A, B, hAB⟩ :=
      (Matrix.rank_le_iff_exists_eq_mul (K_GE * L * K_GEᵀ) 0).mp hle0
    have hzero : K_GE * L * K_GEᵀ = 0 := by
      rw [hAB]
      ext a b
      simp
    exact hGE_ne0 hzero
  have hr1 : (K_GE * L * K_GEᵀ).rank = 1 :=
    Nat.le_antisymm hGE_le1 hGE_pos
  exact ⟨completeOffDiagWeight_isSymm, completeOffDiagWeight_nonneg, hne, hMem, hr0, hr1, by omega⟩

end SourceCounterexamples

section JointNonVacuityWitnesses

/-- Concrete family of 3 non-Dirac equiprobable two-point distributions on
`EuclideanSpace ℝ (Fin 2)` with linearly dependent means `e₀`, `e₁`, `e₀ + e₁` and strictly
positive trace variances `1`, `1`, `2`. -/
noncomputable def domainDistributions : Fin 3 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))
  | 0 => twoPointHalfProb 0 ((2 : ℝ) • basisVec2 0)
  | 1 => twoPointHalfProb 0 ((2 : ℝ) • basisVec2 1)
  | 2 => twoPointHalfProb 0 ((2 : ℝ) • basisVec2 0 + (2 : ℝ) • basisVec2 1)

private lemma domainDistributions_ne_dirac (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z := by
  fin_cases i
  · refine ne_dirac_twoPointHalf (fun h ↦ ?_) z
    have h0 := congrArg (fun v ↦ ⟪v, basisVec2 0⟫_ℝ) h
    rw [inner_zero_left, real_inner_smul_left, inner_basisVec2] at h0
    norm_num at h0
  · refine ne_dirac_twoPointHalf (fun h ↦ ?_) z
    have h1 := congrArg (fun v ↦ ⟪v, basisVec2 1⟫_ℝ) h
    rw [inner_zero_left, real_inner_smul_left, inner_basisVec2] at h1
    norm_num at h1
  · refine ne_dirac_twoPointHalf (fun h ↦ ?_) z
    have h0 := congrArg (fun v ↦ ⟪v, basisVec2 0⟫_ℝ) h
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_basisVec2, inner_basisVec2] at h0
    norm_num at h0

private lemma domainDistributions_memLp (i : Fin 3) :
    MemLp id 2 (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) := by
  fin_cases i <;> exact memLp_id_twoPointHalf _ _

private lemma domainDistributions_traceVariance_pos :
    0 < ∑ i : Fin 3, traceVariance (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Finset.sum_pos (fun i _ ↦
    traceVariance_pos_of_ne_dirac (domainDistributions_memLp i) (domainDistributions_ne_dirac i))
    ⟨0, Finset.mem_univ 0⟩

/-- Off-diagonal unit weight matrix `W_{ij} = 1 - δ_{ij}` on `Fin 3`. -/
noncomputable def witnessWeight3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma witnessWeight3_isSymm : witnessWeight3.IsSymm := by
  ext i j
  simp [witnessWeight3, Matrix.transpose_apply, eq_comm]

private lemma witnessWeight3_nonneg (i j : Fin 3) : 0 ≤ witnessWeight3 i j := by
  simp only [witnessWeight3, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma integral_domainDistributions (g : EuclideanSpace ℝ (Fin 2)) :
    (∫ x, ⟪g, x⟫_ℝ ∂(domainDistributions 0 : Measure (EuclideanSpace ℝ (Fin 2)))) =
        ⟪g, basisVec2 0⟫_ℝ ∧
      (∫ x, ⟪g, x⟫_ℝ ∂(domainDistributions 1 : Measure (EuclideanSpace ℝ (Fin 2)))) =
        ⟪g, basisVec2 1⟫_ℝ ∧
      (∫ x, ⟪g, x⟫_ℝ ∂(domainDistributions 2 : Measure (EuclideanSpace ℝ (Fin 2)))) =
        ⟪g, basisVec2 0⟫_ℝ + ⟪g, basisVec2 1⟫_ℝ := by
  simp only [domainDistributions, coe_twoPointHalfProb, integral_twoPointHalf,
    inner_zero_right, inner_add_right, real_inner_smul_right, smul_eq_mul]
  refine ⟨by ring, by ring, by ring⟩

private lemma rkhsMeanEmbedding_domainDistributions :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (domainDistributions 0 : Measure _) =
        basisVec2 0 ∧
      rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (domainDistributions 1 : Measure _) =
        basisVec2 1 ∧
      rkhsMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (domainDistributions 2 : Measure _) =
        basisVec2 0 + basisVec2 1 := by
  intro
  simp only [linearRKHS_rkhsMeanEmbedding_eq_integral, domainDistributions, coe_twoPointHalfProb,
    integral_twoPointHalf, smul_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩ <;> module

private lemma joint_linear_exists_minimizer_witness :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    ∃ (α : Fin 3 → ℝ),
      let K := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) domainDistributions
      let f := ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) domainDistributions α
      ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f = 1 ∧
      IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions)
        {g : EuclideanSpace ℝ (Fin 2) |
          ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f ∧
      kernelQuadObjective K 1 α = 1 ∧
      IsMinOn (kernelQuadObjective K (weightedLapMatrix witnessWeight3))
        {β : Fin 3 → ℝ | kernelQuadObjective K 1 β = 1} α ∧
      ∃ ρ : ℝ, IsGenEigenvec (K * weightedLapMatrix witnessWeight3 * Kᵀ) (K * 1 * Kᵀ) ρ α := by
  intro _
  let α₀ : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1 / Real.sqrt 6
  let f₀ : EuclideanSpace ℝ (Fin 2) :=
    ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) domainDistributions α₀
  obtain ⟨hμ0, hμ1, hμ2⟩ := rkhsMeanEmbedding_domainDistributions
  have hf₀_eq : f₀ = (1 / Real.sqrt 6) • basisVec2 0 + (1 / Real.sqrt 6) • basisVec2 1 := by
    simp only [f₀, ngeuSpanMap_def, Fin.sum_univ_three, Fin.isValue, hμ0, hμ1, hμ2, α₀]
    norm_num
  have hf₀_0 : ⟪f₀, basisVec2 0⟫_ℝ = 1 / Real.sqrt 6 := by
    rw [hf₀_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_basisVec2, inner_basisVec2]
    norm_num
  have hf₀_1 : ⟪f₀, basisVec2 1⟫_ℝ = 1 / Real.sqrt 6 := by
    rw [hf₀_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_basisVec2, inner_basisVec2]
    norm_num
  have hcon_eq : ∀ g : EuclideanSpace ℝ (Fin 2),
      ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g =
        2 * (⟪g, basisVec2 0⟫_ℝ ^ 2 + ⟪g, basisVec2 0⟫_ℝ * ⟪g, basisVec2 1⟫_ℝ +
          ⟪g, basisVec2 1⟫_ℝ ^ 2) := by
    intro g
    obtain ⟨hg0, hg1, hg2⟩ := integral_domainDistributions g
    rw [ngeuConstraint_def]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, linearRKHS_apply,
      hg0, hg1, hg2]
    ring
  have hobj_eq : ∀ g : EuclideanSpace ℝ (Fin 2),
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions g =
        4 * (⟪g, basisVec2 0⟫_ℝ ^ 2 - ⟪g, basisVec2 0⟫_ℝ * ⟪g, basisVec2 1⟫_ℝ +
          ⟪g, basisVec2 1⟫_ℝ ^ 2) := by
    intro g
    obtain ⟨hg0, hg1, hg2⟩ := integral_domainDistributions g
    rw [ngeuObjective_def]
    simp only [Fin.sum_univ_three, Fin.isValue, witnessWeight3, Matrix.of_apply,
      linearRKHS_apply, hg0, hg1, hg2]
    norm_num
    ring
  have hsq6 : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hf₀_feas :
      ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f₀ = 1 := by
    rw [hcon_eq, hf₀_0, hf₀_1]
    nlinarith [hsq6]
  have hf₀_min :
      IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions)
        {g : EuclideanSpace ℝ (Fin 2) |
          ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f₀ := by
    intro g hg
    change ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions f₀ ≤
      ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions g
    change ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1 at hg
    rw [hcon_eq g] at hg
    rw [hobj_eq f₀, hobj_eq g, hf₀_0, hf₀_1]
    nlinarith [hsq6, sq_nonneg (⟪g, basisVec2 0⟫_ℝ - ⟪g, basisVec2 1⟫_ℝ)]
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    simp only [linearRKHS_kerFun_one]
    fin_cases i <;> exact integrable_twoPointHalf _ _ _
  have hK_eq := (ngeu_feasible_isMinOn_equiv_matrix_opti (H := EuclideanSpace ℝ (Fin 2))
    witnessWeight3_isSymm (1 : Matrix (Fin 3) (Fin 3) ℝ) hint 1 α₀).mpr ⟨hf₀_feas, hf₀_min⟩
  have hL_symm : (weightedLapMatrix witnessWeight3).IsSymm :=
    weightedLapMatrix_isSymm witnessWeight3_isSymm
  have hB_symm : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_one]
  obtain ⟨ρ, hρ, _, _⟩ := isMinOn_kernelQuadObjective_imp_isGenEigenvec_min_eigenvalue
    hL_symm hB_symm (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) domainDistributions)
    zero_lt_one hK_eq.1 hK_eq.2
  exact ⟨α₀, hf₀_feas, hf₀_min, hK_eq.1, hK_eq.2, ⟨ρ, hρ⟩⟩

/-- **Joint Non-Vacuity Witness (Theorems 1–6 on `linearRKHS`)**: the `N = 3, D = 2` non-Dirac
distribution family `domainDistributions` simultaneously satisfies all hypotheses of Theorems 1–6
(with a nontrivial Laplacian objective `witnessWeight3` and radius `A = 2`) and exhibits strict
rank increase (`rank ≤ 2 < 3`) under `linearAugKernelMatrix`. -/
theorem joint_linear_theorems_witness :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let K_GE := linearGEKernelMatrix fun i ↦
      ∫ x, x ∂(domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))
    (∀ i z, (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z) ∧
      (∀ i, MemLp id 2 (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
        (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (linearAugKernelMatrix domainDistributions).PosDef ∧
      (K_GE * (1 : Matrix (Fin 3) (Fin 3) ℝ) * K_GEᵀ).rank <
        (linearAugKernelMatrix domainDistributions * (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          (linearAugKernelMatrix domainDistributions)ᵀ).rank ∧
      (K_GE * weightedLapMatrix witnessWeight3 * K_GEᵀ).rank ≤
        (linearAugKernelMatrix domainDistributions * weightedLapMatrix witnessWeight3 *
          (linearAugKernelMatrix domainDistributions)ᵀ).rank ∧
      empiricalRademacherComplexity
          (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ)))
          domainDistributions ≤
        (∫ S : Fin 3 → EuclideanSpace ℝ (Fin 2),
          empiricalRademacherComplexity
            (geHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ))) S
            ∂(Measure.pi fun i ↦ (domainDistributions i : Measure _))) ∧
      empiricalRademacherComplexity
          (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ)))
          domainDistributions ≤
        2 * Real.sqrt
          (Matrix.trace (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) domainDistributions)) /
          3 ∧
      0 < ∑ i : Fin 3,
        traceVariance (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      empiricalRademacherComplexity
          (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ)))
          domainDistributions ≤
        ((2 : ℝ) / 3) * Real.sqrt (Matrix.trace K_GE) +
          ((2 : ℝ) / 3) *
            Real.sqrt (∑ i : Fin 3,
              traceVariance (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ (W B : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (f : EuclideanSpace ℝ (Fin 2)),
        ngeuConstraint B domainDistributions f = m →
        IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) W domainDistributions)
          {g | ngeuConstraint B domainDistributions g = m} f →
        ∃ f_star ∈ ngeuSpanSubmodule (EuclideanSpace ℝ (Fin 2)) domainDistributions,
          ngeuConstraint B domainDistributions f_star = m ∧
          IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) W domainDistributions)
            {g | ngeuConstraint B domainDistributions g = m} f_star) ∧
      (∀ α : Fin 3 → ℝ,
        IsMinOn (kernelQuadObjective (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2))
            domainDistributions) (weightedLapMatrix witnessWeight3))
          {β | kernelQuadObjective (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2))
            domainDistributions) 1 β = 1} α ↔
        IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions)
          {g : EuclideanSpace ℝ (Fin 2) |
            ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1}
          (ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) domainDistributions α)) ∧
      (∃ (α : Fin 3 → ℝ),
        let K := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) domainDistributions
        let f := ngeuSpanMap (EuclideanSpace ℝ (Fin 2)) domainDistributions α
        ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f = 1 ∧
        IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) witnessWeight3 domainDistributions)
          {g : EuclideanSpace ℝ (Fin 2) |
            ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f ∧
        kernelQuadObjective K 1 α = 1 ∧
        IsMinOn (kernelQuadObjective K (weightedLapMatrix witnessWeight3))
          {β : Fin 3 → ℝ | kernelQuadObjective K 1 β = 1} α ∧
        ∃ ρ : ℝ, IsGenEigenvec (K * weightedLapMatrix witnessWeight3 * Kᵀ) (K * 1 * Kᵀ) ρ α) := by
  intro _ K_GE
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    simp only [linearRKHS_kerFun_one]
    fin_cases i <;> exact integrable_twoPointHalf _ _ _
  have hfac : K_GE = Matrix.of (fun i (a : Fin 2) ↦
        (∫ x, x ∂(domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) a) *
      Matrix.of (fun (a : Fin 2) j ↦
        (∫ x, x ∂(domainDistributions j : Measure (EuclideanSpace ℝ (Fin 2)))) a) := by
    ext i j
    simp only [K_GE, linearGEKernelMatrix_apply, Matrix.mul_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  have hKGE_le2 : (K_GE * (1 : Matrix (Fin 3) (Fin 3) ℝ) * K_GEᵀ).rank ≤ 2 := by
    calc (K_GE * (1 : Matrix (Fin 3) (Fin 3) ℝ) * K_GEᵀ).rank
        ≤ K_GE.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
      _ ≤ 2 := (Matrix.rank_le_iff_exists_eq_mul K_GE 2).mpr ⟨_, _, hfac⟩
  have h1_rank : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
    simp [Matrix.rank_one]
  have hlt_M : (K_GE * (1 : Matrix (Fin 3) (Fin 3) ℝ) * K_GEᵀ).rank <
      (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := by
    rw [h1_rank]; omega
  have h5 : empiricalRademacherComplexity
        (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ)))
        domainDistributions ≤
      2 * Real.sqrt
        (Matrix.trace (secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) domainDistributions)) /
        3 := by
    simpa using (empiricalRademacherComplexity_ngeu_ball_le
      (H := EuclideanSpace ℝ (Fin 2)) (N := 3) (A := 2) (by norm_num) hint).1
  have h6 : empiricalRademacherComplexity
        (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ)))
        domainDistributions ≤
      ((2 : ℝ) / 3) * Real.sqrt (Matrix.trace K_GE) +
        ((2 : ℝ) / 3) *
          Real.sqrt (∑ i : Fin 3,
            traceVariance (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    simpa using empiricalRademacherComplexity_linear_ngeu_ball_le (N := 3) (A := 2)
      (by norm_num) domainDistributions_memLp
  have h1 : ∀ (W B : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (f : EuclideanSpace ℝ (Fin 2)),
      ngeuConstraint B domainDistributions f = m →
      IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) W domainDistributions)
        {g | ngeuConstraint B domainDistributions g = m} f →
      ∃ f_star ∈ ngeuSpanSubmodule (EuclideanSpace ℝ (Fin 2)) domainDistributions,
        ngeuConstraint B domainDistributions f_star = m ∧
        IsMinOn (ngeuObjective (EuclideanSpace ℝ (Fin 2)) W domainDistributions)
          {g | ngeuConstraint B domainDistributions g = m} f_star := by
    intro W B m f hf_feas hmin
    obtain ⟨f_star, hf_mem, hfeas, _, hmin_star, _⟩ :=
      exists_span_minimizer_of_isMinOn_ngeuObjective W B hint m hf_feas hmin
    exact ⟨f_star, hf_mem, hfeas, hmin_star⟩
  refine ⟨domainDistributions_ne_dirac, domainDistributions_memLp, hint,
    posDef_linearAugKernelMatrix domainDistributions_memLp domainDistributions_ne_dirac,
    rank_linearGE_mul_lt_rank_linearAug_mul domainDistributions_memLp
      domainDistributions_ne_dirac hlt_M,
    rank_linearGE_mul_le_rank_linearAug_mul domainDistributions_memLp
      domainDistributions_ne_dirac (weightedLapMatrix witnessWeight3),
    empiricalRademacherComplexity_ngeu_ball_le_expect_ge (by norm_num) hint,
    h5, domainDistributions_traceVariance_pos, h6, h1,
    (fun α ↦ ngeu_criterion_equiv_matrix_opti witnessWeight3_isSymm 1 hint 1 α),
    joint_linear_exists_minimizer_witness⟩

/-- **Section II Generalized Eigenvalue Non-Vacuity Witness**: on the non-degenerate `N = 2`
system with `K = 1`, `L = weightedLapMatrix completeOffDiagWeight`, `B = 1`, `m = 2`, and
`α = fun _ ↦ 1`, all hypotheses of `isMinOn_kernelQuadObjective_imp_isGenEigenvec` hold and yield
a generalized eigenvector `(K * L * Kᵀ) *ᵥ α = ρ • (K * B * Kᵀ) *ᵥ α`. -/
theorem joint_spectral_genEigenvec_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L := weightedLapMatrix completeOffDiagWeight
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : Fin 2 → ℝ := fun _ ↦ 1
    L.IsSymm ∧
      B.IsSymm ∧
      kernelQuadObjective K B α = 2 ∧
      IsMinOn (kernelQuadObjective K L) {β : Fin 2 → ℝ | kernelQuadObjective K B β = 2} α ∧
      (K * B * Kᵀ).mulVec α ≠ 0 ∧
      ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α := by
  intro K L B α
  have hL : L.IsSymm := weightedLapMatrix_isSymm completeOffDiagWeight_isSymm
  have hB : B.IsSymm := by
    rw [Matrix.IsSymm]
    exact Matrix.transpose_one
  have hα : kernelQuadObjective K B α = 2 := by
    rw [kernelQuadObjective_def]
    simp only [K, B, Matrix.one_mul, Matrix.transpose_one, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, α]
    norm_num
  have hobj_eq : ∀ β : Fin 2 → ℝ, kernelQuadObjective K L β = dotProduct β (L.mulVec β) := by
    intro β
    rw [kernelQuadObjective_def]
    simp [K]
  have hobj_α : kernelQuadObjective K L α = 0 := by
    rw [hobj_eq]
    have h2 := sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix completeOffDiagWeight_isSymm α
    have hzero : (∑ i : Fin 2, ∑ j : Fin 2,
        if i = j then 0 else (α i - α j) ^ 2 * completeOffDiagWeight i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs
        · rfl
        · simp [α]
    linarith
  have hobj_nn : ∀ β : Fin 2 → ℝ, 0 ≤ kernelQuadObjective K L β := by
    intro β
    rw [hobj_eq]
    have h2 := sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix completeOffDiagWeight_isSymm β
    have hsum : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        if i = j then 0 else (β i - β j) ^ 2 * completeOffDiagWeight i j := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _) (completeOffDiagWeight_nonneg i j)
    linarith
  have hmin : IsMinOn (kernelQuadObjective K L)
      {β : Fin 2 → ℝ | kernelQuadObjective K B β = 2} α := by
    intro β _
    change kernelQuadObjective K L α ≤ kernelQuadObjective K L β
    rw [hobj_α]
    exact hobj_nn β
  have hreg : (K * B * Kᵀ).mulVec α ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [K, B, Matrix.one_mul, Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, α]
      at h00
    norm_num at h00
  exact ⟨hL, hB, hα, hmin, hreg,
    isMinOn_kernelQuadObjective_imp_isGenEigenvec hL hB K 2 hα hmin hreg⟩

/-- **Dirac Extreme-Case Non-Vacuity Witness (Theorem 4 remark)**: on `domainDistributions`
replaced by Dirac measures at `e₀, e₁, e₀ + e₁`, both sides of Theorem 4 coincide. -/
theorem dirac_theorem4_tightness_witness :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      match i with
      | 0 => basisVec2 0
      | 1 => basisVec2 1
      | 2 => basisVec2 0 + basisVec2 1
    let P : Fin 3 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ ⟨Measure.dirac (x i), inferInstance⟩
    empiricalRademacherComplexity
        (ngeuHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ))) P =
      ∫ S : Fin 3 → EuclideanSpace ℝ (Fin 2),
        empiricalRademacherComplexity
          (geHypothesisClass (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 (2 : ℝ))) S
          ∂Measure.pi fun i ↦ (P i : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro _ x P
  exact empiricalRademacherComplexity_ngeu_dirac_eq_expect_ge
    ⟨0, Metric.mem_ball_self (by norm_num)⟩
    (fun _ hw ↦ by simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le) x

/-- The nonlinear degree-2 polynomial kernel $k(x, y) = (1 + \langle x, y \rangle_{\mathbb{R}})^2$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polyDeg2Kernel (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + ⟪x, y⟫_ℝ) ^ 2

/-- Unfolding lemma for `polyDeg2Kernel`. -/
lemma polyDeg2Kernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    polyDeg2Kernel x y = (1 + ⟪x, y⟫_ℝ) ^ 2 := by
  rfl

private noncomputable def polyDeg2Feature (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun k : Fin 7 ↦
    match k with
    | 0 => 1
    | 1 => Real.sqrt 2 * x 0
    | 2 => Real.sqrt 2 * x 1
    | 3 => x 0 * x 0
    | 4 => x 0 * x 1
    | 5 => x 1 * x 0
    | 6 => x 1 * x 1

private lemma inner_polyDeg2Feature (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪polyDeg2Feature x, polyDeg2Feature y⟫_ℝ = polyDeg2Kernel x y := by
  rw [polyDeg2Kernel_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_seven]
  simp only [polyDeg2Feature, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Fin.isValue]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsqrt]
  ring

/-- The degree-2 polynomial kernel `polyDeg2Kernel` is positive semidefinite. -/
lemma posSemidef_polyDeg2Kernel : Matrix.PosSemidef polyDeg2Kernel :=
  TauCeti.posSemidef_of_inner_eq inner_polyDeg2Feature

private lemma joint_nonlinear_exists_minimizer_witness :
    let hk := posSemidef_polyDeg2Kernel
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
    let H := hk.KolmogorovSpace
    ∃ (α : Fin 3 → ℝ),
      let K := secondLevelKernelMatrix H domainDistributions
      let f := ngeuSpanMap H domainDistributions α
      ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f = 1 ∧
      IsMinOn (ngeuObjective H witnessWeight3 domainDistributions)
        {g : H | ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f ∧
      kernelQuadObjective K 1 α = 1 ∧
      IsMinOn (kernelQuadObjective K (weightedLapMatrix witnessWeight3))
        {β : Fin 3 → ℝ | kernelQuadObjective K 1 β = 1} α ∧
      ∃ ρ : ℝ, IsGenEigenvec (K * weightedLapMatrix witnessWeight3 * Kᵀ) (K * 1 * Kᵀ) ρ α := by
  intro hk _ H
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1)
      (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    fin_cases i <;> exact integrable_twoPointHalf _ _ _
  let c : ℝ := 1 / Real.sqrt 3
  let f₀ : H := c • RKHS.kerFun H 0 1
  have hf₀_eval : ∀ x : EuclideanSpace ℝ (Fin 2), f₀ x = c := by
    intro x
    have h1 : (c • RKHS.kerFun H 0 1) x = c * RKHS.kerFun H 0 1 x := by
      rw [RKHS.coe_smul]
      rfl
    have h2 : RKHS.kerFun H 0 1 x = RKHS.kernel H x 0 1 := RKHS.kerFun_apply H 0 1 x
    have h3 : RKHS.kernel H x 0 1 = polyDeg2Kernel x 0 := hk.rkhs_kernel_one x 0
    have h4 : polyDeg2Kernel x 0 = 1 := by simp [polyDeg2Kernel_def]
    dsimp [f₀]
    rw [h1, h2, h3, h4, mul_one]
  have hf₀_int : ∀ i : Fin 3,
      (∫ x, f₀ x ∂(domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) = c := by
    intro i
    simp_rw [hf₀_eval]
    rw [integral_const, probReal_univ, one_smul]
  have hsq3 : c ^ 2 = 1 / 3 := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hf₀_feas :
      ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f₀ = 1 := by
    rw [ngeuConstraint_def]
    simp_rw [hf₀_int]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
    linarith [hsq3]
  have hf₀_obj : ngeuObjective H witnessWeight3 domainDistributions f₀ = 0 := by
    rw [ngeuObjective_def]
    simp_rw [hf₀_int]
    simp
  have hf₀_min : IsMinOn (ngeuObjective H witnessWeight3 domainDistributions)
      {g : H | ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f₀ := by
    intro g _
    change ngeuObjective H witnessWeight3 domainDistributions f₀ ≤
      ngeuObjective H witnessWeight3 domainDistributions g
    rw [hf₀_obj, ngeuObjective_def]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sq_nonneg _) (witnessWeight3_nonneg i j)
  obtain ⟨α, hα_feas, hα_min⟩ := exists_span_rep_of_isMinOn_ngeuObjective witnessWeight3
    (1 : Matrix (Fin 3) (Fin 3) ℝ) hint 1 hf₀_feas hf₀_min
  have hK_eq := (ngeu_feasible_isMinOn_equiv_matrix_opti (H := H) witnessWeight3_isSymm
    (1 : Matrix (Fin 3) (Fin 3) ℝ) hint 1 α).mpr ⟨hα_feas, hα_min⟩
  have hL_symm : (weightedLapMatrix witnessWeight3).IsSymm :=
    weightedLapMatrix_isSymm witnessWeight3_isSymm
  have hB_symm : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_one]
  obtain ⟨ρ, hρ, _, _⟩ := isMinOn_kernelQuadObjective_imp_isGenEigenvec_min_eigenvalue
    hL_symm hB_symm (secondLevelKernelMatrix H domainDistributions)
    zero_lt_one hK_eq.1 hK_eq.2
  exact ⟨α, hα_feas, hα_min, hK_eq.1, hK_eq.2, ⟨ρ, hρ⟩⟩

/-- **Nonlinear RKHS Non-Vacuity Witness**: the Kolmogorov RKHS `hk.KolmogorovSpace` of the
degree-2 polynomial kernel `polyDeg2Kernel` satisfies the integrability hypotheses on
`domainDistributions`, realizes Theorems 1–2 and 4–5, and has strictly positive second-level
self-similarity `0 < secondLevelKernel hk.KolmogorovSpace P₀ P₀`. -/
theorem joint_nonlinear_kolmogorov_witness :
    let hk := posSemidef_polyDeg2Kernel
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
    let H := hk.KolmogorovSpace
    (∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1)
      (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      0 < secondLevelKernel H (domainDistributions 0 : Measure _)
        (domainDistributions 0 : Measure _) ∧
      (∀ (W B : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (f : H),
        ngeuConstraint B domainDistributions f = m →
        IsMinOn (ngeuObjective H W domainDistributions)
          {g | ngeuConstraint B domainDistributions g = m} f →
        ∃ f_star ∈ ngeuSpanSubmodule H domainDistributions,
          ngeuConstraint B domainDistributions f_star = m ∧
          IsMinOn (ngeuObjective H W domainDistributions)
            {g | ngeuConstraint B domainDistributions g = m} f_star) ∧
      (∀ α : Fin 3 → ℝ,
        IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H domainDistributions)
            (weightedLapMatrix witnessWeight3))
          {β | kernelQuadObjective (secondLevelKernelMatrix H domainDistributions) 1 β = 1} α ↔
        IsMinOn (ngeuObjective H witnessWeight3 domainDistributions)
          {g | ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1}
          (ngeuSpanMap H domainDistributions α)) ∧
      empiricalRademacherComplexity
          (ngeuHypothesisClass H (Metric.ball (0 : H) 2)) domainDistributions ≤
        (∫ S : Fin 3 → EuclideanSpace ℝ (Fin 2),
          empiricalRademacherComplexity (geHypothesisClass H (Metric.ball (0 : H) 2)) S
            ∂(Measure.pi fun i ↦ (domainDistributions i : Measure _))) ∧
      empiricalRademacherComplexity
          (ngeuHypothesisClass H (Metric.ball (0 : H) 2)) domainDistributions ≤
        2 * Real.sqrt (Matrix.trace (secondLevelKernelMatrix H domainDistributions)) / 3 ∧
      (∃ (α : Fin 3 → ℝ),
        let K := secondLevelKernelMatrix H domainDistributions
        let f := ngeuSpanMap H domainDistributions α
        ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions f = 1 ∧
        IsMinOn (ngeuObjective H witnessWeight3 domainDistributions)
          {g | ngeuConstraint (1 : Matrix (Fin 3) (Fin 3) ℝ) domainDistributions g = 1} f ∧
        kernelQuadObjective K 1 α = 1 ∧
        IsMinOn (kernelQuadObjective K (weightedLapMatrix witnessWeight3))
          {β : Fin 3 → ℝ | kernelQuadObjective K 1 β = 1} α ∧
        ∃ ρ : ℝ, IsGenEigenvec (K * weightedLapMatrix witnessWeight3 * Kᵀ) (K * 1 * Kᵀ) ρ α) := by
  intro hk _ H
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1)
      (domainDistributions i : Measure (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    fin_cases i <;> exact integrable_twoPointHalf _ _ _
  have hpos0 : 0 < secondLevelKernel H (domainDistributions 0 : Measure _)
      (domainDistributions 0 : Measure _) := by
    rw [secondLevelKernel_eq_integral H (hint 0) (hint 0)]
    have hker : ∀ x y, RKHS.kernel H x y 1 = polyDeg2Kernel x y := hk.rkhs_kernel_one
    simp_rw [hker]
    have hpos_pt : ∀ x y : EuclideanSpace ℝ (Fin 2), 0 ≤ polyDeg2Kernel x y :=
      fun x y ↦ sq_nonneg _
    have h00 : polyDeg2Kernel 0 0 = 1 := by simp [polyDeg2Kernel_def]
    simp only [domainDistributions, coe_twoPointHalfProb, integral_twoPointHalf, smul_eq_mul]
    nlinarith [hpos_pt 0 ((2 : ℝ) • basisVec2 0), hpos_pt ((2 : ℝ) • basisVec2 0) 0,
      hpos_pt ((2 : ℝ) • basisVec2 0) ((2 : ℝ) • basisVec2 0)]
  have h1 : ∀ (W B : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (f : H),
      ngeuConstraint B domainDistributions f = m →
      IsMinOn (ngeuObjective H W domainDistributions)
        {g | ngeuConstraint B domainDistributions g = m} f →
      ∃ f_star ∈ ngeuSpanSubmodule H domainDistributions,
        ngeuConstraint B domainDistributions f_star = m ∧
        IsMinOn (ngeuObjective H W domainDistributions)
          {g | ngeuConstraint B domainDistributions g = m} f_star := by
    intro W B m f hf_feas hmin
    obtain ⟨f_star, hf_mem, hfeas, _, hmin_star, _⟩ :=
      exists_span_minimizer_of_isMinOn_ngeuObjective W B hint m hf_feas hmin
    exact ⟨f_star, hf_mem, hfeas, hmin_star⟩
  refine ⟨hint, hpos0, h1, (fun α ↦ ngeu_criterion_equiv_matrix_opti witnessWeight3_isSymm
      1 hint 1 α),
    empiricalRademacherComplexity_ngeu_ball_le_expect_ge (by norm_num) hint, ?_,
    joint_nonlinear_exists_minimizer_witness⟩
  simpa using (empiricalRademacherComplexity_ngeu_ball_le (H := H) (N := 3) (A := 2)
    (by norm_num) hint).1

/-- **Multi-dimensional ($d \ge 1$) Generalized Eigenbasis Trace-Minimization Witness**: on the
non-Dirac `N = 2, D = 2` family `P₀ = \frac{1}{2}\delta_{e_0 - e_1} + \frac{1}{2}\delta_{e_0 +
e_1}`, `P₁ = \frac{1}{2}\delta_{e_1 - e_0} + \frac{1}{2}\delta_{e_1 + e_0}` (with
`secondLevelKernelMatrix = 1`), `W = completeOffDiagWeight`, and `B = 1`, the orthonormal
eigenbasis `U` with eigenvalues `(0, 2)` jointly satisfies all hypotheses of
`isMinOn_trace_ngeu_of_isGenEigenBasis` (`d = 1 ≤ 2`) and
`isMinOn_trace_linearGE_of_isGenEigenBasis` with `X = 1`. -/
theorem joint_trace_genEigenBasis_witness :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin 2))
    let e₀ := basisVec2 0
    let e₁ := basisVec2 1
    let P : Fin 2 → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0 then twoPointHalfProb (e₀ - e₁) (e₀ + e₁)
        else twoPointHalfProb (e₁ - e₀) (e₁ + e₀)
    let K := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin 2)) P
    let L := weightedLapMatrix completeOffDiagWeight
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
    let eig : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 2
    K = 1 ∧
      (∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z) ∧
      (∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
        (P i : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      IsGenEigenMatrix (K * L * Kᵀ) (K * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Kᵀ) eig U ∧
      Uᵀ * (K * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Kᵀ) * U = 1 ∧
      Monotone eig := by
  intro _ e₀ e₁ P K L U eig
  have hP0_ne : e₀ - e₁ ≠ e₀ + e₁ := by
    intro h
    have h1 := congrArg (fun v ↦ ⟪v, e₁⟫_ℝ) h
    dsimp [e₀, e₁] at h1
    rw [inner_sub_left, inner_add_left, inner_basisVec2, inner_basisVec2] at h1
    norm_num at h1
  have hP1_ne : e₁ - e₀ ≠ e₁ + e₀ := by
    intro h
    have h0 := congrArg (fun v ↦ ⟪v, e₀⟫_ℝ) h
    dsimp [e₀, e₁] at h0
    rw [inner_sub_left, inner_add_left, inner_basisVec2, inner_basisVec2] at h0
    norm_num at h0
  have hne : ∀ i z, (P i : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac z := by
    intro i z
    fin_cases i
    · exact ne_dirac_twoPointHalf hP0_ne z
    · exact ne_dirac_twoPointHalf hP1_ne z
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) x 1)
      (P i : Measure (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    simp only [linearRKHS_kerFun_one]
    fin_cases i <;> exact integrable_twoPointHalf _ _ _
  have hmean0 : ∫ x, x ∂(P 0 : Measure (EuclideanSpace ℝ (Fin 2))) = e₀ := by
    simp only [P, ↓reduceIte, coe_twoPointHalfProb, integral_twoPointHalf]
    module
  have hmean1 : ∫ x, x ∂(P 1 : Measure (EuclideanSpace ℝ (Fin 2))) = e₁ := by
    simp only [P, one_ne_zero, ↓reduceIte, coe_twoPointHalfProb, integral_twoPointHalf]
    module
  have hK : K = 1 := by
    dsimp [K]
    rw [secondLevelKernelMatrix_linearRKHS_eq P]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hmean0, hmean1, e₀, e₁, inner_basisVec2, norm_basisVec2]
  obtain ⟨hL00, hL01, hL10, hL11⟩ := weightedLapMatrix_completeOffDiagWeight_entries
  have hU_eig : IsGenEigenMatrix (K * L * Kᵀ) (K * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Kᵀ) eig U := by
    rw [hK, isGenEigenMatrix_def]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, isGenEigenvec_def,
      Matrix.one_mulVec]
    intro k
    fin_cases k
    · refine ⟨fun h0 ↦ ?_, funext fun i ↦ ?_⟩
      · have h00 := congrFun h0 0
        simp [U] at h00
      · dsimp only [L]
        fin_cases i
        · have hrow : (weightedLapMatrix completeOffDiagWeight *ᵥ U.col 0) 0 =
              eig 0 * U.col 0 0 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, U, eig]
            rw [hL00, hL01]
            norm_num
          exact hrow
        · have hrow : (weightedLapMatrix completeOffDiagWeight *ᵥ U.col 0) 1 =
              eig 0 * U.col 0 1 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, U, eig]
            rw [hL10, hL11]
            norm_num
          exact hrow
    · refine ⟨fun h0 ↦ ?_, funext fun i ↦ ?_⟩
      · have h00 := congrFun h0 0
        simp [U] at h00
      · dsimp only [L]
        fin_cases i
        · have hrow : (weightedLapMatrix completeOffDiagWeight *ᵥ U.col 1) 0 =
              eig 1 * U.col 1 0 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, U, eig]
            rw [hL00, hL01]
            norm_num
            ring
          exact hrow
        · have hrow : (weightedLapMatrix completeOffDiagWeight *ᵥ U.col 1) 1 =
              eig 1 * U.col 1 1 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, U, eig]
            rw [hL10, hL11]
            norm_num
            ring
          exact hrow
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hU_orth : Uᵀ * (K * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Kᵀ) * U = 1 := by
    rw [hK]
    simp only [Matrix.transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, U] <;>
      linarith [hsq2]
  have heig : Monotone eig := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eig]
  exact ⟨hK, hne, hint, hU_eig, hU_orth, heig⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2202_04678
