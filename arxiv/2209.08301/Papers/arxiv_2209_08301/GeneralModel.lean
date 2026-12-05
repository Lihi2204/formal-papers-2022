module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# General EIV Regression Posterior and State Space

Formalizes the general multivariate error-in-variables (EIV) regression posterior density
from Section 2 of `arXiv:2209.08301`, establishes its propriety (`0 < Z < ∞`) when
$n + a_0 > m - 1$, and defines the resulting normalized posterior probability measure $\Pi_n$.

## Main declarations

* `Papers.arxiv_2209_08301.SymMat`, `Papers.arxiv_2209_08301.ThetaBetaIndex`,
  `Papers.arxiv_2209_08301.EIVFirstCoord`, `Papers.arxiv_2209_08301.EIVSpace`: canonical
  state spaces for $(\mathcal{A}, \theta, \beta, \Sigma)$.
* `Papers.arxiv_2209_08301.vecStackEquiv`, `Papers.arxiv_2209_08301.extractTheta`,
  `Papers.arxiv_2209_08301.extractBeta`, `Papers.arxiv_2209_08301.rowsEquiv`:
  coordinate equivalences between vectorized blocks and matrices.
* `Papers.arxiv_2209_08301.GeneralEIVRegression`: hyperparameter bundle for the general
  EIV posterior density.
* `Papers.arxiv_2209_08301.generalUnnormalizedDensity`,
  `Papers.arxiv_2209_08301.generalRefMeasure`,
  `Papers.arxiv_2209_08301.generalNormalizingConst`,
  `Papers.arxiv_2209_08301.generalPosterior`: unnormalized density, reference measure,
  strictly positive finite normalizing constant, and normalized posterior probability measure
  $\Pi_n$.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2
(`\label{section:gibbs_sampler}`), equation `\eqref{eq:general_posterior}`.

## Formalization notes

Requires `(m : ℝ) - 1 < (n : ℝ) + P.a₀` (rather than merely `0 < P.a₀` as stated in
`main.tex:204`) for posterior integrability and proper inverse-Wishart conditionals; see
`Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2209_08301

/-! ### 1. State Spaces and Coordinate Equivalences -/

section StateSpaces

/-- Space of real `m × m` symmetric matrices carrying the covariance parameter `Σ`. -/
abbrev SymMat (m : ℕ) : Type :=
  selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)

/-- Index type for the stacked regression vector `(θ, β)` of dimension `m * q + m * p`. -/
abbrev ThetaBetaIndex (m q p : ℕ) : Type :=
  (Fin m × Fin q) ⊕ (Fin m × Fin p)

/-- First coordinate `(A, (θ, β))` of the Gibbs state space, decoupled from `Σ`. -/
abbrev EIVFirstCoord (n p m q : ℕ) : Type :=
  Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)

/-- Full 4-block state space `((A, (θ, β)), Σ)` of the 3-variable EIV Gibbs sampler. -/
abbrev EIVSpace (n p m q : ℕ) : Type :=
  EIVFirstCoord n p m q × SymMat m

/-- Canonical block-column permutation relating `(θ, β)^T = (vec Θ, vec B)^T` on
`(Fin m × Fin q) ⊕ (Fin m × Fin p)` to `vec [Θ; B]` on `Fin m × (Fin q ⊕ Fin p)`. -/
def vecStackEquiv (m q p : ℕ) : ThetaBetaIndex m q p ≃ Fin m × (Fin q ⊕ Fin p) :=
  (Equiv.prodSumDistrib (Fin m) (Fin q) (Fin p)).symm

@[simp]
theorem vecStackEquiv_inl (m q p : ℕ) (k : Fin m) (j : Fin q) :
    vecStackEquiv m q p (Sum.inl (k, j)) = (k, Sum.inl j) := rfl

@[simp]
theorem vecStackEquiv_inr (m q p : ℕ) (k : Fin m) (l : Fin p) :
    vecStackEquiv m q p (Sum.inr (k, l)) = (k, Sum.inr l) := rfl

@[simp]
theorem vecStackEquiv_symm_inl (m q p : ℕ) (k : Fin m) (j : Fin q) :
    (vecStackEquiv m q p).symm (k, Sum.inl j) = Sum.inl (k, j) := rfl

@[simp]
theorem vecStackEquiv_symm_inr (m q p : ℕ) (k : Fin m) (l : Fin p) :
    (vecStackEquiv m q p).symm (k, Sum.inr l) = Sum.inr (k, l) := rfl

/-- Extract the `q × m` regression matrix `Θ` from `(θ, β)`. -/
def extractTheta {m q p : ℕ} (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun j k ↦ θβ (Sum.inl (k, j))

/-- Extract the `p × m` regression matrix `B` from `(θ, β)`. -/
def extractBeta {m q p : ℕ} (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun l k ↦ θβ (Sum.inr (k, l))

@[simp]
theorem extractTheta_apply {m q p : ℕ} (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (j : Fin q) (k : Fin m) :
    extractTheta θβ j k = θβ (Sum.inl (k, j)) := rfl

@[simp]
theorem extractBeta_apply {m q p : ℕ} (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (l : Fin p) (k : Fin m) :
    extractBeta θβ l k = θβ (Sum.inr (k, l)) := rfl

theorem continuous_extractTheta {m q p : ℕ} :
    Continuous (extractTheta (m := m) (q := q) (p := p)) := by
  refine continuous_matrix fun j k ↦ ?_
  simpa only [extractTheta_apply] using PiLp.continuous_apply 2 _ (Sum.inl (k, j))

theorem continuous_extractBeta {m q p : ℕ} :
    Continuous (extractBeta (m := m) (q := q) (p := p)) := by
  refine continuous_matrix fun l k ↦ ?_
  simpa only [extractBeta_apply] using PiLp.continuous_apply 2 _ (Sum.inr (k, l))

@[fun_prop]
theorem measurable_extractTheta {m q p : ℕ} :
    Measurable (extractTheta (m := m) (q := q) (p := p)) :=
  continuous_extractTheta.measurable

@[fun_prop]
theorem measurable_extractBeta {m q p : ℕ} :
    Measurable (extractBeta (m := m) (q := q) (p := p)) :=
  continuous_extractBeta.measurable

/-- Stack `Θ` above `B` as the `(q + p) × m` block matrix `fromRows Θ B`. -/
def stackThetaBeta {m q p : ℕ} (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    Matrix (Fin q ⊕ Fin p) (Fin m) ℝ :=
  Matrix.fromRows (extractTheta θβ) (extractBeta θβ)

theorem vec_stackThetaBeta_comp_vecStackEquiv {m q p : ℕ}
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    (stackThetaBeta θβ).vec ∘ vecStackEquiv m q p = θβ.ofLp := by
  ext x
  rcases x with ⟨k, j⟩ | ⟨k, l⟩ <;> simp [stackThetaBeta, Matrix.vec]

/-- Euclidean row-extraction map `A ↦ fun i ↦ WithLp.toLp 2 (A i)` on `Matrix (Fin n) (Fin p) ℝ`.
-/
def extractRow {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (A i)

@[simp]
theorem extractRow_apply {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    extractRow A i j = A i j := rfl

/-- Measurable equivalence identifying `n` Euclidean `p`-vectors with an `n × p` matrix. -/
def rowsEquiv (n p : ℕ) : (Fin n → EuclideanSpace ℝ (Fin p)) ≃ᵐ Matrix (Fin n) (Fin p) ℝ where
  toFun f := Matrix.of fun i j ↦ f i j
  invFun A := extractRow A
  left_inv f := by ext i j; rfl
  right_inv A := by ext i j; rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp
      (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)

@[simp]
theorem rowsEquiv_apply {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (j : Fin p) :
    rowsEquiv n p f i j = f i j := rfl

@[simp]
theorem rowsEquiv_symm_apply {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    (rowsEquiv n p).symm A i = extractRow A i := rfl

/-- `rowsEquiv n p` preserves product Lebesgue measure. -/
theorem volume_preserving_rowsEquiv (n p : ℕ) :
    MeasurePreserving (rowsEquiv n p) volume volume := by
  let e₁ : (Fin n → EuclideanSpace ℝ (Fin p)) ≃ᵐ (Fin n → Fin p → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm
  have h₁ : MeasurePreserving e₁ volume volume := by
    have hp := measurePreserving_pi
      (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin p))))
      (fun _ : Fin n ↦ (volume : Measure (Fin p → ℝ)))
      (fun _ ↦ EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p))
    rw [volume_pi, volume_pi]
    exact ⟨e₁.measurable, hp.map_eq⟩
  have h₂ : MeasurePreserving (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ) volume volume :=
    Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin p) ℝ
  have hcomp := h₂.comp h₁
  have hfun : (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ ∘ e₁) = rowsEquiv n p := by
    ext f i j
    rfl
  rwa [hfun] at hcomp

/-- `rowsEquiv.symm` preserves product Lebesgue measure. -/
theorem volume_preserving_rowsEquiv_symm (n p : ℕ) :
    MeasurePreserving (rowsEquiv n p).symm volume volume :=
  (volume_preserving_rowsEquiv n p).symm (rowsEquiv n p)

/-- Product reference measure `dA dθ dβ dΣ` on `EIVSpace n p m q`. -/
def generalRefMeasure (m n p q : ℕ) : Measure (EIVSpace n p m q) :=
  ((volume : Measure (Matrix (Fin n) (Fin p) ℝ)).prod
    (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p)))).prod (symmetricLebesgue m)

theorem generalRefMeasure_def (m n p q : ℕ) :
    generalRefMeasure m n p q =
      ((volume : Measure (Matrix (Fin n) (Fin p) ℝ)).prod
        (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p)))).prod
        (symmetricLebesgue m) := rfl

instance sigmaFinite_generalRefMeasure (m n p q : ℕ) :
    SigmaFinite (generalRefMeasure m n p q) := by
  dsimp [generalRefMeasure]
  infer_instance

end StateSpaces

/-! ### 2. General EIV Hyperparameters and Posterior Density -/

section GeneralPosterior

/-- Hyperparameters `(a₀, B₀, c₀, C₀, d, D, R, M)` specifying the general EIV regression
posterior `\eqref{eq:general_posterior}` (`main.tex:204–231`). -/
@[ext]
structure GeneralEIVRegression (m n p q : ℕ) where
  /-- Hyperparameter `a₀` in the inverse-Wishart exponent `(n + a₀ + m + 1) / 2`. -/
  a₀ : ℝ
  /-- Inverse-Wishart prior scale matrix `B₀ ∈ ℝ^{m × m}`. -/
  B₀ : Matrix (Fin m) (Fin m) ℝ
  /-- Normal prior mean `c₀ ∈ ℝ^{m(q+p)}` for `(θ, β)^T`. -/
  c₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p)
  /-- Normal prior covariance `C₀ ∈ ℝ^{m(q+p) × m(q+p)}` for `(θ, β)^T`. -/
  C₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ
  /-- Prior/measurement location vectors `d_i ∈ ℝ^p` for `i : Fin n`. -/
  d : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Prior/measurement covariance matrices `D_i ∈ ℝ^{p × p}` for `i : Fin n`. -/
  D : Fin n → Matrix (Fin p) (Fin p) ℝ
  /-- Response matrix `R ∈ ℝ^{n × m}`. -/
  R : Matrix (Fin n) (Fin m) ℝ
  /-- Known covariate matrix `M ∈ ℝ^{n × q}`. -/
  M : Matrix (Fin n) (Fin q) ℝ

variable {m n p q : ℕ}

/-- Matrix of locations `d̃ = (d₁, ..., d_n)^T ∈ ℝ^{n × p}` (`\tilde{X}` in `main.tex:444`). -/
def dMatrix (P : GeneralEIVRegression m n p q) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ P.d i j

@[simp]
theorem dMatrix_apply (P : GeneralEIVRegression m n p q) (i : Fin n) (j : Fin p) :
    dMatrix P i j = P.d i j := rfl

/-- Residual matrix `R - M Θ - A B ∈ ℝ^{n × m}`. -/
def generalResidual (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) : Matrix (Fin n) (Fin m) ℝ :=
  P.R - P.M * extractTheta θβ - A * extractBeta θβ

theorem generalResidual_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    generalResidual P A θβ = P.R - P.M * extractTheta θβ - A * extractBeta θβ := rfl

theorem continuous_generalResidual (P : GeneralEIVRegression m n p q) :
    Continuous fun x : EIVFirstCoord n p m q ↦ generalResidual P x.1 x.2 := by
  have hM : Continuous fun x : EIVFirstCoord n p m q ↦ P.M * extractTheta x.2 :=
    continuous_const.matrix_mul (continuous_extractTheta.comp continuous_snd)
  have hA : Continuous fun x : EIVFirstCoord n p m q ↦ x.1 * extractBeta x.2 :=
    continuous_fst.matrix_mul (continuous_extractBeta.comp continuous_snd)
  exact (continuous_const.sub hM).sub hA

@[fun_prop]
theorem measurable_generalResidual (P : GeneralEIVRegression m n p q) :
    Measurable fun x : EIVFirstCoord n p m q ↦ generalResidual P x.1 x.2 :=
  (continuous_generalResidual P).measurable

/-- Row `i` of `generalResidual P A θβ` equals `R_i - Θᵀ M_i - Bᵀ A_i`. -/
theorem generalResidual_row (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (i : Fin n) :
    generalResidual P A θβ i =
      P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i := by
  ext k
  simp [generalResidual, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Likelihood quadratic form `∑ i, (R_i - Θᵀ M_i - Bᵀ A_i)ᵀ Σ⁻¹ (R_i - Θᵀ M_i - Bᵀ A_i)` equals
`tr((R - M Θ - A B)ᵀ (R - M Θ - A B) Σ⁻¹)` for symmetric `Σ`. -/
theorem sum_residual_quadForm_eq_trace (P : GeneralEIVRegression m n p q)
    (A : Matrix (Fin n) (Fin p) ℝ) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) :
    (∑ i : Fin n,
        (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
          ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *ᵥ
            (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i))) =
      ((generalResidual P A θβ)ᵀ * generalResidual P A θβ *
        (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace := by
  have hrow : ∀ i : Fin n,
      P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i - (extractBeta θβ)ᵀ *ᵥ A i =
        generalResidual P A θβ i := fun i ↦ (generalResidual_row P A θβ i).symm
  simp_rw [hrow]
  set E := generalResidual P A θβ
  set S := (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹
  calc ∑ i : Fin n, E i ⬝ᵥ S *ᵥ E i
      = ∑ i : Fin n, ∑ k₁ : Fin m, ∑ k₂ : Fin m, E i k₁ * (S k₁ k₂ * E i k₂) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ k₁ : Fin m, ∑ k₂ : Fin m, (∑ i : Fin n, E i k₁ * E i k₂) * S k₂ k₁ := by
        have hSsym : ∀ k₁ k₂ : Fin m, S k₁ k₂ = S k₂ k₁ := fun k₁ k₂ ↦
          (selfAdjoint.isHermitian_coe cov).inv.isSymm.apply k₂ k₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hSsym k₁ k₂]
        ring
    _ = (Eᵀ * E * S).trace := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]

/-- Real-valued unnormalized joint density `\pi_n(\A, \theta, \beta, \Sigma)` from
`\eqref{eq:general_posterior}` (`main.tex:209–230`), supported on `Σ.PosDef`. -/
def generalUnnormalizedDensityReal (P : GeneralEIVRegression m n p q)
    (z : EIVSpace n p m q) : ℝ := by
  classical
  exact
    let A := z.1.1
    let θβ := z.1.2
    let cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    if cov.PosDef then
      cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) *
          ((generalResidual P A θβ)ᵀ * generalResidual P A θβ * cov⁻¹).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ)
    else 0

theorem generalUnnormalizedDensityReal_of_posDef (P : GeneralEIVRegression m n p q)
    {z : EIVSpace n p m q} (hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    generalUnnormalizedDensityReal P z =
      (z.2 : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) *
          ((generalResidual P z.1.1 z.1.2)ᵀ * generalResidual P z.1.1 z.1.2 *
            (z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ) := by
  classical
  exact ite_eq_left hcov

theorem generalUnnormalizedDensityReal_of_not_posDef (P : GeneralEIVRegression m n p q)
    {z : EIVSpace n p m q} (hcov : ¬ (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    generalUnnormalizedDensityReal P z = 0 := by
  classical
  exact ite_eq_right hcov

theorem generalUnnormalizedDensityReal_nonneg (P : GeneralEIVRegression m n p q)
    (z : EIVSpace n p m q) : 0 ≤ generalUnnormalizedDensityReal P z := by
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · rw [generalUnnormalizedDensityReal_of_posDef P hcov]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hcov.det_pos.le _) (Real.exp_nonneg _)) (Real.exp_nonneg _))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)
  · rw [generalUnnormalizedDensityReal_of_not_posDef P hcov]

theorem generalUnnormalizedDensityReal_pos (P : GeneralEIVRegression m n p q)
    {z : EIVSpace n p m q} (hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    0 < generalUnnormalizedDensityReal P z := by
  rw [generalUnnormalizedDensityReal_of_posDef P hcov]
  have hdet : 0 < (z.2 : Matrix (Fin m) (Fin m) ℝ).det := hcov.det_pos
  positivity

/-- `ℝ≥0∞`-valued unnormalized joint density of `\eqref{eq:general_posterior}`. -/
def generalUnnormalizedDensity (P : GeneralEIVRegression m n p q) (z : EIVSpace n p m q) :
    ℝ≥0∞ :=
  ENNReal.ofReal (generalUnnormalizedDensityReal P z)

theorem generalUnnormalizedDensity_def (P : GeneralEIVRegression m n p q)
    (z : EIVSpace n p m q) :
    generalUnnormalizedDensity P z = ENNReal.ofReal (generalUnnormalizedDensityReal P z) := rfl

@[fun_prop]
theorem measurable_generalUnnormalizedDensityReal (P : GeneralEIVRegression m n p q) :
    Measurable (generalUnnormalizedDensityReal P) := by
  classical
  have hrpow : Measurable fun x : ℝ × ℝ ↦ x.1 ^ x.2 := by fun_prop
  have hcov : Measurable fun z : EIVSpace n p m q ↦ (z.2 : Matrix (Fin m) (Fin m) ℝ) :=
    measurable_subtype_coe.comp measurable_snd
  have hcovInv : Measurable fun z : EIVSpace n p m q ↦ (z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp hcov
  have hdet : Measurable fun z : EIVSpace n p m q ↦ (z.2 : Matrix (Fin m) (Fin m) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hcov
  have htrB₀ : Measurable fun z : EIVSpace n p m q ↦
      ((z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
    exact (hcovInv.eval_matrix (i := i) (j := k)).mul measurable_const
  have hres : Measurable fun z : EIVSpace n p m q ↦ generalResidual P z.1.1 z.1.2 :=
    (measurable_generalResidual P).comp measurable_fst
  have htrLik : Measurable fun z : EIVSpace n p m q ↦
      ((generalResidual P z.1.1 z.1.2)ᵀ * generalResidual P z.1.1 z.1.2 *
        (z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace := by
    have hE' : Measurable fun z : EIVSpace n p m q ↦
        (generalResidual P z.1.1 z.1.2)ᵀ * generalResidual P z.1.1 z.1.2 := by
      rw [Matrix.measurable_iff]
      intro j₁ j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun i _ ↦
        (hres.eval_matrix (i := i) (j := j₁)).mul (hres.eval_matrix (i := i) (j := j₂))
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
    exact (hE'.eval_matrix (i := i) (j := k)).mul (hcovInv.eval_matrix (i := k) (j := i))
  have hA : Measurable fun z : EIVSpace n p m q ↦
      ∑ i : Fin n, ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
        (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hrow : Continuous fun z : EIVSpace n p m q ↦
        WithLp.toLp 2 (z.1.1 i) - P.d i := by
      have h1 : Continuous fun z : EIVSpace n p m q ↦ z.1.1 i :=
        (continuous_apply i).comp (continuous_fst.comp continuous_fst)
      exact ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp h1).sub continuous_const
    exact (Continuous.inner hrow
      ((LinearMap.continuous_of_finiteDimensional _).comp hrow)).measurable
  have hθβ : Measurable fun z : EIVSpace n p m q ↦
      ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ := by
    have hdiff : Continuous fun z : EIVSpace n p m q ↦ z.1.2 - P.c₀ :=
      (continuous_snd.comp continuous_fst).sub continuous_const
    exact (Continuous.inner hdiff
      ((LinearMap.continuous_of_finiteDimensional _).comp hdiff)).measurable
  have hfun : generalUnnormalizedDensityReal P = fun z : EIVSpace n p m q ↦
      if (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef then
        (z.2 : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ((z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) *
          Real.exp (-(1 / 2 : ℝ) *
            ((generalResidual P z.1.1 z.1.2)ᵀ * generalResidual P z.1.1 z.1.2 *
              (z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
              (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ)
      else 0 := by
    ext z
    by_cases hc : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
    · rw [generalUnnormalizedDensityReal_of_posDef P hc, ite_eq_left hc]
    · rw [generalUnnormalizedDensityReal_of_not_posDef P hc, ite_eq_right hc]
  rw [hfun]
  refine Measurable.ite ((measurableSet_posDefMatrix m).preimage measurable_snd) ?_ measurable_const
  have hdetpow : Measurable fun z : EIVSpace n p m q ↦
      (z.2 : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) :=
    hrpow.comp (hdet.prodMk measurable_const)
  have heB₀ : Measurable fun z : EIVSpace n p m q ↦
      Real.exp (-(1 / 2 : ℝ) * ((z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * P.B₀).trace) :=
    Real.measurable_exp.comp (measurable_const.mul htrB₀)
  have heLik : Measurable fun z : EIVSpace n p m q ↦
      Real.exp (-(1 / 2 : ℝ) * ((generalResidual P z.1.1 z.1.2)ᵀ *
        generalResidual P z.1.1 z.1.2 * (z.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) :=
    Real.measurable_exp.comp (measurable_const.mul htrLik)
  have heA : Measurable fun z : EIVSpace n p m q ↦
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
        ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
          (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) :=
    Real.measurable_exp.comp (measurable_const.mul hA)
  have heθβ : Measurable fun z : EIVSpace n p m q ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ) :=
    Real.measurable_exp.comp (measurable_const.mul hθβ)
  exact (((hdetpow.mul heB₀).mul heLik).mul heA).mul heθβ

@[fun_prop]
theorem measurable_generalUnnormalizedDensity (P : GeneralEIVRegression m n p q) :
    Measurable (generalUnnormalizedDensity P) :=
  (measurable_generalUnnormalizedDensityReal P).ennreal_ofReal

/-! ### 3. Propriety and Normalizing Constant (`0 < Z < ∞`) -/

private lemma lintegral_multivariateGaussianPDF_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ x : EuclideanSpace ℝ ι, multivariateGaussianPDF m S x = 1 := by
  have h1 : multivariateGaussian m S Set.univ = 1 := measure_univ
  rwa [multivariateGaussian_eq_withDensity hS, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1

private lemma lintegral_inverseWishartPDF_eq_one {m : ℕ} {ν : ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hν : (m : ℝ) - 1 < ν) :
    ∫⁻ cov : SymMat m, inverseWishartPDF ν S cov ∂symmetricLebesgue m = 1 := by
  have := isProbabilityMeasure_inverseWishartMeasure hS hν
  have h1 : inverseWishartMeasure ν S Set.univ = 1 := measure_univ
  rwa [inverseWishartMeasure_of_posDef hS hν, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1

private lemma lintegral_pi_gaussianPDF_eq_one {n p : ℕ}
    (d : Fin n → EuclideanSpace ℝ (Fin p)) (D : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hD : ∀ i, (D i).PosDef) :
    ∫⁻ A : Matrix (Fin n) (Fin p) ℝ,
        ∏ i : Fin n, multivariateGaussianPDF (d i) (D i) (extractRow A i) = 1 := by
  have hmp := (volume_preserving_rowsEquiv_symm n p).lintegral_comp_emb
    (rowsEquiv n p).symm.measurableEmbedding
    (fun f : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ∏ i : Fin n, multivariateGaussianPDF (d i) (D i) (f i))
  have heq : (∫⁻ A : Matrix (Fin n) (Fin p) ℝ,
      ∏ i : Fin n, multivariateGaussianPDF (d i) (D i) (extractRow A i)) =
      ∫⁻ f : Fin n → EuclideanSpace ℝ (Fin p),
        ∏ i : Fin n, multivariateGaussianPDF (d i) (D i) (f i) := by
    simpa only [rowsEquiv_symm_apply] using hmp
  rw [heq, volume_pi]
  have hprod := lintegral_fintype_prod_eq_prod
    (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (f := fun i x ↦ multivariateGaussianPDF (d i) (D i) x)
    (fun i ↦ measurable_multivariateGaussianPDF (d i) (D i))
  rw [hprod]
  exact Finset.prod_eq_one fun i _ ↦ lintegral_multivariateGaussianPDF_eq_one (d i) (hD i)

private lemma upperBound_generalUnnormalizedDensity (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (z : EIVSpace n p m q) :
    generalUnnormalizedDensity P z ≤
      ENNReal.ofReal (P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
          ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
          ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
          ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
            P.C₀.det ^ ((1 : ℝ) / 2))) *
        (inverseWishartPDF ((n : ℝ) + P.a₀) P.B₀ z.2 *
          (∏ i : Fin n, multivariateGaussianPDF (P.d i) (P.D i) (extractRow z.1.1 i)) *
          multivariateGaussianPDF P.c₀ P.C₀ z.1.2) := by
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · set E := generalResidual P z.1.1 z.1.2
    set cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    have hE_psd : (Eᵀ * E).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self E
    have hLik_nn : 0 ≤ (Eᵀ * E * cov⁻¹).trace := hE_psd.trace_mul_nonneg hcov.inv.posSemidef
    have hLik_le : Real.exp (-(1 / 2 : ℝ) * (Eᵀ * E * cov⁻¹).trace) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have htr_comm : (cov⁻¹ * P.B₀).trace = (P.B₀ * cov⁻¹).trace := Matrix.trace_mul_comm _ _
    have hc_gm : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (multivariateGamma_pos (by linarith))
    have hIW : cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) =
        P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
          ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
          inverseWishartPDFReal ((n : ℝ) + P.a₀) P.B₀ z.2 := by
      rw [inverseWishartPDFReal_of_posDef _ _ hcov, htr_comm]
      have hdet_inv :
          P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) * P.B₀.det ^ (((n : ℝ) + P.a₀) / 2) = 1 := by
        rw [← Real.rpow_add hB₀.det_pos,
          show -((n : ℝ) + P.a₀) / 2 + ((n : ℝ) + P.a₀) / 2 = 0 by ring, Real.rpow_zero]
      have hexp : -(((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) =
          -((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2 := by ring
      have htr2 : -(P.B₀ * cov⁻¹).trace / 2 = -(1 / 2 : ℝ) * (P.B₀ * cov⁻¹).trace := by ring
      rw [hexp, htr2]
      calc cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * (P.B₀ * cov⁻¹).trace)
          = (P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) * P.B₀.det ^ (((n : ℝ) + P.a₀) / 2)) *
              (cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
                Real.exp (-(1 / 2 : ℝ) * (P.B₀ * cov⁻¹).trace)) := by rw [hdet_inv, one_mul]
        _ = P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
              ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
              (P.B₀.det ^ (((n : ℝ) + P.a₀) / 2) *
                cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
                Real.exp (-(1 / 2 : ℝ) * (P.B₀ * cov⁻¹).trace) /
                ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                  multivariateGamma m (((n : ℝ) + P.a₀) / 2))) := by
            have hgm_ne : multivariateGamma m (((n : ℝ) + P.a₀) / 2) ≠ 0 :=
              (multivariateGamma_pos (by linarith)).ne'
            field_simp [hc_gm.ne', hgm_ne]
    have hA_eq : Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
        ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
          (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) =
        ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
          ∏ i : Fin n, multivariateGaussianPDFReal (P.d i) (P.D i) (extractRow z.1.1 i) := by
      have hsum_neg : -(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ =
          ∑ i : Fin n, -(⟪extractRow z.1.1 i - P.d i,
            (P.D i)⁻¹.toEuclideanLin (extractRow z.1.1 i - P.d i)⟫_ℝ) / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hx : WithLp.toLp 2 (z.1.1 i) = extractRow z.1.1 i := rfl
        rw [hx]
        ring
      rw [hsum_neg, Real.exp_sum]
      simp_rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hpi : (2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ((2 * π) ^ (-(p : ℝ) / 2)) ^ n = 1 := by
        rw [← Real.rpow_natCast ((2 * π) ^ (-(p : ℝ) / 2)) n,
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        have hex : (n : ℝ) * (p : ℝ) / 2 + -(p : ℝ) / 2 * (n : ℝ) = 0 := by ring
        rw [hex, Real.rpow_zero]
      have hdetD : (∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
          (∏ i : Fin n, (P.D i).det ^ (-(1 : ℝ) / 2)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← Real.rpow_add (hD i).det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      calc ∏ i : Fin n, Real.exp (-(⟪extractRow z.1.1 i - P.d i,
              (P.D i)⁻¹.toEuclideanLin (extractRow z.1.1 i - P.d i)⟫_ℝ) / 2)
          = ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ((2 * π) ^ (-(p : ℝ) / 2)) ^ n) *
              ((∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
                (∏ i : Fin n, (P.D i).det ^ (-(1 : ℝ) / 2))) *
              ∏ i : Fin n, Real.exp (-(⟪extractRow z.1.1 i - P.d i,
                (P.D i)⁻¹.toEuclideanLin (extractRow z.1.1 i - P.d i)⟫_ℝ) / 2) := by
            rw [hpi, hdetD, one_mul, one_mul]
        _ = ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
              ((((2 * π) ^ (-(p : ℝ) / 2)) ^ n * ∏ i : Fin n, (P.D i).det ^ (-(1 : ℝ) / 2)) *
                ∏ i : Fin n, Real.exp (-(⟪extractRow z.1.1 i - P.d i,
                  (P.D i)⁻¹.toEuclideanLin (extractRow z.1.1 i - P.d i)⟫_ℝ) / 2)) := by ring
    have hθβ_eq : Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ) =
        ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) * P.C₀.det ^ ((1 : ℝ) / 2)) *
          multivariateGaussianPDFReal P.c₀ P.C₀ z.1.2 := by
      rw [multivariateGaussianPDFReal_def]
      have h1 : (2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
          (2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity),
          show (Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2 +
            -(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : P.C₀.det ^ ((1 : ℝ) / 2) * P.C₀.det ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hC₀.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      have hexp : -(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ =
          -⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ / 2 := by ring
      rw [hexp]
      calc Real.exp (-⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ / 2)
          = ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
              (2 * π) ^ (-(Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2)) *
            (P.C₀.det ^ ((1 : ℝ) / 2) * P.C₀.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ / 2) := by
            rw [h1, h2, one_mul, one_mul]
        _ = _ := by ring
    have hreal_lo : generalUnnormalizedDensityReal P z ≤
        (P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
          ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
          ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
          ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
            P.C₀.det ^ ((1 : ℝ) / 2))) *
          (inverseWishartPDFReal ((n : ℝ) + P.a₀) P.B₀ z.2 *
            (∏ i : Fin n, multivariateGaussianPDFReal (P.d i) (P.D i) (extractRow z.1.1 i)) *
            multivariateGaussianPDFReal P.c₀ P.C₀ z.1.2) := by
      rw [generalUnnormalizedDensityReal_of_posDef P hcov]
      have hdet_nn : 0 ≤ cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) :=
        Real.rpow_nonneg hcov.det_pos.le _
      calc cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) * (Eᵀ * E * cov⁻¹).trace) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
              ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
                (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) *
            Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ)
          ≤ cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
              Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) * 1 *
              Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
                ⟪WithLp.toLp 2 (z.1.1 i) - P.d i,
                  (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.d i)⟫_ℝ) *
              Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.c₀, P.C₀⁻¹.toEuclideanLin (z.1.2 - P.c₀)⟫_ℝ) := by
            gcongr
        _ = _ := by
            rw [mul_one, hIW, hA_eq, hθβ_eq]
            ring
    have hprod_ofReal :
        ENNReal.ofReal (inverseWishartPDFReal ((n : ℝ) + P.a₀) P.B₀ z.2 *
            (∏ i : Fin n, multivariateGaussianPDFReal (P.d i) (P.D i) (extractRow z.1.1 i)) *
            multivariateGaussianPDFReal P.c₀ P.C₀ z.1.2) =
          inverseWishartPDF ((n : ℝ) + P.a₀) P.B₀ z.2 *
            (∏ i : Fin n, multivariateGaussianPDF (P.d i) (P.D i) (extractRow z.1.1 i)) *
            multivariateGaussianPDF P.c₀ P.C₀ z.1.2 := by
      have hiw_nn := inverseWishartPDFReal_nonneg hB₀ ha₀ z.2
      have hA_nn : 0 ≤ ∏ i : Fin n,
          multivariateGaussianPDFReal (P.d i) (P.D i) (extractRow z.1.1 i) :=
        Finset.prod_nonneg fun i _ ↦ multivariateGaussianPDFReal_nonneg _ _ _
      rw [ENNReal.ofReal_mul (mul_nonneg hiw_nn hA_nn), ENNReal.ofReal_mul hiw_nn,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ multivariateGaussianPDFReal_nonneg _ _ _]
      simp only [inverseWishartPDF_def, multivariateGaussianPDF_def]
    have hconst_nn : 0 ≤ P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
        ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
          multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
        ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
        ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) *
          P.C₀.det ^ ((1 : ℝ) / 2)) := by
      have h1 := hB₀.det_pos.le
      have h2 := hc_gm.le
      have h3 : 0 ≤ ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2) :=
        Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hD i).det_pos.le _
      have h4 := hC₀.det_pos.le
      positivity
    rw [generalUnnormalizedDensity_def]
    exact (ENNReal.ofReal_le_ofReal hreal_lo).trans_eq (by
      rw [ENNReal.ofReal_mul hconst_nn, hprod_ofReal])
  · rw [generalUnnormalizedDensity_def, generalUnnormalizedDensityReal_of_not_posDef P hcov,
      ENNReal.ofReal_zero]
    exact zero_le

/-- The normalizing constant `Z = ∫⁻ z, π_n(z) d(dA dθ dβ dΣ)` is finite whenever `B₀`, `C₀`,
`D_i` are positive definite and `(m : ℝ) - 1 < n + a₀`. -/
theorem generalUnnormalizedDensity_lintegral_lt_top (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    ∫⁻ z : EIVSpace n p m q, generalUnnormalizedDensity P z ∂generalRefMeasure m n p q < ⊤ := by
  let K : ℝ≥0∞ := ENNReal.ofReal
    (P.B₀.det ^ (-((n : ℝ) + P.a₀) / 2) *
      ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
      ((2 * π) ^ ((n : ℝ) * (p : ℝ) / 2) * ∏ i : Fin n, (P.D i).det ^ ((1 : ℝ) / 2)) *
      ((2 * π) ^ ((Fintype.card (ThetaBetaIndex m q p) : ℝ) / 2) * P.C₀.det ^ ((1 : ℝ) / 2)))
  let gA : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞ :=
    fun A ↦ ∏ i : Fin n, multivariateGaussianPDF (P.d i) (P.D i) (extractRow A i)
  let gθβ : EuclideanSpace ℝ (ThetaBetaIndex m q p) → ℝ≥0∞ :=
    fun θβ ↦ multivariateGaussianPDF P.c₀ P.C₀ θβ
  let gcov : SymMat m → ℝ≥0∞ := fun cov ↦ inverseWishartPDF ((n : ℝ) + P.a₀) P.B₀ cov
  have hgA_meas : Measurable gA := Finset.measurable_prod _ fun i _ ↦
    (measurable_multivariateGaussianPDF _ _).comp
      ((measurable_pi_apply i).comp (rowsEquiv n p).symm.measurable)
  have hgθβ_meas : Measurable gθβ := measurable_multivariateGaussianPDF _ _
  have hgcov_meas : Measurable gcov := measurable_inverseWishartPDF _ _
  have hbound_meas : Measurable fun z : EIVSpace n p m q ↦ gcov z.2 * gA z.1.1 * gθβ z.1.2 :=
    ((hgcov_meas.comp measurable_snd).mul
      (hgA_meas.comp (measurable_fst.comp measurable_fst))).mul
      (hgθβ_meas.comp (measurable_snd.comp measurable_fst))
  have hle : ∫⁻ z, generalUnnormalizedDensity P z ∂generalRefMeasure m n p q ≤
      K * ∫⁻ z : EIVSpace n p m q, (gcov z.2 * gA z.1.1 * gθβ z.1.2)
        ∂generalRefMeasure m n p q := by
    rw [← lintegral_const_mul _ hbound_meas]
    exact lintegral_mono (upperBound_generalUnnormalizedDensity P hB₀ hC₀ hD ha₀)
  have hprod_eq : ∫⁻ z : EIVSpace n p m q, (gcov z.2 * gA z.1.1 * gθβ z.1.2)
      ∂generalRefMeasure m n p q = 1 := by
    let f : EIVSpace n p m q → ℝ≥0∞ := fun z ↦ (gA z.1.1 * gθβ z.1.2) * gcov z.2
    have hfeq : (fun z : EIVSpace n p m q ↦ gcov z.2 * gA z.1.1 * gθβ z.1.2) = f := by
      ext z; simp only [f]; ring
    rw [hfeq, generalRefMeasure, lintegral_prod f (by
      exact (((hgA_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hgθβ_meas.comp (measurable_snd.comp measurable_fst))).mul
        (hgcov_meas.comp measurable_snd)).aemeasurable)]
    have hin : ∀ x : EIVFirstCoord n p m q,
        (∫⁻ y : SymMat m, f (x, y) ∂symmetricLebesgue m) = gA x.1 * gθβ x.2 := fun x ↦ by
      change (∫⁻ y : SymMat m, (gA x.1 * gθβ x.2) * gcov y ∂symmetricLebesgue m) =
        gA x.1 * gθβ x.2
      rw [lintegral_const_mul _ hgcov_meas, lintegral_inverseWishartPDF_eq_one hB₀ ha₀, mul_one]
    simp_rw [hin]
    rw [lintegral_prod (fun x : EIVFirstCoord n p m q ↦ gA x.1 * gθβ x.2)
      (((hgA_meas.comp measurable_fst).mul (hgθβ_meas.comp measurable_snd)).aemeasurable)]
    have hinA : ∀ A : Matrix (Fin n) (Fin p) ℝ,
        (∫⁻ θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p), gA A * gθβ θβ) = gA A := fun A ↦ by
      rw [lintegral_const_mul _ hgθβ_meas, lintegral_multivariateGaussianPDF_eq_one P.c₀ hC₀,
        mul_one]
    simp_rw [hinA]
    exact lintegral_pi_gaussianPDF_eq_one P.d P.D hD
  rw [hprod_eq, mul_one] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma gram_le_sumSq_smul_one {m n : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) {M₀ : ℝ}
    (hE : ∑ i : Fin n, ∑ k : Fin m, (E i k) ^ 2 ≤ M₀) :
    Eᵀ * E ≤ M₀ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by
      have hsym : (M₀ • (1 : Matrix (Fin m) (Fin m) ℝ) - Eᵀ * E).IsHermitian := by
        refine Matrix.IsHermitian.sub
          (Matrix.IsHermitian.smul Matrix.isHermitian_one (isSelfAdjoint_iff.mpr rfl)) ?_
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self E).isHermitian
      exact hsym)
    fun x ↦ ?_
  have h1 : x ⬝ᵥ (Eᵀ * E) *ᵥ x = ∑ i : Fin n, (∑ k : Fin m, E i k * x k) ^ 2 := by
    have hmul : (Eᵀ * E) *ᵥ x = Eᵀ *ᵥ (E *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, sq]
  have hcs : ∑ i : Fin n, (∑ k : Fin m, E i k * x k) ^ 2 ≤
      ∑ i : Fin n, (∑ k : Fin m, (E i k) ^ 2) * (∑ k : Fin m, (x k) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x
  rw [← Finset.sum_mul] at hcs
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
  have h2 : x ⬝ᵥ (Eᵀ * E) *ᵥ x ≤ M₀ * (x ⬝ᵥ x) := by
    calc x ⬝ᵥ (Eᵀ * E) *ᵥ x ≤ (∑ i : Fin n, ∑ k : Fin m, (E i k) ^ 2) * (∑ k : Fin m, x k ^ 2) :=
          h1 ▸ hcs
      _ = (∑ i : Fin n, ∑ k : Fin m, (E i k) ^ 2) * (x ⬝ᵥ x) := by
          congr 1; simp [dotProduct, sq]
      _ ≤ M₀ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hE hxx
  have hsub : star x ⬝ᵥ (M₀ • (1 : Matrix (Fin m) (Fin m) ℝ) - Eᵀ * E) *ᵥ x =
      M₀ * (x ⬝ᵥ x) - x ⬝ᵥ (Eᵀ * E) *ᵥ x := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
  rw [hsub]
  linarith

private lemma inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ ≤ ‖M‖ * ‖v‖ ^ 2 := by
  calc ⟪v, M.toEuclideanLin v⟫_ℝ
      ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec v) (norm_nonneg _)
    _ = ‖M‖ * ‖v‖ ^ 2 := by ring

private lemma lowerBound_generalUnnormalizedDensity (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀)
    {M₀ M_A M_θβ c_lo : ℝ} (hM₀_nn : 0 ≤ M₀)
    (hM₀ : M₀ = ∑ i : Fin n, ∑ k : Fin m,
      (|P.R i k| + (∑ j : Fin q, |P.M i j| +
        ∑ l : Fin p, (|P.d i l| + 1)) * (‖P.c₀‖ + 1)) ^ 2)
    (hMA : M_A = ∑ i : Fin n, ‖(P.D i)⁻¹‖ * (p : ℝ))
    (hMθβ : M_θβ = ‖P.C₀⁻¹‖)
    (hc_lo : c_lo = (P.B₀ + M₀ • (1 : Matrix (Fin m) (Fin m) ℝ)).det ^ (-((n : ℝ) + P.a₀) / 2) *
      ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
      Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ))
    (hc_lo_pos : 0 < c_lo) {z : EIVSpace n p m q}
    (hA_ent : ∀ i j, |z.1.1 i j - P.d i j| ≤ 1) (hθβ_dist : ‖z.1.2 - P.c₀‖ < 1) :
    ENNReal.ofReal c_lo *
        inverseWishartPDF ((n : ℝ) + P.a₀) (P.B₀ + M₀ • (1 : Matrix (Fin m) (Fin m) ℝ)) z.2 ≤
      generalUnnormalizedDensity P z := by
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · set A := z.1.1
    set θβ := z.1.2
    set cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    set S_hi : Matrix (Fin m) (Fin m) ℝ := P.B₀ + M₀ • (1 : Matrix (Fin m) (Fin m) ℝ)
    have hShi : S_hi.PosDef := hB₀.add_posSemidef (Matrix.PosSemidef.one.smul hM₀_nn)
    have hc_gm : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (multivariateGamma_pos (by linarith))
    have hA_abs : ∀ i l, |A i l| ≤ |P.d i l| + 1 := fun i l ↦ by
      have htri : |A i l| ≤ |A i l - P.d i l| + |P.d i l| := by
        simpa using abs_add_le (A i l - P.d i l) (P.d i l)
      linarith [hA_ent i l]
    have hθβ_norm : ‖θβ‖ ≤ ‖P.c₀‖ + 1 := by
      have htri : ‖θβ‖ ≤ ‖θβ - P.c₀‖ + ‖P.c₀‖ := by
        simpa using norm_add_le (θβ - P.c₀) P.c₀
      linarith
    have hθβ_ent : ∀ u, |θβ u| ≤ ‖P.c₀‖ + 1 := fun u ↦
      (PiLp.norm_apply_le θβ u).trans hθβ_norm
    have hE_le : ∑ i : Fin n, ∑ k : Fin m, (generalResidual P A θβ i k) ^ 2 ≤ M₀ := by
      rw [hM₀]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have habs : |generalResidual P A θβ i k| ≤
          |P.R i k| + (∑ j : Fin q, |P.M i j| + ∑ l : Fin p, (|P.d i l| + 1)) * (‖P.c₀‖ + 1) := by
        simp only [generalResidual, Matrix.sub_apply, Matrix.mul_apply]
        have hMsum : |∑ j : Fin q, P.M i j * extractTheta θβ j k| ≤
            ∑ j : Fin q, |P.M i j| * (‖P.c₀‖ + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, extractTheta_apply]
          exact mul_le_mul_of_nonneg_left (hθβ_ent _) (abs_nonneg _)
        have hAsum : |∑ l : Fin p, A i l * extractBeta θβ l k| ≤
            ∑ l : Fin p, (|P.d i l| + 1) * (‖P.c₀‖ + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul, extractBeta_apply]
          exact mul_le_mul (hA_abs i l) (hθβ_ent _) (abs_nonneg _) (by positivity)
        have ht1 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ j k -
            ∑ l : Fin p, A i l * extractBeta θβ l k| ≤
            |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ j k| +
              |∑ l : Fin p, A i l * extractBeta θβ l k| := abs_sub _ _
        have ht2 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ j k| ≤
            |P.R i k| + |∑ j : Fin q, P.M i j * extractTheta θβ j k| := abs_sub _ _
        rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        linarith
      exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    have hgram := gram_le_sumSq_smul_one (generalResidual P A θβ) hE_le
    have hloew : P.B₀ + (generalResidual P A θβ)ᵀ * generalResidual P A θβ ≤ S_hi :=
      add_le_add le_rfl hgram
    have htr_le : (cov⁻¹ * P.B₀).trace +
        ((generalResidual P A θβ)ᵀ * generalResidual P A θβ * cov⁻¹).trace ≤
        (S_hi * cov⁻¹).trace := by
      have hpsd : (S_hi - (P.B₀ + (generalResidual P A θβ)ᵀ *
          generalResidual P A θβ)).PosSemidef := Matrix.le_iff.mp hloew
      have htr0 := hpsd.trace_mul_nonneg hcov.inv.posSemidef
      have hadd : (P.B₀ + (generalResidual P A θβ)ᵀ * generalResidual P A θβ) * cov⁻¹ =
          P.B₀ * cov⁻¹ + (generalResidual P A θβ)ᵀ * generalResidual P A θβ * cov⁻¹ :=
        Matrix.add_mul _ _ _
      rw [Matrix.sub_mul, hadd, Matrix.trace_sub, Matrix.trace_add] at htr0
      rw [Matrix.trace_mul_comm cov⁻¹ P.B₀]
      linarith
    have hA_quad : ∑ i : Fin n,
        ⟪WithLp.toLp 2 (A i) - P.d i,
          (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ ≤ M_A := by
      rw [hMA]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnorm_sq : ‖WithLp.toLp 2 (A i) - P.d i‖ ^ 2 ≤ (p : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ j : Fin p, (A i j - P.d i j) ^ 2 ≤ ∑ _j : Fin p, (1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                have h1 := hA_ent i j
                exact sq_le_sq' (by linarith [abs_le.mp h1]) (by linarith [abs_le.mp h1])
          _ = (p : ℝ) := by simp
      exact (inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq (P.D i)⁻¹ _).trans
        (mul_le_mul_of_nonneg_left hnorm_sq (norm_nonneg _))
    have hθβ_quad : ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ ≤ M_θβ := by
      rw [hMθβ]
      calc ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ
          ≤ ‖P.C₀⁻¹‖ * ‖θβ - P.c₀‖ ^ 2 := inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq P.C₀⁻¹ _
        _ ≤ ‖P.C₀⁻¹‖ * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hθβ_dist.le 2) (norm_nonneg _)
        _ = ‖P.C₀⁻¹‖ := by ring
    have hreal_lo : c_lo * inverseWishartPDFReal ((n : ℝ) + P.a₀) S_hi z.2 ≤
        generalUnnormalizedDensityReal P z := by
      rw [inverseWishartPDFReal_of_posDef _ _ hcov, generalUnnormalizedDensityReal_of_posDef P hcov]
      have hdet_inv :
          S_hi.det ^ (-((n : ℝ) + P.a₀) / 2) * S_hi.det ^ (((n : ℝ) + P.a₀) / 2) = 1 := by
        rw [← Real.rpow_add hShi.det_pos,
          show -((n : ℝ) + P.a₀) / 2 + ((n : ℝ) + P.a₀) / 2 = 0 by ring, Real.rpow_zero]
      have hexp1 : -(((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) =
          -((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2 := by ring
      have hexp_lik : Real.exp (-(S_hi * cov⁻¹).trace / 2) ≤
          Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
            Real.exp (-(1 / 2 : ℝ) *
              ((generalResidual P A θβ)ᵀ * generalResidual P A θβ * cov⁻¹).trace) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hexp_A : Real.exp (-(1 / 2 : ℝ) * M_A) ≤ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.d i,
            (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_θβ : Real.exp (-(1 / 2 : ℝ) * M_θβ) ≤
          Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have hIW_part : c_lo * (S_hi.det ^ (((n : ℝ) + P.a₀) / 2) *
          cov.det ^ (-(((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2)) *
          Real.exp (-(S_hi * cov⁻¹).trace / 2) /
          ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2))) =
          cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(S_hi * cov⁻¹).trace / 2) *
            Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ) := by
        rw [hc_lo, hexp1]
        have hS_ne : (2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
            multivariateGamma m (((n : ℝ) + P.a₀) / 2) ≠ 0 := hc_gm.ne'
        calc (S_hi.det ^ (-((n : ℝ) + P.a₀) / 2) *
              ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
              Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ)) *
            (S_hi.det ^ (((n : ℝ) + P.a₀) / 2) *
              cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
              Real.exp (-(S_hi * cov⁻¹).trace / 2) /
              ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                multivariateGamma m (((n : ℝ) + P.a₀) / 2)))
            = (S_hi.det ^ (-((n : ℝ) + P.a₀) / 2) * S_hi.det ^ (((n : ℝ) + P.a₀) / 2)) *
                (((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                  multivariateGamma m (((n : ℝ) + P.a₀) / 2)) /
                 ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
                  multivariateGamma m (((n : ℝ) + P.a₀) / 2))) *
                cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
                Real.exp (-(S_hi * cov⁻¹).trace / 2) *
                Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ) := by ring
          _ = cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
                Real.exp (-(S_hi * cov⁻¹).trace / 2) *
                Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ) := by
              rw [hdet_inv, div_self hS_ne, one_mul, one_mul]
      rw [hIW_part]
      calc cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
            Real.exp (-(S_hi * cov⁻¹).trace / 2) *
            Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ)
          ≤ cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) *
              (Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
                Real.exp (-(1 / 2 : ℝ) *
                  ((generalResidual P A θβ)ᵀ * generalResidual P A θβ * cov⁻¹).trace)) *
              Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
                ⟪WithLp.toLp 2 (A i) - P.d i,
                  (P.D i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.d i)⟫_ℝ) *
              Real.exp (-(1 / 2 : ℝ) *
                ⟪θβ - P.c₀, P.C₀⁻¹.toEuclideanLin (θβ - P.c₀)⟫_ℝ) := by
            have hdet_nn : 0 ≤ cov.det ^ (-((n : ℝ) + P.a₀ + 1 + (m : ℝ)) / 2) :=
              Real.rpow_nonneg hcov.det_pos.le _
            gcongr
        _ = _ := by ring
    rw [generalUnnormalizedDensity_def, inverseWishartPDF_def, ← ENNReal.ofReal_mul hc_lo_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal_lo
  · rw [inverseWishartPDF_of_not_posDef _ _ hcov, mul_zero]
    exact zero_le

/-- The normalizing constant `Z = ∫⁻ z, π_n(z) d(dA dθ dβ dΣ)` is strictly positive whenever
`B₀` is positive definite and `(m : ℝ) - 1 < n + a₀`. -/
theorem generalUnnormalizedDensity_lintegral_pos (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    0 < ∫⁻ z : EIVSpace n p m q, generalUnnormalizedDensity P z ∂generalRefMeasure m n p q := by
  let S_A : Set (Matrix (Fin n) (Fin p) ℝ) :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ) ''
      (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Set.Icc (P.d i j - 1) (P.d i j + 1))
  let S_θβ : Set (EuclideanSpace ℝ (ThetaBetaIndex m q p)) := Metric.ball P.c₀ 1
  have hSA_meas : MeasurableSet S_A :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ).measurableSet_image.mpr
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hSθβ_meas : MeasurableSet S_θβ := measurableSet_ball
  have hvolA : 0 < (volume : Measure (Matrix (Fin n) (Fin p) ℝ)) S_A := by
    rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin p) ℝ).map_eq,
      Measure.map_apply (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ).measurable hSA_meas,
      MeasurableEquiv.preimage_image, volume_pi, Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [volume_pi, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [Real.volume_Icc]
    simp
  have hvolθβ : 0 < (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ :=
    Metric.measure_ball_pos volume P.c₀ zero_lt_one
  let Rθβ : ℝ := ‖P.c₀‖ + 1
  let M₀ : ℝ := ∑ i : Fin n, ∑ k : Fin m,
    (|P.R i k| + (∑ j : Fin q, |P.M i j| + ∑ l : Fin p, (|P.d i l| + 1)) * Rθβ) ^ 2
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  let S_hi : Matrix (Fin m) (Fin m) ℝ := P.B₀ + M₀ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hShi : S_hi.PosDef := hB₀.add_posSemidef (Matrix.PosSemidef.one.smul hM₀_nn)
  let M_A : ℝ := ∑ i : Fin n, ‖(P.D i)⁻¹‖ * (p : ℝ)
  let M_θβ : ℝ := ‖P.C₀⁻¹‖
  let c_lo : ℝ :=
    S_hi.det ^ (-((n : ℝ) + P.a₀) / 2) *
      ((2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
        multivariateGamma m (((n : ℝ) + P.a₀) / 2)) *
      Real.exp (-(1 / 2 : ℝ) * M_A) * Real.exp (-(1 / 2 : ℝ) * M_θβ)
  have hc_gm : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) + P.a₀) * (m : ℝ) / 2) *
      multivariateGamma m (((n : ℝ) + P.a₀) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (multivariateGamma_pos (by linarith))
  have hc_lo_pos : 0 < c_lo := by
    have h1 := hShi.det_pos
    positivity
  have hpt : ∀ z : EIVSpace n p m q,
      (S_A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.1 *
        S_θβ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.2) *
        (ENNReal.ofReal c_lo * inverseWishartPDF ((n : ℝ) + P.a₀) S_hi z.2) ≤
      generalUnnormalizedDensity P z := fun z ↦ by
    by_cases hA : z.1.1 ∈ S_A
    · by_cases hθβ : z.1.2 ∈ S_θβ
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hθβ, mul_one, one_mul]
        have hA_ent : ∀ i j, |z.1.1 i j - P.d i j| ≤ 1 := fun i j ↦ by
          rcases hA with ⟨f, hf, hfeq⟩
          have hmem := hf i (Set.mem_univ i) j (Set.mem_univ j)
          have hAi : z.1.1 i j = f i j := by rw [← hfeq]; rfl
          rw [← hAi, Set.mem_Icc] at hmem
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hθβ_dist : ‖z.1.2 - P.c₀‖ < 1 := by
          simpa only [S_θβ, Metric.mem_ball, dist_eq_norm] using hθβ
        exact lowerBound_generalUnnormalizedDensity P hB₀ ha₀ hM₀_nn rfl rfl rfl rfl
          hc_lo_pos hA_ent hθβ_dist
      · rw [Set.indicator_of_notMem hθβ, mul_zero, zero_mul]
        exact zero_le
    · rw [Set.indicator_of_notMem hA, zero_mul, zero_mul]
      exact zero_le
  let gA : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞ := S_A.indicator 1
  let gθβ : EuclideanSpace ℝ (ThetaBetaIndex m q p) → ℝ≥0∞ := S_θβ.indicator 1
  let gcov : SymMat m → ℝ≥0∞ :=
    fun cov ↦ ENNReal.ofReal c_lo * inverseWishartPDF ((n : ℝ) + P.a₀) S_hi cov
  have hgA_meas : Measurable gA := measurable_const.indicator hSA_meas
  have hgθβ_meas : Measurable gθβ := measurable_const.indicator hSθβ_meas
  have hgcov_meas : Measurable gcov := measurable_const.mul (measurable_inverseWishartPDF _ _)
  have hprod_lt :
      0 < ∫⁻ z : EIVSpace n p m q, (gA z.1.1 * gθβ z.1.2) * gcov z.2
        ∂generalRefMeasure m n p q := by
    rw [generalRefMeasure, lintegral_prod
      (fun z : EIVSpace n p m q ↦ (gA z.1.1 * gθβ z.1.2) * gcov z.2)
      (((hgA_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hgθβ_meas.comp (measurable_snd.comp measurable_fst))).mul
        (hgcov_meas.comp measurable_snd)).aemeasurable]
    have hcovInt : ∫⁻ cov : SymMat m, gcov cov ∂symmetricLebesgue m = ENNReal.ofReal c_lo := by
      dsimp [gcov]
      rw [lintegral_const_mul _ (measurable_inverseWishartPDF _ _),
        lintegral_inverseWishartPDF_eq_one hShi ha₀, mul_one]
    have hin : ∀ x : EIVFirstCoord n p m q,
        (∫⁻ y : SymMat m, (gA x.1 * gθβ x.2) * gcov y ∂symmetricLebesgue m) =
          (gA x.1 * gθβ x.2) * ENNReal.ofReal c_lo := fun x ↦ by
      rw [lintegral_const_mul _ hgcov_meas, hcovInt]
    simp_rw [hin]
    rw [lintegral_prod (fun x : EIVFirstCoord n p m q ↦ (gA x.1 * gθβ x.2) * ENNReal.ofReal c_lo)
      (((hgA_meas.comp measurable_fst).mul (hgθβ_meas.comp measurable_snd)).mul
        measurable_const).aemeasurable]
    have hinA : ∀ A : Matrix (Fin n) (Fin p) ℝ,
        (∫⁻ θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p),
          (gA A * gθβ θβ) * ENNReal.ofReal c_lo) =
        (gA A * ENNReal.ofReal c_lo) *
          (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ := fun A ↦ by
      have hfun : (fun θβ ↦ (gA A * gθβ θβ) * ENNReal.ofReal c_lo) =
          fun θβ ↦ (gA A * ENNReal.ofReal c_lo) * gθβ θβ := by ext θβ; ring
      rw [hfun, lintegral_const_mul _ hgθβ_meas, lintegral_indicator_one hSθβ_meas]
    simp_rw [hinA]
    have hfunA : (fun A : Matrix (Fin n) (Fin p) ℝ ↦
        (gA A * ENNReal.ofReal c_lo) *
          (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ) =
        fun A ↦ (ENNReal.ofReal c_lo *
          (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ) * gA A := by
      ext A; ring
    rw [hfunA, lintegral_const_mul _ hgA_meas, lintegral_indicator_one hSA_meas]
    have hclo_pos : 0 < ENNReal.ofReal c_lo := ENNReal.ofReal_pos.mpr hc_lo_pos
    exact ENNReal.mul_pos (ENNReal.mul_pos hclo_pos.ne' hvolθβ.ne').ne' hvolA.ne'
  exact lt_of_lt_of_le hprod_lt (lintegral_mono hpt)

/-- Normalizing constant `Z = ∫⁻ z, π_n(z) d(dA dθ dβ dΣ)` of `\eqref{eq:general_posterior}`. -/
def generalNormalizingConst (P : GeneralEIVRegression m n p q) : ℝ≥0∞ :=
  ∫⁻ z : EIVSpace n p m q, generalUnnormalizedDensity P z ∂generalRefMeasure m n p q

theorem generalNormalizingConst_def (P : GeneralEIVRegression m n p q) :
    generalNormalizingConst P =
      ∫⁻ z : EIVSpace n p m q, generalUnnormalizedDensity P z ∂generalRefMeasure m n p q := rfl

theorem generalNormalizingConst_pos (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    0 < generalNormalizingConst P :=
  generalUnnormalizedDensity_lintegral_pos P hB₀ ha₀

theorem generalNormalizingConst_ne_top (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    generalNormalizingConst P ≠ ⊤ :=
  (generalUnnormalizedDensity_lintegral_lt_top P hB₀ hC₀ hD ha₀).ne

/-- Normalized general Bayesian EIV regression posterior probability measure `\Pi_n`
(`\eqref{eq:general_posterior}`). -/
def generalPosterior (P : GeneralEIVRegression m n p q) : Measure (EIVSpace n p m q) :=
  (generalRefMeasure m n p q).withDensity
    fun z ↦ (generalNormalizingConst P)⁻¹ * generalUnnormalizedDensity P z

theorem generalPosterior_def (P : GeneralEIVRegression m n p q) :
    generalPosterior P = (generalRefMeasure m n p q).withDensity
      fun z ↦ (generalNormalizingConst P)⁻¹ * generalUnnormalizedDensity P z := rfl

/-- Under positive definiteness of `B₀, C₀, D_i` and `(m : ℝ) - 1 < n + a₀`, `generalPosterior P`
is a probability measure. -/
theorem isProbabilityMeasure_generalPosterior (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsProbabilityMeasure (generalPosterior P) := by
  refine ⟨?_⟩
  rw [generalPosterior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ (measurable_generalUnnormalizedDensity P)]
  exact ENNReal.inv_mul_cancel
    (generalNormalizingConst_pos P hB₀ ha₀).ne'
    (generalNormalizingConst_ne_top P hB₀ hC₀ hD ha₀)

end GeneralPosterior

end Papers.arxiv_2209_08301
