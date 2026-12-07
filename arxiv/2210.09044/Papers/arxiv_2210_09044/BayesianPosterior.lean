module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v3), https://arxiv.org/abs/2210.09044v3, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Papers.arxiv_2210_09044.DiscrepancyOperator
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bayesian Inverse Problem and Gaussian Posterior Law

This module formalizes the linear-Gaussian Bayesian inverse problem for the parameterized model
discrepancy operator from Section 4.2 of `arXiv:2210.09044v3`, including stacked discrepancy data,
the unnormalized negative log-posterior objective, the posterior precision, covariance, and mean,
completion of the square and unique MAP optimality of the posterior mean, and the exact
measure-theoretic Bayesian update theorem identifying the Gibbs posterior of the zero-mean Gaussian
prior `𝒩(0, M_θ⁻¹)` under the quadratic data-misfit likelihood potential with the multivariate
Gaussian posterior `𝒩(θ̄, Σ)`.

## Main declarations

* `Papers.arxiv_2210_09044.stackedObs` and `Papers.arxiv_2210_09044.discrepancyData`: stacked
  observation vector `b ∈ ℝ^(N×m)` and point-by-point model discrepancy data `S(z_ℓ) - S̃(z_ℓ)`.
* `Papers.arxiv_2210_09044.negLogPosterior`: unnormalized negative log-posterior density
  `(1 / (2 α)) ‖A θ - b‖² + (1 / 2) θᵀ M_θ θ`.
* `Papers.arxiv_2210_09044.posteriorPrecision`, `Papers.arxiv_2210_09044.posteriorCovariance`,
  and `Papers.arxiv_2210_09044.posteriorMean`: posterior precision `M_θ + α⁻¹ Aᵀ A`, covariance
  `Σ = (M_θ + α⁻¹ Aᵀ A)⁻¹`, and mean `θ̄ = α⁻¹ Σ Aᵀ b`, together with symmetry and positive
  definiteness theorems.
* `Papers.arxiv_2210_09044.negLogPosterior_sub_min_eq`,
  `Papers.arxiv_2210_09044.isMin_negLogPosterior`, and
  `Papers.arxiv_2210_09044.eq_posteriorMean_of_negLogPosterior_le`: completion-of-the-square
  identity and unique global MAP optimality of `posteriorMean`.
* `Papers.arxiv_2210_09044.likelihoodPotential` and
  `Papers.arxiv_2210_09044.gibbsPosterior_prior_eq_multivariateGaussian`: quadratic Gaussian
  data-misfit potential and measure-theoretic conjugacy theorem under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v3`): Section 4.2
  (`Bayesian inverse problem`, lines 274–309).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace

section StackedObservations

variable {ιN ιn ιm : Type*}

/-- Stack a family of `ιm`-dimensional observation vectors `yData : ιN → ιm → ℝ` into a single
vector indexed by `ιN × ιm`. -/
def stackedObs (yData : ιN → ιm → ℝ) : ιN × ιm → ℝ :=
  fun li ↦ yData li.1 li.2

/-- Unfolding equation for `stackedObs`. -/
theorem stackedObs_def (yData : ιN → ιm → ℝ) :
    stackedObs yData = fun li ↦ yData li.1 li.2 := by rfl

/-- Coordinatewise evaluation of `stackedObs`. -/
@[simp, grind =]
theorem stackedObs_apply (yData : ιN → ιm → ℝ) (li : ιN × ιm) :
    stackedObs yData li = yData li.1 li.2 := by rfl

/-- Discrepancy observation vectors `y_ℓ = S(z_ℓ) - S̃(z_ℓ)` collected across controller samples
`zData : ιN → ιn → ℝ`. -/
def discrepancyData (S STilde : (ιn → ℝ) → (ιm → ℝ)) (zData : ιN → ιn → ℝ) : ιN → ιm → ℝ :=
  fun l ↦ S (zData l) - STilde (zData l)

/-- Unfolding equation for `discrepancyData`. -/
theorem discrepancyData_def (S STilde : (ιn → ℝ) → (ιm → ℝ)) (zData : ιN → ιn → ℝ) :
    discrepancyData S STilde zData = fun l ↦ S (zData l) - STilde (zData l) := by rfl

/-- Evaluation of `discrepancyData` at sample index `l`. -/
@[simp, grind =]
theorem discrepancyData_apply (S STilde : (ιn → ℝ) → (ιm → ℝ)) (zData : ιN → ιn → ℝ) (l : ιN) :
    discrepancyData S STilde zData l = S (zData l) - STilde (zData l) := by rfl

/-- Applying the stacked observation matrix `obsMatrix` to `θ` produces the stacked vector of
discrepancy evaluations across all controller samples. -/
theorem obsMatrix_mulVec_eq_stackedObs [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    obsMatrix ιm M_z zData *ᵥ θ = stackedObs (fun l ↦ discrepancyEval M_z (zData l) θ) := by
  ext ⟨l, i⟩
  simp

/-- Entrywise evaluation of `stackedObs` applied to `discrepancyData`. -/
theorem stackedObs_discrepancyData_apply
    (S STilde : (ιn → ℝ) → (ιm → ℝ)) (zData : ιN → ιn → ℝ) (l : ιN) (i : ιm) :
    stackedObs (discrepancyData S STilde zData) (l, i) = S (zData l) i - STilde (zData l) i := by
  simp

end StackedObservations

section PosteriorOperators

variable {ιm ιn ιN : Type*}

/-- Unnormalized negative log-posterior density
`(1 / (2 * α)) * ‖A *ᵥ θ - b‖² + (1 / 2) * (θ ⬝ᵥ (M_θ *ᵥ θ))` for prior precision `M_θ`,
observation matrix `A`, stacked data `b`, and noise variance scale `α`. -/
noncomputable def negLogPosterior [Fintype ιm] [Fintype ιn] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ)
    (b : ιN × ιm → ℝ) (α : ℝ) (θ : ParamIdx ιm ιn → ℝ) : ℝ :=
  (1 / (2 * α)) * ((A *ᵥ θ - b) ⬝ᵥ (A *ᵥ θ - b)) + (1 / 2) * (θ ⬝ᵥ (M_θ *ᵥ θ))

/-- Unfolding equation for `negLogPosterior`. -/
theorem negLogPosterior_def [Fintype ιm] [Fintype ιn] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    negLogPosterior M_θ A b α =
      fun θ ↦ (1 / (2 * α)) * ((A *ᵥ θ - b) ⬝ᵥ (A *ᵥ θ - b)) + (1 / 2) * (θ ⬝ᵥ (M_θ *ᵥ θ)) := by
  rfl

/-- Pointwise evaluation of `negLogPosterior`. -/
@[simp, grind =]
theorem negLogPosterior_apply [Fintype ιm] [Fintype ιn] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ)
    (b : ιN × ιm → ℝ) (α : ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    negLogPosterior M_θ A b α θ =
      (1 / (2 * α)) * ((A *ᵥ θ - b) ⬝ᵥ (A *ᵥ θ - b)) + (1 / 2) * (θ ⬝ᵥ (M_θ *ᵥ θ)) := by
  rfl

/-- Posterior precision matrix `Σ⁻¹ = M_θ + α⁻¹ • (Aᵀ * A)`. -/
noncomputable def posteriorPrecision [Fintype ιm] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) :
    Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  M_θ + α⁻¹ • (Aᵀ * A)

/-- Unfolding equation for `posteriorPrecision`. -/
theorem posteriorPrecision_def [Fintype ιm] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) :
    posteriorPrecision M_θ A α = M_θ + α⁻¹ • (Aᵀ * A) := by rfl

/-- Entrywise evaluation of `posteriorPrecision`. -/
@[simp, grind =]
theorem posteriorPrecision_apply [Fintype ιm] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) (p q : ParamIdx ιm ιn) :
    posteriorPrecision M_θ A α p q = M_θ p q + α⁻¹ * (Aᵀ * A) p q := by rfl

/-- Matrix-vector action of `posteriorPrecision`. -/
theorem posteriorPrecision_mulVec [Fintype ιm] [Fintype ιn] [Fintype ιN]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) (v : ParamIdx ιm ιn → ℝ) :
    posteriorPrecision M_θ A α *ᵥ v = M_θ *ᵥ v + α⁻¹ • (Aᵀ *ᵥ (A *ᵥ v)) := by
  rw [posteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Symmetry of `posteriorPrecision` whenever the prior precision `M_θ` is symmetric. -/
theorem posteriorPrecision_isSymm [Fintype ιm] [Fintype ιN]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.IsSymm)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) :
    (posteriorPrecision M_θ A α).IsSymm := by
  rw [posteriorPrecision_def]
  have hATA : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hMθ.add (hATA.smul α⁻¹)

/-- Positive definiteness of `posteriorPrecision M_θ A α` when `M_θ` is positive definite and
`0 < α`. -/
theorem posteriorPrecision_posDef [Fintype ιm] [Finite ιn] [Fintype ιN]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    (posteriorPrecision M_θ A α).PosDef := by
  have := Fintype.ofFinite ιn
  have hSymm : (posteriorPrecision M_θ A α).IsSymm :=
    posteriorPrecision_isSymm (Matrix.isHermitian_iff_isSymm.mp hMθ.isHermitian) A α
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  rw [posteriorPrecision_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : 0 < star x ⬝ᵥ (M_θ *ᵥ x) := hMθ.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ α⁻¹ * (star x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x))) := by
    have hquad : star x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [star_trivial, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    exact mul_nonneg (inv_nonneg.mpr hα.le) (dotProduct_self_star_nonneg (A *ᵥ x))
  linarith

/-- Posterior covariance matrix `Σ = (M_θ + α⁻¹ • (Aᵀ * A))⁻¹`. -/
noncomputable def posteriorCovariance [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) :
    Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  (posteriorPrecision M_θ A α)⁻¹

/-- Unfolding equation for `posteriorCovariance`. -/
theorem posteriorCovariance_def [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) :
    posteriorCovariance M_θ A α = (posteriorPrecision M_θ A α)⁻¹ := by rfl

/-- Entrywise evaluation of `posteriorCovariance`. -/
@[simp, grind =]
theorem posteriorCovariance_apply [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (α : ℝ) (p q : ParamIdx ιm ιn) :
    posteriorCovariance M_θ A α p q = (posteriorPrecision M_θ A α)⁻¹ p q := by rfl

/-- Positive definiteness of `posteriorCovariance M_θ A α` when `M_θ` is positive definite and
`0 < α`. -/
theorem posteriorCovariance_posDef [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    (posteriorCovariance M_θ A α).PosDef := by
  rw [posteriorCovariance_def]
  exact (posteriorPrecision_posDef hMθ hα A).inv

/-- Symmetry of `posteriorCovariance M_θ A α` when `M_θ` is positive definite and `0 < α`. -/
theorem posteriorCovariance_isSymm [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    (posteriorCovariance M_θ A α).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posteriorCovariance_posDef hMθ hα A).isHermitian

/-- Right-inverse identity `posteriorPrecision * posteriorCovariance = 1`. -/
theorem posteriorPrecision_mul_posteriorCovariance [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    posteriorPrecision M_θ A α * posteriorCovariance M_θ A α = 1 := by
  rw [posteriorCovariance_def]
  exact Matrix.mul_nonsing_inv _ (posteriorPrecision_posDef hMθ hα A).det_pos.ne'.isUnit

/-- Left-inverse identity `posteriorCovariance * posteriorPrecision = 1`. -/
theorem posteriorCovariance_mul_posteriorPrecision [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    posteriorCovariance M_θ A α * posteriorPrecision M_θ A α = 1 := by
  rw [posteriorCovariance_def]
  exact Matrix.nonsing_inv_mul _ (posteriorPrecision_posDef hMθ hα A).det_pos.ne'.isUnit

/-- Inverse of `posteriorCovariance` recovers `posteriorPrecision`. -/
theorem inv_posteriorCovariance [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α) (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) :
    (posteriorCovariance M_θ A α)⁻¹ = posteriorPrecision M_θ A α := by
  rw [posteriorCovariance_def]
  exact Matrix.nonsing_inv_nonsing_inv _ (posteriorPrecision_posDef hMθ hα A).det_pos.ne'.isUnit

/-- Posterior mean vector `θ̄ = α⁻¹ • (Σ *ᵥ (Aᵀ *ᵥ b))`. -/
noncomputable def posteriorMean [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ)
    (b : ιN × ιm → ℝ) (α : ℝ) : ParamIdx ιm ιn → ℝ :=
  α⁻¹ • (posteriorCovariance M_θ A α *ᵥ (Aᵀ *ᵥ b))

/-- Unfolding equation for `posteriorMean`. -/
theorem posteriorMean_def [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    posteriorMean M_θ A b α = α⁻¹ • (posteriorCovariance M_θ A α *ᵥ (Aᵀ *ᵥ b)) := by rfl

/-- Coordinatewise evaluation of `posteriorMean`. -/
@[simp, grind =]
theorem posteriorMean_apply [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ)
    (b : ιN × ιm → ℝ) (α : ℝ) (p : ParamIdx ιm ιn) :
    posteriorMean M_θ A b α p = α⁻¹ * (posteriorCovariance M_θ A α *ᵥ (Aᵀ *ᵥ b)) p := by rfl

/-- Normal equation `(M_θ + α⁻¹ Aᵀ A) θ̄ = α⁻¹ Aᵀ b` satisfied by `posteriorMean`. -/
theorem posteriorPrecision_mulVec_posteriorMean [Fintype ιm] [Fintype ιn] [Fintype ιN]
    [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) :
    posteriorPrecision M_θ A α *ᵥ posteriorMean M_θ A b α = α⁻¹ • (Aᵀ *ᵥ b) := by
  rw [posteriorMean_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    posteriorPrecision_mul_posteriorCovariance hMθ hα A, Matrix.one_mulVec]

end PosteriorOperators

section CompletionOfSquareAndMAP

variable {ιm ιn ιN : Type*} [Fintype ιm] [Fintype ιn] [Fintype ιN]

private theorem dotProduct_transpose_mulVec {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (B : Matrix κ₁ κ₂ ℝ) (u : κ₂ → ℝ) (w : κ₁ → ℝ) :
    (B *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Bᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem dotProduct_symm_mulVec_comm {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (u v : κ → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  calc
    u ⬝ᵥ (S *ᵥ v) = (Sᵀ *ᵥ u) ⬝ᵥ v := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]
    _ = (S *ᵥ u) ⬝ᵥ v := by rw [hS.eq]
    _ = v ⬝ᵥ (S *ᵥ u) := dotProduct_comm _ _

/-- **Completion of the square for the negative log-posterior**: for positive definite `M_θ` and
`0 < α`, the excess objective above `θ̄ = posteriorMean M_θ A b α` equals the quadratic form
`(1 / 2) * ((θ - θ̄) ⬝ᵥ (posteriorPrecision M_θ A α *ᵥ (θ - θ̄)))`. -/
theorem negLogPosterior_sub_min_eq [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ)
    (b : ιN × ιm → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    negLogPosterior M_θ A b α θ -
        negLogPosterior M_θ A b α (posteriorMean M_θ A b α) =
      (1 / 2) *
        ((θ - posteriorMean M_θ A b α) ⬝ᵥ
          (posteriorPrecision M_θ A α *ᵥ (θ - posteriorMean M_θ A b α))) := by
  set θbar := posteriorMean M_θ A b α
  set δ := θ - θbar
  have hθ : θ = θbar + δ := (add_sub_cancel θbar θ).symm
  have hSymm : M_θ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hMθ.isHermitian
  have hNormal : posteriorPrecision M_θ A α *ᵥ θbar = α⁻¹ • (Aᵀ *ᵥ b) :=
    posteriorPrecision_mulVec_posteriorMean hMθ hα A b
  have hMisfit : (A *ᵥ θ - b) ⬝ᵥ (A *ᵥ θ - b) - (A *ᵥ θbar - b) ⬝ᵥ (A *ᵥ θbar - b) =
      2 * (δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ θbar) - Aᵀ *ᵥ b)) + δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ δ)) := by
    have hsplit : A *ᵥ θ - b = (A *ᵥ θbar - b) + A *ᵥ δ := by
      rw [hθ, Matrix.mulVec_add]
      abel
    have hcross : (A *ᵥ δ) ⬝ᵥ (A *ᵥ θbar - b) = δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ θbar) - Aᵀ *ᵥ b) := by
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_sub]
    have hquad : (A *ᵥ δ) ⬝ᵥ (A *ᵥ δ) = δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ δ)) :=
      dotProduct_transpose_mulVec A δ (A *ᵥ δ)
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (A *ᵥ θbar - b) (A *ᵥ δ), hcross, hquad]
    ring
  have hPrior : θ ⬝ᵥ (M_θ *ᵥ θ) - θbar ⬝ᵥ (M_θ *ᵥ θbar) =
      2 * (δ ⬝ᵥ (M_θ *ᵥ θbar)) + δ ⬝ᵥ (M_θ *ᵥ δ) := by
    rw [hθ, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_symm_mulVec_comm hSymm θbar δ]
    ring
  have hLinZero : δ ⬝ᵥ (M_θ *ᵥ θbar + α⁻¹ • (Aᵀ *ᵥ (A *ᵥ θbar) - Aᵀ *ᵥ b)) = 0 := by
    have hvec : M_θ *ᵥ θbar + α⁻¹ • (Aᵀ *ᵥ (A *ᵥ θbar) - Aᵀ *ᵥ b) = 0 := by
      rw [smul_sub, ← add_sub_assoc, ← posteriorPrecision_mulVec, hNormal, sub_self]
    rw [hvec, dotProduct_zero]
  have hQuadEq : δ ⬝ᵥ (posteriorPrecision M_θ A α *ᵥ δ) =
      δ ⬝ᵥ (M_θ *ᵥ δ) + α⁻¹ * (δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ δ))) := by
    rw [posteriorPrecision_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hα_half : 1 / (2 * α) = (1 / 2 : ℝ) * α⁻¹ := by ring
  calc
    negLogPosterior M_θ A b α θ - negLogPosterior M_θ A b α θbar
        = (1 / 2 : ℝ) * α⁻¹ *
            ((A *ᵥ θ - b) ⬝ᵥ (A *ᵥ θ - b) - (A *ᵥ θbar - b) ⬝ᵥ (A *ᵥ θbar - b)) +
          (1 / 2) * (θ ⬝ᵥ (M_θ *ᵥ θ) - θbar ⬝ᵥ (M_θ *ᵥ θbar)) := by
          simp only [negLogPosterior_apply, hα_half]
          ring
    _ = δ ⬝ᵥ (M_θ *ᵥ θbar + α⁻¹ • (Aᵀ *ᵥ (A *ᵥ θbar) - Aᵀ *ᵥ b)) +
          (1 / 2) * (δ ⬝ᵥ (M_θ *ᵥ δ) + α⁻¹ * (δ ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ δ)))) := by
          rw [hMisfit, hPrior, dotProduct_add, dotProduct_smul, smul_eq_mul]
          ring
    _ = (1 / 2) * (δ ⬝ᵥ (posteriorPrecision M_θ A α *ᵥ δ)) := by
          rw [hLinZero, zero_add, hQuadEq]

/-- **Global MAP optimality**: `posteriorMean M_θ A b α` minimizes `negLogPosterior M_θ A b α`
over all parameter vectors `θ`. -/
theorem isMin_negLogPosterior [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) :
    IsMinOn (negLogPosterior M_θ A b α) Set.univ (posteriorMean M_θ A b α) := by
  rw [isMinOn_iff]
  intro θ _
  have hPos : (posteriorPrecision M_θ A α).PosDef := posteriorPrecision_posDef hMθ hα A
  have hSub := negLogPosterior_sub_min_eq hMθ hα A b θ
  have hQuadNonneg : 0 ≤ (θ - posteriorMean M_θ A b α) ⬝ᵥ
      (posteriorPrecision M_θ A α *ᵥ (θ - posteriorMean M_θ A b α)) := by
    have := hPos.posSemidef.dotProduct_mulVec_nonneg (θ - posteriorMean M_θ A b α)
    simpa [star_trivial] using this
  linarith

/-- **Strict global MAP optimality**: any `θ ≠ posteriorMean M_θ A b α` has strictly larger
negative log-posterior value. -/
theorem negLogPosterior_lt_of_ne [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    {A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ} {b : ιN × ιm → ℝ}
    {θ : ParamIdx ιm ιn → ℝ} (hne : θ ≠ posteriorMean M_θ A b α) :
    negLogPosterior M_θ A b α (posteriorMean M_θ A b α) < negLogPosterior M_θ A b α θ := by
  have hPos : (posteriorPrecision M_θ A α).PosDef := posteriorPrecision_posDef hMθ hα A
  have hSub := negLogPosterior_sub_min_eq hMθ hα A b θ
  have hQuadPos : 0 < (θ - posteriorMean M_θ A b α) ⬝ᵥ
      (posteriorPrecision M_θ A α *ᵥ (θ - posteriorMean M_θ A b α)) := by
    have := hPos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simpa [star_trivial] using this
  linarith

/-- **Uniqueness of the MAP estimator**: if `negLogPosterior M_θ A b α θ` does not exceed the
minimum value at `posteriorMean M_θ A b α`, then `θ = posteriorMean M_θ A b α`. -/
theorem eq_posteriorMean_of_negLogPosterior_le [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    {A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ} {b : ιN × ιm → ℝ}
    {θ : ParamIdx ιm ιn → ℝ}
    (hθ : negLogPosterior M_θ A b α θ ≤
      negLogPosterior M_θ A b α (posteriorMean M_θ A b α)) :
    θ = posteriorMean M_θ A b α := by
  by_contra hne
  exact (not_lt_of_ge hθ) (negLogPosterior_lt_of_ne hMθ hα hne)

end CompletionOfSquareAndMAP

section BayesianPosteriorLaw

variable {ιm ιn ιN : Type*} [Fintype ιm] [Fintype ιn] [Fintype ιN]

/-- Quadratic Gaussian data-misfit potential
`Φ(θ) = (1 / (2 * α)) * ∑ li, ((A *ᵥ θ.ofLp) li - b li) ^ 2` on the Euclidean parameter space
`EuclideanSpace ℝ (ParamIdx ιm ιn)`. -/
noncomputable def likelihoodPotential
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) : ℝ :=
  (1 / (2 * α)) * ∑ li, ((A *ᵥ θ.ofLp) li - b li) ^ 2

/-- Unfolding equation for `likelihoodPotential`. -/
theorem likelihoodPotential_def
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    likelihoodPotential A b α =
      fun θ ↦ (1 / (2 * α)) * ∑ li, ((A *ᵥ θ.ofLp) li - b li) ^ 2 := by rfl

/-- Pointwise evaluation of `likelihoodPotential`. -/
@[simp, grind =]
theorem likelihoodPotential_apply
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    likelihoodPotential A b α θ = (1 / (2 * α)) * ∑ li, ((A *ᵥ θ.ofLp) li - b li) ^ 2 := by rfl

/-- Equivalence between `likelihoodPotential` and `ProbabilityTheory.quadMisfitPotential` with
constant inverse-variance weight `1 / (2 * α)`. -/
theorem likelihoodPotential_eq_quadMisfitPotential
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    likelihoodPotential A b α =
      ProbabilityTheory.quadMisfitPotential (fun _ ↦ 1 / (2 * α)) b (fun θ ↦ A *ᵥ θ.ofLp) := by
  ext θ
  simp only [likelihoodPotential_apply, ProbabilityTheory.quadMisfitPotential_apply]
  congr 1
  refine Finset.sum_congr rfl fun li _ ↦ ?_
  ring

/-- Nonnegativity of `likelihoodPotential` for `0 < α`. -/
theorem likelihoodPotential_nonneg
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) {α : ℝ} (hα : 0 < α)
    (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    0 ≤ likelihoodPotential A b α θ := by
  rw [likelihoodPotential_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of `likelihoodPotential`. -/
@[fun_prop]
theorem continuous_likelihoodPotential
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    Continuous (likelihoodPotential A b α) := by
  rw [likelihoodPotential_def]
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Measurability of `likelihoodPotential`. -/
@[fun_prop]
theorem measurable_likelihoodPotential
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ) :
    Measurable (likelihoodPotential A b α) :=
  (continuous_likelihoodPotential A b α).measurable

/-- Adding the prior quadratic energy `(1 / 2) * (θ.ofLp ⬝ᵥ (M_θ *ᵥ θ.ofLp))` to
`likelihoodPotential` recovers `negLogPosterior`. -/
theorem likelihoodPotential_add_priorQuad_eq_negLogPosterior
    (M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    likelihoodPotential A b α θ + (1 / 2) * (θ.ofLp ⬝ᵥ (M_θ *ᵥ θ.ofLp)) =
      negLogPosterior M_θ A b α θ.ofLp := by
  simp only [likelihoodPotential_apply, negLogPosterior_apply, dotProduct, Pi.sub_apply]
  congr 2
  refine Finset.sum_congr rfl fun li _ ↦ ?_
  ring

private theorem inner_toEuclideanLin_eq_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    ⟪u, B.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (B.toEuclideanLin v).ofLp i = (B *ᵥ v.ofLp) i := rfl
  rw [hv, mul_comm]

/-- **Measure-theoretic linear-Gaussian Bayesian posterior theorem**: for positive definite prior
precision `M_θ` and noise variance scale `0 < α`, the Gibbs posterior of the centered Gaussian
prior `multivariateGaussian 0 M_θ⁻¹` with respect to `likelihoodPotential A b α` equals the
multivariate Gaussian law with mean `posteriorMean M_θ A b α` and covariance
`posteriorCovariance M_θ A α`. -/
theorem gibbsPosterior_prior_eq_multivariateGaussian [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) :
    ProbabilityTheory.gibbsPosterior
        (ProbabilityTheory.multivariateGaussian 0 M_θ⁻¹)
        (likelihoodPotential A b α) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (posteriorMean M_θ A b α))
        (posteriorCovariance M_θ A α) := by
  set μ₀ := ProbabilityTheory.multivariateGaussian
    (0 : EuclideanSpace ℝ (ParamIdx ιm ιn)) M_θ⁻¹
  set Φ := likelihoodPotential A b α
  set θbar := posteriorMean M_θ A b α
  set mPost : EuclideanSpace ℝ (ParamIdx ιm ιn) := WithLp.toLp 2 θbar
  set covPost := posteriorCovariance M_θ A α
  have hMθInv : M_θ⁻¹.PosDef := hMθ.inv
  have hCovPost : covPost.PosDef := posteriorCovariance_posDef hMθ hα A
  have hInvPrior : (M_θ⁻¹)⁻¹ = M_θ :=
    Matrix.nonsing_inv_nonsing_inv _ hMθ.det_pos.ne'.isUnit
  have hInvPost : covPost⁻¹ = posteriorPrecision M_θ A α :=
    inv_posteriorCovariance hMθ hα A
  have hMeasΦ : Measurable Φ := measurable_likelihoodPotential A b α
  have hInt : Integrable (fun x ↦ Real.exp (-Φ x)) μ₀ := by
    have hW := ProbabilityTheory.integrable_weightedGibbsLikelihood
      (ψ₀ := μ₀) (A := fun _ ↦ (1 : ℝ)) (Φ := Φ) (c := 0)
      (integrable_const (1 : ℝ)) hMeasΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall (likelihoodPotential_nonneg A b hα))
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using hW
  have hZpos : 0 < ProbabilityTheory.gibbsPartition μ₀ Φ :=
    ProbabilityTheory.gibbsPartition_pos hInt
  have hProbGibbs : IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior μ₀ Φ) :=
    ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hInt
  have hμ₀ : μ₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M_θ⁻¹) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hMθInv 0
  have hμPost : ProbabilityTheory.multivariateGaussian mPost covPost =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF mPost covPost) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hCovPost mPost
  set c₀ : ℝ := (2 * π) ^ (-(Fintype.card (ParamIdx ιm ιn) : ℝ) / 2) *
    (M_θ⁻¹).det ^ (-(1 : ℝ) / 2)
  set c₁ : ℝ := (2 * π) ^ (-(Fintype.card (ParamIdx ιm ιn) : ℝ) / 2) *
    covPost.det ^ (-(1 : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by
    have := hMθInv.det_pos
    positivity
  have hc₁_pos : 0 < c₁ := by
    have := hCovPost.det_pos
    positivity
  set C : ℝ := (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ *
    (c₀ / c₁ * Real.exp (-negLogPosterior M_θ A b α θbar))
  have hC_pos : 0 < C := by positivity
  have hPointwise : ∀ x : EuclideanSpace ℝ (ParamIdx ιm ιn),
      TauCeti.Probability.multivariateGaussianPDFReal 0 M_θ⁻¹ x *
        ProbabilityTheory.gibbsDensity μ₀ Φ x =
      C * TauCeti.Probability.multivariateGaussianPDFReal mPost covPost x := by
    intro x
    have hp₀ := congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M_θ⁻¹) x
    have hp₁ := congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def mPost covPost) x
    rw [hp₀, hp₁, ProbabilityTheory.gibbsDensity_apply, sub_zero, hInvPrior, hInvPost,
      inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    have hxm : (x - mPost).ofLp = x.ofLp - θbar := rfl
    rw [hxm]
    have hExpEq : -(x.ofLp ⬝ᵥ (M_θ *ᵥ x.ofLp)) / 2 + -Φ x =
        -negLogPosterior M_θ A b α θbar +
          -((x.ofLp - θbar) ⬝ᵥ (posteriorPrecision M_θ A α *ᵥ (x.ofLp - θbar))) / 2 := by
      have h1 := likelihoodPotential_add_priorQuad_eq_negLogPosterior M_θ A b α x
      have h2 := negLogPosterior_sub_min_eq hMθ hα A b x.ofLp
      dsimp only [Φ, θbar] at h1 h2 ⊢
      linarith
    calc
      c₀ * Real.exp (-(x.ofLp ⬝ᵥ (M_θ *ᵥ x.ofLp)) / 2) *
          ((ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ x))
          = (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * c₀ *
              (Real.exp (-(x.ofLp ⬝ᵥ (M_θ *ᵥ x.ofLp)) / 2) * Real.exp (-Φ x)) := by ring
      _ = (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * c₀ *
            Real.exp (-(x.ofLp ⬝ᵥ (M_θ *ᵥ x.ofLp)) / 2 + -Φ x) := by
            rw [← Real.exp_add]
      _ = (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * c₀ *
            (Real.exp (-negLogPosterior M_θ A b α θbar) *
              Real.exp (-((x.ofLp - θbar) ⬝ᵥ
                (posteriorPrecision M_θ A α *ᵥ (x.ofLp - θbar))) / 2)) := by
            rw [hExpEq, Real.exp_add]
      _ = C * (c₁ * Real.exp (-((x.ofLp - θbar) ⬝ᵥ
            (posteriorPrecision M_θ A α *ᵥ (x.ofLp - θbar))) / 2)) := by
            dsimp only [C]
            field_simp [hc₁_pos.ne']
  have hGibbsDensityEq : ProbabilityTheory.gibbsPosterior μ₀ Φ =
      volume.withDensity (fun x ↦ ENNReal.ofReal C *
        TauCeti.Probability.multivariateGaussianPDF mPost covPost x) := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def,
      ← ProbabilityTheory.gibbsDensity_def]
    conv_lhs => enter [1]; rw [hμ₀]
    rw [← MeasureTheory.withDensity_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 M_θ⁻¹)
      ((ProbabilityTheory.measurable_gibbsDensity μ₀ hMeasΦ).ennreal_ofReal)]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpdf0 := congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M_θ⁻¹) x
    have hpdf1 := congrFun (TauCeti.Probability.multivariateGaussianPDF_def mPost covPost) x
    dsimp only [Pi.mul_apply]
    rw [hpdf0, hpdf1]
    have hnn0 := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M_θ⁻¹ x
    rw [← ENNReal.ofReal_mul hnn0, hPointwise x, ENNReal.ofReal_mul hC_pos.le]
  have hC_one : ENNReal.ofReal C = 1 := by
    have hUniv1 : ProbabilityTheory.gibbsPosterior μ₀ Φ Set.univ = 1 := measure_univ
    have hUniv2 : ProbabilityTheory.multivariateGaussian mPost covPost Set.univ = 1 := measure_univ
    rw [hGibbsDensityEq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF mPost covPost)]
      at hUniv1
    rw [hμPost, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hUniv2
    rw [hUniv2, mul_one] at hUniv1
    exact hUniv1
  rw [hGibbsDensityEq, hμPost]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [hC_one]

/-- Coordinate expectation of the Bayesian posterior measure equals `posteriorMean`. -/
theorem integral_gibbsPosterior_prior_apply [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) (p : ParamIdx ιm ιn) :
    (∫ θ, θ p ∂ProbabilityTheory.gibbsPosterior
      (ProbabilityTheory.multivariateGaussian 0 M_θ⁻¹)
      (likelihoodPotential A b α)) = posteriorMean M_θ A b α p := by
  rw [gibbsPosterior_prior_eq_multivariateGaussian hMθ hα A b,
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Covariance matrix of the Bayesian posterior measure equals `posteriorCovariance`. -/
theorem covMatrix_gibbsPosterior_prior [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ) :
    TauCeti.covMatrix (ProbabilityTheory.gibbsPosterior
      (ProbabilityTheory.multivariateGaussian 0 M_θ⁻¹)
      (likelihoodPotential A b α)) = posteriorCovariance M_θ A α := by
  rw [gibbsPosterior_prior_eq_multivariateGaussian hMθ hα A b,
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (posteriorCovariance_posDef hMθ hα A).posSemidef]

end BayesianPosteriorLaw

end Papers.arxiv_2210_09044
