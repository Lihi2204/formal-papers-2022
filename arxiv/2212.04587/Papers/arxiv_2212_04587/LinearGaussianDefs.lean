module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v3), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Linear-Gaussian MUD and Bayesian MAP Definitions (`arXiv:2212.04587`)

Core definitions, definitional unfolding lemmas, and measurability/continuity API for Section
4.1, Section 4.3, and
Appendix A of Michael Pilosov, Carlos del-Castillo-Negrete,
Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with Maximal Updated Densities*
(`arXiv:2212.04587`, `main.tex`). All results in this module rely
only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04587.qoiAffine`: affine quantity-of-interest map `Q(λ) = A λ + b`.
* `Papers.arxiv_2212_04587.predCov`: predicted covariance `Σ_pred = A Σ_init Aᵀ`.
* `Papers.arxiv_2212_04587.effectiveRegularization`: effective regularization matrix
  `R = Σ_init⁻¹ - Aᵀ Σ_pred⁻¹ A`.
* `Papers.arxiv_2212_04587.updatedCov`: DCI updated covariance
  `Σ_update = Σ_init - Σ_init Aᵀ Σ_pred⁻¹ (Σ_pred - Σ_obs) Σ_pred⁻¹ A Σ_init`.
* `Papers.arxiv_2212_04587.mapCov`: Bayesian posterior (MAP) covariance
  `Σ_post = (Aᵀ Σ_obs⁻¹ A + Σ_init⁻¹)⁻¹`.
* `Papers.arxiv_2212_04587.mudPoint`: Maximal Updated Density (MUD) point
  `λ_MUD = λ₀ + Σ_init Aᵀ Σ_pred⁻¹ (y - b - A λ₀)`.
* `Papers.arxiv_2212_04587.tikhonovFunctional`: Tikhonov / Bayesian MAP quadratic functional
  `T(λ)`.
* `Papers.arxiv_2212_04587.dciFunctional`: data-consistent quadratic functional `J(λ)`.
* `Papers.arxiv_2212_04587.mapPoint`: Bayesian MAP estimate `λ_MAP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### Core Definitions and Measurability/Continuity API -/

section Definitions

private lemma continuous_mahalanobisForm {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (mahalanobisForm S) := by
  rw [show mahalanobisForm S = fun x ↦ ⟪x, S⁻¹.toEuclideanLin x⟫ from
    funext (mahalanobisForm_def S)]
  exact continuous_id.inner S⁻¹.toEuclideanLin.continuous_of_finiteDimensional

section MapAndPred

variable {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)

/-- Affine quantity-of-interest map `Q(λ) = A λ + b`. -/
def qoiAffine (b : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin m) := A.toEuclideanLin lam + b

lemma qoiAffine_def (b : EuclideanSpace ℝ (Fin m)) :
    qoiAffine A b = fun lam ↦ A.toEuclideanLin lam + b := by rfl

@[simp, grind =] lemma qoiAffine_apply (b : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin p)) : qoiAffine A b lam = A.toEuclideanLin lam + b := by rfl

@[fun_prop] lemma continuous_qoiAffine (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (qoiAffine A b) :=
  A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const

@[fun_prop] lemma measurable_qoiAffine (b : EuclideanSpace ℝ (Fin m)) :
    Measurable (qoiAffine A b) := (continuous_qoiAffine A b).measurable

/-- Predicted covariance matrix `Σ_pred = A Σ_init Aᵀ`. -/
def predCov (S_init : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin m) (Fin m) ℝ := A * S_init * Aᵀ

lemma predCov_def (S_init : Matrix (Fin p) (Fin p) ℝ) : predCov A S_init = A * S_init * Aᵀ := by rfl

@[simp, grind =] lemma predCov_apply (S_init : Matrix (Fin p) (Fin p) ℝ) (i j : Fin m) :
    predCov A S_init i j = (A * S_init * Aᵀ) i j := by rfl

@[fun_prop] lemma continuous_predCov : Continuous (predCov A) := by
  refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
  simp only [predCov_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop

@[fun_prop] lemma measurable_predCov : Measurable (predCov A) := (continuous_predCov A).measurable

/-- Effective regularization matrix `R = Σ_init⁻¹ - Aᵀ Σ_pred⁻¹ A`. -/
def effectiveRegularization (S_init : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  S_init⁻¹ - Aᵀ * (predCov A S_init)⁻¹ * A

lemma effectiveRegularization_def (S_init : Matrix (Fin p) (Fin p) ℝ) :
    effectiveRegularization A S_init = S_init⁻¹ - Aᵀ * (predCov A S_init)⁻¹ * A := by rfl

@[simp, grind =] lemma effectiveRegularization_apply (S_init : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    effectiveRegularization A S_init i j = (S_init⁻¹ - Aᵀ * (predCov A S_init)⁻¹ * A) i j := by rfl

@[fun_prop] lemma measurable_effectiveRegularization : Measurable (effectiveRegularization A) := by
  rw [show effectiveRegularization A = fun S ↦ S⁻¹ - Aᵀ * (predCov A S)⁻¹ * A from rfl,
    Matrix.measurable_iff]
  exact fun _ _ ↦ measurable_inv.eval_matrix.sub (TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk
      (measurable_inv.comp (measurable_predCov A)))).prodMk measurable_const)).eval_matrix

/-- Updated covariance matrix
`Σ_update = Σ_init - Σ_init Aᵀ Σ_pred⁻¹ (Σ_pred - Σ_obs) Σ_pred⁻¹ A Σ_init`. -/
def updatedCov (S_init : Matrix (Fin p) (Fin p) ℝ) (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  S_init - S_init * Aᵀ * (predCov A S_init)⁻¹ * (predCov A S_init - S_obs) *
    (predCov A S_init)⁻¹ * A * S_init

lemma updatedCov_def (S_init : Matrix (Fin p) (Fin p) ℝ) (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    updatedCov A S_init S_obs = S_init - S_init * Aᵀ * (predCov A S_init)⁻¹ *
      (predCov A S_init - S_obs) * (predCov A S_init)⁻¹ * A * S_init := by rfl

@[simp, grind =] lemma updatedCov_apply (S_init : Matrix (Fin p) (Fin p) ℝ)
    (S_obs : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) :
    updatedCov A S_init S_obs i j = (S_init - S_init * Aᵀ * (predCov A S_init)⁻¹ *
      (predCov A S_init - S_obs) * (predCov A S_init)⁻¹ * A * S_init) i j := by rfl

@[fun_prop] lemma continuous_updatedCov (S_init : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (updatedCov A S_init) := by
  refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
  simp only [updatedCov_apply, Matrix.sub_apply, Matrix.mul_apply]; fun_prop

@[fun_prop] lemma measurable_updatedCov (S_init : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (updatedCov A S_init) := (continuous_updatedCov A S_init).measurable

/-- Bayesian posterior (MAP) covariance `Σ_post = (Aᵀ Σ_obs⁻¹ A + Σ_init⁻¹)⁻¹`. -/
def mapCov (S_init : Matrix (Fin p) (Fin p) ℝ) (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := (Aᵀ * S_obs⁻¹ * A + S_init⁻¹)⁻¹

lemma mapCov_def (S_init : Matrix (Fin p) (Fin p) ℝ) (S_obs : Matrix (Fin m) (Fin m) ℝ) :
    mapCov A S_init S_obs = (Aᵀ * S_obs⁻¹ * A + S_init⁻¹)⁻¹ := by rfl

@[simp, grind =] lemma mapCov_apply (S_init : Matrix (Fin p) (Fin p) ℝ)
    (S_obs : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) :
    mapCov A S_init S_obs i j = (Aᵀ * S_obs⁻¹ * A + S_init⁻¹)⁻¹ i j := by rfl

@[fun_prop] lemma measurable_mapCov (S_init : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (mapCov A S_init) := by
  rw [show mapCov A S_init = fun S ↦ (Aᵀ * S⁻¹ * A + S_init⁻¹)⁻¹ from rfl]
  refine measurable_inv.comp ?_; rw [Matrix.measurable_iff]
  exact fun _ _ ↦ (TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
    (measurable_const.prodMk measurable_inv)).prodMk measurable_const)).eval_matrix.add
    measurable_const

end MapAndPred

section FunctionalsAndPoints

variable {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (lam₀ : EuclideanSpace ℝ (Fin p)) (S_init : Matrix (Fin p) (Fin p) ℝ)

/-- Maximal Updated Density (MUD) point `λ_MUD = λ₀ + Σ_init Aᵀ Σ_pred⁻¹ (y - b - A λ₀)`. -/
def mudPoint (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  lam₀ + (S_init * Aᵀ * (predCov A S_init)⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀)

lemma mudPoint_def : mudPoint A b lam₀ S_init = fun y ↦ lam₀ +
    (S_init * Aᵀ * (predCov A S_init)⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀) := by rfl

@[simp, grind =] lemma mudPoint_apply (y : EuclideanSpace ℝ (Fin m)) :
    mudPoint A b lam₀ S_init y = lam₀ +
      (S_init * Aᵀ * (predCov A S_init)⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀) := by rfl

@[fun_prop] lemma continuous_mudPoint : Continuous (mudPoint A b lam₀ S_init) :=
  continuous_const.add (((S_init * Aᵀ * (predCov A S_init)⁻¹).toEuclideanLin
    |>.continuous_of_finiteDimensional).comp
    ((continuous_id.sub continuous_const).sub continuous_const))

@[fun_prop] lemma measurable_mudPoint : Measurable (mudPoint A b lam₀ S_init) :=
  (continuous_mudPoint A b lam₀ S_init).measurable

variable (y : EuclideanSpace ℝ (Fin m)) (S_obs : Matrix (Fin m) (Fin m) ℝ)

/-- Tikhonov / Bayesian MAP quadratic functional
`T(λ) = ‖Q(λ) - y‖_{Σ_obs⁻¹}² + ‖λ - λ₀‖_{Σ_init⁻¹}²`. -/
def tikhonovFunctional (lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  mahalanobisForm S_obs (qoiAffine A b lam - y) + mahalanobisForm S_init (lam - lam₀)

lemma tikhonovFunctional_def : tikhonovFunctional A b lam₀ S_init y S_obs = fun lam ↦
    mahalanobisForm S_obs (qoiAffine A b lam - y) + mahalanobisForm S_init (lam - lam₀) := by rfl

@[simp, grind =] lemma tikhonovFunctional_apply (lam : EuclideanSpace ℝ (Fin p)) :
    tikhonovFunctional A b lam₀ S_init y S_obs lam =
      mahalanobisForm S_obs (qoiAffine A b lam - y) + mahalanobisForm S_init (lam - lam₀) := by rfl

@[fun_prop] lemma continuous_tikhonovFunctional :
    Continuous (tikhonovFunctional A b lam₀ S_init y S_obs) :=
  ((continuous_mahalanobisForm S_obs).comp ((continuous_qoiAffine A b).sub continuous_const)).add
    ((continuous_mahalanobisForm S_init).comp (continuous_id.sub continuous_const))

@[fun_prop] lemma measurable_tikhonovFunctional :
    Measurable (tikhonovFunctional A b lam₀ S_init y S_obs) :=
  (continuous_tikhonovFunctional A b lam₀ S_init y S_obs).measurable

/-- Data-consistent quadratic functional
`J(λ) = T(λ) - ‖Q(λ) - Q(λ₀)‖_{Σ_pred⁻¹}²`. -/
def dciFunctional (lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  tikhonovFunctional A b lam₀ S_init y S_obs lam -
    mahalanobisForm (predCov A S_init) (qoiAffine A b lam - qoiAffine A b lam₀)

lemma dciFunctional_def : dciFunctional A b lam₀ S_init y S_obs = fun lam ↦
    tikhonovFunctional A b lam₀ S_init y S_obs lam -
      mahalanobisForm (predCov A S_init) (qoiAffine A b lam - qoiAffine A b lam₀) := by rfl

@[simp, grind =] lemma dciFunctional_apply (lam : EuclideanSpace ℝ (Fin p)) :
    dciFunctional A b lam₀ S_init y S_obs lam = tikhonovFunctional A b lam₀ S_init y S_obs lam -
      mahalanobisForm (predCov A S_init) (qoiAffine A b lam - qoiAffine A b lam₀) := by rfl

@[fun_prop] lemma continuous_dciFunctional : Continuous (dciFunctional A b lam₀ S_init y S_obs) :=
  (continuous_tikhonovFunctional A b lam₀ S_init y S_obs).sub ((continuous_mahalanobisForm
    (predCov A S_init)).comp ((continuous_qoiAffine A b).sub continuous_const))

@[fun_prop] lemma measurable_dciFunctional : Measurable (dciFunctional A b lam₀ S_init y S_obs) :=
  (continuous_dciFunctional A b lam₀ S_init y S_obs).measurable

/-- Bayesian MAP estimate `λ_MAP = λ₀ + Σ_post Aᵀ Σ_obs⁻¹ (y - b - A λ₀)`. -/
def mapPoint : EuclideanSpace ℝ (Fin p) :=
  lam₀ + (mapCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀)

lemma mapPoint_def : mapPoint A b lam₀ S_init = fun y S_obs ↦ lam₀ +
    (mapCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀) := by rfl

@[simp, grind =] lemma mapPoint_apply : mapPoint A b lam₀ S_init y S_obs = lam₀ +
    (mapCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin (y - b - A.toEuclideanLin lam₀) := by rfl

@[fun_prop] lemma continuous_mapPoint : Continuous (fun y' ↦ mapPoint A b lam₀ S_init y' S_obs) :=
  continuous_const.add (((mapCov A S_init S_obs * Aᵀ * S_obs⁻¹).toEuclideanLin
    |>.continuous_of_finiteDimensional).comp
    ((continuous_id.sub continuous_const).sub continuous_const))

@[fun_prop] lemma measurable_mapPoint : Measurable (fun y' ↦ mapPoint A b lam₀ S_init y' S_obs) :=
  (continuous_mapPoint A b lam₀ S_init S_obs).measurable

end FunctionalsAndPoints

end Definitions

end Papers.arxiv_2212_04587

end

end
