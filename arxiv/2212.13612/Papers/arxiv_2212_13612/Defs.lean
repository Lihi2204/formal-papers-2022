module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompoundSymmetric
public import PaperLib.Probability.Distributions.ConvolvedGamma
public import PaperLib.Probability.Distributions.KummerBeta
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Core Definitions for Conjugate Bayesian Analysis of Compound-Symmetric Gaussian Models

Defines the compound-symmetric positive-definite cone $\mathcal{C}_d$, the compound-symmetric
rectangle $\mathcal{R}_d$, the linear cone isomorphism $\mathbf{C}_d : \mathbb{R}_{>0}^2 \to
\mathcal{C}_d$, compound-symmetric precision and variance-covariance matrices, sample scatter
statistics, compound-symmetric Gaussian likelihoods, normalizing constants, and prior measures
from `arXiv:2212.13612v1` (Sections 1, 2, 3.2, 4, and Appendix B).

## Main declarations

* **Cones and linear maps**: `csCone`, `csRectangle`, `csConeToRect`, `csRectToCone`,
  `csLinTransMat`, `csLinTransInvMat`, `csLinTrans`, `csLinTransInv`.
* **Compound-symmetric matrices and parameterizations**: `csMatrix`, `csHalfPrecToCov`,
  `csCovToHalfPrec`.
* **Sample statistics, likelihoods, and priors**: `sampleScatter`, `sampleMean`,
  `centeredScatter`, `onesDotMulVecOne`, `csPrecLikelihood`, `csCovLikelihood`,
  `csPriorNormConst`, `csPrecPriorPDFReal`, `csPrecPriorMeasure`, `csGammaLinearPriorMeasure`,
  `csInvGammaLinearPriorMeasure`, `csCovPriorMeasure`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 1, Section 2: `csCone`, `csLinTransMat`, `csLinTransInvMat`, `csLinTrans`,
    `csLinTransInv`, `csPrecLikelihood`, `csCovLikelihood`, `csGammaLinearPriorMeasure`,
    `csInvGammaLinearPriorMeasure`.
  * Section 3.2: `csPriorNormConst`, `csPrecPriorPDFReal`,
    `csPrecPriorMeasure`.
  * Section 4: `sampleMean`, `centeredScatter`, `csCovPriorMeasure`.
  * Appendix B: `csRectangle`, `csConeToRect`, `csRectToCone`, `csMatrix`.

## Formalization Notes

None in the definitions collected here.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2212_13612

/-! ### 1. Compound-Symmetric Cones and Linear Cone Isomorphism -/

section ConesAndMaps

/-- The $d$-th compound-symmetric positive-definite cone $\mathcal{C}_d \subset \mathbb{R}^2$,
consisting of pairs $(x, y)$ with $x > 0$ and $-x / (d - 1) < y < x$. -/
def csCone (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ -p.1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < p.1}

/-- Definitional unfolding of `csCone`. -/
theorem csCone_def (d : ℕ) :
    csCone d = {p : ℝ × ℝ | 0 < p.1 ∧ -p.1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < p.1} := by rfl

/-- Membership characterization for `csCone`. -/
@[simp, grind =]
theorem mem_csCone_iff (d : ℕ) (p : ℝ × ℝ) :
    p ∈ csCone d ↔ 0 < p.1 ∧ -p.1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < p.1 := by rfl

/-- For `2 ≤ d`, `(x, y) ∈ csCone d` if and only if `0 < x - y` and `0 < x + (d - 1) * y`. -/
theorem mem_csCone_iff_sub_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ × ℝ) :
    p ∈ csCone d ↔ 0 < p.1 - p.2 ∧ 0 < p.1 + ((d : ℝ) - 1) * p.2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  simp only [mem_csCone_iff]
  constructor
  · rintro ⟨hx, hlow, hhigh⟩
    refine ⟨sub_pos.mpr hhigh, ?_⟩
    have h1 : -p.1 < p.2 * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).mp hlow
    linarith
  · rintro ⟨h1, h2⟩
    have hhigh : p.2 < p.1 := sub_pos.mp h1
    have hlow : -p.1 / ((d : ℝ) - 1) < p.2 := (div_lt_iff₀ hd1).mpr (by linarith)
    have hx : 0 < p.1 := by nlinarith
    exact ⟨hx, hlow, hhigh⟩

/-- The $d$-th compound-symmetric rectangle $\mathcal{R}_d \subset \mathbb{R}^2$, consisting of
pairs $(x, y)$ with $x > 0$ and $-1 / (d - 1) < y < 1$. -/
def csRectangle (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ -1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < 1}

/-- Definitional unfolding of `csRectangle`. -/
theorem csRectangle_def (d : ℕ) :
    csRectangle d = {p : ℝ × ℝ | 0 < p.1 ∧ -1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < 1} := by rfl

/-- Membership characterization for `csRectangle`. -/
@[simp, grind =]
theorem mem_csRectangle_iff (d : ℕ) (p : ℝ × ℝ) :
    p ∈ csRectangle d ↔ 0 < p.1 ∧ -1 / ((d : ℝ) - 1) < p.2 ∧ p.2 < 1 := by rfl

/-- Projection map $(x, y) \mapsto (x, y / x)$ from $\mathcal{C}_d$ to $\mathcal{R}_d$. -/
def csConeToRect (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 / p.1)

/-- Definitional unfolding of `csConeToRect`. -/
theorem csConeToRect_def : csConeToRect = fun p : ℝ × ℝ ↦ (p.1, p.2 / p.1) := by rfl

/-- Evaluation of `csConeToRect`. -/
@[simp, grind =]
theorem csConeToRect_apply (p : ℝ × ℝ) : csConeToRect p = (p.1, p.2 / p.1) := by rfl

/-- Inverse map $(x, y) \mapsto (x, x y)$ from $\mathcal{R}_d$ to $\mathcal{C}_d$. -/
def csRectToCone (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.1 * p.2)

/-- Definitional unfolding of `csRectToCone`. -/
theorem csRectToCone_def : csRectToCone = fun p : ℝ × ℝ ↦ (p.1, p.1 * p.2) := by rfl

/-- Evaluation of `csRectToCone`. -/
@[simp, grind =]
theorem csRectToCone_apply (p : ℝ × ℝ) : csRectToCone p = (p.1, p.1 * p.2) := by rfl

/-- The $2 \times 2$ transformation matrix $\mathbf{C}_d$ mapping $\mathbb{R}_{>0}^2$ onto
$\mathcal{C}_d$. -/
def csLinTransMat (d : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else -1 / ((d : ℝ) - 1)

/-- Definitional unfolding of `csLinTransMat`. -/
theorem csLinTransMat_def (d : ℕ) :
    csLinTransMat d =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then 1 else if j = 0 then 1 else -1 / ((d : ℝ) - 1) := by rfl

/-- Entry evaluation of `csLinTransMat`. -/
@[simp, grind =]
theorem csLinTransMat_apply (d : ℕ) (i j : Fin 2) :
    csLinTransMat d i j =
      if i = 0 then 1 else if j = 0 then 1 else -1 / ((d : ℝ) - 1) := by rfl

/-- The inverse $2 \times 2$ matrix $\mathbf{C}_d^{-1}$ mapping $\mathcal{C}_d$ onto
$\mathbb{R}_{>0}^2$. -/
def csLinTransInvMat (d : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / (d : ℝ) else ((d : ℝ) - 1) / (d : ℝ))
    else (if j = 0 then ((d : ℝ) - 1) / (d : ℝ) else -(((d : ℝ) - 1) / (d : ℝ)))

/-- Definitional unfolding of `csLinTransInvMat`. -/
theorem csLinTransInvMat_def (d : ℕ) :
    csLinTransInvMat d = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 / (d : ℝ) else ((d : ℝ) - 1) / (d : ℝ))
      else (if j = 0 then ((d : ℝ) - 1) / (d : ℝ) else -(((d : ℝ) - 1) / (d : ℝ))) := by rfl

/-- Entry evaluation of `csLinTransInvMat`. -/
@[simp, grind =]
theorem csLinTransInvMat_apply (d : ℕ) (i j : Fin 2) :
    csLinTransInvMat d i j =
      if i = 0 then (if j = 0 then 1 / (d : ℝ) else ((d : ℝ) - 1) / (d : ℝ))
      else (if j = 0 then ((d : ℝ) - 1) / (d : ℝ) else -(((d : ℝ) - 1) / (d : ℝ))) := by rfl

/-- Linear map $(y_1, y_2) \mapsto (y_1 + y_2, y_1 - y_2 / (d - 1))$ induced by $\mathbf{C}_d$. -/
def csLinTrans (d : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 + y.2, y.1 - y.2 / ((d : ℝ) - 1))

/-- Definitional unfolding of `csLinTrans`. -/
theorem csLinTrans_def (d : ℕ) :
    csLinTrans d = fun y : ℝ × ℝ ↦ (y.1 + y.2, y.1 - y.2 / ((d : ℝ) - 1)) := by rfl

/-- Evaluation of `csLinTrans`. -/
@[simp, grind =]
theorem csLinTrans_apply (d : ℕ) (y : ℝ × ℝ) :
    csLinTrans d y = (y.1 + y.2, y.1 - y.2 / ((d : ℝ) - 1)) := by rfl

/-- Inverse linear map $(\eta_1, \eta_2) \mapsto
((\eta_1 + (d - 1)\eta_2)/d, ((d - 1)/d)(\eta_1 - \eta_2))$ induced by $\mathbf{C}_d^{-1}$. -/
def csLinTransInv (d : ℕ) (η : ℝ × ℝ) : ℝ × ℝ :=
  ((η.1 + ((d : ℝ) - 1) * η.2) / (d : ℝ), (((d : ℝ) - 1) / (d : ℝ)) * (η.1 - η.2))

/-- Definitional unfolding of `csLinTransInv`. -/
theorem csLinTransInv_def (d : ℕ) :
    csLinTransInv d = fun η : ℝ × ℝ ↦
      ((η.1 + ((d : ℝ) - 1) * η.2) / (d : ℝ), (((d : ℝ) - 1) / (d : ℝ)) * (η.1 - η.2)) := by rfl

/-- Evaluation of `csLinTransInv`. -/
@[simp, grind =]
theorem csLinTransInv_apply (d : ℕ) (η : ℝ × ℝ) :
    csLinTransInv d η =
      ((η.1 + ((d : ℝ) - 1) * η.2) / (d : ℝ), (((d : ℝ) - 1) / (d : ℝ)) * (η.1 - η.2)) := by rfl

end ConesAndMaps

/-! ### 2. Compound-Symmetric Matrices and Half-Precision/Covariance Maps -/

section MatricesAndParams

/-- The $d \times d$ real compound-symmetric matrix $(\eta_1 - \eta_2)\mathbf{I}_d +
\eta_2 \mathbf{1}_d \mathbf{1}_d^\top$. -/
def csMatrix (d : ℕ) (η₁ η₂ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.compoundSymmetric η₁ η₂

/-- Definitional unfolding of `csMatrix`. -/
theorem csMatrix_def (d : ℕ) (η₁ η₂ : ℝ) :
    csMatrix d η₁ η₂ = Matrix.compoundSymmetric η₁ η₂ := by rfl

/-- Entry evaluation of `csMatrix`. -/
@[simp, grind =]
theorem csMatrix_apply (d : ℕ) (η₁ η₂ : ℝ) (i j : Fin d) :
    csMatrix d η₁ η₂ i j = if i = j then η₁ else η₂ :=
  Matrix.compoundSymmetric_apply η₁ η₂ i j

/-- Algebraic expansion `csMatrix d η₁ η₂ = (η₁ - η₂) • 1 + η₂ • Matrix.of (fun _ _ ↦ 1)`. -/
theorem csMatrix_eq_sub_add_allOnes (d : ℕ) (η₁ η₂ : ℝ) :
    csMatrix d η₁ η₂ =
      (η₁ - η₂) • (1 : Matrix (Fin d) (Fin d) ℝ) + η₂ • Matrix.of fun _ _ ↦ (1 : ℝ) :=
  Matrix.compoundSymmetric_def η₁ η₂

/-- Parameter map sending half-precision entries $(\eta_1, \eta_2)$ to the entries
$(\sigma_1, \sigma_2)$ of $\boldsymbol\Sigma = \frac{1}{2}\boldsymbol{\mathcal{H}}^{-1}$. -/
def csHalfPrecToCov (d : ℕ) (η₁ η₂ : ℝ) : ℝ × ℝ :=
  ((η₁ + ((d : ℝ) - 2) * η₂) / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)),
   -η₂ / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)))

/-- Definitional unfolding of `csHalfPrecToCov`. -/
theorem csHalfPrecToCov_def (d : ℕ) (η₁ η₂ : ℝ) :
    csHalfPrecToCov d η₁ η₂ =
      ((η₁ + ((d : ℝ) - 2) * η₂) / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)),
       -η₂ / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂))) := by rfl

/-- Evaluation of `csHalfPrecToCov`. -/
@[simp, grind =]
theorem csHalfPrecToCov_apply (d : ℕ) (η₁ η₂ : ℝ) :
    csHalfPrecToCov d η₁ η₂ =
      ((η₁ + ((d : ℝ) - 2) * η₂) / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)),
       -η₂ / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂))) := by rfl

/-- Parameter map sending variance-covariance entries $(\sigma_1, \sigma_2)$ to the entries
$(\eta_1, \eta_2)$ of $\boldsymbol{\mathcal{H}} = \frac{1}{2}\boldsymbol\Sigma^{-1}$. -/
def csCovToHalfPrec (d : ℕ) (σ₁ σ₂ : ℝ) : ℝ × ℝ :=
  ((σ₁ + ((d : ℝ) - 2) * σ₂) / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)),
   -σ₂ / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)))

/-- Definitional unfolding of `csCovToHalfPrec`. -/
theorem csCovToHalfPrec_def (d : ℕ) (σ₁ σ₂ : ℝ) :
    csCovToHalfPrec d σ₁ σ₂ =
      ((σ₁ + ((d : ℝ) - 2) * σ₂) / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)),
       -σ₂ / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂))) := by rfl

/-- Evaluation of `csCovToHalfPrec`. -/
@[simp, grind =]
theorem csCovToHalfPrec_apply (d : ℕ) (σ₁ σ₂ : ℝ) :
    csCovToHalfPrec d σ₁ σ₂ =
      ((σ₁ + ((d : ℝ) - 2) * σ₂) / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)),
       -σ₂ / (2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂))) := by rfl

end MatricesAndParams

/-! ### 3. Sample Scatter Statistics, Likelihoods, and Prior Measures -/

section LikelihoodsAndPriors

/-- Uncentered sample scatter matrix
$\mathbf{s}_n = \sum_{i=1}^n \mathbf{x}_i \mathbf{x}_i^\top$. -/
def sampleScatter {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

/-- Definitional unfolding of `sampleScatter`. -/
theorem sampleScatter_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleScatter x = ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp := by
  rfl

/-- Entry evaluation of `sampleScatter`. -/
@[simp, grind =]
theorem sampleScatter_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    sampleScatter x j k = ∑ i : Fin n, x i j * x i k := by
  simp [sampleScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Sample mean $\overline{\mathbf{x}} = \frac{1}{n} \sum_{i=1}^n \mathbf{x}_i$. -/
def sampleMean {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, x i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean x = (1 / (n : ℝ)) • ∑ i : Fin n, x i := by rfl

/-- Coordinate evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    sampleMean x j = (1 / (n : ℝ)) * ∑ i : Fin n, x i j := by
  simp [sampleMean]

/-- Centered sample scatter matrix
$\mathbf{s}_n = \sum_{i=1}^n (\mathbf{x}_i - \overline{\mathbf{x}})
(\mathbf{x}_i - \overline{\mathbf{x}})^\top$. -/
def centeredScatter {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, Matrix.vecMulVec (x i - sampleMean x).ofLp (x i - sampleMean x).ofLp

/-- Definitional unfolding of `centeredScatter`. -/
theorem centeredScatter_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    centeredScatter x =
      ∑ i : Fin n, Matrix.vecMulVec (x i - sampleMean x).ofLp (x i - sampleMean x).ofLp := by rfl

/-- Entry evaluation of `centeredScatter`. -/
@[simp, grind =]
theorem centeredScatter_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    centeredScatter x j k = ∑ i : Fin n, (x i j - sampleMean x j) * (x i k - sampleMean x k) := by
  simp [centeredScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Quadratic form $\mathbf{1}_d^\top \mathbf{A} \mathbf{1}_d = \sum_{i, j} A_{ij}$. -/
def onesDotMulVecOne {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j

/-- Definitional unfolding of `onesDotMulVecOne`. -/
theorem onesDotMulVecOne_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    onesDotMulVecOne A = ∑ i : Fin d, ∑ j : Fin d, A i j := by rfl

/-- Evaluation of `onesDotMulVecOne`. -/
@[simp, grind =]
theorem onesDotMulVecOne_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    onesDotMulVecOne A = ∑ i : Fin d, ∑ j : Fin d, A i j := by rfl

/-- Zero-mean compound-symmetric Gaussian likelihood $L(\eta_1, \eta_2)$ parameterized by the
half-precision entries $(\eta_1, \eta_2)$. -/
def csPrecLikelihood (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (η₁ η₂ : ℝ) : ℝ :=
  Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
    (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
    (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
    Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace))

/-- Definitional unfolding of `csPrecLikelihood`. -/
theorem csPrecLikelihood_def (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (η₁ η₂ : ℝ) :
    csPrecLikelihood n d S η₁ η₂ =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
        Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace)) := by rfl

/-- Evaluation of `csPrecLikelihood`. -/
@[simp, grind =]
theorem csPrecLikelihood_apply (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (η₁ η₂ : ℝ) :
    csPrecLikelihood n d S η₁ η₂ =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
        (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
        Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace)) := by rfl

/-- Zero-mean compound-symmetric Gaussian likelihood $L(\sigma_1, \sigma_2)$ parameterized by the
variance-covariance entries $(\sigma_1, \sigma_2)$. -/
def csCovLikelihood (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
    (σ₁ - σ₂) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) *
    (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((n : ℝ) / 2)) *
    Real.exp (-(1 / 2 : ℝ) *
      ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (σ₁ - σ₂) +
       (onesDotMulVecOne S / (d : ℝ)) / (σ₁ + ((d : ℝ) - 1) * σ₂)))

/-- Definitional unfolding of `csCovLikelihood`. -/
theorem csCovLikelihood_def (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (σ₁ σ₂ : ℝ) :
    csCovLikelihood n d S σ₁ σ₂ =
      (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (σ₁ - σ₂) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) *
        (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((n : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (σ₁ - σ₂) +
           (onesDotMulVecOne S / (d : ℝ)) / (σ₁ + ((d : ℝ) - 1) * σ₂))) := by rfl

/-- Evaluation of `csCovLikelihood`. -/
@[simp, grind =]
theorem csCovLikelihood_apply (n d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (σ₁ σ₂ : ℝ) :
    csCovLikelihood n d S σ₁ σ₂ =
      (2 * Real.pi) ^ (-((n * d : ℕ) : ℝ) / 2) *
        (σ₁ - σ₂) ^ (-(((n * (d - 1) : ℕ) : ℝ) / 2)) *
        (σ₁ + ((d : ℝ) - 1) * σ₂) ^ (-((n : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((S.trace - onesDotMulVecOne S / (d : ℝ)) / (σ₁ - σ₂) +
           (onesDotMulVecOne S / (d : ℝ)) / (σ₁ + ((d : ℝ) - 1) * σ₂))) := by rfl

/-- Normalizing constant $Z_d(m, \beta_1, \beta_2)$ of the conjugate prior density on
$\mathcal{C}_d$. -/
def csPriorNormConst (d : ℕ) (m β₁ β₂ : ℝ) : ℝ :=
  ((β₁ + β₂) ^ ((m + 2) / 2) * (((d : ℝ) - 1) * β₁ - β₂) ^ ((m * ((d : ℝ) - 1) + 2) / 2)) /
    ((d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) *
      Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) * Real.Gamma ((m + 2) / 2))

/-- Definitional unfolding of `csPriorNormConst`. -/
theorem csPriorNormConst_def (d : ℕ) (m β₁ β₂ : ℝ) :
    csPriorNormConst d m β₁ β₂ =
      ((β₁ + β₂) ^ ((m + 2) / 2) * (((d : ℝ) - 1) * β₁ - β₂) ^ ((m * ((d : ℝ) - 1) + 2) / 2)) /
        ((d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) *
          Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) * Real.Gamma ((m + 2) / 2)) := by rfl

/-- Evaluation of `csPriorNormConst`. -/
@[simp, grind =]
theorem csPriorNormConst_apply (d : ℕ) (m β₁ β₂ : ℝ) :
    csPriorNormConst d m β₁ β₂ =
      ((β₁ + β₂) ^ ((m + 2) / 2) * (((d : ℝ) - 1) * β₁ - β₂) ^ ((m * ((d : ℝ) - 1) + 2) / 2)) /
        ((d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) *
          Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) * Real.Gamma ((m + 2) / 2)) := by rfl

/-- Real-valued density $\rho(\eta_1, \eta_2)$ of the conjugate prior on $\mathcal{C}_d$,
vanishing outside $\mathcal{C}_d$ or when parameter constraints fail. -/
def csPrecPriorPDFReal (d : ℕ) (m β₁ β₂ η₁ η₂ : ℝ) : ℝ := by
  classical
  exact if 2 ≤ d ∧ 0 < m ∧ 0 < β₁ ∧ -β₁ < β₂ ∧ β₂ < ((d : ℝ) - 1) * β₁ ∧ (η₁, η₂) ∈ csCone d then
    csPriorNormConst d m β₁ β₂ *
      (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
      (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
      Real.exp (-β₁ * η₁ - β₂ * η₂)
  else 0

/-- Definitional unfolding of `csPrecPriorPDFReal`. -/
theorem csPrecPriorPDFReal_def (d : ℕ) (m β₁ β₂ η₁ η₂ : ℝ) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ = by
      classical
      exact if 2 ≤ d ∧ 0 < m ∧ 0 < β₁ ∧ -β₁ < β₂ ∧ β₂ < ((d : ℝ) - 1) * β₁ ∧
          (η₁, η₂) ∈ csCone d then
        csPriorNormConst d m β₁ β₂ *
          (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
          Real.exp (-β₁ * η₁ - β₂ * η₂)
      else 0 := by rfl

/-- Formula for `csPrecPriorPDFReal` on the valid parameter and cone locus. -/
@[simp, grind =]
theorem csPrecPriorPDFReal_of_mem {d : ℕ} {m β₁ β₂ η₁ η₂ : ℝ}
    (hd : 2 ≤ d) (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (hη : (η₁, η₂) ∈ csCone d) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ =
      csPriorNormConst d m β₁ β₂ *
        (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
        Real.exp (-β₁ * η₁ - β₂ * η₂) := by
  classical
  simp [csPrecPriorPDFReal, hd, hm, hβ₁, hlow, hhigh, hη]

/-- Vanishing of `csPrecPriorPDFReal` outside `csCone d`. -/
@[simp, grind =]
theorem csPrecPriorPDFReal_of_not_mem_cone {d : ℕ} {m β₁ β₂ η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∉ csCone d) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ = 0 := by
  classical
  rw [csPrecPriorPDFReal, ite_eq_right]
  exact fun h ↦ hη h.2.2.2.2.2

/-- Pushforward measure of independent $\Gamma(\alpha_1, \lambda_1)$ and
$\Gamma(\alpha_2, \lambda_2)$ laws under $\mathbf{C}_d$. -/
def csGammaLinearPriorMeasure (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) : Measure (ℝ × ℝ) :=
  ((ProbabilityTheory.gammaMeasure α₁ lam₁).prod
    (ProbabilityTheory.gammaMeasure α₂ lam₂)).map (csLinTrans d)

/-- Definitional unfolding of `csGammaLinearPriorMeasure`. -/
theorem csGammaLinearPriorMeasure_def (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) :
    csGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂ =
      ((ProbabilityTheory.gammaMeasure α₁ lam₁).prod
        (ProbabilityTheory.gammaMeasure α₂ lam₂)).map (csLinTrans d) := by rfl

/-- The conjugate prior measure for compound-symmetric half-precision entries
$(\eta_1, \eta_2)$ parameterized by $(m, \beta_1, \beta_2)$. -/
def csPrecPriorMeasure (d : ℕ) (m β₁ β₂ : ℝ) : Measure (ℝ × ℝ) :=
  csGammaLinearPriorMeasure d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
    (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1))

/-- Definitional unfolding of `csPrecPriorMeasure`. -/
theorem csPrecPriorMeasure_def (d : ℕ) (m β₁ β₂ : ℝ) :
    csPrecPriorMeasure d m β₁ β₂ =
      csGammaLinearPriorMeasure d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ + β₂) (β₁ - β₂ / ((d : ℝ) - 1)) := by rfl

/-- Pushforward measure of independent $\Gamma^{-1}(\alpha_1, \lambda_1)$ and
$\Gamma^{-1}(\alpha_2, \lambda_2)$ laws under $\mathbf{C}_d$. -/
def csInvGammaLinearPriorMeasure (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) : Measure (ℝ × ℝ) :=
  ((TauCeti.Probability.inverseGammaMeasure α₁ lam₁).prod
    (TauCeti.Probability.inverseGammaMeasure α₂ lam₂)).map (csLinTrans d)

/-- Definitional unfolding of `csInvGammaLinearPriorMeasure`. -/
theorem csInvGammaLinearPriorMeasure_def (d : ℕ) (α₁ α₂ lam₁ lam₂ : ℝ) :
    csInvGammaLinearPriorMeasure d α₁ α₂ lam₁ lam₂ =
      ((TauCeti.Probability.inverseGammaMeasure α₁ lam₁).prod
        (TauCeti.Probability.inverseGammaMeasure α₂ lam₂)).map (csLinTrans d) := by rfl

/-- The conjugate prior measure for compound-symmetric variance-covariance entries
$(\sigma_1, \sigma_2)$ parameterized by $(m_{\boldsymbol\Sigma}, \lambda_1, \lambda_2)$. -/
def csCovPriorMeasure (d : ℕ) (m lam₁ lam₂ : ℝ) : Measure (ℝ × ℝ) :=
  csInvGammaLinearPriorMeasure d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2) lam₁ lam₂

/-- Definitional unfolding of `csCovPriorMeasure`. -/
theorem csCovPriorMeasure_def (d : ℕ) (m lam₁ lam₂ : ℝ) :
    csCovPriorMeasure d m lam₁ lam₂ =
      csInvGammaLinearPriorMeasure d ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2) lam₁ lam₂ := by
  rfl

end LikelihoodsAndPriors

end Papers.arxiv_2212_13612
