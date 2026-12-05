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

public import Papers.arxiv_2212_13612.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Exponential Family Formulation and Compound Symmetry as a Linear Submodel

Formalizes Section 3.1 and Section 3.2 of `arXiv:2212.13612v1`, establishing:

1. **Canonical $k$-rank exponential families and linearly nested submodels** (Section 3.1):
   `CanonicalExpFamily`, likelihood and product-density formulas, Diaconis–Ylvisaker conjugate
   prior kernels and hyperparameter updates, and linearly nested submodels `linearSubmodel M`.
2. **Full $d$-dimensional zero-mean Gaussian exponential family** (Section 3.2):
   half-vectorization maps `symmToHalfVec` and `halfVecToSymm` on `Fin d ⊕ offDiagPairs d`,
   the sufficient statistic `suffStatHalfVec`, the trace-inner-product identity, and the
   identification of `gaussianFullExpFamily` with
   `TauCeti.Probability.multivariateGaussianPDFReal`.
3. **Compound symmetry as a rank-2 linear submodel** (Section 3.2):
   the rank-2 selection matrix `csSubmodelMatrix` (and its `Fin`-indexed counterpart
   `csSubmodelMatrixFin`), identification of the submodel canonical parameter space with the
   compound-symmetric cone `csCone d`, projection of the Wishart conjugate prior kernel onto the
   compound-symmetric prior density `csPrecPriorPDFReal`, and the hyperparameter update rule.

## Main declarations

* `CanonicalExpFamily`, `CanonicalExpFamily.logLikelihood`, `CanonicalExpFamily.densityProd`,
  `CanonicalExpFamily.diaconisYlvisakerPriorUnnorm`,
  `CanonicalExpFamily.diaconisYlvisaker_conjugate_update`, `CanonicalExpFamily.linearSubmodel`,
  `CanonicalExpFamily.linearSubmodel_inner_eq`,
  `CanonicalExpFamily.linearSubmodel_densityProd_eq`,
  `CanonicalExpFamily.linearSubmodel_conjugate_update`.
* `offDiagPairs`, `card_offDiagPairs`, `symmToHalfVec`, `halfVecToSymm`,
  `halfVecToSymm_isSymm`, `symmToHalfVec_halfVecToSymm`, `halfVecToSymm_symmToHalfVec`,
  `suffStatHalfVec`, `inner_symmToHalfVec_suffStatHalfVec`, `gaussianFullExpFamily`,
  `gaussianFullExpFamily_densityProd_eq`.
* `csSubmodelMatrix`, `csSubmodelMatrixFin`,
  `halfVecToSymm_csSubmodelMatrix_transpose_mulVec`, `csSubmodel_Theta_iff`,
  `csSubmodel_densityProd_eq`, `wishart_projection_hyperparam_pos`,
  `wishart_projection_unnorm_eq`, `wishart_projection_to_cs_prior`,
  `cs_exp_fam_hyperparam_update`, `cs_exp_fam_hyperparam_update_sampleScatter`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 3.1: `CanonicalExpFamily`,
    `CanonicalExpFamily.diaconisYlvisaker_conjugate_update`, `CanonicalExpFamily.linearSubmodel`,
    `CanonicalExpFamily.linearSubmodel_conjugate_update`.
  * Section 3.2:
    `symmToHalfVec`, `halfVecToSymm`, `suffStatHalfVec`, `gaussianFullExpFamily`,
    `csSubmodelMatrix`, `csSubmodel_Theta_iff`, `wishart_projection_to_cs_prior`,
    `cs_exp_fam_hyperparam_update`.

## Formalization Notes

None in the results formalized here.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix

namespace Papers.arxiv_2212_13612

/-! ### 1. Canonical $k$-Rank Exponential Families and Linearly Nested Submodels -/

section CanonicalFamilies

/-- A canonical $k$-rank exponential family on $\mathbb{R}^d$, specified by canonical parameter
space $\boldsymbol{\Theta} \subseteq \mathbb{R}^k$, base-measure weight $h : \mathbb{R}^d \to
\mathbb{R}$, sufficient statistic $\mathbf{T} : \mathbb{R}^d \to \mathbb{R}^k$, and
log-partition function $A : \mathbb{R}^k \to \mathbb{R}$. -/
@[ext]
structure CanonicalExpFamily (k d : ℕ) where
  /-- Canonical parameter space $\boldsymbol{\Theta} \subseteq \mathbb{R}^k$. -/
  Theta : Set (EuclideanSpace ℝ (Fin k))
  /-- Base-measure density weight $h(\mathbf{x})$. -/
  h : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Natural sufficient statistic $\mathbf{T}(\mathbf{x}) \in \mathbb{R}^k$. -/
  T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)
  /-- Log-partition function $A(\boldsymbol{\theta})$. -/
  A : EuclideanSpace ℝ (Fin k) → ℝ

/-- Sample log-likelihood $\sum_{i=1}^n \log h(\mathbf{x}_i) +
\langle \boldsymbol{\theta}, \sum_{i=1}^n \mathbf{T}(\mathbf{x}_i) \rangle -
n A(\boldsymbol{\theta})$ of $n$ observations in a canonical exponential family. -/
def CanonicalExpFamily.logLikelihood {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∑ i : Fin n, Real.log (fam.h (x i))) +
    ⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ

/-- Definitional unfolding of `CanonicalExpFamily.logLikelihood`. -/
theorem CanonicalExpFamily.logLikelihood_def {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.logLikelihood n x θ =
      (∑ i : Fin n, Real.log (fam.h (x i))) +
        ⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ := by rfl

/-- Evaluation of `CanonicalExpFamily.logLikelihood`. -/
@[simp, grind =]
theorem CanonicalExpFamily.logLikelihood_apply {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.logLikelihood n x θ =
      (∑ i : Fin n, Real.log (fam.h (x i))) +
        ⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ := by rfl

/-- Product likelihood $\bigl(\prod_{i=1}^n h(\mathbf{x}_i)\bigr)
\exp\bigl(\langle \boldsymbol{\theta}, \sum_{i=1}^n \mathbf{T}(\mathbf{x}_i) \rangle -
n A(\boldsymbol{\theta})\bigr)$ of $n$ observations in a canonical exponential family. -/
def CanonicalExpFamily.densityProd {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∏ i : Fin n, fam.h (x i)) *
    Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ)

/-- Definitional unfolding of `CanonicalExpFamily.densityProd`. -/
theorem CanonicalExpFamily.densityProd_def {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.densityProd n x θ =
      (∏ i : Fin n, fam.h (x i)) *
        Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ) := by rfl

/-- Evaluation of `CanonicalExpFamily.densityProd`. -/
@[simp, grind =]
theorem CanonicalExpFamily.densityProd_apply {k d : ℕ} (fam : CanonicalExpFamily k d)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.densityProd n x θ =
      (∏ i : Fin n, fam.h (x i)) *
        Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ) := by rfl

/-- Unnormalized Diaconis–Ylvisaker natural conjugate prior kernel
$\exp(\langle \boldsymbol{\theta}, \boldsymbol{\tau} \rangle - m A(\boldsymbol{\theta}))$. -/
def CanonicalExpFamily.diaconisYlvisakerPriorUnnorm {k d : ℕ}
    (fam : CanonicalExpFamily k d)
    (τ : EuclideanSpace ℝ (Fin k)) (m : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.exp (⟪θ, τ⟫ - m * fam.A θ)

/-- Definitional unfolding of `CanonicalExpFamily.diaconisYlvisakerPriorUnnorm`. -/
theorem CanonicalExpFamily.diaconisYlvisakerPriorUnnorm_def {k d : ℕ}
    (fam : CanonicalExpFamily k d)
    (τ : EuclideanSpace ℝ (Fin k)) (m : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.diaconisYlvisakerPriorUnnorm τ m θ = Real.exp (⟪θ, τ⟫ - m * fam.A θ) := by rfl

/-- Evaluation of `CanonicalExpFamily.diaconisYlvisakerPriorUnnorm`. -/
@[simp, grind =]
theorem CanonicalExpFamily.diaconisYlvisakerPriorUnnorm_apply {k d : ℕ}
    (fam : CanonicalExpFamily k d)
    (τ : EuclideanSpace ℝ (Fin k)) (m : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.diaconisYlvisakerPriorUnnorm τ m θ = Real.exp (⟪θ, τ⟫ - m * fam.A θ) := by rfl

/-- Diaconis–Ylvisaker conjugate prior update rule: multiplying the prior kernel at
$(\boldsymbol{\tau}, m)$ by the sample likelihood updates the hyperparameters to
$(\boldsymbol{\tau} + \sum_{i=1}^n \mathbf{T}(\mathbf{x}_i), m + n)$. -/
theorem CanonicalExpFamily.diaconisYlvisaker_conjugate_update {k d : ℕ}
    (fam : CanonicalExpFamily k d) (τ : EuclideanSpace ℝ (Fin k)) (m : ℝ)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin k)) :
    fam.diaconisYlvisakerPriorUnnorm τ m θ * fam.densityProd n x θ =
      (∏ i : Fin n, fam.h (x i)) *
        fam.diaconisYlvisakerPriorUnnorm (τ + ∑ i : Fin n, fam.T (x i)) (m + (n : ℝ)) θ := by
  simp only [CanonicalExpFamily.diaconisYlvisakerPriorUnnorm_apply,
    CanonicalExpFamily.densityProd_apply, inner_add_right]
  have hexp :
      Real.exp (⟪θ, τ⟫ - m * fam.A θ) *
        Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ) =
      Real.exp (⟪θ, τ⟫ + ⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (m + (n : ℝ)) * fam.A θ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (⟪θ, τ⟫ - m * fam.A θ) *
        ((∏ i : Fin n, fam.h (x i)) *
          Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ))
      = (∏ i : Fin n, fam.h (x i)) *
          (Real.exp (⟪θ, τ⟫ - m * fam.A θ) *
            Real.exp (⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (n : ℝ) * fam.A θ)) := by ring
    _ = (∏ i : Fin n, fam.h (x i)) *
          Real.exp (⟪θ, τ⟫ + ⟪θ, ∑ i : Fin n, fam.T (x i)⟫ - (m + (n : ℝ)) * fam.A θ) := by
        rw [hexp]

/-- Linearly nested submodel of rank $\ell$ induced by a matrix $\mathbf{M} \in
\mathbb{R}^{\ell \times k}$, with canonical parameter space
$\boldsymbol{\mathcal{E}} = \{\boldsymbol{\eta} : \mathbf{M}^\top \boldsymbol{\eta} \in
\boldsymbol{\Theta}\}$, base measure $h$, sufficient statistic $\mathbf{M}\mathbf{T}(\mathbf{x})$,
and log-partition $B(\boldsymbol{\eta}) = A(\mathbf{M}^\top \boldsymbol{\eta})$. -/
def CanonicalExpFamily.linearSubmodel {k d ℓ : ℕ} (fam : CanonicalExpFamily k d)
    (M : Matrix (Fin ℓ) (Fin k) ℝ) : CanonicalExpFamily ℓ d where
  Theta := {η | Matrix.toEuclideanLin M.transpose η ∈ fam.Theta}
  h := fam.h
  T x := Matrix.toEuclideanLin M (fam.T x)
  A η := fam.A (Matrix.toEuclideanLin M.transpose η)

/-- Definitional unfolding of `CanonicalExpFamily.linearSubmodel`. -/
theorem CanonicalExpFamily.linearSubmodel_def {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ) :
    fam.linearSubmodel M =
      { Theta := {η | Matrix.toEuclideanLin M.transpose η ∈ fam.Theta}
        h := fam.h
        T := fun x ↦ Matrix.toEuclideanLin M (fam.T x)
        A := fun η ↦ fam.A (Matrix.toEuclideanLin M.transpose η) } := by rfl

/-- Canonical parameter space of `CanonicalExpFamily.linearSubmodel`. -/
@[simp, grind =]
theorem CanonicalExpFamily.linearSubmodel_Theta {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ) :
    (fam.linearSubmodel M).Theta = {η | Matrix.toEuclideanLin M.transpose η ∈ fam.Theta} := by
  simp [CanonicalExpFamily.linearSubmodel_def]

/-- Membership characterization for `(fam.linearSubmodel M).Theta`. -/
theorem CanonicalExpFamily.mem_linearSubmodel_Theta_iff {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (η : EuclideanSpace ℝ (Fin ℓ)) :
    η ∈ (fam.linearSubmodel M).Theta ↔ Matrix.toEuclideanLin M.transpose η ∈ fam.Theta := by
  simp [CanonicalExpFamily.linearSubmodel_Theta]

/-- Base-measure weight of `CanonicalExpFamily.linearSubmodel`. -/
@[simp, grind =]
theorem CanonicalExpFamily.linearSubmodel_h {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ) :
    (fam.linearSubmodel M).h = fam.h := by simp [CanonicalExpFamily.linearSubmodel_def]

/-- Sufficient statistic of `CanonicalExpFamily.linearSubmodel`. -/
@[simp, grind =]
theorem CanonicalExpFamily.linearSubmodel_T {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fam.linearSubmodel M).T x = Matrix.toEuclideanLin M (fam.T x) := by
  simp [CanonicalExpFamily.linearSubmodel_def]

/-- Log-partition function of `CanonicalExpFamily.linearSubmodel`. -/
@[simp, grind =]
theorem CanonicalExpFamily.linearSubmodel_A {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (η : EuclideanSpace ℝ (Fin ℓ)) :
    (fam.linearSubmodel M).A η = fam.A (Matrix.toEuclideanLin M.transpose η) := by
  simp [CanonicalExpFamily.linearSubmodel_def]

/-- Adjoint inner-product identity $\langle \boldsymbol{\eta}, \mathbf{M}\mathbf{T}(\mathbf{x})
\rangle = \langle \mathbf{M}^\top \boldsymbol{\eta}, \mathbf{T}(\mathbf{x}) \rangle$. -/
theorem CanonicalExpFamily.linearSubmodel_inner_eq {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (η : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪η, (fam.linearSubmodel M).T x⟫ = ⟪Matrix.toEuclideanLin M.transpose η, fam.T x⟫ := by
  simp only [CanonicalExpFamily.linearSubmodel_T, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ i : Fin ℓ, (∑ j : Fin k, M i j * fam.T x j) * η i
      = ∑ i : Fin ℓ, ∑ j : Fin k, fam.T x j * (M i j * η i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin k, ∑ i : Fin ℓ, fam.T x j * (M i j * η i) := Finset.sum_comm
    _ = ∑ j : Fin k, fam.T x j * ∑ i : Fin ℓ, M i j * η i :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Product likelihood of a linear submodel at $\boldsymbol{\eta}$ equals the parent family
product likelihood at $\mathbf{M}^\top \boldsymbol{\eta}$. -/
theorem CanonicalExpFamily.linearSubmodel_densityProd_eq {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin ℓ)) :
    (fam.linearSubmodel M).densityProd n x η =
      fam.densityProd n x (Matrix.toEuclideanLin M.transpose η) := by
  simp only [CanonicalExpFamily.densityProd_apply, CanonicalExpFamily.linearSubmodel_h,
    CanonicalExpFamily.linearSubmodel_A, inner_sum,
    CanonicalExpFamily.linearSubmodel_inner_eq]

/-- Conjugate prior hyperparameter update rule for a linearly nested submodel:
$(\boldsymbol{\upsilon}, w) \mapsto \bigl(\mathbf{M}\sum_{i=1}^n \mathbf{T}(\mathbf{x}_i) +
\boldsymbol{\upsilon}, w + n\bigr)$. -/
theorem CanonicalExpFamily.linearSubmodel_conjugate_update {k d ℓ : ℕ}
    (fam : CanonicalExpFamily k d) (M : Matrix (Fin ℓ) (Fin k) ℝ)
    (υ : EuclideanSpace ℝ (Fin ℓ)) (w : ℝ)
    (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin ℓ)) :
    (fam.linearSubmodel M).diaconisYlvisakerPriorUnnorm υ w η *
      (fam.linearSubmodel M).densityProd n x η =
      (∏ i : Fin n, fam.h (x i)) *
        (fam.linearSubmodel M).diaconisYlvisakerPriorUnnorm
          (Matrix.toEuclideanLin M (∑ i : Fin n, fam.T (x i)) + υ) (w + (n : ℝ)) η := by
  have hupd := (fam.linearSubmodel M).diaconisYlvisaker_conjugate_update υ w n x η
  have hsum : υ + ∑ i : Fin n, (fam.linearSubmodel M).T (x i) =
      Matrix.toEuclideanLin M (∑ i : Fin n, fam.T (x i)) + υ := by
    simp only [CanonicalExpFamily.linearSubmodel_T, ← map_sum, add_comm]
  simpa only [CanonicalExpFamily.linearSubmodel_h, hsum] using hupd

end CanonicalFamilies

/-! ### 2. Full $d$-Dimensional Zero-Mean Gaussian Exponential Family & Half-Vectorization -/

section HalfVectorization

/-- Strict upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\, d \times \mathrm{Fin}\, d :
i < j\}$. -/
abbrev offDiagPairs (d : ℕ) : Type :=
  {p : Fin d × Fin d // p.1 < p.2}

/-- Cardinality of `offDiagPairs d` equals $d(d - 1)/2$. -/
theorem card_offDiagPairs (d : ℕ) : Fintype.card (offDiagPairs d) = d * (d - 1) / 2 := by
  let sDiag : Finset (Fin d × Fin d) := Finset.univ.image (fun i : Fin d ↦ (i, i))
  let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hcard_lt : sLt.card = Fintype.card (offDiagPairs d) := (Fintype.card_subtype _).symm
  have hcard_gt : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp; simpa [sGt, sLt] using hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro q hq; simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.swap, by simp [sGt, hq], Prod.swap_swap q⟩
  have hcard_diag : sDiag.card = d := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h), Finset.card_fin]
  have hunion : sDiag ∪ (sLt ∪ sGt) = Finset.univ := by
    ext p
    simp only [sDiag, sLt, sGt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl ⟨p.1, Prod.ext rfl heq⟩
    · exact Or.inr (Or.inr hgt)
  have hdisj2 : Disjoint sLt sGt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj1 : Disjoint sDiag (sLt ∪ sGt) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [sDiag, sLt, sGt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with hlt | hgt <;> exact lt_irrefl i ‹_›
  have htot : d + 2 * Fintype.card (offDiagPairs d) = d * d := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hcard_diag, hcard_gt, hcard_lt, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h1
    omega
  have harith : d + 2 * (d * (d - 1) / 2) = d * d := by
    cases d with
    | zero => simp
    | succ m =>
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
      have hr' : (m + 1) * m = r + r := by linarith
      have hsq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      simp only [Nat.add_sub_cancel]; omega
  omega

/-- Half-vectorization map $\mathbf{H} \mapsto [\mathrm{diag}(\mathbf{H}),
\triangle(\mathbf{H})]^\top \in \mathbb{R}^{d \oplus \binom{d}{2}}$. -/
def symmToHalfVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ H i i) (fun p ↦ H p.1.1 p.1.2))

/-- Definitional unfolding of `symmToHalfVec`. -/
theorem symmToHalfVec_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    symmToHalfVec H =
      WithLp.toLp 2 (Sum.elim (fun i ↦ H i i) (fun p ↦ H p.1.1 p.1.2)) := by rfl

/-- Diagonal component of `symmToHalfVec`. -/
@[simp, grind =]
theorem symmToHalfVec_apply_inl {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    symmToHalfVec H (Sum.inl i) = H i i := by simp [symmToHalfVec_def]

/-- Upper-triangular component of `symmToHalfVec`. -/
@[simp, grind =]
theorem symmToHalfVec_apply_inr {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (p : offDiagPairs d) :
    symmToHalfVec H (Sum.inr p) = H p.1.1 p.1.2 := by simp [symmToHalfVec_def]

/-- Symmetric matrix reconstruction from a half-vectorization $\boldsymbol{\theta} \in
\mathbb{R}^{d \oplus \binom{d}{2}}$. -/
def halfVecToSymm {d : ℕ} (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if hij : i = j then θ (Sum.inl i)
    else if hlt : i < j then θ (Sum.inr ⟨(i, j), hlt⟩)
    else θ (Sum.inr ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)⟩)

/-- Definitional unfolding of `halfVecToSymm`. -/
theorem halfVecToSymm_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    halfVecToSymm θ = Matrix.of fun i j ↦
      if hij : i = j then θ (Sum.inl i)
      else if hlt : i < j then θ (Sum.inr ⟨(i, j), hlt⟩)
      else θ (Sum.inr ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)⟩) := by rfl

/-- Diagonal entry of `halfVecToSymm θ`. -/
@[simp, grind =]
theorem halfVecToSymm_apply_diag {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) (i : Fin d) :
    halfVecToSymm θ i i = θ (Sum.inl i) := by simp [halfVecToSymm_def]

/-- Strict upper-triangular entry (`i < j`) of `halfVecToSymm θ`. -/
@[simp, grind =]
theorem halfVecToSymm_apply_lt {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) {i j : Fin d} (hij : i < j) :
    halfVecToSymm θ i j = θ (Sum.inr ⟨(i, j), hij⟩) := by
  simp [halfVecToSymm_def, ne_of_lt hij, hij]

/-- Strict lower-triangular entry (`j < i`) of `halfVecToSymm θ`. -/
@[simp, grind =]
theorem halfVecToSymm_apply_gt {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) {i j : Fin d} (hji : j < i) :
    halfVecToSymm θ i j = θ (Sum.inr ⟨(j, i), hji⟩) := by
  simp [halfVecToSymm_def, ne_of_gt hji, not_lt_of_gt hji]

/-- Every matrix reconstructed via `halfVecToSymm` is symmetric. -/
theorem halfVecToSymm_isSymm {d : ℕ} (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    (halfVecToSymm θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [halfVecToSymm_apply_gt θ hlt, halfVecToSymm_apply_lt θ hlt]
  · rfl
  · rw [halfVecToSymm_apply_lt θ hgt, halfVecToSymm_apply_gt θ hgt]

/-- Left inverse property `symmToHalfVec (halfVecToSymm θ) = θ`. -/
@[simp]
theorem symmToHalfVec_halfVecToSymm {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    symmToHalfVec (halfVecToSymm θ) = θ := by
  ext s
  rcases s with i | p
  · rw [symmToHalfVec_apply_inl, halfVecToSymm_apply_diag]
  · rw [symmToHalfVec_apply_inr, halfVecToSymm_apply_lt θ p.2]

/-- Right inverse property `halfVecToSymm (symmToHalfVec H) = H` for symmetric matrices `H`. -/
theorem halfVecToSymm_symmToHalfVec {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    halfVecToSymm (symmToHalfVec H) = H := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [halfVecToSymm_apply_lt _ hlt, symmToHalfVec_apply_inr]
  · rw [halfVecToSymm_apply_diag, symmToHalfVec_apply_inl]
  · rw [halfVecToSymm_apply_gt _ hgt, symmToHalfVec_apply_inr]
    exact hH.apply i j

/-- Sufficient statistic vector $\mathbf{T}(\mathbf{x}) =
-[\mathrm{diag}(\mathbf{x}\mathbf{x}^\top), 2\triangle(\mathbf{x}\mathbf{x}^\top)]^\top$
for the full zero-mean Gaussian exponential family. -/
def suffStatHalfVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ -(x i * x i)) (fun p ↦ -2 * (x p.1.1 * x p.1.2)))

/-- Definitional unfolding of `suffStatHalfVec`. -/
theorem suffStatHalfVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    suffStatHalfVec x =
      WithLp.toLp 2 (Sum.elim (fun i ↦ -(x i * x i)) (fun p ↦ -2 * (x p.1.1 * x p.1.2))) := by
  rfl

/-- Diagonal entry of `suffStatHalfVec`. -/
@[simp, grind =]
theorem suffStatHalfVec_apply_inl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    suffStatHalfVec x (Sum.inl i) = -(x i * x i) := by simp [suffStatHalfVec_def]

/-- Upper-triangular entry of `suffStatHalfVec`. -/
@[simp, grind =]
theorem suffStatHalfVec_apply_inr {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : offDiagPairs d) :
    suffStatHalfVec x (Sum.inr p) = -2 * (x p.1.1 * x p.1.2) := by simp [suffStatHalfVec_def]

private lemma trace_mul_vecMulVec_self {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    (H * Matrix.vecMulVec x.ofLp x.ofLp).trace =
      (∑ i : Fin d, H i i * (x i * x i)) +
        2 * ∑ p : offDiagPairs d, H p.1.1 p.1.2 * (x p.1.1 * x p.1.2) := by
  let f : Fin d × Fin d → ℝ := fun p ↦ H p.1 p.2 * (x p.1 * x p.2)
  have htr : (H * Matrix.vecMulVec x.ofLp x.ofLp).trace = ∑ p : Fin d × Fin d, f p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, f]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let sDiag : Finset (Fin d × Fin d) := Finset.univ.image (fun i : Fin d ↦ (i, i))
  let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hunion : sDiag ∪ (sLt ∪ sGt) = Finset.univ := by
    ext p
    simp only [sDiag, sLt, sGt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl ⟨p.1, Prod.ext rfl heq⟩
    · exact Or.inr (Or.inr hgt)
  have hdisj2 : Disjoint sLt sGt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj1 : Disjoint sDiag (sLt ∪ sGt) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [sDiag, sLt, sGt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with hlt | hgt <;> exact lt_irrefl i ‹_›
  have hdiag_sum : ∑ p ∈ sDiag, f p = ∑ i : Fin d, H i i * (x i * x i) :=
    Finset.sum_image (fun i _ j _ h ↦ congrArg Prod.fst h)
  have hlt_sum : ∑ p ∈ sLt, f p = ∑ p : offDiagPairs d, H p.1.1 p.1.2 * (x p.1.1 * x p.1.2) :=
    Finset.sum_subtype (p := fun p : Fin d × Fin d ↦ p.1 < p.2) sLt (fun p ↦ by simp [sLt]) f
  have hgt_sum : ∑ p ∈ sGt, f p = ∑ p ∈ sLt, f p := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp; simpa [sGt, sLt] using hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro q hq; simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.swap, by simp [sGt, hq], Prod.swap_swap q⟩
    · intro p _; simp only [f, Prod.fst_swap, Prod.snd_swap]; rw [hH.apply p.1 p.2]; ring
  rw [htr, ← hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hdiag_sum, hgt_sum,
    hlt_sum]
  ring

/-- Trace-inner-product identity $\langle \mathrm{halfvec}(\mathbf{H}),
\mathbf{T}(\mathbf{x}) \rangle = -\mathrm{tr}(\mathbf{H}\mathbf{x}\mathbf{x}^\top)$
for symmetric matrices $\mathbf{H}$. -/
theorem inner_symmToHalfVec_suffStatHalfVec {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪symmToHalfVec H, suffStatHalfVec x⟫ =
      -(H * Matrix.vecMulVec x.ofLp x.ofLp).trace := by
  rw [trace_mul_vecMulVec_self hH x]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
    symmToHalfVec_apply_inl, symmToHalfVec_apply_inr, suffStatHalfVec_apply_inl,
    suffStatHalfVec_apply_inr]
  have h1 : ∑ i : Fin d, -(x i * x i) * H i i = -∑ i : Fin d, H i i * (x i * x i) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ p : offDiagPairs d, -2 * (x p.1.1 * x p.1.2) * H p.1.1 p.1.2 =
      -(2 * ∑ p : offDiagPairs d, H p.1.1 p.1.2 * (x p.1.1 * x p.1.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h1, h2]; ring

/-- Equivalence between `Fin d ⊕ offDiagPairs d` and `Fin (d + Fintype.card (offDiagPairs d))`. -/
def halfVecEquiv (d : ℕ) :
    (Fin d ⊕ offDiagPairs d) ≃ Fin (d + Fintype.card (offDiagPairs d)) :=
  (Equiv.sumCongr (Equiv.refl (Fin d)) (Fintype.equivFin (offDiagPairs d))).trans
    finSumFinEquiv

/-- Reindex a vector from `Fin (d + Fintype.card (offDiagPairs d))` to
`Fin d ⊕ offDiagPairs d`. -/
def halfVecFinToSum {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))) :
    EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d) :=
  WithLp.toLp 2 (fun s ↦ θ.ofLp (halfVecEquiv d s))

/-- Definitional unfolding of `halfVecFinToSum`. -/
theorem halfVecFinToSum_def {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))) :
    halfVecFinToSum θ = WithLp.toLp 2 (fun s ↦ θ.ofLp (halfVecEquiv d s)) := by rfl

/-- Coordinate evaluation of `halfVecFinToSum`. -/
@[simp, grind =]
theorem halfVecFinToSum_apply {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d))))
    (s : Fin d ⊕ offDiagPairs d) :
    halfVecFinToSum θ s = θ (halfVecEquiv d s) := by simp [halfVecFinToSum_def]

/-- Reindex a vector from `Fin d ⊕ offDiagPairs d` to
`Fin (d + Fintype.card (offDiagPairs d))`. -/
def halfVecSumToFin {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d))) :=
  WithLp.toLp 2 (fun idx ↦ θ.ofLp ((halfVecEquiv d).symm idx))

/-- Definitional unfolding of `halfVecSumToFin`. -/
theorem halfVecSumToFin_def {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    halfVecSumToFin θ = WithLp.toLp 2 (fun idx ↦ θ.ofLp ((halfVecEquiv d).symm idx)) := by rfl

/-- Coordinate evaluation of `halfVecSumToFin`. -/
@[simp, grind =]
theorem halfVecSumToFin_apply {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d))
    (idx : Fin (d + Fintype.card (offDiagPairs d))) :
    halfVecSumToFin θ idx = θ ((halfVecEquiv d).symm idx) := by simp [halfVecSumToFin_def]

/-- Left inverse property `halfVecFinToSum (halfVecSumToFin θ) = θ`. -/
@[simp]
theorem halfVecFinToSum_halfVecSumToFin {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    halfVecFinToSum (halfVecSumToFin θ) = θ := by ext s; simp

/-- Right inverse property `halfVecSumToFin (halfVecFinToSum θ) = θ`. -/
@[simp]
theorem halfVecSumToFin_halfVecFinToSum {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))) :
    halfVecSumToFin (halfVecFinToSum θ) = θ := by ext idx; simp

/-- Inner-product preservation `⟪θ, halfVecSumToFin v⟫ = ⟪halfVecFinToSum θ, v⟫`. -/
theorem inner_halfVecSumToFin {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d))))
    (v : EuclideanSpace ℝ (Fin d ⊕ offDiagPairs d)) :
    ⟪θ, halfVecSumToFin v⟫ = ⟪halfVecFinToSum θ, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, halfVecSumToFin_apply,
    halfVecFinToSum_apply]
  refine (Equiv.sum_comp (halfVecEquiv d)
    (fun idx ↦ v ((halfVecEquiv d).symm idx) * θ idx)).symm.trans ?_
  exact Finset.sum_congr rfl fun s _ ↦ by simp

/-- The full $d$-dimensional zero-mean Gaussian canonical exponential family with half-precision
canonical parameter $\boldsymbol{\theta} \leftrightarrow \boldsymbol{\mathcal{H}} \succ 0$,
base measure $h(\mathbf{x}) = \pi^{-d/2}$, sufficient statistic
$\mathbf{T}(\mathbf{x}) = -[\mathrm{diag}(\mathbf{x}\mathbf{x}^\top),
2\triangle(\mathbf{x}\mathbf{x}^\top)]^\top$, and log-partition
$A(\boldsymbol{\theta}) = -\frac{1}{2}\log \det(\boldsymbol{\mathcal{H}})$. -/
def gaussianFullExpFamily (d : ℕ) :
    CanonicalExpFamily (d + Fintype.card (offDiagPairs d)) d where
  Theta := {θ | (halfVecToSymm (halfVecFinToSum θ)).PosDef}
  h _ := Real.pi ^ (-(d : ℝ) / 2)
  T x := halfVecSumToFin (suffStatHalfVec x)
  A θ := -(1 / 2 : ℝ) * Real.log (halfVecToSymm (halfVecFinToSum θ)).det

/-- Definitional unfolding of `gaussianFullExpFamily`. -/
theorem gaussianFullExpFamily_def (d : ℕ) :
    gaussianFullExpFamily d =
      { Theta := {θ | (halfVecToSymm (halfVecFinToSum θ)).PosDef}
        h := fun _ ↦ Real.pi ^ (-(d : ℝ) / 2)
        T := fun x ↦ halfVecSumToFin (suffStatHalfVec x)
        A := fun θ ↦ -(1 / 2 : ℝ) * Real.log (halfVecToSymm (halfVecFinToSum θ)).det } := by
  rfl

/-- Canonical parameter space of `gaussianFullExpFamily`. -/
@[simp, grind =]
theorem gaussianFullExpFamily_Theta (d : ℕ) :
    (gaussianFullExpFamily d).Theta = {θ | (halfVecToSymm (halfVecFinToSum θ)).PosDef} := by rfl

/-- Membership characterization for `(gaussianFullExpFamily d).Theta`. -/
theorem mem_gaussianFullExpFamily_Theta_iff (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))) :
    θ ∈ (gaussianFullExpFamily d).Theta ↔ (halfVecToSymm (halfVecFinToSum θ)).PosDef := by rfl

/-- Base-measure weight of `gaussianFullExpFamily`. -/
@[simp, grind =]
theorem gaussianFullExpFamily_h (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianFullExpFamily d).h x = Real.pi ^ (-(d : ℝ) / 2) := by rfl

/-- Sufficient statistic of `gaussianFullExpFamily`. -/
@[simp, grind =]
theorem gaussianFullExpFamily_T (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianFullExpFamily d).T x = halfVecSumToFin (suffStatHalfVec x) := by rfl

/-- Log-partition function of `gaussianFullExpFamily`. -/
@[simp, grind =]
theorem gaussianFullExpFamily_A (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))) :
    (gaussianFullExpFamily d).A θ =
      -(1 / 2 : ℝ) * Real.log (halfVecToSymm (halfVecFinToSum θ)).det := by rfl

private lemma inv_half_smul_inv_of_posDef {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ((2 : ℝ)⁻¹ • H⁻¹)⁻¹ = (2 : ℝ) • H := by
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul H hdet, smul_smul]
  norm_num

private lemma gaussian_factor_eq_multivariateGaussianPDFReal {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Real.pi ^ (-(d : ℝ) / 2) *
        Real.exp (-(H * Matrix.vecMulVec x.ofLp x.ofLp).trace +
          (1 / 2 : ℝ) * Real.log H.det) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 ((2 : ℝ)⁻¹ • H⁻¹) x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, inv_half_smul_inv_of_posDef hH]
  have hdet_pos : 0 < H.det := hH.det_pos
  have hcov_det : ((2 : ℝ)⁻¹ • H⁻¹).det = (2 : ℝ)⁻¹ ^ d * H.det⁻¹ := by
    simp [Matrix.det_nonsing_inv]
  have hpref :
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℝ)⁻¹ • H⁻¹).det ^ (-(1 : ℝ) / 2) =
        Real.pi ^ (-(d : ℝ) / 2) * H.det ^ (1 / 2 : ℝ) := by
    have h1 : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h2a : ((2 : ℝ)⁻¹ ^ d) ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ)⁻¹ d, ← Real.rpow_mul (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    have h2b : (H.det⁻¹) ^ (-(1 : ℝ) / 2) = H.det ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le]
      congr 1; ring
    have h2 : ((2 : ℝ)⁻¹ ^ d * H.det⁻¹) ^ (-(1 : ℝ) / 2) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * H.det ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hdet_pos.le), h2a, h2b]
    have h2prod : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      have hexp : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hcov_det, h1, h2]
    calc (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * H.det ^ (1 / 2 : ℝ))
        = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
            (Real.pi ^ (-(d : ℝ) / 2) * H.det ^ (1 / 2 : ℝ)) := by ring
      _ = Real.pi ^ (-(d : ℝ) / 2) * H.det ^ (1 / 2 : ℝ) := by rw [h2prod, one_mul]
  have hquad :
      -⟪x, Matrix.toEuclideanLin ((2 : ℝ) • H) x⟫ / 2 =
        -(H * Matrix.vecMulVec x.ofLp x.ofLp).trace := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    have htr : ⟪x, Matrix.toEuclideanLin H x⟫ = (H * Matrix.vecMulVec x.ofLp x.ofLp).trace := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htr]; ring
  rw [hpref, hquad, Real.rpow_def_of_pos hdet_pos, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The product likelihood of `gaussianFullExpFamily d` at canonical parameter
$\boldsymbol{\theta}$ equals the product of zero-mean multivariate Gaussian densities with
covariance $\boldsymbol{\Sigma} = \frac{1}{2}\boldsymbol{\mathcal{H}}^{-1}$. -/
theorem gaussianFullExpFamily_densityProd_eq {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin (d + Fintype.card (offDiagPairs d)))}
    (hθ : θ ∈ (gaussianFullExpFamily d).Theta) :
    (gaussianFullExpFamily d).densityProd n x θ =
      ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDFReal 0
        ((2 : ℝ)⁻¹ • (halfVecToSymm (halfVecFinToSum θ))⁻¹) (x i) := by
  let H := halfVecToSymm (halfVecFinToSum θ)
  have hH : H.PosDef := (mem_gaussianFullExpFamily_Theta_iff d θ).mp hθ
  have hHsymm : H.IsSymm := halfVecToSymm_isSymm _
  have hHθ : symmToHalfVec H = halfVecFinToSum θ := symmToHalfVec_halfVecToSymm _
  have hinner : ∀ i : Fin n,
      ⟪θ, (gaussianFullExpFamily d).T (x i)⟫ =
        -(H * Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace := fun i ↦ by
    rw [gaussianFullExpFamily_T, inner_halfVecSumToFin, ← hHθ,
      inner_symmToHalfVec_suffStatHalfVec hHsymm (x i)]
  have hexp :
      Real.exp (⟪θ, ∑ i : Fin n, (gaussianFullExpFamily d).T (x i)⟫ -
        (n : ℝ) * (gaussianFullExpFamily d).A θ) =
      ∏ i : Fin n, Real.exp (-(H * Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace +
        (1 / 2 : ℝ) * Real.log H.det) := by
    rw [inner_sum, ← Real.exp_sum]
    congr 1
    simp only [hinner, gaussianFullExpFamily_A, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, H]
    ring
  rw [CanonicalExpFamily.densityProd_apply, hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianFullExpFamily_h]
  exact gaussian_factor_eq_multivariateGaussianPDFReal hH (x i)

end HalfVectorization

/-! ### 3. Compound Symmetry as a Rank-2 Linear Submodel -/

section CompoundSymmetrySubmodel

/-- The $2 \times (d + \binom{d}{2})$ selection matrix $\mathbf{M}$ whose transpose maps
$(\eta_1, \eta_2)^\top \in \mathbb{R}^2$ to
$[\eta_1 \mathbf{1}_d^\top, \eta_2 \mathbf{1}_{d(d-1)/2}^\top]^\top$. -/
def csSubmodelMatrix (d : ℕ) : Matrix (Fin 2) (Fin d ⊕ offDiagPairs d) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 then Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) s
    else Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) s

/-- Definitional unfolding of `csSubmodelMatrix`. -/
theorem csSubmodelMatrix_def (d : ℕ) :
    csSubmodelMatrix d = Matrix.of fun r s ↦
      if r = 0 then Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) s
      else Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) s := by rfl

/-- Row 0, diagonal-block entry of `csSubmodelMatrix`. -/
@[simp, grind =]
theorem csSubmodelMatrix_apply_zero_inl (d : ℕ) (i : Fin d) :
    csSubmodelMatrix d 0 (Sum.inl i) = 1 := by simp [csSubmodelMatrix_def]

/-- Row 0, off-diagonal-block entry of `csSubmodelMatrix`. -/
@[simp, grind =]
theorem csSubmodelMatrix_apply_zero_inr (d : ℕ) (p : offDiagPairs d) :
    csSubmodelMatrix d 0 (Sum.inr p) = 0 := by simp [csSubmodelMatrix_def]

/-- Row 1, diagonal-block entry of `csSubmodelMatrix`. -/
@[simp, grind =]
theorem csSubmodelMatrix_apply_one_inl (d : ℕ) (i : Fin d) :
    csSubmodelMatrix d 1 (Sum.inl i) = 0 := by simp [csSubmodelMatrix_def]

/-- Row 1, off-diagonal-block entry of `csSubmodelMatrix`. -/
@[simp, grind =]
theorem csSubmodelMatrix_apply_one_inr (d : ℕ) (p : offDiagPairs d) :
    csSubmodelMatrix d 1 (Sum.inr p) = 1 := by simp [csSubmodelMatrix_def]

/-- Reindexed `Fin`-column version of `csSubmodelMatrix`. -/
def csSubmodelMatrixFin (d : ℕ) :
    Matrix (Fin 2) (Fin (d + Fintype.card (offDiagPairs d))) ℝ :=
  (csSubmodelMatrix d).submatrix id (halfVecEquiv d).symm

/-- Definitional unfolding of `csSubmodelMatrixFin`. -/
theorem csSubmodelMatrixFin_def (d : ℕ) :
    csSubmodelMatrixFin d = (csSubmodelMatrix d).submatrix id (halfVecEquiv d).symm := by rfl

/-- Entry evaluation of `csSubmodelMatrixFin`. -/
@[simp, grind =]
theorem csSubmodelMatrixFin_apply (d : ℕ) (r : Fin 2)
    (idx : Fin (d + Fintype.card (offDiagPairs d))) :
    csSubmodelMatrixFin d r idx = csSubmodelMatrix d r ((halfVecEquiv d).symm idx) := by
  simp [csSubmodelMatrixFin_def]

/-- Applying `(csSubmodelMatrix d)ᵀ` to $(\eta_1, \eta_2)$ and reconstructing the symmetric
matrix yields the compound-symmetric matrix `csMatrix d η₁ η₂`. -/
theorem halfVecToSymm_csSubmodelMatrix_transpose_mulVec (d : ℕ) (η₁ η₂ : ℝ) :
    halfVecToSymm
        (Matrix.toEuclideanLin (csSubmodelMatrix d).transpose (WithLp.toLp 2 ![η₁, η₂])) =
      csMatrix d η₁ η₂ := by
  have hvec_inl : ∀ i : Fin d,
      Matrix.toEuclideanLin (csSubmodelMatrix d).transpose
        (WithLp.toLp 2 ![η₁, η₂]) (Sum.inl i) = η₁ := fun i ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hvec_inr : ∀ p : offDiagPairs d,
      Matrix.toEuclideanLin (csSubmodelMatrix d).transpose
        (WithLp.toLp 2 ![η₁, η₂]) (Sum.inr p) = η₂ := fun p ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext i j
  rw [csMatrix_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [halfVecToSymm_apply_lt _ hlt, hvec_inr, ite_eq_right (fun h ↦ ne_of_lt hlt h)]
  · rw [halfVecToSymm_apply_diag, hvec_inl]; simp
  · rw [halfVecToSymm_apply_gt _ hgt, hvec_inr, ite_eq_right (fun h ↦ ne_of_gt hgt h)]

/-- Reindexed version of `halfVecToSymm_csSubmodelMatrix_transpose_mulVec`. -/
theorem halfVecToSymm_csSubmodelMatrixFin_transpose_mulVec (d : ℕ) (η₁ η₂ : ℝ) :
    halfVecToSymm (halfVecFinToSum
      (Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂]))) =
      csMatrix d η₁ η₂ := by
  have hlin : halfVecFinToSum
      (Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂])) =
      Matrix.toEuclideanLin (csSubmodelMatrix d).transpose (WithLp.toLp 2 ![η₁, η₂]) := by
    ext s; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hlin, halfVecToSymm_csSubmodelMatrix_transpose_mulVec]

/-- For $d \ge 2$, the canonical parameter space of the compound-symmetric rank-2 linear
submodel coincides with the compound-symmetric cone $\mathcal{C}_d$. -/
theorem csSubmodel_Theta_iff {d : ℕ} (hd : 2 ≤ d) (η₁ η₂ : ℝ) :
    WithLp.toLp 2 ![η₁, η₂] ∈
      ((gaussianFullExpFamily d).linearSubmodel (csSubmodelMatrixFin d)).Theta ↔
      (η₁, η₂) ∈ csCone d := by
  rw [CanonicalExpFamily.mem_linearSubmodel_Theta_iff, mem_gaussianFullExpFamily_Theta_iff,
    halfVecToSymm_csSubmodelMatrixFin_transpose_mulVec, csMatrix_def]
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  rw [Matrix.posDef_compoundSymmetric_iff hcard, mem_csCone_iff, Fintype.card_fin]

private lemma trace_csMatrix_mul (d : ℕ) (η₁ η₂ : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    (csMatrix d η₁ η₂ * B).trace =
      B.trace * η₁ + (onesDotMulVecOne B - B.trace) * η₂ := by
  rw [csMatrix_eq_sub_add_allOnes, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  have hall : ((Matrix.of fun _ _ : Fin d ↦ (1 : ℝ)) * B).trace = onesDotMulVecOne B := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, one_mul,
      onesDotMulVecOne_apply]
    exact Finset.sum_comm
  rw [hall]; ring

private lemma det_csMatrix_of_two_le {d : ℕ} (hd : 2 ≤ d) (η₁ η₂ : ℝ) :
    (csMatrix d η₁ η₂).det =
      (η₁ - η₂) ^ (d - 1) * (η₁ + ((d : ℝ) - 1) * η₂) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [csMatrix_def, Matrix.det_compoundSymmetric, Fintype.card_fin]

private lemma log_det_csMatrix_of_mem {d : ℕ} (hd : 2 ≤ d)
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    Real.log (csMatrix d η₁ η₂).det =
      ((d : ℝ) - 1) * Real.log (η₁ - η₂) + Real.log (η₁ + ((d : ℝ) - 1) * η₂) := by
  obtain ⟨hsub, hs⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hs
  rw [det_csMatrix_of_two_le hd, Real.log_mul (pow_ne_zero _ hsub.ne') hs.ne', Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]

/-- On $\mathcal{C}_d$ (for $d \ge 2$), the product likelihood of the compound-symmetric rank-2
linear submodel equals `csPrecLikelihood n d (sampleScatter x) η₁ η₂`. -/
theorem csSubmodel_densityProd_eq {d n : ℕ} (hd : 2 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    ((gaussianFullExpFamily d).linearSubmodel (csSubmodelMatrixFin d)).densityProd
        n x (WithLp.toLp 2 ![η₁, η₂]) =
      csPrecLikelihood n d (sampleScatter x) η₁ η₂ := by
  rw [CanonicalExpFamily.linearSubmodel_densityProd_eq, CanonicalExpFamily.densityProd_apply]
  have hH : halfVecToSymm (halfVecFinToSum
      (Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂]))) =
      csMatrix d η₁ η₂ :=
    halfVecToSymm_csSubmodelMatrixFin_transpose_mulVec d η₁ η₂
  have hHsymm : (csMatrix d η₁ η₂).IsSymm := by
    rw [csMatrix_def]; exact Matrix.compoundSymmetric_isSymm η₁ η₂
  have hHvec : symmToHalfVec (csMatrix d η₁ η₂) = halfVecFinToSum
      (Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂])) := by
    rw [← hH, symmToHalfVec_halfVecToSymm]
  have hinner :
      ⟪Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂]),
        ∑ i : Fin n, (gaussianFullExpFamily d).T (x i)⟫ =
      -(csMatrix d η₁ η₂ * sampleScatter x).trace := by
    rw [inner_sum]
    have hterm : ∀ i : Fin n,
        ⟪Matrix.toEuclideanLin (csSubmodelMatrixFin d).transpose (WithLp.toLp 2 ![η₁, η₂]),
          (gaussianFullExpFamily d).T (x i)⟫ =
        -(csMatrix d η₁ η₂ * Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace := fun i ↦ by
      rw [gaussianFullExpFamily_T, inner_halfVecSumToFin, ← hHvec,
        inner_symmToHalfVec_suffStatHalfVec hHsymm (x i)]
    simp_rw [hterm, sampleScatter_def, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_neg_distrib]
  obtain ⟨hsub, hs⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hs
  rw [hinner, gaussianFullExpFamily_A, hH, trace_csMatrix_mul, log_det_csMatrix_of_mem hd hη,
    csPrecLikelihood_apply]
  simp only [gaussianFullExpFamily_h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast]
  have hpi : (Real.pi ^ (-(d : ℝ) / 2)) ^ (n : ℝ) =
      Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_mul Real.pi_nonneg, Nat.cast_mul]; congr 1; ring
  have hexp :
      Real.exp (-((sampleScatter x).trace * η₁ +
          (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace) * η₂) -
        (n : ℝ) * (-(1 / 2 : ℝ) * (((d : ℝ) - 1) * Real.log (η₁ - η₂) +
          Real.log (η₁ + ((d : ℝ) - 1) * η₂)))) =
      (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
        Real.exp (-η₁ * (sampleScatter x).trace -
          η₂ * (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace)) := by
    have hsplit :
        -((sampleScatter x).trace * η₁ +
            (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace) * η₂) -
          (n : ℝ) * (-(1 / 2 : ℝ) * (((d : ℝ) - 1) * Real.log (η₁ - η₂) +
            Real.log (η₁ + ((d : ℝ) - 1) * η₂))) =
        Real.log (η₁ - η₂) * (((n * (d - 1) : ℕ) : ℝ) / 2) +
          Real.log (η₁ + ((d : ℝ) - 1) * η₂) * ((n : ℝ) / 2) +
          (-η₁ * (sampleScatter x).trace -
            η₂ * (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    rw [hsplit, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hsub,
      ← Real.rpow_def_of_pos hs]
  rw [hpi, hexp]; ring

/-- Positivity and cone inequalities for the projected Wishart hyperparameters
$\beta_1 = \mathrm{tr}(\mathbf{B})$ and $\beta_2 = \mathbf{1}_d^\top \mathbf{B} \mathbf{1}_d -
\mathrm{tr}(\mathbf{B})$ when $\mathbf{B} \succ 0$ and $d \ge 2$. -/
theorem wishart_projection_hyperparam_pos {d : ℕ} (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    let β₁ := B.trace
    let β₂ := onesDotMulVecOne B - B.trace
    0 < β₁ ∧ -β₁ < β₂ ∧ β₂ < ((d : ℝ) - 1) * β₁ ∧
      0 < β₁ + β₂ ∧ 0 < ((d : ℝ) - 1) * β₁ - β₂ := by
  dsimp only
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hd_card : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have hsum_pos : 0 < onesDotMulVecOne B := by
    rw [onesDotMulVecOne_apply]; exact hB.sum_pos
  have hsum_lt : onesDotMulVecOne B < (d : ℝ) * B.trace := by
    rw [onesDotMulVecOne_apply]
    simpa [Fintype.card_fin] using hB.sum_lt_card_mul_trace hd_card
  have hadd : 0 < B.trace + (onesDotMulVecOne B - B.trace) := by linarith
  have hsub : 0 < ((d : ℝ) - 1) * B.trace - (onesDotMulVecOne B - B.trace) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have htr_pos : 0 < B.trace := (mul_pos_iff_of_pos_left hd_pos).mp (by linarith)
  exact ⟨htr_pos, by linarith, by linarith, hadd, hsub⟩

/-- Algebraic identity equating the Wishart conjugate prior kernel evaluated at
$\boldsymbol{\mathcal{H}} = (\eta_1 - \eta_2)\mathbf{I}_d + \eta_2 \mathbf{1}_d \mathbf{1}_d^\top$
with the unnormalized compound-symmetric prior kernel on $\mathcal{C}_d$. -/
theorem wishart_projection_unnorm_eq {d : ℕ} (hd : 2 ≤ d) (m : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    Real.exp (-(csMatrix d η₁ η₂ * B).trace + (m / 2) * Real.log (csMatrix d η₁ η₂).det) =
      (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
        Real.exp (-B.trace * η₁ - (onesDotMulVecOne B - B.trace) * η₂) := by
  obtain ⟨hsub, hs⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hs
  rw [trace_csMatrix_mul, log_det_csMatrix_of_mem hd hη]
  have hsplit :
      -(B.trace * η₁ + (onesDotMulVecOne B - B.trace) * η₂) +
        (m / 2) * (((d : ℝ) - 1) * Real.log (η₁ - η₂) +
          Real.log (η₁ + ((d : ℝ) - 1) * η₂)) =
      Real.log (η₁ - η₂) * (m * ((d : ℝ) - 1) / 2) +
        Real.log (η₁ + ((d : ℝ) - 1) * η₂) * (m / 2) +
        (-B.trace * η₁ - (onesDotMulVecOne B - B.trace) * η₂) := by ring
  rw [hsplit, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hsub,
    ← Real.rpow_def_of_pos hs]

/-- Normalized Wishart projection formula: multiplying the Wishart prior kernel at
$\boldsymbol{\mathcal{H}}(\eta_1, \eta_2)$ by $Z_d(m, \beta_1, \beta_2)$ gives
`csPrecPriorPDFReal d m β₁ β₂ η₁ η₂` on $\mathcal{C}_d$. -/
theorem wishart_projection_to_cs_prior {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csPriorNormConst d m B.trace (onesDotMulVecOne B - B.trace) *
      Real.exp (-(csMatrix d η₁ η₂ * B).trace + (m / 2) * Real.log (csMatrix d η₁ η₂).det) =
      csPrecPriorPDFReal d m B.trace (onesDotMulVecOne B - B.trace) η₁ η₂ := by
  obtain ⟨hβ₁, hlow, hhigh, _, _⟩ := wishart_projection_hyperparam_pos hd hB
  rw [wishart_projection_unnorm_eq hd m B hη,
    csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη]
  ring

private lemma trace_nonneg_of_posSemidef {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : 0 ≤ S.trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hS.dotProduct_mulVec_nonneg (Pi.single i 1)

private lemma onesDotMulVecOne_nonneg_of_posSemidef {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : 0 ≤ onesDotMulVecOne S := by
  rw [onesDotMulVecOne_apply]
  simpa [dotProduct, Matrix.mulVec] using
    hS.dotProduct_mulVec_nonneg (fun _ : Fin d ↦ (1 : ℝ))

private lemma onesDotMulVecOne_le_card_mul_trace_of_posSemidef {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    onesDotMulVecOne S ≤ (d : ℝ) * S.trace := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / ((d : ℝ) * ((d : ℝ) - 1))
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hδ : 0 < δ := div_pos hε (mul_pos hd_pos hd1)
  have hSδ : (S + δ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hherm : (S + δ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
      ext i j
      have hSsymm : S i j = S j i := by
        simpa [Matrix.conjTranspose_apply] using hS.isHermitian.apply j i
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, hSsymm, eq_comm]
    refine ⟨hherm, fun x hx ↦ ?_⟩
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ x ⬝ᵥ (Matrix.mulVec S x) := by simpa using hS.dotProduct_mulVec_nonneg x
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have h2 : 0 < δ * (x ⬝ᵥ x) := mul_pos hδ hxx
    linarith
  have hlt := hSδ.sum_lt_card_mul_trace (by simpa using hd)
  simp only [Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one] at hlt
  have hdiag_δ : (∑ i : Fin d, ∑ j : Fin d, if i = j then δ else 0) = (d : ℝ) * δ := by simp
  rw [hdiag_δ] at hlt
  rw [onesDotMulVecOne_apply]
  have hδ_eq : (d : ℝ) * ((d : ℝ) * δ) - (d : ℝ) * δ = ε := by
    simp only [δ]
    have hden : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := (mul_pos hd_pos hd1).ne'
    calc (d : ℝ) * ((d : ℝ) * (ε / ((d : ℝ) * ((d : ℝ) - 1)))) -
          (d : ℝ) * (ε / ((d : ℝ) * ((d : ℝ) - 1)))
        = (((d : ℝ) * ((d : ℝ) - 1)) * ε) / ((d : ℝ) * ((d : ℝ) - 1)) := by ring
      _ = ε := mul_div_cancel_left₀ ε hden
  linarith

private lemma csPriorNormConst_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hadd : 0 < β₁ + β₂) (hsub : 0 < ((d : ℝ) - 1) * β₁ - β₂) :
    csPriorNormConst d m β₁ β₂ ≠ 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hg1 : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by positivity
  have hg2 : 0 < (m + 2) / 2 := by positivity
  rw [csPriorNormConst_apply]
  exact div_ne_zero
    (mul_ne_zero (Real.rpow_pos_of_pos hadd _).ne' (Real.rpow_pos_of_pos hsub _).ne')
    (mul_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos hd_pos _).ne' (Real.Gamma_pos_of_pos hg1).ne')
      (Real.Gamma_pos_of_pos hg2).ne')

/-- Compound-symmetric exponential family hyperparameter update rule (Section 3.2):
multiplying `csPrecPriorPDFReal d m β₁ β₂ η₁ η₂` by `csPrecLikelihood n d S η₁ η₂` yields
`csPrecPriorPDFReal d (m + n) (β₁ + tr(S)) (β₂ + (1ᵀ S 1 - tr(S))) η₁ η₂` scaled by
$\pi^{-nd/2} Z_d(m, \beta_1, \beta_2) / Z_d(m + n, \beta_1 + \mathrm{tr}(S),
\beta_2 + (\mathbf{1}^\top S \mathbf{1} - \mathrm{tr}(S)))$. -/
theorem cs_exp_fam_hyperparam_update {n d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁)
    (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (η₁ η₂ : ℝ) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ * csPrecLikelihood n d S η₁ η₂ =
      (Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * csPriorNormConst d m β₁ β₂ /
        csPriorNormConst d (m + (n : ℝ)) (β₁ + S.trace)
          (β₂ + (onesDotMulVecOne S - S.trace))) *
        csPrecPriorPDFReal d (m + (n : ℝ)) (β₁ + S.trace)
          (β₂ + (onesDotMulVecOne S - S.trace)) η₁ η₂ := by
  by_cases hη : (η₁, η₂) ∈ csCone d
  · have hm' : 0 < m + (n : ℝ) := by positivity
    have htr : 0 ≤ S.trace := trace_nonneg_of_posSemidef hS
    have hsum : 0 ≤ onesDotMulVecOne S := onesDotMulVecOne_nonneg_of_posSemidef hS
    have hsum_le : onesDotMulVecOne S ≤ (d : ℝ) * S.trace :=
      onesDotMulVecOne_le_card_mul_trace_of_posSemidef hd hS
    have hβ₁' : 0 < β₁ + S.trace := by linarith
    have hlow' : -(β₁ + S.trace) < β₂ + (onesDotMulVecOne S - S.trace) := by linarith
    have hhigh' : β₂ + (onesDotMulVecOne S - S.trace) < ((d : ℝ) - 1) * (β₁ + S.trace) := by
      linarith
    have hadd' : 0 < (β₁ + S.trace) + (β₂ + (onesDotMulVecOne S - S.trace)) := by linarith
    have hsub' : 0 < ((d : ℝ) - 1) * (β₁ + S.trace) - (β₂ + (onesDotMulVecOne S - S.trace)) := by
      linarith
    have hZ_ne : csPriorNormConst d (m + (n : ℝ)) (β₁ + S.trace)
        (β₂ + (onesDotMulVecOne S - S.trace)) ≠ 0 :=
      csPriorNormConst_ne_zero hd hm' hadd' hsub'
    rw [csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη,
      csPrecPriorPDFReal_of_mem hd hm' hβ₁' hlow' hhigh' hη,
      csPrecLikelihood_apply]
    obtain ⟨hsub, hs⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
    dsimp only at hsub hs
    have hrpow1 :
        (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
          (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) =
        (η₁ - η₂) ^ ((m + (n : ℝ)) * ((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hsub]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    have hrpow2 :
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
          (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) =
        (η₁ + ((d : ℝ) - 1) * η₂) ^ ((m + (n : ℝ)) / 2) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    have hexp :
        Real.exp (-β₁ * η₁ - β₂ * η₂) *
          Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace)) =
        Real.exp (-(β₁ + S.trace) * η₁ - (β₂ + (onesDotMulVecOne S - S.trace)) * η₂) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (csPriorNormConst d m β₁ β₂ *
            (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
            Real.exp (-β₁ * η₁ - β₂ * η₂)) *
          (Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) *
            (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2) *
            Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace)))
        = Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * csPriorNormConst d m β₁ β₂ *
            ((η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) *
              (η₁ - η₂) ^ (((n * (d - 1) : ℕ) : ℝ) / 2)) *
            ((η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) *
              (η₁ + ((d : ℝ) - 1) * η₂) ^ ((n : ℝ) / 2)) *
            (Real.exp (-β₁ * η₁ - β₂ * η₂) *
              Real.exp (-η₁ * S.trace - η₂ * (onesDotMulVecOne S - S.trace))) := by ring
      _ = Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * csPriorNormConst d m β₁ β₂ *
            (η₁ - η₂) ^ ((m + (n : ℝ)) * ((d : ℝ) - 1) / 2) *
            (η₁ + ((d : ℝ) - 1) * η₂) ^ ((m + (n : ℝ)) / 2) *
            Real.exp (-(β₁ + S.trace) * η₁ - (β₂ + (onesDotMulVecOne S - S.trace)) * η₂) := by
          rw [hrpow1, hrpow2, hexp]
      _ = (Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * csPriorNormConst d m β₁ β₂ /
            csPriorNormConst d (m + (n : ℝ)) (β₁ + S.trace)
              (β₂ + (onesDotMulVecOne S - S.trace))) *
            (csPriorNormConst d (m + (n : ℝ)) (β₁ + S.trace)
              (β₂ + (onesDotMulVecOne S - S.trace)) *
              (η₁ - η₂) ^ ((m + (n : ℝ)) * ((d : ℝ) - 1) / 2) *
              (η₁ + ((d : ℝ) - 1) * η₂) ^ ((m + (n : ℝ)) / 2) *
              Real.exp (-(β₁ + S.trace) * η₁ -
                (β₂ + (onesDotMulVecOne S - S.trace)) * η₂)) := by
          field_simp [hZ_ne]
  · simp [csPrecPriorPDFReal_of_not_mem_cone hη]

private lemma sampleScatter_posSemidef {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleScatter x).PosSemidef := by
  rw [sampleScatter_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.vecMulVec_mulVec,
      dotProduct_smul]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [dotProduct_comm v (x i).ofLp]
    exact mul_self_nonneg ((x i).ofLp ⬝ᵥ v)

/-- Specialization of `cs_exp_fam_hyperparam_update` to the sample scatter matrix
$\mathbf{s}_n = \sum_{i=1}^n \mathbf{x}_i \mathbf{x}_i^\top$. -/
theorem cs_exp_fam_hyperparam_update_sampleScatter {n d : ℕ} (hd : 2 ≤ d)
    {m β₁ β₂ : ℝ} (hm : 0 < m) (hβ₁ : 0 < β₁)
    (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ * csPrecLikelihood n d (sampleScatter x) η₁ η₂ =
      (Real.pi ^ (-((n * d : ℕ) : ℝ) / 2) * csPriorNormConst d m β₁ β₂ /
        csPriorNormConst d (m + (n : ℝ)) (β₁ + (sampleScatter x).trace)
          (β₂ + (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace))) *
        csPrecPriorPDFReal d (m + (n : ℝ)) (β₁ + (sampleScatter x).trace)
          (β₂ + (onesDotMulVecOne (sampleScatter x) - (sampleScatter x).trace)) η₁ η₂ :=
  cs_exp_fam_hyperparam_update hd hm hβ₁ hlow hhigh (sampleScatter_posSemidef x) η₁ η₂

end CompoundSymmetrySubmodel

end Papers.arxiv_2212_13612
