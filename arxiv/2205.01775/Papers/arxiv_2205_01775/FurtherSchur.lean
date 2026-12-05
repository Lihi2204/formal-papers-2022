module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Further Schur Complement Reduction and Regularization Parameter Selection

This module formalizes Section 5.1.1 (*Further Schur complement reduction*,
`\label{sec:further_schur}`) and the Section 4 regularization parameter and stopping rules of
Cipolla and Gondzio (`arXiv:2205.01775v1`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2205_01775.furtherSchurL1`: the doubly regularized further Schur complement
  $L_1(\Theta) = -(\delta I + A (\rho I + (\delta I + (\Theta^{-1} + \rho I)^{-1})^{-1})^{-1} A^T)$
  for $H = 0$.
* `Papers.arxiv_2205_01775.furtherSchurL2`: the standard regularized further Schur complement
  $L_2(\Theta) = -(\delta I + A (\rho I + \Theta^{-1})^{-1} A^T)$ for $H = 0$.
* `Papers.arxiv_2205_01775.furtherSchurDelta1` and `Papers.arxiv_2205_01775.furtherSchurDelta2`:
  the diagonal difference matrices $\Delta_{1,\widehat{\Theta},\Theta}$ and
  $\Delta_{2,\widehat{\Theta},\Theta}$ between two interior-point iterations.
* `Papers.arxiv_2205_01775.absMatrix`: the entrywise absolute value $|M|$ of a real matrix $M$.
* `Papers.arxiv_2205_01775.matrixInftyNorm`: the canonical Mathlib $\ell_\infty$ operator norm
  $\|M\|_\infty$ (`Matrix.linftyOpNormedAddCommGroup`).
* `Papers.arxiv_2205_01775.ipmRegParam`: the practical regularization parameter
  $\rho = \max\{1 / \max\{\|A\|_\infty, \|H\|_\infty\}, 10^{-10}\}$ (`\eqref{eq:regularizion_par}`).
* `Papers.arxiv_2205_01775.ipmStoppingCriterion`: the relative primal-dual feasibility and
  complementarity stopping criterion.

## Main results

* `furtherSchurL1_sub_eq` and `furtherSchurL2_sub_eq`: exact congruence decompositions
  $L_k(\widehat{\Theta}) - L_k(\Theta) = A \Delta_{k,\widehat{\Theta},\Theta} A^T$ for $k = 1, 2$.
* `furtherSchurDelta1_diag_eq`, `abs_furtherSchurDelta1_le`, and `abs_furtherSchurDelta1_lt`:
  exact diagonal factorization and entrywise damping factor $(1 + \rho\delta)^{-2} < 1$.
* `posSemidef_inner_nonneg`, `inner_le_l2OpNorm`, `posSemidef_l2OpNorm_le_of_inner_le`,
  `posSemidef_l2OpNorm_eq_iSup_rayleigh`, and `posSemidef_exists_unit_vector_inner_eq_l2OpNorm`:
  Rayleigh-quotient characterization of the Euclidean operator norm on symmetric positive
  semidefinite matrices.
* `l2OpNorm_furtherSchur_abs_le`, `l2OpNorm_furtherSchur_abs_lt`, `l2OpNorm_furtherSchurL1_sub_le`,
  and `l2OpNorm_furtherSchurL1_sub_lt`: spectral norm damping for $A |\Delta_1| A^T$ and
  $L_1(\widehat{\Theta}) - L_1(\Theta)$ relative to $A |\Delta_2| A^T$, valid unconditionally in
  non-strict form even for rank-deficient $A$ and strictly whenever $A |\Delta_2| A^T \ne 0$.
* `ipmRegParam_pos`, `le_ipmRegParam`, `ipmRegParam_eq_max_of_ne_zero`, and
  `ipmStoppingCriterion_zero_of_nonneg`: positivity of the regularization parameter and exact
  optimality equivalence at zero tolerance.

## Source correspondence

* Section 4 (`Reg_Aug_IPM.tex`, lines 813–820): `ipmStoppingCriterion`, `matrixInftyNorm`,
  `ipmRegParam`.
* Section 5.1.1 (`Reg_Aug_IPM.tex`, lines 1282–1344): `furtherSchurL1`, `furtherSchurL2`,
  `furtherSchurDelta1`, `furtherSchurDelta2`, and the entrywise and spectral damping bounds.

## Formalization notes

* In the source proof of the spectral norm bound (`Reg_Aug_IPM.tex`, lines 1336–1338), the
  Rayleigh quotient is divided by $\mathbf{x}^T A A^T \mathbf{x}$, which vanishes on $\ker(A^T)$
  when $A$ is rank-deficient. Comparing the quadratic forms directly avoids division by
  $\mathbf{x}^T A A^T \mathbf{x}$ and establishes the $(1 + \rho\delta)^{-2}$ damping bound for
  arbitrary (possibly rank-deficient or zero) matrices $A$.
* Strict inequality $\|A |\Delta_1| A^T\|_2 < \|A |\Delta_2| A^T\|_2$ requires
  $A |\Delta_2| A^T \ne 0$ (for example, $A \ne 0$ with $\widehat{\theta}_i \ne \theta_i$ for all
  $i$, or $\ker(A) = \{0\}$ with $\widehat{\theta} \ne \theta$); when $A |\Delta_2| A^T = 0$, both
  norms equal $0$.
-/

public section

namespace Papers.arxiv_2205_01775

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal

section FurtherSchurDefs

variable {m₁ d₁ : ℕ}

/-- Doubly regularized further Schur complement matrix $L_1(\Theta)$ for $H = 0$, where `θ i`
represents $\Theta_{ii}^{-1}$. -/
noncomputable def furtherSchurL1 (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin m₁) (Fin m₁) ℝ :=
  -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + (δ + (θ i + ρ)⁻¹)⁻¹)⁻¹) * Aᵀ)

theorem furtherSchurL1_def (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    furtherSchurL1 A ρ δ θ =
      -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + (δ + (θ i + ρ)⁻¹)⁻¹)⁻¹) * Aᵀ) := by
  rfl

@[simp, grind =]
theorem furtherSchurL1_apply (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i j : Fin m₁) :
    furtherSchurL1 A ρ δ θ i j =
      -((if i = j then δ else 0) +
        ∑ k, A i k * (ρ + (δ + (θ k + ρ)⁻¹)⁻¹)⁻¹ * A j k) := by
  rw [furtherSchurL1_def]
  simp [Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply, mul_comm, mul_left_comm]

/-- Standard regularized further Schur complement matrix $L_2(\Theta)$ for $H = 0$, where `θ i`
represents $\Theta_{ii}^{-1}$. -/
noncomputable def furtherSchurL2 (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    Matrix (Fin m₁) (Fin m₁) ℝ :=
  -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + θ i)⁻¹) * Aᵀ)

theorem furtherSchurL2_def (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ) :
    furtherSchurL2 A ρ δ θ =
      -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + θ i)⁻¹) * Aᵀ) := by
  rfl

@[simp, grind =]
theorem furtherSchurL2_apply (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ) (θ : Fin d₁ → ℝ)
    (i j : Fin m₁) :
    furtherSchurL2 A ρ δ θ i j =
      -((if i = j then δ else 0) + ∑ k, A i k * (ρ + θ k)⁻¹ * A j k) := by
  rw [furtherSchurL2_def]
  simp [Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply, mul_comm, mul_left_comm]

/-- Diagonal scaling variation matrix $\Delta_{1,\widehat{\Theta},\Theta}$ appearing in
$L_1(\widehat{\Theta}) - L_1(\Theta)$. -/
noncomputable def furtherSchurDelta1 (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.diagonal fun i ↦
    (ρ + (δ + (ρ + θ i)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + θHat i)⁻¹)⁻¹)⁻¹

theorem furtherSchurDelta1_def (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    furtherSchurDelta1 ρ δ θHat θ =
      Matrix.diagonal fun i ↦
        (ρ + (δ + (ρ + θ i)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + θHat i)⁻¹)⁻¹)⁻¹ := by
  rfl

@[simp, grind =]
theorem furtherSchurDelta1_apply (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    furtherSchurDelta1 ρ δ θHat θ i j =
      if i = j then (ρ + (δ + (ρ + θ i)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + θHat i)⁻¹)⁻¹)⁻¹ else 0 := by
  rw [furtherSchurDelta1_def, Matrix.diagonal_apply]

/-- Diagonal scaling variation matrix $\Delta_{2,\widehat{\Theta},\Theta}$ appearing in
$L_2(\widehat{\Theta}) - L_2(\Theta)$. -/
noncomputable def furtherSchurDelta2 (ρ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.diagonal fun i ↦ (ρ + θ i)⁻¹ - (ρ + θHat i)⁻¹

theorem furtherSchurDelta2_def (ρ : ℝ) (θHat θ : Fin d₁ → ℝ) :
    furtherSchurDelta2 ρ θHat θ = Matrix.diagonal fun i ↦ (ρ + θ i)⁻¹ - (ρ + θHat i)⁻¹ := by
  rfl

@[simp, grind =]
theorem furtherSchurDelta2_apply (ρ : ℝ) (θHat θ : Fin d₁ → ℝ) (i j : Fin d₁) :
    furtherSchurDelta2 ρ θHat θ i j =
      if i = j then (ρ + θ i)⁻¹ - (ρ + θHat i)⁻¹ else 0 := by
  rw [furtherSchurDelta2_def, Matrix.diagonal_apply]

/-- Entrywise absolute value $|M|$ of a real matrix $M$. -/
noncomputable def absMatrix {ι κ : Type*} (M : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ |M i j|

theorem absMatrix_def {ι κ : Type*} (M : Matrix ι κ ℝ) :
    absMatrix M = Matrix.of fun i j ↦ |M i j| := by
  rfl

@[simp, grind =]
theorem absMatrix_apply {ι κ : Type*} (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    absMatrix M i j = |M i j| := by
  rfl

@[simp, grind =]
theorem absMatrix_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    absMatrix (Matrix.diagonal d) = Matrix.diagonal fun i ↦ |d i| := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

@[simp, grind =]
theorem absMatrix_transpose {ι κ : Type*} (M : Matrix ι κ ℝ) :
    absMatrix Mᵀ = (absMatrix M)ᵀ := by
  ext i j
  simp

@[simp, grind =]
theorem absMatrix_zero {ι κ : Type*} :
    absMatrix (0 : Matrix ι κ ℝ) = 0 := by
  ext i j
  simp

/-- Congruence decomposition of the difference $L_1(\widehat{\Theta}) - L_1(\Theta)$. -/
theorem furtherSchurL1_sub_eq (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) :
    furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ =
      A * furtherSchurDelta1 ρ δ θHat θ * Aᵀ := by
  rw [furtherSchurL1_def, furtherSchurL1_def, furtherSchurDelta1_def]
  have hdiag :
      (Matrix.diagonal fun i ↦ (ρ + (δ + (θ i + ρ)⁻¹)⁻¹)⁻¹) -
        (Matrix.diagonal fun i ↦ (ρ + (δ + (θHat i + ρ)⁻¹)⁻¹)⁻¹) =
      Matrix.diagonal fun i ↦
        (ρ + (δ + (ρ + θ i)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + θHat i)⁻¹)⁻¹)⁻¹ := by
    ext i j
    by_cases hij : i = j <;> simp [hij, add_comm]
  calc
    -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + (δ + (θHat i + ρ)⁻¹)⁻¹)⁻¹) * Aᵀ) -
        -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + (δ + (θ i + ρ)⁻¹)⁻¹)⁻¹) * Aᵀ)
      = A * (Matrix.diagonal (fun i ↦ (ρ + (δ + (θ i + ρ)⁻¹)⁻¹)⁻¹) -
          Matrix.diagonal (fun i ↦ (ρ + (δ + (θHat i + ρ)⁻¹)⁻¹)⁻¹)) * Aᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel
    _ = A * (Matrix.diagonal fun i ↦
          (ρ + (δ + (ρ + θ i)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + θHat i)⁻¹)⁻¹)⁻¹) * Aᵀ := by
        rw [hdiag]

/-- Congruence decomposition of the difference $L_2(\widehat{\Theta}) - L_2(\Theta)$. -/
theorem furtherSchurL2_sub_eq (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) :
    furtherSchurL2 A ρ δ θHat - furtherSchurL2 A ρ δ θ =
      A * furtherSchurDelta2 ρ θHat θ * Aᵀ := by
  rw [furtherSchurL2_def, furtherSchurL2_def, furtherSchurDelta2_def]
  have hdiag :
      (Matrix.diagonal fun i ↦ (ρ + θ i)⁻¹) - (Matrix.diagonal fun i ↦ (ρ + θHat i)⁻¹) =
        Matrix.diagonal fun i ↦ (ρ + θ i)⁻¹ - (ρ + θHat i)⁻¹ := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + θHat i)⁻¹) * Aᵀ) -
        -(δ • 1 + A * Matrix.diagonal (fun i ↦ (ρ + θ i)⁻¹) * Aᵀ)
      = A * (Matrix.diagonal (fun i ↦ (ρ + θ i)⁻¹) -
          Matrix.diagonal (fun i ↦ (ρ + θHat i)⁻¹)) * Aᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel
    _ = A * (Matrix.diagonal fun i ↦ (ρ + θ i)⁻¹ - (ρ + θHat i)⁻¹) * Aᵀ := by
        rw [hdiag]

end FurtherSchurDefs

section DiagonalDamping

private lemma scalar_delta1_eq {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ρ + (δ + (ρ + a)⁻¹)⁻¹)⁻¹ - (ρ + (δ + (ρ + b)⁻¹)⁻¹)⁻¹ =
      (1 / ((ρ * (δ + (b + ρ)⁻¹) + 1) * (ρ * (δ + (a + ρ)⁻¹) + 1))) *
        ((b - a) / ((b + ρ) * (a + ρ))) := by
  have haρ : 0 < a + ρ := by positivity
  have hbρ : 0 < b + ρ := by positivity
  have hρa : 0 < ρ + a := by positivity
  have hρb : 0 < ρ + b := by positivity
  have hda : 0 < δ + (ρ + a)⁻¹ := by positivity
  have hdb : 0 < δ + (ρ + b)⁻¹ := by positivity
  have hda' : 0 < δ + (a + ρ)⁻¹ := by positivity
  have hdb' : 0 < δ + (b + ρ)⁻¹ := by positivity
  have h1 : 0 < ρ + (δ + (ρ + a)⁻¹)⁻¹ := by positivity
  have h2 : 0 < ρ + (δ + (ρ + b)⁻¹)⁻¹ := by positivity
  have h3 : 0 < ρ * (δ + (b + ρ)⁻¹) + 1 := by positivity
  have h4 : 0 < ρ * (δ + (a + ρ)⁻¹) + 1 := by positivity
  field_simp
  ring

private lemma scalar_damping_factor_lt {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / ((ρ * (δ + (b + ρ)⁻¹) + 1) * (ρ * (δ + (a + ρ)⁻¹) + 1)) < 1 / (1 + ρ * δ) ^ 2 := by
  have haρ : 0 < a + ρ := by positivity
  have hbρ : 0 < b + ρ := by positivity
  have h1 : 1 + ρ * δ < ρ * (δ + (b + ρ)⁻¹) + 1 := by
    have hinv : 0 < ρ * (b + ρ)⁻¹ := by positivity
    linarith
  have h2 : 1 + ρ * δ < ρ * (δ + (a + ρ)⁻¹) + 1 := by
    have hinv : 0 < ρ * (a + ρ)⁻¹ := by positivity
    linarith
  have hpos : 0 < (1 + ρ * δ) ^ 2 := by positivity
  have hprod :
      (1 + ρ * δ) ^ 2 < (ρ * (δ + (b + ρ)⁻¹) + 1) * (ρ * (δ + (a + ρ)⁻¹) + 1) := by
    rw [sq]
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  exact one_div_lt_one_div_of_lt hpos hprod

/-- Exact factorization of the diagonal entries of $\Delta_{1,\widehat{\Theta},\Theta}$. -/
theorem furtherSchurDelta1_diag_eq {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (i : Fin d₁) :
    (furtherSchurDelta1 ρ δ θHat θ) i i =
      (1 / ((ρ * (δ + (θHat i + ρ)⁻¹) + 1) * (ρ * (δ + (θ i + ρ)⁻¹) + 1))) *
        ((θHat i - θ i) / ((θHat i + ρ) * (θ i + ρ))) := by
  simp only [furtherSchurDelta1_apply, ↓reduceIte]
  exact scalar_delta1_eq hρ hδ (hθ i) (hθHat i)

/-- Exact factorization of the diagonal entries of $\Delta_{2,\widehat{\Theta},\Theta}$. -/
theorem furtherSchurDelta2_diag_eq {d₁ : ℕ} (ρ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (i : Fin d₁) :
    (furtherSchurDelta2 ρ θHat θ) i i = (θHat i - θ i) / ((θHat i + ρ) * (θ i + ρ)) := by
  have h1 : 0 < θ i + ρ := by linarith [hθ i]
  have h2 : 0 < θHat i + ρ := by linarith [hθHat i]
  have h3 : 0 < ρ + θ i := by linarith [hθ i]
  have h4 : 0 < ρ + θHat i := by linarith [hθHat i]
  simp only [furtherSchurDelta2_apply, ↓reduceIte]
  field_simp
  ring

/-- Entrywise damping bound with explicit factor $(1 + \rho\delta)^{-2}$ on the diagonal of
$\Delta_{1,\widehat{\Theta},\Theta}$. -/
theorem abs_furtherSchurDelta1_le {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (i : Fin d₁) :
    |(furtherSchurDelta1 ρ δ θHat θ) i i| ≤
      (1 / (1 + ρ * δ) ^ 2) * |(furtherSchurDelta2 ρ θHat θ) i i| := by
  rw [furtherSchurDelta1_diag_eq ρ δ θHat θ hρ hδ hθ hθHat i,
    furtherSchurDelta2_diag_eq ρ θHat θ hρ hθ hθHat i, abs_mul]
  have h1 : 0 < θ i + ρ := by linarith [hθ i]
  have h2 : 0 < θHat i + ρ := by linarith [hθHat i]
  have hden : 0 < (ρ * (δ + (θHat i + ρ)⁻¹) + 1) * (ρ * (δ + (θ i + ρ)⁻¹) + 1) := by
    positivity
  rw [abs_of_pos (one_div_pos.mpr hden)]
  exact mul_le_mul_of_nonneg_right
    (scalar_damping_factor_lt hρ hδ (hθ i) (hθHat i)).le (abs_nonneg _)

/-- Unscaled entrywise damping bound $|(\Delta_{1,\widehat{\Theta},\Theta})_{ii}| \le
|(\Delta_{2,\widehat{\Theta},\Theta})_{ii}|$. -/
theorem abs_furtherSchurDelta1_le_delta2 {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (i : Fin d₁) :
    |(furtherSchurDelta1 ρ δ θHat θ) i i| ≤ |(furtherSchurDelta2 ρ θHat θ) i i| := by
  have hle := abs_furtherSchurDelta1_le ρ δ θHat θ hρ hδ hθ hθHat i
  have hsq : 1 ≤ (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  calc
    |(furtherSchurDelta1 ρ δ θHat θ) i i|
      ≤ (1 / (1 + ρ * δ) ^ 2) * |(furtherSchurDelta2 ρ θHat θ) i i| := hle
    _ ≤ 1 * |(furtherSchurDelta2 ρ θHat θ) i i| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    _ = |(furtherSchurDelta2 ρ θHat θ) i i| := one_mul _

/-- Strict entrywise damping bound when $\widehat{\theta}_i \ne \theta_i$. -/
theorem abs_furtherSchurDelta1_lt {d₁ : ℕ} (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    {i : Fin d₁} (hne : θHat i ≠ θ i) :
    |(furtherSchurDelta1 ρ δ θHat θ) i i| < |(furtherSchurDelta2 ρ θHat θ) i i| := by
  have hle := abs_furtherSchurDelta1_le ρ δ θHat θ hρ hδ hθ hθHat i
  have h1 : 0 < θ i + ρ := by linarith [hθ i]
  have h2 : 0 < θHat i + ρ := by linarith [hθHat i]
  have hnum : θHat i - θ i ≠ 0 := sub_ne_zero.mpr hne
  have hpos2 : 0 < |(furtherSchurDelta2 ρ θHat θ) i i| := by
    rw [furtherSchurDelta2_diag_eq ρ θHat θ hρ hθ hθHat i, abs_pos]
    exact div_ne_zero hnum (mul_pos h2 h1).ne'
  have hsq : 1 < (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  calc
    |(furtherSchurDelta1 ρ δ θHat θ) i i|
      ≤ (1 / (1 + ρ * δ) ^ 2) * |(furtherSchurDelta2 ρ θHat θ) i i| := hle
    _ < 1 * |(furtherSchurDelta2 ρ θHat θ) i i| := mul_lt_mul_of_pos_right hfac hpos2
    _ = |(furtherSchurDelta2 ρ θHat θ) i i| := one_mul _

end DiagonalDamping

section RayleighAndSpectralDamping

variable {m₁ d₁ : ℕ}

private lemma inner_toEuclideanLin (M : Matrix (Fin m₁) (Fin m₁) ℝ)
    (x y : EuclideanSpace ℝ (Fin m₁)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    star_trivial, dotProduct_comm]

/-- Nonnegativity of the quadratic form $\langle x, M x\rangle$ for a symmetric positive
semidefinite matrix $M$. -/
theorem posSemidef_inner_nonneg {M : Matrix (Fin m₁) (Fin m₁) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin m₁)) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin]
  simpa using hM.dotProduct_mulVec_nonneg x.ofLp

/-- Upper bound $\langle x, M x\rangle \le \|M\|_2 \|x\|_2^2$ for any square matrix $M$. -/
theorem inner_le_l2OpNorm (M : Matrix (Fin m₁) (Fin m₁) ℝ) (x : EuclideanSpace ℝ (Fin m₁)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖M‖ * ‖x‖ ^ 2 := by
  calc
    ⟪x, M.toEuclideanLin x⟫_ℝ
      ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm x (M.toEuclideanLin x)
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := by
        gcongr
        exact M.l2_opNorm_mulVec x
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- Spectral norm upper bound from a quadratic-form bound on a symmetric positive semidefinite
matrix. -/
theorem posSemidef_l2OpNorm_le_of_inner_le {M : Matrix (Fin m₁) (Fin m₁) ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ (Fin m₁), ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2) :
    ‖M‖ ≤ c := by
  let T := Matrix.toEuclideanCLM (n := Fin m₁) (𝕜 := ℝ) M
  have hTsym : (T : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  rw [Matrix.cstar_norm_def, T.norm_eq_iSup_rayleighQuotient hTsym]
  refine ciSup_le fun x ↦ ?_
  have hnn : 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := posSemidef_inner_nonneg hM x
  have hrq : T.rayleighQuotient x = ⟪x, M.toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      real_inner_comm, T]
    rfl
  rw [hrq, abs_of_nonneg (div_nonneg hnn (sq_nonneg _))]
  by_cases hx : x = 0
  · simp [hx, hc]
  · have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    exact (div_le_iff₀ hx2).mpr (h x)

/-- Rayleigh-quotient supremum identity for the Euclidean operator norm of a symmetric positive
semidefinite matrix. -/
theorem posSemidef_l2OpNorm_eq_iSup_rayleigh {M : Matrix (Fin m₁) (Fin m₁) ℝ} (hM : M.PosSemidef) :
    ‖M‖ = ⨆ x : EuclideanSpace ℝ (Fin m₁), ⟪x, M.toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2 := by
  have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin m₁) ↦
      ⟪x, M.toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2) := by
    refine ⟨‖M‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : y = 0
    · simp [hy]
    · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hy))).mpr (inner_le_l2OpNorm M y)
  refine le_antisymm ?_ ?_
  · refine posSemidef_l2OpNorm_le_of_inner_le hM ?_ fun x ↦ ?_
    · exact le_ciSup_of_le hbdd 0 (by simp)
    · by_cases hx : x = 0
      · simp [hx]
      · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp (le_ciSup hbdd x)
  · refine ciSup_le fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (inner_le_l2OpNorm M x)

/-- Attainment of the Euclidean operator norm at a unit vector for a nonempty symmetric positive
semidefinite matrix. -/
theorem posSemidef_exists_unit_vector_inner_eq_l2OpNorm {M : Matrix (Fin m₁) (Fin m₁) ℝ}
    (hM : M.PosSemidef) [Nonempty (Fin m₁)] :
    ∃ x : EuclideanSpace ℝ (Fin m₁), ‖x‖ = 1 ∧ ⟪x, M.toEuclideanLin x⟫_ℝ = ‖M‖ := by
  let f : EuclideanSpace ℝ (Fin m₁) → ℝ := fun x ↦ ⟪x, M.toEuclideanLin x⟫_ℝ
  have hfcont : Continuous f := by fun_prop
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin m₁)) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m₁)) 1).Nonempty :=
    ⟨PiLp.single 2 (Classical.arbitrary (Fin m₁)) 1, by simp [PiLp.norm_single]⟩
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := hcomp.exists_isMaxOn hne hfcont.continuousOn
  have hx₀norm : ‖x₀‖ = 1 := by simpa using hx₀mem
  refine ⟨x₀, hx₀norm, le_antisymm ?_ ?_⟩
  · simpa [hx₀norm] using inner_le_l2OpNorm M x₀
  · refine posSemidef_l2OpNorm_le_of_inner_le hM (posSemidef_inner_nonneg hM x₀) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m₁)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hynorm.ne']
      have hmax : f (‖y‖⁻¹ • y) ≤ f x₀ := hx₀max hu
      have hscale : f (‖y‖⁻¹ • y) = (‖y‖ ^ 2)⁻¹ * f y := by
        simp only [f, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hscale, inv_mul_le_iff₀ (sq_pos_of_pos hynorm), mul_comm (‖y‖ ^ 2)] at hmax
      exact hmax

/-- Quadratic form identity for $A \, \mathrm{diag}(d) \, A^T$. -/
theorem quadForm_mul_diagonal_mul_transpose (A : Matrix (Fin m₁) (Fin d₁) ℝ) (d : Fin d₁ → ℝ)
    (x : EuclideanSpace ℝ (Fin m₁)) :
    ⟪x, (A * Matrix.diagonal d * Aᵀ).toEuclideanLin x⟫_ℝ =
      ∑ i, d i * ((Aᵀ *ᵥ x.ofLp) i) ^ 2 := by
  rw [inner_toEuclideanLin]
  have hmul :
      (A * Matrix.diagonal d * Aᵀ) *ᵥ x.ofLp = A *ᵥ (Matrix.diagonal d *ᵥ (Aᵀ *ᵥ x.ofLp)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isHermitian_mul_diagonal_mul_transpose (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (d : Fin d₁ → ℝ) :
    (A * Matrix.diagonal d * Aᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Symmetry and positive semidefiniteness of $A \, \mathrm{diag}(d) \, A^T$ whenever all
diagonal entries $d_i$ are nonnegative. -/
theorem posSemidef_mul_diagonal_mul_transpose (A : Matrix (Fin m₁) (Fin d₁) ℝ) (d : Fin d₁ → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    (A * Matrix.diagonal d * Aᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_mul_diagonal_mul_transpose A d) fun x ↦ ?_
  have hqf := quadForm_mul_diagonal_mul_transpose A d (WithLp.toLp 2 x)
  rw [inner_toEuclideanLin] at hqf
  simpa [hqf] using Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

private lemma absDelta1_matrix_eq (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) :
    A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ =
      A * Matrix.diagonal (fun i ↦ |(furtherSchurDelta1 ρ δ θHat θ) i i|) * Aᵀ := by
  rw [furtherSchurDelta1_def, absMatrix_diagonal]
  simp

private lemma absDelta2_matrix_eq (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ : ℝ)
    (θHat θ : Fin d₁ → ℝ) :
    A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ =
      A * Matrix.diagonal (fun i ↦ |(furtherSchurDelta2 ρ θHat θ) i i|) * Aᵀ := by
  rw [furtherSchurDelta2_def, absMatrix_diagonal]
  simp

/-- Spectral norm damping bound with explicit factor $(1 + \rho\delta)^{-2}$ for
$A |\Delta_{1,\widehat{\Theta},\Theta}| A^T$ versus $A |\Delta_{2,\widehat{\Theta},\Theta}| A^T$,
valid unconditionally even when $A$ is rank-deficient. -/
theorem l2OpNorm_furtherSchur_abs_le (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ ≤
      (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  rw [absDelta1_matrix_eq, absDelta2_matrix_eq]
  set M₁ := A * Matrix.diagonal (fun i ↦ |(furtherSchurDelta1 ρ δ θHat θ) i i|) * Aᵀ
  set M₂ := A * Matrix.diagonal (fun i ↦ |(furtherSchurDelta2 ρ θHat θ) i i|) * Aᵀ
  have hM₁ : M₁.PosSemidef :=
    posSemidef_mul_diagonal_mul_transpose A _ fun i ↦ abs_nonneg _
  have hM₂ : M₂.PosSemidef :=
    posSemidef_mul_diagonal_mul_transpose A _ fun i ↦ abs_nonneg _
  refine posSemidef_l2OpNorm_le_of_inner_le hM₁ (by positivity) fun x ↦ ?_
  calc
    ⟪x, M₁.toEuclideanLin x⟫_ℝ
      = ∑ i, |(furtherSchurDelta1 ρ δ θHat θ) i i| * ((Aᵀ *ᵥ x.ofLp) i) ^ 2 :=
        quadForm_mul_diagonal_mul_transpose A _ x
    _ ≤ ∑ i, ((1 / (1 + ρ * δ) ^ 2) * |(furtherSchurDelta2 ρ θHat θ) i i|) *
          ((Aᵀ *ᵥ x.ofLp) i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (abs_furtherSchurDelta1_le ρ δ θHat θ hρ hδ hθ hθHat i) (sq_nonneg _)
    _ = (1 / (1 + ρ * δ) ^ 2) *
          ∑ i, |(furtherSchurDelta2 ρ θHat θ) i i| * ((Aᵀ *ᵥ x.ofLp) i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (1 / (1 + ρ * δ) ^ 2) * ⟪x, M₂.toEuclideanLin x⟫_ℝ := by
        rw [quadForm_mul_diagonal_mul_transpose A _ x]
    _ ≤ (1 / (1 + ρ * δ) ^ 2) * (‖M₂‖ * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (inner_le_l2OpNorm M₂ x) (by positivity)
    _ = ((1 / (1 + ρ * δ) ^ 2) * ‖M₂‖) * ‖x‖ ^ 2 := by ring

/-- Unscaled spectral norm damping bound $\|A |\Delta_{1,\widehat{\Theta},\Theta}| A^T\|_2 \le
\|A |\Delta_{2,\widehat{\Theta},\Theta}| A^T\|_2$. -/
theorem l2OpNorm_furtherSchur_abs_le_delta2 (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ ≤
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hle := l2OpNorm_furtherSchur_abs_le A ρ δ θHat θ hρ hδ hθ hθHat
  have hsq : 1 ≤ (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  calc
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖
      ≤ (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := hle
    _ ≤ 1 * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ = ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := one_mul _

/-- Strict spectral norm damping bound when $A |\Delta_{2,\widehat{\Theta},\Theta}| A^T \ne 0$. -/
theorem l2OpNorm_furtherSchur_abs_lt (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hM₂ : A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ ≠ 0) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hle := l2OpNorm_furtherSchur_abs_le A ρ δ θHat θ hρ hδ hθ hθHat
  have hpos : 0 < ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := norm_pos_iff.mpr hM₂
  have hsq : 1 < (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  calc
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖
      ≤ (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := hle
    _ < 1 * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ :=
        mul_lt_mul_of_pos_right hfac hpos
    _ = ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := one_mul _

private lemma absDelta2_mul_transpose_ne_zero_of_exists (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hex : ∃ i, θHat i ≠ θ i ∧ ∃ j, A j i ≠ 0) :
    A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ ≠ 0 := by
  obtain ⟨i₀, hi₀, j₀, hj₀⟩ := hex
  intro hzero
  let e : EuclideanSpace ℝ (Fin m₁) := PiLp.single 2 j₀ 1
  have hqf : ⟪e, (A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ).toEuclideanLin e⟫_ℝ = 0 := by
    simp [hzero]
  rw [absDelta2_matrix_eq, quadForm_mul_diagonal_mul_transpose] at hqf
  have hnonneg : ∀ i ∈ Finset.univ,
      0 ≤ |(furtherSchurDelta2 ρ θHat θ) i i| * ((Aᵀ *ᵥ e.ofLp) i) ^ 2 :=
    fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hqf i₀ (Finset.mem_univ i₀)
  have h1 : 0 < θ i₀ + ρ := by linarith [hθ i₀]
  have h2 : 0 < θHat i₀ + ρ := by linarith [hθHat i₀]
  have hd2 : 0 < |(furtherSchurDelta2 ρ θHat θ) i₀ i₀| := by
    rw [furtherSchurDelta2_diag_eq ρ θHat θ hρ hθ hθHat i₀, abs_pos]
    exact div_ne_zero (sub_ne_zero.mpr hi₀) (mul_pos h2 h1).ne'
  have hAe : (Aᵀ *ᵥ e.ofLp) i₀ = A j₀ i₀ := by
    simp [e, Matrix.mulVec_single]
  rw [hAe] at hterm
  rcases mul_eq_zero.mp hterm with h | h
  · exact hd2.ne' h
  · exact hj₀ (sq_eq_zero_iff.mp h)

/-- Strict spectral norm damping bound when $A \ne 0$ and $\widehat{\theta}_i \ne \theta_i$ for
all $i$. -/
theorem l2OpNorm_furtherSchur_abs_lt_of_ne_zero (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hA : A ≠ 0) (hdiff : ∀ i, θHat i ≠ θ i) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hex : ∃ i, θHat i ≠ θ i ∧ ∃ j, A j i ≠ 0 := by
    by_contra! hall
    apply hA
    ext j i
    exact hall i (hdiff i) j
  exact l2OpNorm_furtherSchur_abs_lt A ρ δ θHat θ hρ hδ hθ hθHat
    (absDelta2_mul_transpose_ne_zero_of_exists A ρ θHat θ hρ hθ hθHat hex)

/-- Strict spectral norm damping bound when $\ker(A) = \{0\}$ (`Function.Injective A.mulVec`)
and $\widehat{\theta} \ne \theta$. -/
theorem l2OpNorm_furtherSchur_abs_lt_of_injective_mulVec (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hA : Function.Injective A.mulVec) (hdiff : θHat ≠ θ) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hdiff
  have hcol : ∃ j, A j i ≠ 0 := by
    by_contra! hzero
    have hmul : A *ᵥ Pi.single i (1 : ℝ) = A *ᵥ 0 := by
      ext j
      simp [Matrix.mulVec_single, hzero j]
    have hsingle := congrFun (hA hmul) i
    simp at hsingle
  exact l2OpNorm_furtherSchur_abs_lt A ρ δ θHat θ hρ hδ hθ hθHat
    (absDelta2_mul_transpose_ne_zero_of_exists A ρ θHat θ hρ hθ hθHat ⟨i, hi, hcol⟩)

/-- Strict spectral norm damping bound when $m_1 > 0$, `Function.Injective Aᵀ.mulVec`, and
$\widehat{\theta}_i \ne \theta_i$ for all $i$. -/
theorem l2OpNorm_furtherSchur_abs_lt_of_injective_transpose (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ) [Nonempty (Fin m₁)] (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hA : Function.Injective Aᵀ.mulVec) (hdiff : ∀ i, θHat i ≠ θ i) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hAne : A ≠ 0 := by
    intro hzero
    have h1 : Aᵀ *ᵥ (fun _ : Fin m₁ ↦ (1 : ℝ)) = Aᵀ *ᵥ 0 := by simp [hzero]
    have h0 := congrFun (hA h1) (Classical.arbitrary (Fin m₁))
    simp at h0
  exact l2OpNorm_furtherSchur_abs_lt_of_ne_zero A ρ δ θHat θ hρ hδ hθ hθHat hAne hdiff

/-- Strict spectral norm damping bound for square matrices $A \in \mathbb{R}^{m_1 \times m_1}$
when `Function.Injective Aᵀ.mulVec` and $\widehat{\theta} \ne \theta$. -/
theorem l2OpNorm_furtherSchur_abs_lt_of_square_injective_transpose
    (A : Matrix (Fin m₁) (Fin m₁) ℝ) (ρ δ : ℝ) (θHat θ : Fin m₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hA : Function.Injective Aᵀ.mulVec) (hdiff : θHat ≠ θ) :
    ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hsurj : Function.Surjective Aᵀ.mulVec :=
    (LinearMap.injective_iff_surjective (f := Aᵀ.mulVecLin)).mp hA
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hdiff
  obtain ⟨x, hx⟩ := hsurj (Pi.single i (1 : ℝ))
  have hcol : ∃ j, A j i ≠ 0 := by
    by_contra! hzero
    have hxi : (Aᵀ *ᵥ x) i = 0 := by
      simp [Matrix.mulVec, dotProduct, hzero]
    rw [hx] at hxi
    simp at hxi
  exact l2OpNorm_furtherSchur_abs_lt A ρ δ θHat θ hρ hδ hθ hθHat
    (absDelta2_mul_transpose_ne_zero_of_exists A ρ θHat θ hρ hθ hθHat ⟨i, hi, hcol⟩)

/-- Sharpness counterexample for rectangular $m_1 < d_1$: when $A = [1 \; 0]$,
`Function.Injective Aᵀ.mulVec`, $0 < \rho$, $0 < \delta$, $\theta > 0$, $\widehat{\theta} > 0$,
and $\widehat{\theta} \ne \theta$ all hold, yet
$A |\Delta_{2,\widehat{\Theta},\Theta}| A^T = 0$ and both spectral norms vanish. -/
theorem not_l2OpNorm_furtherSchur_abs_lt_of_injective_transpose :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let ρ : ℝ := 1
    let δ : ℝ := 1
    let θ : Fin 2 → ℝ := ![1, 1]
    let θHat : Fin 2 → ℝ := ![1, 2]
    0 < ρ ∧ 0 < δ ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < θHat i) ∧
      Function.Injective Aᵀ.mulVec ∧ θHat ≠ θ ∧
      ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ =
        ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  intro A ρ δ θ θHat
  have hθ : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθHat : ∀ i, 0 < θHat i := fun i ↦ by fin_cases i <;> norm_num [θHat]
  have hinj : Function.Injective Aᵀ.mulVec := by
    intro x y hxy
    ext i
    fin_cases i
    have h0 := congrFun hxy 0
    simpa [A, Matrix.mulVec, dotProduct] using h0
  have hne : θHat ≠ θ := by
    intro h
    have h1 := congrFun h 1
    norm_num [θ, θHat] at h1
  have hM1 : A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, ρ, δ, θ, θHat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hM2 : A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, ρ, θ, θHat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact ⟨zero_lt_one, zero_lt_one, hθ, hθHat, hinj, hne, by rw [hM1, hM2]⟩

/-- Comparison between the spectral norm of $A D A^T$ and $A |D| A^T$ for any diagonal matrix
$D = \mathrm{diag}(d)$. -/
theorem l2OpNorm_mul_diagonal_mul_transpose_le_abs (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (d : Fin d₁ → ℝ) :
    ‖A * Matrix.diagonal d * Aᵀ‖ ≤
      ‖A * absMatrix (Matrix.diagonal d) * Aᵀ‖ := by
  rw [absMatrix_diagonal]
  set M := A * Matrix.diagonal d * Aᵀ
  set Mabs := A * Matrix.diagonal (fun i ↦ |d i|) * Aᵀ
  have hMabs : Mabs.PosSemidef :=
    posSemidef_mul_diagonal_mul_transpose A _ fun i ↦ abs_nonneg _
  let T := Matrix.toEuclideanCLM (n := Fin m₁) (𝕜 := ℝ) M
  have hTsym : (T : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_diagonal_mul_transpose A d)
  rw [Matrix.cstar_norm_def, T.norm_eq_iSup_rayleighQuotient hTsym]
  refine ciSup_le fun x ↦ ?_
  have hrq : T.rayleighQuotient x = ⟪x, M.toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      real_inner_comm, T]
    rfl
  rw [hrq, abs_div, abs_sq]
  by_cases hx : x = 0
  · simp [hx]
  · have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    refine (div_le_iff₀ hx2).mpr ?_
    calc
      |⟪x, M.toEuclideanLin x⟫_ℝ|
        = |∑ i, d i * ((Aᵀ *ᵥ x.ofLp) i) ^ 2| := by
          rw [quadForm_mul_diagonal_mul_transpose A d x]
      _ ≤ ∑ i, |d i * ((Aᵀ *ᵥ x.ofLp) i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |d i| * ((Aᵀ *ᵥ x.ofLp) i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_sq]
      _ = ⟪x, Mabs.toEuclideanLin x⟫_ℝ := (quadForm_mul_diagonal_mul_transpose A _ x).symm
      _ ≤ ‖Mabs‖ * ‖x‖ ^ 2 := inner_le_l2OpNorm Mabs x

/-- Unconditional spectral norm bound
$\|L_1(\widehat{\Theta}) - L_1(\Theta)\|_2 \le \|A |\Delta_{1,\widehat{\Theta},\Theta}| A^T\|_2$. -/
theorem l2OpNorm_furtherSchurL1_sub_le_abs (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) :
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖ ≤
      ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ := by
  rw [furtherSchurL1_sub_eq, furtherSchurDelta1_def]
  exact l2OpNorm_mul_diagonal_mul_transpose_le_abs A _

/-- Spectral norm bound on $L_1(\widehat{\Theta}) - L_1(\Theta)$ in terms of
$A |\Delta_{2,\widehat{\Theta},\Theta}| A^T$ with damping factor $(1 + \rho\delta)^{-2}$. -/
theorem l2OpNorm_furtherSchurL1_sub_le (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) :
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖ ≤
      (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  calc
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖
      ≤ ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ :=
        l2OpNorm_furtherSchurL1_sub_le_abs A ρ δ θHat θ
    _ ≤ (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ :=
        l2OpNorm_furtherSchur_abs_le A ρ δ θHat θ hρ hδ hθ hθHat

/-- Strict spectral norm bound $\|L_1(\widehat{\Theta}) - L_1(\Theta)\|_2 <
\|A |\Delta_{2,\widehat{\Theta},\Theta}| A^T\|_2$ when
$A |\Delta_{2,\widehat{\Theta},\Theta}| A^T \ne 0$. -/
theorem l2OpNorm_furtherSchurL1_sub_lt (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hM₂ : A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ ≠ 0) :
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  have hle := l2OpNorm_furtherSchurL1_sub_le A ρ δ θHat θ hρ hδ hθ hθHat
  have hpos : 0 < ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := norm_pos_iff.mpr hM₂
  have hsq : 1 < (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  calc
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖
      ≤ (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := hle
    _ < 1 * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ :=
        mul_lt_mul_of_pos_right hfac hpos
    _ = ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := one_mul _

/-- Strict spectral norm damping bound $\|L_1(\widehat{\Theta}) - L_1(\Theta)\|_2 <
\|A |\Delta_{2,\widehat{\Theta},\Theta}| A^T\|_2$ when $A \ne 0$ and
$\widehat{\theta}_i \ne \theta_i$ for all $i$. -/
theorem l2OpNorm_furtherSchurL1_sub_lt_of_ne_zero (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hA : A ≠ 0) (hdiff : ∀ i, θHat i ≠ θ i) :
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖ <
      ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  calc
    ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖
      ≤ ‖A * absMatrix (furtherSchurDelta1 ρ δ θHat θ) * Aᵀ‖ :=
        l2OpNorm_furtherSchurL1_sub_le_abs A ρ δ θHat θ
    _ < ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ :=
        l2OpNorm_furtherSchur_abs_lt_of_ne_zero A ρ δ θHat θ hρ hδ hθ hθHat hA hdiff

/-- Spectral norm damping bound $\|\Delta_{1,\widehat{\Theta},\Theta}\|_2 \le
(1 + \rho\delta)^{-2} \|\Delta_{2,\widehat{\Theta},\Theta}\|_2$ on the diagonal scaling
variations. -/
theorem l2OpNorm_furtherSchurDelta1_le (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) :
    ‖furtherSchurDelta1 ρ δ θHat θ‖ ≤
      (1 / (1 + ρ * δ) ^ 2) * ‖furtherSchurDelta2 ρ θHat θ‖ := by
  rw [furtherSchurDelta1_def, furtherSchurDelta2_def, Matrix.l2_opNorm_diagonal,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hi := abs_furtherSchurDelta1_le ρ δ θHat θ hρ hδ hθ hθHat i
  simp only [furtherSchurDelta1_apply, furtherSchurDelta2_apply, ↓reduceIte] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (fun j ↦ (ρ + θ j)⁻¹ - (ρ + θHat j)⁻¹) i)) (by positivity))

/-- Strict spectral norm damping bound
$\|\Delta_{1,\widehat{\Theta},\Theta}\|_2 < \|\Delta_{2,\widehat{\Theta},\Theta}\|_2$ when
$\widehat{\theta} \ne \theta$. -/
theorem l2OpNorm_furtherSchurDelta1_lt (ρ δ : ℝ) (θHat θ : Fin d₁ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i)
    (hdiff : θHat ≠ θ) :
    ‖furtherSchurDelta1 ρ δ θHat θ‖ < ‖furtherSchurDelta2 ρ θHat θ‖ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdiff
  have h1 : 0 < θ i₀ + ρ := by linarith [hθ i₀]
  have h2 : 0 < θHat i₀ + ρ := by linarith [hθHat i₀]
  have hpos2 : 0 < ‖furtherSchurDelta2 ρ θHat θ‖ := by
    rw [furtherSchurDelta2_def, Matrix.l2_opNorm_diagonal]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ i₀)
    have hdiag : |(furtherSchurDelta2 ρ θHat θ) i₀ i₀| =
        |(θHat i₀ - θ i₀) / ((θHat i₀ + ρ) * (θ i₀ + ρ))| := by
      rw [furtherSchurDelta2_diag_eq ρ θHat θ hρ hθ hθHat i₀]
    simp only [furtherSchurDelta2_apply, ↓reduceIte, Real.norm_eq_abs] at hdiag ⊢
    rw [hdiag, abs_pos]
    exact div_ne_zero (sub_ne_zero.mpr hi₀) (mul_pos h2 h1).ne'
  have hsq : 1 < (1 + ρ * δ) ^ 2 := by nlinarith [mul_pos hρ hδ]
  have hfac : 1 / (1 + ρ * δ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  calc
    ‖furtherSchurDelta1 ρ δ θHat θ‖
      ≤ (1 / (1 + ρ * δ) ^ 2) * ‖furtherSchurDelta2 ρ θHat θ‖ :=
        l2OpNorm_furtherSchurDelta1_le ρ δ θHat θ hρ hδ hθ hθHat
    _ < 1 * ‖furtherSchurDelta2 ρ θHat θ‖ := mul_lt_mul_of_pos_right hfac hpos2
    _ = ‖furtherSchurDelta2 ρ θHat θ‖ := one_mul _

/-- Entrywise bound on $L_1(\widehat{\Theta}) - L_1(\Theta)$ deduced from the spectral norm
damping inequality. -/
theorem abs_furtherSchurL1_sub_apply_le (A : Matrix (Fin m₁) (Fin d₁) ℝ) (ρ δ : ℝ)
    (θHat θ : Fin d₁ → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i) (hθHat : ∀ i, 0 ≤ θHat i) (i j : Fin m₁) :
    |(furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ) i j| ≤
      (1 / (1 + ρ * δ) ^ 2) * ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    (l2OpNorm_furtherSchurL1_sub_le A ρ δ θHat θ hρ hδ hθ hθHat)

end RayleighAndSpectralDamping

section ParameterAndStoppingRule

variable {m₁ d₁ : ℕ}

/-- Matrix $\ell_\infty$ induced norm $\|M\|_\infty = \max_i \sum_j |M_{ij}|$, grounded in
Mathlib's canonical `Matrix.linftyOpNormedAddCommGroup`. -/
noncomputable def matrixInftyNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ℝ :=
  @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm M

/-- Explicit row-sum formula for `matrixInftyNorm`, directly from `Matrix.linfty_opNorm_def`. -/
theorem matrixInftyNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    matrixInftyNorm M = ((Finset.univ.sup fun i ↦ ∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) :=
  Matrix.linfty_opNorm_def M

@[simp]
theorem matrixInftyNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 ≤ matrixInftyNorm M := by
  rw [matrixInftyNorm_def]
  exact NNReal.coe_nonneg _

@[simp, grind =]
theorem matrixInftyNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matrixInftyNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixInftyNorm_def]

@[simp, grind =]
theorem matrixInftyNorm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    matrixInftyNorm M = 0 ↔ M = 0 := by
  rw [matrixInftyNorm_def, NNReal.coe_eq_zero, ← bot_eq_zero', Finset.sup_eq_bot_iff]
  simp only [Finset.mem_univ, bot_eq_zero', Finset.sum_eq_zero_iff, nnNorm_eq_zero, forall_const]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

/-- Entrywise bound $|M_{ij}| \le \|M\|_\infty$. -/
theorem abs_apply_le_matrixInftyNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |M i j| ≤ matrixInftyNorm M :=
  @Matrix.norm_apply_le_linfty_opNorm _ _ _ _ _ _ M i j

/-- Practical regularization parameter rule:
$\rho = \max\{1 / \max\{\|A\|_\infty, \|H\|_\infty\}, 10^{-10}\}$ for nontrivial
$(A, H) \neq (0, 0)$, defaulting to the floor $10^{-10}$ when
$\max\{\|A\|_\infty, \|H\|_\infty\} = 0$ so that division by zero never occurs. -/
noncomputable def ipmRegParam (A : Matrix (Fin m₁) (Fin d₁) ℝ)
    (H : Matrix (Fin d₁) (Fin d₁) ℝ) : ℝ :=
  let m := max (matrixInftyNorm A) (matrixInftyNorm H)
  if m = 0 then (1e-10 : ℝ) else max (1 / m) (1e-10 : ℝ)

theorem ipmRegParam_def (A : Matrix (Fin m₁) (Fin d₁) ℝ) (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    ipmRegParam A H =
      (let m := max (matrixInftyNorm A) (matrixInftyNorm H)
       if m = 0 then (1e-10 : ℝ) else max (1 / m) (1e-10 : ℝ)) := by
  rfl

/-- For any nontrivial problem data $A \neq 0 \vee H \neq 0$, `ipmRegParam A H` equals the exact
reciprocal-floor formula $\max\{1 / \max\{\|A\|_\infty, \|H\|_\infty\}, 10^{-10}\}$ with a strictly
positive denominator. -/
theorem ipmRegParam_eq_max_of_ne_zero {A : Matrix (Fin m₁) (Fin d₁) ℝ}
    {H : Matrix (Fin d₁) (Fin d₁) ℝ} (hAH : A ≠ 0 ∨ H ≠ 0) :
    0 < max (matrixInftyNorm A) (matrixInftyNorm H) ∧
      ipmRegParam A H = max (1 / max (matrixInftyNorm A) (matrixInftyNorm H)) (1e-10 : ℝ) := by
  have hm_pos : 0 < max (matrixInftyNorm A) (matrixInftyNorm H) := by
    rcases hAH with hA | hH
    · have hA_pos : 0 < matrixInftyNorm A :=
        lt_of_le_of_ne (matrixInftyNorm_nonneg A)
          (Ne.symm ((not_congr (matrixInftyNorm_eq_zero_iff A)).mpr hA))
      exact lt_of_lt_of_le hA_pos (le_max_left _ _)
    · have hH_pos : 0 < matrixInftyNorm H :=
        lt_of_le_of_ne (matrixInftyNorm_nonneg H)
          (Ne.symm ((not_congr (matrixInftyNorm_eq_zero_iff H)).mpr hH))
      exact lt_of_lt_of_le hH_pos (le_max_right _ _)
  exact ⟨hm_pos, by rw [ipmRegParam_def]; simp only [hm_pos.ne', ↓reduceIte]⟩

/-- Lower bound $10^{-10} \le \rho$ on the regularization parameter. -/
theorem le_ipmRegParam (A : Matrix (Fin m₁) (Fin d₁) ℝ) (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    (1e-10 : ℝ) ≤ ipmRegParam A H := by
  rw [ipmRegParam_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

/-- Strict positivity $0 < \rho$ of the regularization parameter. -/
@[simp]
theorem ipmRegParam_pos (A : Matrix (Fin m₁) (Fin d₁) ℝ) (H : Matrix (Fin d₁) (Fin d₁) ℝ) :
    0 < ipmRegParam A H :=
  lt_of_lt_of_le (by norm_num) (le_ipmRegParam A H)

/-- Practical relative primal-dual feasibility and complementarity stopping predicate with
$\mu = (\mathbf{x}^T \mathbf{s}) / d_1$ for $d_1 > 0$ (and $0$ when $d_1 = 0$). -/
noncomputable def ipmStoppingCriterion (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) (tol : ℝ) : Prop :=
  let μ : ℝ := if d₁ = 0 then 0 else (x ⬝ᵥ s) / (d₁ : ℝ)
  ‖WithLp.toLp 2 (g - Aᵀ *ᵥ y + H *ᵥ x - s)‖ / max ‖WithLp.toLp 2 g‖ 1 ≤ tol ∧
    ‖WithLp.toLp 2 (b - A *ᵥ x)‖ / max ‖WithLp.toLp 2 b‖ 1 ≤ tol ∧
    μ ≤ tol

theorem ipmStoppingCriterion_def (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) (tol : ℝ) :
    ipmStoppingCriterion H g A b x s y tol =
      (let μ : ℝ := if d₁ = 0 then 0 else (x ⬝ᵥ s) / (d₁ : ℝ)
       ‖WithLp.toLp 2 (g - Aᵀ *ᵥ y + H *ᵥ x - s)‖ / max ‖WithLp.toLp 2 g‖ 1 ≤ tol ∧
         ‖WithLp.toLp 2 (b - A *ᵥ x)‖ / max ‖WithLp.toLp 2 b‖ 1 ≤ tol ∧
         μ ≤ tol) := by
  rfl

@[simp, grind =]
theorem ipmStoppingCriterion_iff (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) (tol : ℝ) :
    ipmStoppingCriterion H g A b x s y tol ↔
      ‖WithLp.toLp 2 (g - Aᵀ *ᵥ y + H *ᵥ x - s)‖ ≤ tol * max ‖WithLp.toLp 2 g‖ 1 ∧
        ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ tol * max ‖WithLp.toLp 2 b‖ 1 ∧
        (if d₁ = 0 then 0 else (x ⬝ᵥ s) / (d₁ : ℝ)) ≤ tol := by
  rw [ipmStoppingCriterion_def]
  have hg : 0 < max ‖WithLp.toLp 2 g‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb : 0 < max ‖WithLp.toLp 2 b‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [div_le_iff₀ hg, div_le_iff₀ hb]

/-- Characterization of the stopping criterion at zero tolerance ($tol = 0$). -/
theorem ipmStoppingCriterion_zero_iff (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) :
    ipmStoppingCriterion H g A b x s y 0 ↔
      g - Aᵀ *ᵥ y + H *ᵥ x - s = 0 ∧ b - A *ᵥ x = 0 ∧
        (if d₁ = 0 then 0 else (x ⬝ᵥ s) / (d₁ : ℝ)) ≤ 0 := by
  rw [ipmStoppingCriterion_iff]
  simp only [zero_mul, norm_le_zero_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h ↦ WithLp.toLp_injective 2 (by simpa using h), fun h ↦ by simp [h]⟩
  · exact ⟨fun h ↦ WithLp.toLp_injective 2 (by simpa using h), fun h ↦ by simp [h]⟩

/-- For nonnegative primal-dual iterates $x \ge 0, s \ge 0$ in positive dimension $d_1 > 0$,
the stopping criterion at $tol = 0$ is equivalent to primal feasibility, dual feasibility, and
complementary slackness. -/
theorem ipmStoppingCriterion_zero_of_nonneg (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) (hd : 0 < d₁)
    (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, 0 ≤ s i) :
    ipmStoppingCriterion H g A b x s y 0 ↔
      H *ᵥ x + g - Aᵀ *ᵥ y - s = 0 ∧ A *ᵥ x = b ∧ ∀ i, x i * s i = 0 := by
  rw [ipmStoppingCriterion_zero_iff]
  simp only [hd.ne', ↓reduceIte]
  have hdpos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd
  have hdual : g - Aᵀ *ᵥ y + H *ᵥ x - s = 0 ↔ H *ᵥ x + g - Aᵀ *ᵥ y - s = 0 := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> simp at hi ⊢ <;> linarith
  have hprim : b - A *ᵥ x = 0 ↔ A *ᵥ x = b := sub_eq_zero.trans eq_comm
  have hcomp : (x ⬝ᵥ s) / (d₁ : ℝ) ≤ 0 ↔ ∀ i, x i * s i = 0 := by
    rw [div_le_iff₀ hdpos, zero_mul]
    constructor
    · intro hle
      have hge : 0 ≤ x ⬝ᵥ s := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hs i)
      have heq : x ⬝ᵥ s = 0 := le_antisymm hle hge
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hx i) (hs i)).mp heq
    · intro h
      simp [dotProduct, h]
  rw [hdual, hprim, hcomp]

/-- Any KKT point satisfies the stopping criterion for every nonnegative tolerance $0 \le tol$. -/
theorem ipmStoppingCriterion_of_kkt (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) {tol : ℝ} (htol : 0 ≤ tol)
    (hdual : H *ᵥ x + g - Aᵀ *ᵥ y - s = 0) (hprim : A *ᵥ x = b) (hcomp : x ⬝ᵥ s ≤ 0) :
    ipmStoppingCriterion H g A b x s y tol := by
  rw [ipmStoppingCriterion_iff]
  have hg0 : g - Aᵀ *ᵥ y + H *ᵥ x - s = 0 := by
    ext i
    have hi := congrFun hdual i
    simp at hi ⊢
    linarith
  have hb0 : b - A *ᵥ x = 0 := sub_eq_zero.mpr hprim.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hg0, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg htol (le_trans zero_le_one (le_max_right _ _))
  · rw [hb0, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg htol (le_trans zero_le_one (le_max_right _ _))
  · split_ifs
    · exact htol
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hcomp (Nat.cast_nonneg d₁)) htol

/-- The stopping criterion implies nonnegativity $0 \le tol$ of the tolerance parameter. -/
theorem ipmStoppingCriterion_nonneg_tol (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ)
    (x s : Fin d₁ → ℝ) (y : Fin m₁ → ℝ) {tol : ℝ}
    (h : ipmStoppingCriterion H g A b x s y tol) :
    0 ≤ tol := by
  rw [ipmStoppingCriterion_def] at h
  have hden : 0 < max ‖WithLp.toLp 2 g‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact le_trans (div_nonneg (norm_nonneg _) hden.le) h.1

/-- Characterization of the stopping criterion at the zero iterate $(x, y, s) = (0, 0, 0)$ for
$0 \le tol$. -/
theorem ipmStoppingCriterion_zero_iterates_iff (H : Matrix (Fin d₁) (Fin d₁) ℝ) (g : Fin d₁ → ℝ)
    (A : Matrix (Fin m₁) (Fin d₁) ℝ) (b : Fin m₁ → ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    ipmStoppingCriterion H g A b 0 0 0 tol ↔
      ‖WithLp.toLp 2 g‖ ≤ tol * max ‖WithLp.toLp 2 g‖ 1 ∧
        ‖WithLp.toLp 2 b‖ ≤ tol * max ‖WithLp.toLp 2 b‖ 1 := by
  rw [ipmStoppingCriterion_iff]
  simp [htol]

end ParameterAndStoppingRule

section RankDeficientWitness

/-- Concrete rank-deficient intended-domain witness verifying that the regularization parameter
rule and strict further Schur complement damping hold simultaneously on a rank-deficient linear
program constraint matrix $A \in \mathbb{R}^{2 \times 3}$ with $\mathrm{rank}(A) = 1 < 2 < 3$. -/
theorem rankDeficient_furtherSchur_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 1, 0]]
    let H : Matrix (Fin 3) (Fin 3) ℝ := 0
    let ρ := ipmRegParam A H
    let δ := ρ
    let θ : Fin 3 → ℝ := ![1, 2, 3]
    let θHat : Fin 3 → ℝ := ![2, 3, 4]
    ¬ Function.Injective A.mulVec ∧
      ¬ Function.Injective Aᵀ.mulVec ∧
      0 < ρ ∧
      ‖furtherSchurL1 A ρ δ θHat - furtherSchurL1 A ρ δ θ‖ <
        ‖A * absMatrix (furtherSchurDelta2 ρ θHat θ) * Aᵀ‖ := by
  intro A H ρ δ θ θHat
  have hnotA : ¬ Function.Injective A.mulVec := by
    intro hinj
    have hmul : A *ᵥ ![1, -1, 0] = A *ᵥ 0 := by
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0 := congrFun (hinj hmul) 0
    simp at h0
  have hnotAT : ¬ Function.Injective Aᵀ.mulVec := by
    intro hinj
    have hmul : Aᵀ *ᵥ ![1, -1] = Aᵀ *ᵥ 0 := by
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have h0 := congrFun (hinj hmul) 0
    simp at h0
  have hρ : 0 < ρ := ipmRegParam_pos A H
  have hδ : 0 < δ := hρ
  have hθ : ∀ i, 0 ≤ θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθHat : ∀ i, 0 ≤ θHat i := fun i ↦ by fin_cases i <;> norm_num [θHat]
  have hdiff : ∀ i, θHat i ≠ θ i := fun i ↦ by fin_cases i <;> norm_num [θ, θHat]
  have hhex : ∃ i, θHat i ≠ θ i ∧ ∃ j, A j i ≠ 0 :=
    ⟨0, hdiff 0, 0, by simp [A]⟩
  exact ⟨hnotA, hnotAT, hρ, l2OpNorm_furtherSchurL1_sub_lt A ρ δ θHat θ hρ hδ hθ hθHat
    (absDelta2_mul_transpose_ne_zero_of_exists A ρ θHat θ hρ hθ hθHat hhex)⟩

end RankDeficientWitness

end Papers.arxiv_2205_01775

end
