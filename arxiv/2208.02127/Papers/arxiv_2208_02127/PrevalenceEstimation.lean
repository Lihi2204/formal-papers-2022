module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Toeplitz.UnitLowerTriangular
public import Papers.arxiv_2208_02127.ProbabilityModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Time-Dependent Prevalence Estimation and Recursive Toeplitz Inversion

Formalizes Subsection 2.2 of Prajakta Bedekar, Anthony J. Kearsley, and
Paul N. Patrone, *Prevalence Estimation and Optimal Classification Methods to Account for Time
Dependence in Antibody Levels* (`arXiv:2208.02127v1`). Monte Carlo unbiasedness and exact
variances (Equation `(8)` and Appendix A) are formalized in
`Papers.arxiv_2208_02127.PrevalenceUnbiasedness`.

## Main declarations

- `Papers.arxiv_2208_02127.negRegionMass`, `Papers.arxiv_2208_02127.respRegionMass`,
  `Papers.arxiv_2208_02127.totalRegionMass`: probability masses
  $N_P = \int_{D_P} N(\mathbf{r})\,d\rho(\mathbf{r})$,
  $R_P(t) = \int_{D_P} R(\mathbf{r}, t)\,d\rho(\mathbf{r})$, and
  $Q_P(T) = \int_{D_P} Q(\mathbf{r}, T)\,d\rho(\mathbf{r})$.
- `Papers.arxiv_2208_02127.totalRegionMass_eq_add_sum`,
  `Papers.arxiv_2208_02127.incidence_zero_eq`: integral mass identity
  $Q_P(T) = N_P + \sum_{t=0}^{T-1} f(t) (R_P(T - t) - N_P)$ and exact baseline incidence
  $f(0) = (Q_P(1) - N_P) / (R_P(1) - N_P)$.
- `Papers.arxiv_2208_02127.betaCoeff`, `Papers.arxiv_2208_02127.alphaCoeff`,
  `Papers.arxiv_2208_02127.incidenceEst`, `Papers.arxiv_2208_02127.prevalenceEst`,
  `Papers.arxiv_2208_02127.toeplitzMatrix`,
  `Papers.arxiv_2208_02127.toeplitzMatrix_mulVec_eq_iff`: recursive estimators
  $\widehat{f}(T - 1)$ and $\widehat{q}(T)$ and unique solution of their unit lower-triangular
  Toeplitz system via `Matrix.lowerUnitriangularToeplitz` and
  `Matrix.lowerUnitriangularForwardSub`.
- `Papers.arxiv_2208_02127.compiledIncidenceEstTwo`,
  `Papers.arxiv_2208_02127.compiledIncidenceEstTwo_discrepancy`: formalization and
  counterexample for the missing $+\alpha_P(2)^2 \beta_P(1)$ back-substitution term in the
  compiled expression for $\widehat{f}(2)$.

## Source correspondence

- Subsection 2.2:
  - Equation `(7)`: `Papers.arxiv_2208_02127.negRegionMass`,
    `Papers.arxiv_2208_02127.respRegionMass`, `Papers.arxiv_2208_02127.totalRegionMass`,
    `Papers.arxiv_2208_02127.totalRegionMass_eq_add_sum`,
    `Papers.arxiv_2208_02127.totalRegionMass_succ_eq`.
  - Equations `(9)`--`(11)`:
    `Papers.arxiv_2208_02127.incidence_zero_eq`, `Papers.arxiv_2208_02127.incidenceEst_zero`,
    `Papers.arxiv_2208_02127.incidenceEst`, `Papers.arxiv_2208_02127.incidenceEst_def`.
  - Equations `(12)`--`(17)` (, unit lower-triangular Toeplitz system):
    `Papers.arxiv_2208_02127.betaCoeff`, `Papers.arxiv_2208_02127.alphaCoeff`,
    `Papers.arxiv_2208_02127.toeplitzMatrix`,
    `Papers.arxiv_2208_02127.toeplitzMatrix_det_eq_one`,
    `Papers.arxiv_2208_02127.toeplitzMatrix_mulVec_incidenceEst`,
    `Papers.arxiv_2208_02127.toeplitzMatrix_mulVec_eq_iff`,
    `Papers.arxiv_2208_02127.incidenceEst_one`, `Papers.arxiv_2208_02127.incidenceEst_two`.
  - Equation `(18)`: `Papers.arxiv_2208_02127.prevalenceEst`,
    `Papers.arxiv_2208_02127.prevalenceEst_zero`,
    `Papers.arxiv_2208_02127.prevalenceEst_succ`.

## Formalization Notes

- **Equation `(17)` back-substitution term (Subsection 2.2, )**: the
  compiled formula for $\widehat{f}(2)$ reads
  $\beta_P(3) - \alpha_P(3)\beta_P(1) - \alpha_P(2)\beta_P(2)$, omitting $+\alpha_P(2)^2 \beta_P(1)$
  from forward/backward substitution of the lower-triangular system. Proven in
  `Papers.arxiv_2208_02127.incidenceEst_two` and demonstrated on a normalized model in
  `Papers.arxiv_2208_02127.compiledIncidenceEstTwo_discrepancy`.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset MeasureTheory
open scoped Matrix

section RegionMasses

variable {E : Type*} [MeasurableSpace E]

/-- Negative reference probability mass $N_P = \int_{D_P} N(\mathbf{r})\,d\rho(\mathbf{r})$
inside measurable region $D_P$. -/
@[expose] noncomputable def negRegionMass (ρ : Measure E) (DP : Set E) (N : E → ℝ) : ℝ :=
  ∫ r in DP, N r ∂ρ

/-- Definitional unfolding of `Papers.arxiv_2208_02127.negRegionMass`. -/
lemma negRegionMass_def (ρ : Measure E) (DP : Set E) (N : E → ℝ) :
    negRegionMass ρ DP N = ∫ r in DP, N r ∂ρ := rfl

/-- Day-$t$ infected response probability mass
$R_P(t) = \int_{D_P} R(\mathbf{r}, t)\,d\rho(\mathbf{r})$ inside measurable region $D_P$. -/
@[expose] noncomputable def respRegionMass (ρ : Measure E) (DP : Set E) (R : E → ℕ → ℝ)
    (t : ℕ) : ℝ :=
  ∫ r in DP, R r t ∂ρ

/-- Definitional unfolding of `Papers.arxiv_2208_02127.respRegionMass`. -/
lemma respRegionMass_def (ρ : Measure E) (DP : Set E) (R : E → ℕ → ℝ) (t : ℕ) :
    respRegionMass ρ DP R t = ∫ r in DP, R r t ∂ρ := rfl

/-- Total probability mass $Q_P(T) = \int_{D_P} Q(\mathbf{r}, T)\,d\rho(\mathbf{r})$ on day $T$
inside measurable region $D_P$. -/
@[expose] noncomputable def totalRegionMass (ρ : Measure E) (DP : Set E) (N : E → ℝ)
    (R : E → ℕ → ℝ) (f : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∫ r in DP, totalDensity N R f r T ∂ρ

/-- Definitional unfolding of `Papers.arxiv_2208_02127.totalRegionMass`. -/
lemma totalRegionMass_def (ρ : Measure E) (DP : Set E) (N : E → ℝ) (R : E → ℕ → ℝ)
    (f : ℕ → ℝ) (T : ℕ) :
    totalRegionMass ρ DP N R f T = ∫ r in DP, totalDensity N R f r T ∂ρ := rfl

/-- Probability mass identity inside measurable region $D_P$ when $R(\cdot, 0) = N$ $\rho$-a.e.:
$$Q_P(T) = N_P + \sum_{t=0}^{T-1} f(t) \bigl(R_P(T - t) - N_P\bigr).$$ -/
theorem totalRegionMass_eq_add_sum {ρ : Measure E} {DP : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ t ≤ T, 0 ≤ f t) :
    totalRegionMass ρ DP N R f T =
      negRegionMass ρ DP N +
        ∑ t ∈ range T, f t * (respRegionMass ρ DP R (T - t) - negRegionMass ρ DP N) := by
  have hcongr : (fun r ↦ totalDensity N R f r T) =ᵐ[ρ.restrict DP]
      (fun r ↦ N r + ∑ t ∈ range T, f t * (R r (T - t) - N r)) := by
    filter_upwards [hR0] with r hr0
    exact totalDensity_eq_add_sum hr0 hf
  have hterm_int : ∀ t ∈ range T,
      IntegrableOn (fun r ↦ f t * (R r (T - t) - N r)) DP ρ := fun t _ ↦
    (((hR_int (T - t) (Nat.sub_le T t)).sub hN_int).const_mul (f t)).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hsum_int : IntegrableOn (fun r ↦ ∑ t ∈ range T, f t * (R r (T - t) - N r)) DP ρ :=
    integrable_finsetSum (range T) hterm_int
  rw [totalRegionMass_def, integral_congr_ae hcongr, integral_add hN_int hsum_int,
    ← negRegionMass_def, integral_finsetSum (range T) hterm_int]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  have hsub : T - t ≤ T := Nat.sub_le T t
  rw [integral_const_mul, integral_sub (hR_int (T - t) hsub) hN_int,
    ← respRegionMass_def, ← negRegionMass_def]

/-- Isolated-last-term identity for $T = k + 1$:
$$Q_P(k + 1) = N_P + f(k) (R_P(1) - N_P) +
  \sum_{t=0}^{k-1} f(t) \bigl(R_P(k + 1 - t) - N_P\bigr).$$ -/
theorem totalRegionMass_succ_eq {ρ : Measure E} {DP : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f : ℕ → ℝ} (k : ℕ)
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ t ≤ k + 1, IntegrableOn (fun r ↦ R r t) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ t ≤ k + 1, 0 ≤ f t) :
    totalRegionMass ρ DP N R f (k + 1) =
      negRegionMass ρ DP N +
        f k * (respRegionMass ρ DP R 1 - negRegionMass ρ DP N) +
        ∑ t ∈ range k, f t * (respRegionMass ρ DP R (k + 1 - t) - negRegionMass ρ DP N) := by
  rw [totalRegionMass_eq_add_sum hN_int hR_int hR0 hf, sum_range_succ, Nat.add_sub_cancel_left]
  ring

/-- Exact baseline incidence identity (Equation `(9)`):
$$f(0) = \frac{Q_P(1) - N_P}{R_P(1) - N_P}.$$ -/
theorem incidence_zero_eq {ρ : Measure E} {DP : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ t ≤ 1, IntegrableOn (fun r ↦ R r t) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ t ≤ 1, 0 ≤ f t)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0) :
    f 0 = (totalRegionMass ρ DP N R f 1 - negRegionMass ρ DP N) /
      (respRegionMass ρ DP R 1 - negRegionMass ρ DP N) := by
  have hQ1 := totalRegionMass_eq_add_sum (T := 1) hN_int hR_int hR0 hf
  simp only [Finset.range_one, Finset.sum_singleton, tsub_zero] at hQ1
  rw [hQ1, add_sub_cancel_left, mul_div_cancel_right₀ _ hRP1]

end RegionMasses

section RecursiveEstimators

/-- Reduced observation coefficient
$\beta_P(i) = \frac{\widehat{Q}_P(i) - N_P}{R_P(1) - N_P}$. -/
@[expose] noncomputable def betaCoeff (QHat NP RP1 : ℝ) : ℝ :=
  (QHat - NP) / (RP1 - NP)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.betaCoeff`. -/
lemma betaCoeff_def (QHat NP RP1 : ℝ) :
    betaCoeff QHat NP RP1 = (QHat - NP) / (RP1 - NP) := rfl

/-- Reduced response kernel coefficient
$\alpha_P(i) = \frac{R_P(i) - N_P}{R_P(1) - N_P}$. -/
@[expose] noncomputable def alphaCoeff (RPi NP RP1 : ℝ) : ℝ :=
  (RPi - NP) / (RP1 - NP)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.alphaCoeff`. -/
lemma alphaCoeff_def (RPi NP RP1 : ℝ) :
    alphaCoeff RPi NP RP1 = (RPi - NP) / (RP1 - NP) := rfl

/-- Recursive daily incidence estimator $\widehat{f}(k)$ defined via
`Matrix.lowerUnitriangularForwardSub`:
$$\widehat{f}(k) = \beta_P(k + 1) - \sum_{t=0}^{k-1} \widehat{f}(t)\, \alpha_P(k + 1 - t).$$ -/
@[expose] noncomputable def incidenceEst (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) : ℕ → ℝ :=
  Matrix.lowerUnitriangularForwardSub
    (fun k ↦ alphaCoeff (RP k) NP (RP 1))
    (fun k ↦ betaCoeff (QHat k) NP (RP 1))

/-- Explicit recurrence for `Papers.arxiv_2208_02127.incidenceEst` written with
`Finset.range`. -/
lemma incidenceEst_def (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (k : ℕ) :
    incidenceEst QHat NP RP k =
      betaCoeff (QHat (k + 1)) NP (RP 1) -
        ∑ t ∈ range k, incidenceEst QHat NP RP t * alphaCoeff (RP (k + 1 - t)) NP (RP 1) :=
  Matrix.lowerUnitriangularForwardSub_def _ _ k

/-- Base estimator $\widehat{f}(0) = \beta_P(1) = \frac{\widehat{Q}_P(1) - N_P}{R_P(1) - N_P}$. -/
@[simp]
lemma incidenceEst_zero (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    incidenceEst QHat NP RP 0 = betaCoeff (QHat 1) NP (RP 1) :=
  Matrix.lowerUnitriangularForwardSub_zero _ _

/-- Second estimator $\widehat{f}(1) = \beta_P(2) - \alpha_P(2)\beta_P(1)$. -/
lemma incidenceEst_one (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    incidenceEst QHat NP RP 1 =
      betaCoeff (QHat 2) NP (RP 1) -
        alphaCoeff (RP 2) NP (RP 1) * betaCoeff (QHat 1) NP (RP 1) :=
  Matrix.lowerUnitriangularForwardSub_one _ _

/-- Forward-substitution third estimator $\widehat{f}(2)$:
$$\widehat{f}(2) = \beta_P(3) - \alpha_P(3)\beta_P(1) - \alpha_P(2)\beta_P(2) +
  \alpha_P(2)^2 \beta_P(1).$$ -/
lemma incidenceEst_two (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    incidenceEst QHat NP RP 2 =
      betaCoeff (QHat 3) NP (RP 1) -
        alphaCoeff (RP 3) NP (RP 1) * betaCoeff (QHat 1) NP (RP 1) -
        alphaCoeff (RP 2) NP (RP 1) * betaCoeff (QHat 2) NP (RP 1) +
        (alphaCoeff (RP 2) NP (RP 1)) ^ 2 * betaCoeff (QHat 1) NP (RP 1) :=
  Matrix.lowerUnitriangularForwardSub_two _ _

/-- Cumulative prevalence estimator $\widehat{q}(T) = \sum_{t=0}^T \widehat{f}(t)$ on day $T$. -/
@[expose] noncomputable def prevalenceEst (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), incidenceEst QHat NP RP t

/-- Definitional unfolding of `Papers.arxiv_2208_02127.prevalenceEst`. -/
lemma prevalenceEst_def (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (T : ℕ) :
    prevalenceEst QHat NP RP T = ∑ t ∈ range (T + 1), incidenceEst QHat NP RP t := rfl

/-- At day $T = 0$, $\widehat{q}(0) = \widehat{f}(0) = \beta_P(1)$. -/
@[simp]
lemma prevalenceEst_zero (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    prevalenceEst QHat NP RP 0 = betaCoeff (QHat 1) NP (RP 1) := by
  simp [prevalenceEst_def]

/-- Day-to-day recurrence $\widehat{q}(T + 1) = \widehat{q}(T) + \widehat{f}(T + 1)$. -/
lemma prevalenceEst_succ (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (T : ℕ) :
    prevalenceEst QHat NP RP (T + 1) =
      prevalenceEst QHat NP RP T + incidenceEst QHat NP RP (T + 1) := by
  simp [prevalenceEst_def, sum_range_succ]

/-- Unit lower-triangular Toeplitz system matrix $M_T$ of dimension $T \times T$:
$M_{i, j} = 1$ for $i = j$, $M_{i, j} = \alpha_P(i - j + 1)$ for $j < i$, and
$M_{i, j} = 0$ for $i < j$, instantiated from `Matrix.lowerUnitriangularToeplitz`. -/
@[expose] def toeplitzMatrix (α : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.lowerUnitriangularToeplitz α T

/-- Definitional unfolding of `Papers.arxiv_2208_02127.toeplitzMatrix`. -/
lemma toeplitzMatrix_def (α : ℕ → ℝ) (T : ℕ) :
    toeplitzMatrix α T =
      Matrix.toeplitz T fun d ↦
        if d = 0 then 1 else if 0 < d then α (d.toNat + 1) else 0 :=
  Matrix.lowerUnitriangularToeplitz_def α T

/-- Entry formula for `Papers.arxiv_2208_02127.toeplitzMatrix`. -/
@[simp]
lemma toeplitzMatrix_apply (α : ℕ → ℝ) (T : ℕ) (i j : Fin T) :
    toeplitzMatrix α T i j =
      if i.1 = j.1 then 1 else if j.1 < i.1 then α (i.1 - j.1 + 1) else 0 :=
  Matrix.lowerUnitriangularToeplitz_apply α T i j

/-- `Papers.arxiv_2208_02127.toeplitzMatrix α T` satisfies `Matrix.IsToeplitz`. -/
lemma toeplitzMatrix_isToeplitz (α : ℕ → ℝ) (T : ℕ) :
    (toeplitzMatrix α T).IsToeplitz :=
  Matrix.isToeplitz_lowerUnitriangularToeplitz α T

/-- The Toeplitz matrix $M_T$ is lower triangular. -/
lemma toeplitzMatrix_isLowerTriangular (α : ℕ → ℝ) (T : ℕ) :
    (toeplitzMatrix α T).IsLowerTriangular :=
  Matrix.isLowerTriangular_lowerUnitriangularToeplitz α T

/-- The determinant of $M_T$ equals $1$ (so $M_T$ is invertible for every $T$). -/
theorem toeplitzMatrix_det_eq_one (α : ℕ → ℝ) (T : ℕ) :
    (toeplitzMatrix α T).det = 1 :=
  Matrix.det_lowerUnitriangularToeplitz α T

/-- `Papers.arxiv_2208_02127.toeplitzMatrix α T` has unit determinant (and is invertible over
$\mathbb{R}$). -/
theorem isUnit_det_toeplitzMatrix (α : ℕ → ℝ) (T : ℕ) :
    IsUnit (toeplitzMatrix α T).det :=
  Matrix.isUnit_det_lowerUnitriangularToeplitz α T

/-- Forward-substitution correctness: `Papers.arxiv_2208_02127.incidenceEst` satisfies the
linear system $M_T \widehat{\mathbf{f}} = \boldsymbol{\beta}$ for every dimension
$T \in \mathbb{N}$. -/
theorem toeplitzMatrix_mulVec_incidenceEst (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (T : ℕ) :
    (toeplitzMatrix (fun k ↦ alphaCoeff (RP k) NP (RP 1)) T) *ᵥ
        (fun j : Fin T ↦ incidenceEst QHat NP RP j.1) =
      fun i : Fin T ↦ betaCoeff (QHat (i.1 + 1)) NP (RP 1) :=
  Matrix.lowerUnitriangularToeplitz_mulVec_forwardSub
    (fun k ↦ alphaCoeff (RP k) NP (RP 1)) (fun k ↦ betaCoeff (QHat k) NP (RP 1)) T

/-- Unique solution characterization for the unit lower-triangular Toeplitz linear system
$M_T \mathbf{x} = \boldsymbol{\beta}$: $\mathbf{x}$ satisfies the system if and only if
$x_j = \widehat{f}(j)$ for every $j < T$. -/
theorem toeplitzMatrix_mulVec_eq_iff (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) (T : ℕ)
    (x : Fin T → ℝ) :
    (toeplitzMatrix (fun k ↦ alphaCoeff (RP k) NP (RP 1)) T) *ᵥ x =
        (fun i : Fin T ↦ betaCoeff (QHat (i.1 + 1)) NP (RP 1)) ↔
      x = fun j : Fin T ↦ incidenceEst QHat NP RP j.1 :=
  Matrix.lowerUnitriangularToeplitz_mulVec_eq_iff
    (fun k ↦ alphaCoeff (RP k) NP (RP 1)) (fun k ↦ betaCoeff (QHat k) NP (RP 1)) T x

end RecursiveEstimators

section CompiledFormulaNote

/-- Incomplete third-step incidence estimator
$\beta_P(3) - \alpha_P(3)\beta_P(1) - \alpha_P(2)\beta_P(2)$, omitting the higher-order
back-substitution term $+\alpha_P(2)^2 \beta_P(1)$ when substituting
$\widehat{f}(1) = \beta_P(2) - \alpha_P(2)\beta_P(1)$. -/
@[expose] noncomputable def compiledIncidenceEstTwo (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) : ℝ :=
  betaCoeff (QHat 3) NP (RP 1) -
    alphaCoeff (RP 3) NP (RP 1) * betaCoeff (QHat 1) NP (RP 1) -
    alphaCoeff (RP 2) NP (RP 1) * betaCoeff (QHat 2) NP (RP 1)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.compiledIncidenceEstTwo`. -/
lemma compiledIncidenceEstTwo_def (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    compiledIncidenceEstTwo QHat NP RP =
      betaCoeff (QHat 3) NP (RP 1) -
        alphaCoeff (RP 3) NP (RP 1) * betaCoeff (QHat 1) NP (RP 1) -
        alphaCoeff (RP 2) NP (RP 1) * betaCoeff (QHat 2) NP (RP 1) := rfl

/-- Exact discrepancy between the forward-substitution estimator $\widehat{f}(2)$ and
`Papers.arxiv_2208_02127.compiledIncidenceEstTwo`:
$$\widehat{f}(2) = \widehat{f}_{\mathrm{comp}}(2) + \alpha_P(2)^2 \beta_P(1).$$ -/
theorem incidenceEst_two_eq_compiled_add (QHat : ℕ → ℝ) (NP : ℝ) (RP : ℕ → ℝ) :
    incidenceEst QHat NP RP 2 =
      compiledIncidenceEstTwo QHat NP RP +
        (alphaCoeff (RP 2) NP (RP 1)) ^ 2 * betaCoeff (QHat 1) NP (RP 1) := by
  rw [incidenceEst_two, compiledIncidenceEstTwo_def]

private lemma setIntegral_succ_mul_pow_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Set.Icc a b, ((n : ℝ) + 1) * r ^ n = b ^ (n + 1) - a ^ (n + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_pow]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Explicit normalized probability model on $\Omega = [0, 1]$ demonstrating the third-step
back-substitution discrepancy: with $N(r) = 1$, $R(r, t) = (t + 1) r^t$
($\int_0^1 N = \int_0^1 R(\cdot, t) = 1$ and $R(\cdot, 0) = N$), positive region $D_P = [1/2, 1]$,
and constant incidence $f(t) = 1 / 10$, exact observations $\widehat{Q}_P(k) = Q_P(k)$ yield
$\alpha_P(2) = 3 / 2$, $\beta_P(1) = 1 / 10$, exact estimator $\widehat{f}(2) = 1 / 10$ solving
the $3 \times 3$ Toeplitz system, and `Papers.arxiv_2208_02127.compiledIncidenceEstTwo` equal
to $-1 / 8 \neq 1 / 10$, failing the third row of the Toeplitz matrix equation by
$-9 / 40 \neq 0$. -/
theorem compiledIncidenceEstTwo_discrepancy :
    let Ω : Set ℝ := Set.Icc 0 1
    let DP : Set ℝ := Set.Icc (1 / 2) 1
    let N : ℝ → ℝ := fun _ ↦ 1
    let R : ℝ → ℕ → ℝ := fun r t ↦ ((t : ℝ) + 1) * r ^ t
    let f : ℕ → ℝ := fun _ ↦ 1 / 10
    let QHat : ℕ → ℝ := fun k ↦ totalRegionMass volume DP N R f k
    let NP : ℝ := negRegionMass volume DP N
    let RP : ℕ → ℝ := fun k ↦ respRegionMass volume DP R k
    (∀ r ∈ Ω, 0 ≤ N r) ∧
      (∫ r in Ω, N r = 1) ∧
      (∀ t, ∀ r ∈ Ω, 0 ≤ R r t) ∧
      (∀ t, ∫ r in Ω, R r t = 1) ∧
      (∀ r, R r 0 = N r) ∧
      incidenceEst QHat NP RP 2 = 1 / 10 ∧
      compiledIncidenceEstTwo QHat NP RP = -1 / 8 ∧
      incidenceEst QHat NP RP 2 ≠ compiledIncidenceEstTwo QHat NP RP ∧
      ((toeplitzMatrix (fun k ↦ alphaCoeff (RP k) NP (RP 1)) 3) *ᵥ
          ![incidenceEst QHat NP RP 0, incidenceEst QHat NP RP 1,
            compiledIncidenceEstTwo QHat NP RP]) ⟨2, by decide⟩ -
        betaCoeff (QHat 3) NP (RP 1) = -9 / 40 := by
  dsimp only
  set Ω : Set ℝ := Set.Icc 0 1
  set DP : Set ℝ := Set.Icc (1 / 2) 1
  let N : ℝ → ℝ := fun _ ↦ 1
  let R : ℝ → ℕ → ℝ := fun r t ↦ ((t : ℝ) + 1) * r ^ t
  let f : ℕ → ℝ := fun _ ↦ 1 / 10
  let QHat : ℕ → ℝ := fun k ↦ totalRegionMass volume DP N R f k
  let NP : ℝ := negRegionMass volume DP N
  let RP : ℕ → ℝ := fun k ↦ respRegionMass volume DP R k
  have hN_nonneg : ∀ r ∈ Ω, 0 ≤ N r := fun _ _ ↦ zero_le_one
  have hN_one : ∫ r in Ω, N r = 1 := by
    have h0 := setIntegral_succ_mul_pow_Icc (n := 0) (a := (0 : ℝ)) (b := 1) zero_le_one
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one, sub_zero] at h0
    exact h0
  have hR_nonneg : ∀ t, ∀ r ∈ Ω, 0 ≤ R r t := fun t r hr ↦ by
    dsimp only [R]; exact mul_nonneg (by positivity) (pow_nonneg hr.1 t)
  have hR_one : ∀ t, ∫ r in Ω, R r t = 1 := fun t ↦ by
    have ht := setIntegral_succ_mul_pow_Icc (n := t) (a := (0 : ℝ)) (b := 1) zero_le_one
    simp only [one_pow, zero_pow (Nat.succ_ne_zero t), sub_zero] at ht
    exact ht
  have hR0 : ∀ r, R r 0 = N r := fun r ↦ by simp [R, N]
  have hNP : NP = 1 / 2 := by
    have h0 := setIntegral_succ_mul_pow_Icc (n := 0) (a := (1 : ℝ) / 2) (b := 1) (by norm_num)
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one] at h0
    change ∫ r in DP, (1 : ℝ) = 1 / 2
    rw [h0]; norm_num
  have hRP_eq : ∀ t : ℕ, RP t = 1 - (1 / 2 : ℝ) ^ (t + 1) := fun t ↦ by
    have ht := setIntegral_succ_mul_pow_Icc (n := t) (a := (1 : ℝ) / 2) (b := 1) (by norm_num)
    simp only [one_pow] at ht
    exact ht
  have hRP1 : RP 1 = 3 / 4 := by rw [hRP_eq 1]; norm_num
  have hRP2 : RP 2 = 7 / 8 := by rw [hRP_eq 2]; norm_num
  have hRP3 : RP 3 = 15 / 16 := by rw [hRP_eq 3]; norm_num
  have hN_int : IntegrableOn N DP volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hR_int : ∀ t, IntegrableOn (fun r ↦ R r t) DP volume := fun t ↦
    ((continuous_const.mul (continuous_pow t)).continuousOn).integrableOn_compact isCompact_Icc
  have hQ_eq : ∀ k : ℕ, QHat k =
      NP + ∑ t ∈ range k, (1 / 10 : ℝ) * (RP (k - t) - NP) := fun k ↦
    totalRegionMass_eq_add_sum hN_int (fun t _ ↦ hR_int t) (ae_of_all _ hR0)
      (fun _ _ ↦ by norm_num)
  have hQ1 : QHat 1 = 21 / 40 := by
    rw [hQ_eq 1]; simp only [range_one, sum_singleton, tsub_zero, hNP, hRP1]; norm_num
  have hQ2 : QHat 2 = 9 / 16 := by
    rw [hQ_eq 2, sum_range_succ, sum_range_one]
    simp only [tsub_zero, Nat.add_one_sub_one, hNP, hRP1, hRP2]; norm_num
  have hQ3 : QHat 3 = 97 / 160 := by
    rw [hQ_eq 3, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [tsub_zero, Nat.reduceSub, hNP, hRP1, hRP2, hRP3]; norm_num
  have ha2 : alphaCoeff (RP 2) NP (RP 1) = 3 / 2 := by
    rw [alphaCoeff_def, hNP, hRP1, hRP2]; norm_num
  have ha3 : alphaCoeff (RP 3) NP (RP 1) = 7 / 4 := by
    rw [alphaCoeff_def, hNP, hRP1, hRP3]; norm_num
  have hb1 : betaCoeff (QHat 1) NP (RP 1) = 1 / 10 := by
    rw [betaCoeff_def, hNP, hRP1, hQ1]; norm_num
  have hb2 : betaCoeff (QHat 2) NP (RP 1) = 1 / 4 := by rw [betaCoeff_def, hNP, hRP1, hQ2]; norm_num
  have hb3 : betaCoeff (QHat 3) NP (RP 1) = 17 / 40 := by
    rw [betaCoeff_def, hNP, hRP1, hQ3]; norm_num
  have hf0 : incidenceEst QHat NP RP 0 = 1 / 10 := by rw [incidenceEst_zero, hb1]
  have hf1 : incidenceEst QHat NP RP 1 = 1 / 10 := by rw [incidenceEst_one, hb2, ha2, hb1]; norm_num
  have hf2 : incidenceEst QHat NP RP 2 = 1 / 10 := by
    rw [incidenceEst_two, hb3, ha3, ha2, hb1, hb2]; norm_num
  have hc2 : compiledIncidenceEstTwo QHat NP RP = -1 / 8 := by
    rw [compiledIncidenceEstTwo_def, hb3, ha3, ha2, hb1, hb2]; norm_num
  have hne : incidenceEst QHat NP RP 2 ≠ compiledIncidenceEstTwo QHat NP RP := by
    rw [hf2, hc2]; norm_num
  have hmat : ((toeplitzMatrix (fun k ↦ alphaCoeff (RP k) NP (RP 1)) 3) *ᵥ
        ![incidenceEst QHat NP RP 0, incidenceEst QHat NP RP 1,
          compiledIncidenceEstTwo QHat NP RP]) ⟨2, by decide⟩ -
      betaCoeff (QHat 3) NP (RP 1) = -9 / 40 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.row_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, toeplitzMatrix_apply]
    simp only [Fin.val_two, Fin.val_zero, ↓reduceIte, Nat.zero_lt_succ, tsub_zero,
      Nat.reduceAdd, Fin.val_one, Nat.one_lt_ofNat, Nat.add_one_sub_one]
    rw [ha3, ha2, hf0, hf1, hc2, hb3]; norm_num
  exact ⟨hN_nonneg, hN_one, hR_nonneg, hR_one, hR0, hf2, hc2, hne, hmat⟩

end CompiledFormulaNote

end Papers.arxiv_2208_02127
