module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.Model
public import PaperLib.LinearAlgebra.Matrix.NextGeneration
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Analysis.FractionalCalculus.CaputoStability
public import PaperLib.Analysis.ODE.IndirectLyapunov
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.FractionalStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Basic Reproduction Number and Local Stability of the Disease-Free Equilibrium

Formalizes Section 5 (`\label{sec107}`) and Subsection 5.1.1 (`\label{sec109}`) of Saleh and
Abed-Elhameed, *A new fractional model in Caputo sense for studying the dynamics of COVID-19
spread in France* (`arXiv:2208.07717v1`):

- **Next-generation matrix and basic reproduction number (`\label{sec107}`, `\eqref{E108}`)**:
  new-infection Jacobian $F$, transition Jacobian $V$ and its exact inverse $V^{-1}$, the next
  generation matrix $F V^{-1}$, characteristic polynomial $\det(\lambda I_3 - F V^{-1}) =
  \lambda^2(\lambda - R_0)$ establishing spectral radius $\rho(F V^{-1}) = R_0$, the
  four-pathway decomposition $R_0 = R_1 + R_2 + R_3 + R_4$, entrywise nonnegativity of $F$,
  nonsingular M-matrix structure of $V$, and equivalence of $R_0$ with
  `Matrix.nextGenerationNumber F V`.
- **Local asymptotic stability of $D_0$ (Theorem 1, `\label{sec109}`, `\eqref{mat1}`,
  `\eqref{mat2}`)**: analytical Fréchet derivative `HasFDerivAt` and $C^n$ regularity of
  `sihurField p` at $D_0$ given by the $5 \times 5$ Jacobian $J_{D_0}$, characteristic polynomial
  factorization $\det(\lambda I_5 - J_{D_0}) = (\lambda + \mu)^2(\lambda^3 + C_1 \lambda^2 +
  C_2 \lambda + C_3)$, positivity of $C_1, C_2, C_3$ and the Routh–Hurwitz determinant
  $C_1 C_2 - C_3 > 0$ for $R_0 < 1$, Hurwitz and Matignon stability (`Matrix.IsHurwitzStable`,
  `Matrix.IsMatignonStable α`), nonlinear local asymptotic stability for both Caputo fractional
  systems (`0 < α < 1`, `ODE.IsCaputoLocallyAsymptoticallyStable`) and integer-order ODEs
  (`ODE.IsLocallyAsymptoticallyStable`) when $R_0 < 1$, zero-eigenvalue criticality at $R_0 = 1$,
  and existence of a strictly positive real eigenvalue $\lambda > 0$ with Matignon instability and
  non-decaying Caputo eigenmodes when $R_0 > 1$.
- **Section 5 NGM matrix erratum witness (`SIURDmodel.tex`, lines 323 and 327)**: explicit
  definitions `paperNgmV` and `paperNgmVInv` and counterexample `erratum_paperNGM_matrix_mismatch`.

## Main declarations

- `Papers.«arxiv-2208.07717».ngmF`, `Papers.«arxiv-2208.07717».ngmV`,
  `Papers.«arxiv-2208.07717».ngmVInv`, `Papers.«arxiv-2208.07717».ngmVInv_eq_inv`,
  `Papers.«arxiv-2208.07717».nextGenMatrix`, `Papers.«arxiv-2208.07717».nextGenMatrix_eq_canonical`,
  `Papers.«arxiv-2208.07717».ngmF_isEntrywiseNonneg`,
  `Papers.«arxiv-2208.07717».ngmV_isNonsingularMMatrix`,
  `Papers.«arxiv-2208.07717».basicReproNumber`,
  `Papers.«arxiv-2208.07717».basicReproNumber_eq_nextGenerationNumber`,
  `Papers.«arxiv-2208.07717».reproR₁`..`Papers.«arxiv-2208.07717».reproR₄`,
  `Papers.«arxiv-2208.07717».charpoly_nextGenMatrix`:
  next-generation matrices, M-matrix splitting, basic reproduction number $R_0$, and spectral
  characterization.
- `Papers.«arxiv-2208.07717».jacobianDFE`,
  `Papers.«arxiv-2208.07717».hasFDerivAt_sihurField_dfe`,
  `Papers.«arxiv-2208.07717».contDiffOn_sihurField`,
  `Papers.«arxiv-2208.07717».contDiffAt_sihurField_dfe`,
  `Papers.«arxiv-2208.07717».charCoeffC₁`..`Papers.«arxiv-2208.07717».charCoeffC₃`,
  `Papers.«arxiv-2208.07717».charpoly_jacobianDFE`,
  `Papers.«arxiv-2208.07717».jacobianDFE_eigenvalues_sector_of_basicReproNumber_lt_one`,
  `Papers.«arxiv-2208.07717».jacobianDFE_isHurwitzStable`,
  `Papers.«arxiv-2208.07717».jacobianDFE_isMatignonStable`,
  `Papers.«arxiv-2208.07717».jacobianDFE_caputo_linear_tendsto_zero`,
  `Papers.«arxiv-2208.07717».isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one`,
  `Papers.«arxiv-2208.07717».isLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one`,
  `Papers.«arxiv-2208.07717».zero_eigenvalue_jacobianDFE_of_basicReproNumber_eq_one`,
  `Papers.«arxiv-2208.07717».exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one`,
  `Papers.«arxiv-2208.07717».not_isMatignonStable_jacobianDFE_of_basicReproNumber_gt_one`,
  `Papers.«arxiv-2208.07717».exists_caputo_linear_not_tendsto_zero_of_basicReproNumber_gt_one`:
  analytical Jacobian Fréchet derivative and smoothness at $D_0$, characteristic polynomial,
  Routh–Hurwitz and Matignon stability, nonlinear fractional and integer-order local asymptotic
  stability for $R_0 < 1$, criticality at $R_0 = 1$, and instability for $R_0 > 1$.
- `Papers.«arxiv-2208.07717».paperNgmV`, `Papers.«arxiv-2208.07717».paperNgmVInv`,
  `Papers.«arxiv-2208.07717».erratum_paperNGM_matrix_mismatch`:
  Section 5 printed NGM matrix discrepancy witness.

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`):
  - Section `\label{sec107}`, Equation `\label{E108}`: `ngmF`, `ngmV`, `ngmVInv`, `nextGenMatrix`,
    `basicReproNumber`, `basicReproNumber_eq_nextGenerationNumber`, `reproR₁`..`reproR₄`,
    `basicReproNumber_eq_sum`, `charpoly_nextGenMatrix`.
  - Subsection `\label{sec109}`, Equations `\label{mat1}`–`\label{mat2}`, Theorem 1:
    `jacobianDFE`, `hasFDerivAt_sihurField_dfe`, `contDiffOn_sihurField`,
    `contDiffAt_sihurField_dfe`, `charCoeffC₁`..`charCoeffC₃`, `charpoly_jacobianDFE`,
    `routhHurwitz_pos_of_basicReproNumber_lt_one`,
    `jacobianDFE_eigenvalues_sector_of_basicReproNumber_lt_one`,
    `jacobianDFE_isHurwitzStable`, `jacobianDFE_isMatignonStable`,
    `jacobianDFE_caputo_linear_tendsto_zero`,
    `isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one`,
    `isLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one`,
    `zero_eigenvalue_jacobianDFE_of_basicReproNumber_eq_one`,
    `exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one`,
    `not_isMatignonStable_jacobianDFE_of_basicReproNumber_gt_one`,
    `exists_caputo_linear_not_tendsto_zero_of_basicReproNumber_gt_one`.

## Formalization notes

- In `SIURDmodel.tex` (`arXiv:2208.07717v1`, Section 5, lines 323 and 327), the printed matrix $V$
  (`paperNgmV`) scales rows by $k_2 k_3, k_1 k_3, k_1 k_2$ with positive off-diagonals, and the
  printed inverse $V^{-1}$ (`paperNgmVInv`) omits $\tau$ in the $(2, 1)$ entry $1 / (k_2 k_3)$
  (`erratum_paperNGM_matrix_mismatch`), though its first column and hence
  $(F V^{-1})_{0,0} = R_0$ remain unaffected.
- See also `README.md` (`## Formalization Notes`) for notes on the Lyapunov weight $\Psi_2$
  (Subsection 5.1.2) and Table 2.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter Polynomial Set
open scoped Matrix Topology

/-! ### 1. Next-Generation Matrix and Basic Reproduction Number `R₀` -/

section NextGenerationMatrix

/-- New-infection Jacobian matrix `F` at the disease-free equilibrium `D₀`
(`arXiv:2208.07717v1`, Section `\ref{sec107}`). -/
def ngmF (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.β
    | 0, 1 => p.β * p.q
    | 0, 2 => p.β * p.m
    | _, _ => 0

/-- Transition-outflow Jacobian matrix `V` on the infected classes `(I, H, U)` at `D₀`. -/
def ngmV (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.k₁
    | 1, 0 => -p.γ₁
    | 1, 1 => p.k₂
    | 2, 0 => -p.γ₂
    | 2, 1 => -p.τ
    | 2, 2 => p.k₃
    | _, _ => 0

/-- Explicit inverse `V⁻¹` of the transition matrix `ngmV p` (`arXiv:2208.07717v1`,
Section `\ref{sec107}`). -/
noncomputable def ngmVInv (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / p.k₁
    | 1, 0 => p.γ₁ / (p.k₁ * p.k₂)
    | 1, 1 => 1 / p.k₂
    | 2, 0 => (p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₁ * p.k₂ * p.k₃)
    | 2, 1 => p.τ / (p.k₂ * p.k₃)
    | 2, 2 => 1 / p.k₃
    | _, _ => 0

/-- Right-inverse identity `V * V⁻¹ = 1` whenever `k₁, k₂, k₃ ≠ 0`. -/
theorem ngmV_mul_ngmVInv {p : SIHURParams} (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    ngmV p * ngmVInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmV, ngmVInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hk₁, hk₂, hk₃] <;> ring

/-- Left-inverse identity `V⁻¹ * V = 1` whenever `k₁, k₂, k₃ ≠ 0`. -/
theorem ngmVInv_mul_ngmV {p : SIHURParams} (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    ngmVInv p * ngmV p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmV, ngmVInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hk₁, hk₂, hk₃] <;> ring

/-- Next-generation matrix `K = F V⁻¹` (`arXiv:2208.07717v1`, Section `\ref{sec107}`). -/
noncomputable def nextGenMatrix (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  ngmF p * ngmVInv p

/-- Direct-transmission contribution `R₁ = β / k₁` to `R₀`. -/
noncomputable def reproR₁ (p : SIHURParams) : ℝ := p.β / p.k₁

/-- Definitional unfolding of `reproR₁`. -/
lemma reproR₁_def (p : SIHURParams) : reproR₁ p = p.β / p.k₁ := rfl

/-- Hospitalized-transmission contribution `R₂ = β q γ₁ / (k₁ k₂)` to `R₀`. -/
noncomputable def reproR₂ (p : SIHURParams) : ℝ := p.β * p.q * (p.γ₁ / (p.k₁ * p.k₂))

/-- Definitional unfolding of `reproR₂`. -/
lemma reproR₂_def (p : SIHURParams) : reproR₂ p = p.β * p.q * (p.γ₁ / (p.k₁ * p.k₂)) := rfl

/-- Hospital-to-ICU transmission contribution `R₃ = β m γ₁ τ / (k₁ k₂ k₃)` to `R₀`. -/
noncomputable def reproR₃ (p : SIHURParams) : ℝ :=
  p.β * p.m * (p.γ₁ * p.τ / (p.k₁ * p.k₂ * p.k₃))

/-- Definitional unfolding of `reproR₃`. -/
lemma reproR₃_def (p : SIHURParams) :
    reproR₃ p = p.β * p.m * (p.γ₁ * p.τ / (p.k₁ * p.k₂ * p.k₃)) := rfl

/-- Direct-ICU transmission contribution `R₄ = β m γ₂ / (k₁ k₃)` to `R₀`. -/
noncomputable def reproR₄ (p : SIHURParams) : ℝ := p.β * p.m * (p.γ₂ / (p.k₁ * p.k₃))

/-- Definitional unfolding of `reproR₄`. -/
lemma reproR₄_def (p : SIHURParams) : reproR₄ p = p.β * p.m * (p.γ₂ / (p.k₁ * p.k₃)) := rfl

/-- Basic reproduction number
`R₀ = (β / k₁)(1 + q γ₁ / k₂ + m (γ₁ τ + γ₂ k₂) / (k₂ k₃))` (`\eqref{E108}`). -/
noncomputable def basicReproNumber (p : SIHURParams) : ℝ :=
  (p.β / p.k₁) * (1 + p.q * (p.γ₁ / p.k₂) + p.m * ((p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₂ * p.k₃)))

/-- Definitional unfolding of `basicReproNumber`. -/
lemma basicReproNumber_def (p : SIHURParams) :
    basicReproNumber p =
      (p.β / p.k₁) *
        (1 + p.q * (p.γ₁ / p.k₂) + p.m * ((p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₂ * p.k₃))) :=
  rfl

/-- Four-pathway decomposition `R₀ = R₁ + R₂ + R₃ + R₄` (`arXiv:2208.07717v1`,
Section `\ref{sec107}`). -/
theorem basicReproNumber_eq_sum {p : SIHURParams} (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0)
    (hk₃ : p.k₃ ≠ 0) :
    basicReproNumber p = reproR₁ p + reproR₂ p + reproR₃ p + reproR₄ p := by
  unfold basicReproNumber reproR₁ reproR₂ reproR₃ reproR₄
  field_simp [hk₁, hk₂, hk₃]
  ring

theorem reproR₁_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ reproR₁ p :=
  div_nonneg hp.hβ.le hp.k₁_pos.le

theorem reproR₂_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ reproR₂ p :=
  mul_nonneg (mul_nonneg hp.hβ.le hp.hq) (div_nonneg hp.hγ₁ (mul_pos hp.k₁_pos hp.k₂_pos).le)

theorem reproR₃_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ reproR₃ p :=
  mul_nonneg (mul_nonneg hp.hβ.le hp.hm)
    (div_nonneg (mul_nonneg hp.hγ₁ hp.hτ) (mul_pos (mul_pos hp.k₁_pos hp.k₂_pos) hp.k₃_pos).le)

theorem reproR₄_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ reproR₄ p :=
  mul_nonneg (mul_nonneg hp.hβ.le hp.hm) (div_nonneg hp.hγ₂ (mul_pos hp.k₁_pos hp.k₃_pos).le)

/-- Nonnegativity of `R₁, R₂, R₃, R₄` and strict positivity `0 < R₀` under `p.IsBiological`. -/
theorem basicReproNumber_pos {p : SIHURParams} (hp : p.IsBiological) :
    0 < basicReproNumber p := by
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  rw [basicReproNumber_eq_sum hk₁.ne' hk₂.ne' hk₃.ne']
  have h1 : 0 < reproR₁ p := div_pos hp.hβ hk₁
  have h2 := reproR₂_nonneg hp
  have h3 := reproR₃_nonneg hp
  have h4 := reproR₄_nonneg hp
  linarith

/-- Characteristic polynomial of the next-generation matrix:
`charpoly (F V⁻¹) = X² (X - R₀)`, showing `R₀` is the dominant eigenvalue (spectral radius
`ρ(F V⁻¹) = R₀`). -/
theorem charpoly_nextGenMatrix (p : SIHURParams) :
    Matrix.charpoly (nextGenMatrix p) = X ^ 2 * (X - C (basicReproNumber p)) := by
  have h00 : nextGenMatrix p 0 0 = basicReproNumber p := by
    simp [nextGenMatrix, ngmF, ngmVInv, basicReproNumber, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h10 : nextGenMatrix p 1 0 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  have h11 : nextGenMatrix p 1 1 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  have h12 : nextGenMatrix p 1 2 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  have h20 : nextGenMatrix p 2 0 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  have h21 : nextGenMatrix p 2 1 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  have h22 : nextGenMatrix p 2 2 = 0 := by
    simp [nextGenMatrix, ngmF, ngmVInv, Matrix.mul_apply]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [h00, h10, h11, h12, h20, h21, h22]
  ring

/-- The explicit inverse `ngmVInv p` equals the matrix inverse `(ngmV p)⁻¹` whenever
`k₁, k₂, k₃ ≠ 0`. -/
theorem ngmVInv_eq_inv {p : SIHURParams} (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    ngmVInv p = (ngmV p)⁻¹ :=
  (Matrix.inv_eq_right_inv (ngmV_mul_ngmVInv hk₁ hk₂ hk₃)).symm

/-- `nextGenMatrix p` coincides with canonical `Matrix.nextGenerationMatrix (ngmF p) (ngmV p)`
whenever `k₁, k₂, k₃ ≠ 0`. -/
theorem nextGenMatrix_eq_canonical {p : SIHURParams}
    (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    nextGenMatrix p = Matrix.nextGenerationMatrix (ngmF p) (ngmV p) := by
  rw [nextGenMatrix, Matrix.nextGenerationMatrix_def, ngmVInv_eq_inv hk₁ hk₂ hk₃]

/-- Under `p.IsBiological`, the new-infection matrix `ngmF p` is entrywise nonnegative. -/
theorem ngmF_isEntrywiseNonneg {p : SIHURParams} (hp : p.IsBiological) :
    (ngmF p).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j
  have hβ := hp.hβ.le
  have hq := hp.hq
  have hm := hp.hm
  fin_cases i <;> fin_cases j <;> simp only [ngmF, Matrix.of_apply]
  · exact hβ
  · exact mul_nonneg hβ hq
  · exact mul_nonneg hβ hm
  all_goals exact le_rfl

/-- Under `p.IsBiological`, the transition matrix `ngmV p` is a nonsingular M-matrix. -/
theorem ngmV_isNonsingularMMatrix {p : SIHURParams} (hp : p.IsBiological) :
    (ngmV p).IsNonsingularMMatrix := by
  have hZ : (ngmV p).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    have hγ₁ := hp.hγ₁
    have hγ₂ := hp.hγ₂
    have hτ := hp.hτ
    fin_cases i <;> fin_cases j <;> simp_all [ngmV]
  have hchar : (-ngmV p).charpoly = (X + C p.k₁) * (X + C p.k₂) * (X + C p.k₃) := by
    rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp [ngmV]
    ring
  have hHur : (-ngmV p).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, hchar]
    intro z hz
    simp only [map_mul, map_add, aeval_X, aeval_C, mul_eq_zero] at hz
    rcases hz with (h1 | h2) | h3
    · have hz1 : z = -(p.k₁ : ℂ) := eq_neg_of_add_eq_zero_left h1
      rw [hz1, Complex.neg_re, Complex.ofReal_re]
      linarith [hp.k₁_pos]
    · have hz2 : z = -(p.k₂ : ℂ) := eq_neg_of_add_eq_zero_left h2
      rw [hz2, Complex.neg_re, Complex.ofReal_re]
      linarith [hp.k₂_pos]
    · have hz3 : z = -(p.k₃ : ℂ) := eq_neg_of_add_eq_zero_left h3
      rw [hz3, Complex.neg_re, Complex.ofReal_re]
      linarith [hp.k₃_pos]
  exact hZ.isNonsingularMMatrix_iff_isHurwitzStable_neg.mpr hHur

/-- Under `p.IsBiological`, `basicReproNumber p` equals the canonical next-generation spectral
threshold `Matrix.nextGenerationNumber (ngmF p) (ngmV p) = perronRoot (F * V⁻¹)`. -/
theorem basicReproNumber_eq_nextGenerationNumber {p : SIHURParams} (hp : p.IsBiological) :
    basicReproNumber p = Matrix.nextGenerationNumber (ngmF p) (ngmV p) := by
  have hF := ngmF_isEntrywiseNonneg hp
  have hV := ngmV_isNonsingularMMatrix hp
  have hrow : ∀ i : Fin 3, i ≠ 0 → ∀ j : Fin 3, ngmF p i j = 0 := by
    intro i hi j
    fin_cases i <;> simp_all [ngmF]
  rw [Matrix.nextGenerationNumber_eq_of_row_support hF hV hrow,
    ← ngmVInv_eq_inv hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne']
  simp [ngmF, ngmVInv, basicReproNumber, Fin.sum_univ_three]
  ring

end NextGenerationMatrix

/-! ### 2. Jacobian at `D₀`, Characteristic Polynomial, Routh–Hurwitz, and Matignon Sector -/

section LocalStability

/-- `5 × 5` Jacobian matrix `J_{D₀}` of `sihurField p` at the disease-free equilibrium `D₀`
(`arXiv:2208.07717v1`, Equation `\eqref{mat1}`). -/
def jacobianDFE (p : SIHURParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.μ
    | 0, 1 => -p.β
    | 0, 2 => -p.β * p.q
    | 0, 3 => -p.β * p.m
    | 1, 1 => p.β - p.k₁
    | 1, 2 => p.β * p.q
    | 1, 3 => p.β * p.m
    | 2, 1 => p.γ₁
    | 2, 2 => -p.k₂
    | 3, 1 => p.γ₂
    | 3, 2 => p.τ
    | 3, 3 => -p.k₃
    | 4, 1 => p.θ₁
    | 4, 2 => p.θ₂
    | 4, 3 => p.θ₃
    | 4, 4 => -p.μ
    | _, _ => 0

/-- Analytical Fréchet derivative of `sihurField p` at the disease-free equilibrium `dfe p`:
`D(sihurField p)(D₀) = (jacobianDFE p).toEuclideanLin` whenever `Λ ≠ 0` and `μ ≠ 0`. -/
theorem hasFDerivAt_sihurField_dfe {p : SIHURParams} (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0) :
    HasFDerivAt (sihurField p) (Matrix.toEuclideanLin (jacobianDFE p)).toContinuousLinearMap
      (dfe p) := by
  let p₀ : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 5)
  let p₁ : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 5)
  let p₂ : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 5)
  let p₃ : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 5)
  let p₄ : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (4 : Fin 5)
  have hS : HasFDerivAt susceptible p₀ (dfe p) := p₀.hasFDerivAt
  have hI : HasFDerivAt infected p₁ (dfe p) := p₁.hasFDerivAt
  have hH : HasFDerivAt hospitalized p₂ (dfe p) := p₂.hasFDerivAt
  have hU : HasFDerivAt icu p₃ (dfe p) := p₃.hasFDerivAt
  have hR : HasFDerivAt recovered p₄ (dfe p) := p₄.hasFDerivAt
  have hN : HasFDerivAt totalPop (p₀ + p₁ + p₂ + p₃ + p₄) (dfe p) :=
    (((hS.add hI).add hH).add hU).add hR
  let num' : SIHURState →L[ℝ] ℝ := p.β • (p₁ + p.q • p₂ + p.m • p₃)
  have hnum : HasFDerivAt (fun P ↦ p.β * (infected P + p.q * hospitalized P + p.m * icu P))
      num' (dfe p) :=
    ((hI.add (hH.const_mul p.q)).add (hU.const_mul p.m)).const_mul p.β
  have hN_ne : totalPop (dfe p) ≠ 0 := by rw [totalPop_dfe]; exact div_ne_zero hΛ hμ
  have hinv : HasFDerivAt (fun P ↦ (totalPop P)⁻¹)
      (-(totalPop (dfe p) ^ 2)⁻¹ • (p₀ + p₁ + p₂ + p₃ + p₄)) (dfe p) :=
    ((hasFDerivAt_inv hN_ne).comp (dfe p) hN).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hφ : HasFDerivAt (forceOfInfection p) ((p.Λ / p.μ)⁻¹ • num') (dfe p) := by
    refine (hnum.mul hinv).congr_fderiv ?_
    ext v
    simp [totalPop_dfe]
  have hφS : HasFDerivAt (fun P ↦ forceOfInfection p P * susceptible P) num' (dfe p) := by
    refine (hφ.mul hS).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, susceptible_dfe,
      forceOfInfection_dfe, zero_smul, zero_add]
    field_simp [hΛ, hμ]
  have hf₀ : HasFDerivAt
      (fun P ↦ p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P)
      (-num' - p.μ • p₀) (dfe p) :=
    (((hasFDerivAt_const p.Λ (dfe p)).sub hφS).sub (hS.const_mul p.μ)).congr_fderiv (by simp)
  have hf₁ : HasFDerivAt (fun P ↦ forceOfInfection p P * susceptible P - p.k₁ * infected P)
      (num' - p.k₁ • p₁) (dfe p) :=
    hφS.sub (hI.const_mul p.k₁)
  have hf₂ : HasFDerivAt (fun P ↦ p.γ₁ * infected P - p.k₂ * hospitalized P)
      (p.γ₁ • p₁ - p.k₂ • p₂) (dfe p) :=
    (hI.const_mul p.γ₁).sub (hH.const_mul p.k₂)
  have hf₃ : HasFDerivAt (fun P ↦ p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P)
      (p.γ₂ • p₁ + p.τ • p₂ - p.k₃ • p₃) (dfe p) :=
    ((hI.const_mul p.γ₂).add (hH.const_mul p.τ)).sub (hU.const_mul p.k₃)
  have hf₄ : HasFDerivAt
      (fun P ↦ p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P)
      (p.θ₁ • p₁ + p.θ₂ • p₂ + p.θ₃ • p₃ - p.μ • p₄) (dfe p) :=
    (((hI.const_mul p.θ₁).add (hH.const_mul p.θ₂)).add (hU.const_mul p.θ₃)).sub (hR.const_mul p.μ)
  let rows : Fin 5 → (SIHURState →L[ℝ] ℝ) :=
    ![-num' - p.μ • p₀, num' - p.k₁ • p₁, p.γ₁ • p₁ - p.k₂ • p₂,
      p.γ₂ • p₁ + p.τ • p₂ - p.k₃ • p₃, p.θ₁ • p₁ + p.θ₂ • p₂ + p.θ₃ • p₃ - p.μ • p₄]
  have hpi : HasFDerivAt
      (fun P ↦ ![p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P,
        forceOfInfection p P * susceptible P - p.k₁ * infected P,
        p.γ₁ * infected P - p.k₂ * hospitalized P,
        p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P,
        p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P])
      (ContinuousLinearMap.pi rows) (dfe p) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [rows] using hf₀
    · simpa [rows] using hf₁
    · simpa [rows] using hf₂
    · simpa [rows] using hf₃
    · simpa [rows] using hf₄
  let L : (Fin 5 → ℝ) →L[ℝ] SIHURState :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp : HasFDerivAt (sihurField p) (L.comp (ContinuousLinearMap.pi rows)) (dfe p) :=
    L.hasFDerivAt.comp (dfe p) hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [L, rows, num', p₀, p₁, p₂, p₃, p₄, jacobianDFE,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

/-- Cubic characteristic polynomial coefficient `C₁ = k₁ + k₂ + k₃ - k₁ R₁` (`\eqref{mat2}`). -/
noncomputable def charCoeffC₁ (p : SIHURParams) : ℝ :=
  p.k₁ + p.k₂ + p.k₃ - p.k₁ * reproR₁ p

/-- Cubic characteristic polynomial coefficient
`C₂ = k₂ k₃ + k₁ k₂ (1 - R₂) + k₁ k₃ (1 - R₄) - k₁ (k₂ + k₃) R₁` (`\eqref{mat2}`). -/
noncomputable def charCoeffC₂ (p : SIHURParams) : ℝ :=
  p.k₂ * p.k₃ + p.k₁ * p.k₂ * (1 - reproR₂ p) + p.k₁ * p.k₃ * (1 - reproR₄ p) -
    p.k₁ * (p.k₂ + p.k₃) * reproR₁ p

/-- Cubic characteristic polynomial coefficient `C₃ = k₁ k₂ k₃ (1 - R₀)` (`\eqref{mat2}`). -/
noncomputable def charCoeffC₃ (p : SIHURParams) : ℝ :=
  p.k₁ * p.k₂ * p.k₃ * (1 - basicReproNumber p)

/-- Reduced infected-block cubic characteristic polynomial `λ³ + C₁ λ² + C₂ λ + C₃`
(`\eqref{mat2}`). -/
noncomputable def infectedCharPoly (p : SIHURParams) : ℝ[X] :=
  X ^ 3 + C (charCoeffC₁ p) * X ^ 2 + C (charCoeffC₂ p) * X + C (charCoeffC₃ p)

/-- Exact factorization of the `5 × 5` Jacobian characteristic polynomial at `D₀`:
`charpoly (J_{D₀}) = (X + μ)² (X³ + C₁ X² + C₂ X + C₃)` (`\eqref{mat2}`). -/
theorem charpoly_jacobianDFE {p : SIHURParams} (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    Matrix.charpoly (jacobianDFE p) = (X + C p.μ) ^ 2 * infectedCharPoly p := by
  let M : Matrix (Fin 5) (Fin 5) ℝ[X] :=
    Matrix.scalar (Fin 5) X - (jacobianDFE p).map C
  change M.det = (X + C p.μ) ^ 2 * infectedCharPoly p
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  have h10 : M 1 0 = 0 := by simp [M, jacobianDFE]
  have h20 : M 2 0 = 0 := by simp [M, jacobianDFE]
  have h30 : M 3 0 = 0 := by simp [M, jacobianDFE]
  have h40 : M 4 0 = 0 := by simp [M, jacobianDFE]
  rw [h10, h20, h30, h40]
  simp only [mul_zero, zero_mul, add_zero]
  have h00 : M 0 0 = X + C p.μ := by simp [M, jacobianDFE]
  rw [h00, Fin.val_zero, pow_zero, one_mul]
  let M₁ : Matrix (Fin 4) (Fin 4) ℝ[X] := M.submatrix Fin.succ Fin.succ
  change (X + C p.μ) * M₁.det = (X + C p.μ) ^ 2 * infectedCharPoly p
  rw [Matrix.det_succ_column M₁ (3 : Fin 4), Fin.sum_univ_four]
  have h03 : M₁ 0 3 = 0 := by simp [M₁, M, jacobianDFE]
  have h13 : M₁ 1 3 = 0 := by simp [M₁, M, jacobianDFE]
  have h23 : M₁ 2 3 = 0 := by simp [M₁, M, jacobianDFE]
  rw [h03, h13, h23]
  simp only [mul_zero, zero_mul, zero_add]
  have h33 : M₁ 3 3 = X + C p.μ := by simp [M₁, M, jacobianDFE]
  rw [h33]
  have hsign : (-1 : ℝ[X]) ^ ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by norm_num
  rw [hsign, one_mul]
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => X - C (p.β - p.k₁)
    | 0, 1 => -C (p.β * p.q)
    | 0, 2 => -C (p.β * p.m)
    | 1, 0 => -C p.γ₁
    | 1, 1 => X + C p.k₂
    | 2, 0 => -C p.γ₂
    | 2, 1 => -C p.τ
    | 2, 2 => X + C p.k₃
    | _, _ => 0
  have hsub_eq : M₁.submatrix (Fin.succAbove 3) (Fin.succAbove 3) = M₂ :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [M₁, M, M₂, jacobianDFE, Fin.succAbove, Fin.lt_def, map_mul]
  rw [hsub_eq]
  have hcoeff1 : -(p.β - p.k₁) + p.k₂ + p.k₃ = charCoeffC₁ p := by
    unfold charCoeffC₁ reproR₁; field_simp [hk₁]; ring
  have hcoeff2 : (-(p.β - p.k₁)) * p.k₂ + (-(p.β - p.k₁)) * p.k₃ + p.k₂ * p.k₃ -
      p.β * p.q * p.γ₁ - p.β * p.m * p.γ₂ = charCoeffC₂ p := by
    unfold charCoeffC₂ reproR₁ reproR₂ reproR₄; field_simp [hk₁, hk₂, hk₃]; ring
  have hcoeff3 : (-(p.β - p.k₁)) * p.k₂ * p.k₃ - p.β * p.q * p.γ₁ * p.k₃ -
      p.β * p.m * p.γ₁ * p.τ - p.β * p.m * p.γ₂ * p.k₂ = charCoeffC₃ p := by
    unfold charCoeffC₃ basicReproNumber; field_simp [hk₁, hk₂, hk₃]; ring
  have hM₂ : M₂.det = infectedCharPoly p := by
    rw [Matrix.det_fin_three]
    simp only [M₂, Matrix.of_apply]
    have hdet_poly :
        (X - C (p.β - p.k₁)) * (X + C p.k₂) * (X + C p.k₃) -
        (X - C (p.β - p.k₁)) * 0 * -C p.τ -
        -C (p.β * p.q) * -C p.γ₁ * (X + C p.k₃) +
        -C (p.β * p.q) * 0 * -C p.γ₂ +
        -C (p.β * p.m) * -C p.γ₁ * -C p.τ -
        -C (p.β * p.m) * (X + C p.k₂) * -C p.γ₂ =
        X ^ 3 + C (-(p.β - p.k₁) + p.k₂ + p.k₃) * X ^ 2 +
        C ((-(p.β - p.k₁)) * p.k₂ + (-(p.β - p.k₁)) * p.k₃ + p.k₂ * p.k₃ -
          p.β * p.q * p.γ₁ - p.β * p.m * p.γ₂) * X +
        C ((-(p.β - p.k₁)) * p.k₂ * p.k₃ - p.β * p.q * p.γ₁ * p.k₃ -
          p.β * p.m * p.γ₁ * p.τ - p.β * p.m * p.γ₂ * p.k₂) := by
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    rw [hdet_poly, hcoeff1, hcoeff2, hcoeff3]
    rfl
  rw [hM₂]
  ring

/-- Positivity of `C₁`, `C₂`, `C₃`, and the Routh–Hurwitz determinant `C₁ C₂ - C₃ > 0`
whenever `p.IsBiological` and `R₀ < 1`. -/
theorem routhHurwitz_pos_of_basicReproNumber_lt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) :
    0 < charCoeffC₁ p ∧ 0 < charCoeffC₂ p ∧ 0 < charCoeffC₃ p ∧
      0 < charCoeffC₁ p * charCoeffC₂ p - charCoeffC₃ p := by
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  have hsum := basicReproNumber_eq_sum hk₁.ne' hk₂.ne' hk₃.ne'
  have hr₁ := reproR₁_nonneg hp
  have hr₂ := reproR₂_nonneg hp
  have hr₃ := reproR₃_nonneg hp
  have hr₄ := reproR₄_nonneg hp
  have hlt1 : reproR₁ p < 1 := by linarith
  have hlt12 : reproR₁ p + reproR₂ p < 1 := by linarith
  have hlt14 : reproR₁ p + reproR₄ p < 1 := by linarith
  have hC₁ : 0 < charCoeffC₁ p := by
    unfold charCoeffC₁
    have : p.k₁ * reproR₁ p < p.k₁ := mul_lt_of_lt_one_right hk₁ hlt1
    linarith
  have hC₂_eq : charCoeffC₂ p =
      p.k₂ * p.k₃ + p.k₁ * p.k₂ * (1 - reproR₁ p - reproR₂ p) +
        p.k₁ * p.k₃ * (1 - reproR₁ p - reproR₄ p) := by
    unfold charCoeffC₂; ring
  have hC₂ : 0 < charCoeffC₂ p := by
    rw [hC₂_eq]
    have : 0 < p.k₂ * p.k₃ := mul_pos hk₂ hk₃
    have : 0 < p.k₁ * p.k₂ * (1 - reproR₁ p - reproR₂ p) :=
      mul_pos (mul_pos hk₁ hk₂) (by linarith)
    have : 0 < p.k₁ * p.k₃ * (1 - reproR₁ p - reproR₄ p) :=
      mul_pos (mul_pos hk₁ hk₃) (by linarith)
    linarith
  have hC₃ : 0 < charCoeffC₃ p := by
    unfold charCoeffC₃
    exact mul_pos (mul_pos (mul_pos hk₁ hk₂) hk₃) (by linarith)
  have hRH : 0 < charCoeffC₁ p * charCoeffC₂ p - charCoeffC₃ p := by
    have hC₁_gt : p.k₂ + p.k₃ < charCoeffC₁ p := by
      unfold charCoeffC₁
      have : p.k₁ * reproR₁ p < p.k₁ := mul_lt_of_lt_one_right hk₁ hlt1
      linarith
    have hprod : (p.k₂ + p.k₃) * charCoeffC₂ p < charCoeffC₁ p * charCoeffC₂ p :=
      mul_lt_mul_of_pos_right hC₁_gt hC₂
    have hdiff : charCoeffC₃ p ≤ (p.k₂ + p.k₃) * charCoeffC₂ p := by
      rw [hC₂_eq]
      unfold charCoeffC₃
      rw [hsum]
      have ha : 0 ≤ (p.k₂ + p.k₃) * (p.k₂ * p.k₃) := by positivity
      have hb : 0 ≤ p.k₁ * p.k₂ ^ 2 * (1 - reproR₁ p - reproR₂ p) :=
        mul_nonneg (mul_nonneg hk₁.le (sq_nonneg _)) (by linarith)
      have hc : 0 ≤ p.k₁ * p.k₃ ^ 2 * (1 - reproR₁ p - reproR₄ p) :=
        mul_nonneg (mul_nonneg hk₁.le (sq_nonneg _)) (by linarith)
      have hd : 0 ≤ p.k₁ * p.k₂ * p.k₃ * (1 - reproR₁ p + reproR₃ p) :=
        mul_nonneg (mul_nonneg (mul_nonneg hk₁.le hk₂.le) hk₃.le) (by linarith)
      nlinarith
    linarith
  exact ⟨hC₁, hC₂, hC₃, hRH⟩

/-- **Degree-3 Routh–Hurwitz criterion**: every complex root `λ` of `X³ + c₁ X² + c₂ X + c₃`
with `c₁ > 0`, `c₂ > 0`, `c₃ > 0`, and `c₁ c₂ > c₃` has strictly negative real part `λ.re < 0`. -/
theorem re_lt_zero_of_routhHurwitz {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hRH : 0 < c₁ * c₂ - c₃) {lam : ℂ}
    (hroot : lam ^ 3 + (c₁ : ℂ) * lam ^ 2 + (c₂ : ℂ) * lam + (c₃ : ℂ) = 0) :
    lam.re < 0 :=
  (Polynomial.forall_re_neg_of_cubic_iff c₁ c₂ c₃).mpr ⟨hc₁, hc₂, hc₃, by linarith⟩ lam hroot

/-- **Local asymptotic stability and Matignon sector condition for `D₀`** (Theorem 1,
`arXiv:2208.07717v1`, Subsection `\ref{sec109}`): when `p.IsBiological` and `R₀ < 1`, every
complex eigenvalue `λ` of `jacobianDFE p` satisfies `λ.re < 0`, and hence for every fractional
order `α ≤ 1`, `|λ.arg| > α * (π / 2)`. -/
theorem jacobianDFE_eigenvalues_sector_of_basicReproNumber_lt_one {p : SIHURParams}
    (hp : p.IsBiological) (hR₀ : basicReproNumber p < 1) {lam : ℂ}
    (hroot : aeval lam (Matrix.charpoly (jacobianDFE p)) = 0) :
    lam.re < 0 ∧ ∀ α ≤ (1 : ℝ), α * (Real.pi / 2) < |lam.arg| := by
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  rw [charpoly_jacobianDFE hk₁.ne' hk₂.ne' hk₃.ne', map_mul, map_pow, map_add, aeval_X, aeval_C,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero] at hroot
  have hre_neg : lam.re < 0 := by
    rcases hroot with hμ | hcub
    · have hlam : lam = -(p.μ : ℂ) := eq_neg_of_add_eq_zero_left hμ
      rw [hlam, Complex.neg_re, Complex.ofReal_re]
      linarith [hp.hμ]
    · obtain ⟨hc₁, hc₂, hc₃, hRH⟩ := routhHurwitz_pos_of_basicReproNumber_lt_one hp hR₀
      simp only [infectedCharPoly, map_add, map_pow, map_mul, aeval_X, aeval_C] at hcub
      exact re_lt_zero_of_routhHurwitz hc₁ hc₂ hc₃ hRH hcub
  refine ⟨hre_neg, fun α hα ↦ ?_⟩
  have harg : Real.pi / 2 < |lam.arg| := by
    by_contra hle
    push Not at hle
    have hbounds := abs_le.mp hle
    have hcos : 0 ≤ Real.cos lam.arg :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hre_nonneg : 0 ≤ lam.re := by
      rw [← Complex.norm_mul_cos_arg lam]
      exact mul_nonneg (norm_nonneg lam) hcos
    linarith
  have hle_pi : α * (Real.pi / 2) ≤ 1 * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_right hα (by positivity)
  linarith

/-- Under `p.IsBiological` and `R₀ < 1`, the Jacobian `jacobianDFE p` is Hurwitz stable. -/
theorem jacobianDFE_isHurwitzStable {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) : (jacobianDFE p).IsHurwitzStable :=
  Matrix.isHurwitzStable_iff.mpr fun _ hz ↦
    (jacobianDFE_eigenvalues_sector_of_basicReproNumber_lt_one hp hR₀ hz).1

/-- Under `p.IsBiological` and `R₀ < 1`, `jacobianDFE p` is Matignon stable of every fractional
order `α ≤ 1`. -/
theorem jacobianDFE_isMatignonStable {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {α : ℝ} (hα : α ≤ 1) :
    (jacobianDFE p).IsMatignonStable α :=
  (jacobianDFE_isHurwitzStable hp hR₀).isMatignonStable hα

/-- Under `p.IsBiological` and `R₀ < 1`, every Euclidean Caputo linear trajectory of
`jacobianDFE p` of order `0 < α < 1` converges asymptotically to `0` as `t → ∞`. -/
theorem jacobianDFE_caputo_linear_tendsto_zero {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ → EuclideanSpace ℝ (Fin 5)} (hy : (jacobianDFE p).IsCaputoEuclideanSol α 0 y) :
    Tendsto y atTop (𝓝 0) :=
  (jacobianDFE_isMatignonStable hp hR₀ hα1.le).tendsto_euclidean_atTop_zero hα0 hα1 hy

/-- **Spectral instability of `D₀` when `R₀ > 1`** (Theorem 1, `arXiv:2208.07717v1`,
Subsection `\ref{sec109}`): when `p.IsBiological` and `R₀ > 1`, `jacobianDFE p` possesses a
strictly positive real eigenvalue `r > 0`, violating Matignon's stability condition
`|arg(r)| > α π / 2` for every order `α > 0`. -/
theorem exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one {p : SIHURParams}
    (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) :
    ∃ r : ℝ, 0 < r ∧ aeval (r : ℂ) (Matrix.charpoly (jacobianDFE p)) = 0 := by
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + charCoeffC₁ p * x ^ 2 + charCoeffC₂ p * x + charCoeffC₃ p
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf0 : f 0 < 0 := by
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add, charCoeffC₃]
    have hpos : 0 < p.k₁ * p.k₂ * p.k₃ := mul_pos (mul_pos hk₁ hk₂) hk₃
    nlinarith
  let B : ℝ := 1 + |charCoeffC₁ p| + |charCoeffC₂ p| + |charCoeffC₃ p|
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hfB : 0 < f B := by
    dsimp only [f]
    have hB_ge1 : 1 ≤ B := by
      dsimp only [B]; linarith [abs_nonneg (charCoeffC₁ p),
        abs_nonneg (charCoeffC₂ p), abs_nonneg (charCoeffC₃ p)]
    have hB_le_B2 : B ≤ B ^ 2 := by nlinarith
    have hsum_abs : |charCoeffC₁ p| + |charCoeffC₂ p| + |charCoeffC₃ p| = B - 1 := by
      dsimp only [B]; ring
    have hc1 : -(|charCoeffC₁ p| * B ^ 2) ≤ charCoeffC₁ p * B ^ 2 := by
      nlinarith [neg_abs_le (charCoeffC₁ p), sq_nonneg B]
    have hc2 : -(|charCoeffC₂ p| * B ^ 2) ≤ charCoeffC₂ p * B := by
      nlinarith [neg_abs_le (charCoeffC₂ p), abs_nonneg (charCoeffC₂ p)]
    have hc3 : -(|charCoeffC₃ p| * B ^ 2) ≤ charCoeffC₃ p := by
      nlinarith [neg_abs_le (charCoeffC₃ p), abs_nonneg (charCoeffC₃ p)]
    have hcub_id :
        B ^ 3 - (|charCoeffC₁ p| + |charCoeffC₂ p| + |charCoeffC₃ p|) * B ^ 2 = B ^ 2 := by
      rw [hsum_abs]; ring
    nlinarith [sq_nonneg B]
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hB_pos.le hf_cont.continuousOn ⟨hf0.le, hfB.le⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
    · rw [← h0] at hr0; linarith
    · exact hpos
  refine ⟨r, hr_pos, ?_⟩
  rw [charpoly_jacobianDFE hk₁.ne' hk₂.ne' hk₃.ne', map_mul, infectedCharPoly]
  have hcub : aeval (r : ℂ) (X ^ 3 + C (charCoeffC₁ p) * X ^ 2 +
      C (charCoeffC₂ p) * X + C (charCoeffC₃ p)) = 0 := by
    simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
    have hcast : ((f r : ℝ) : ℂ) = 0 := by rw [hr0, Complex.ofReal_zero]
    simpa [f] using hcast
  rw [hcub, mul_zero]

/-- Under `p.IsBiological` and `1 < R₀`, `jacobianDFE p` is not Matignon stable for any order
`α > 0`. -/
theorem not_isMatignonStable_jacobianDFE_of_basicReproNumber_gt_one {p : SIHURParams}
    (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) {α : ℝ} (hα : 0 < α) :
    ¬ (jacobianDFE p).IsMatignonStable α := by
  obtain ⟨r, hr, hroot⟩ := exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one hp hR₀
  intro hM
  have harg := (Matrix.isMatignonStable_iff.mp hM) (r : ℂ) hroot
  rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero] at harg
  have hpos : 0 < Real.pi * α / 2 := by positivity
  linarith

/-- Under `p.IsBiological` and `1 < R₀`, for every `0 < α < 1`, the linearized Caputo system
`jacobianDFE p` admits a nontrivial trajectory `y` with `y 0 ≠ 0` that fails to converge to `0` as
`t → ∞`. -/
theorem exists_caputo_linear_not_tendsto_zero_of_basicReproNumber_gt_one {p : SIHURParams}
    (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ y : ℝ → Fin 5 → ℝ, y 0 ≠ 0 ∧ (jacobianDFE p).IsCaputoLinearSol α 0 y ∧
      ¬ Tendsto y atTop (𝓝 0) := by
  obtain ⟨r, hr, hroot⟩ := exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one hp hR₀
  have heval : (jacobianDFE p).charpoly.eval r = 0 := by
    have hcast : aeval (algebraMap ℝ ℂ r) (jacobianDFE p).charpoly =
        algebraMap ℝ ℂ ((jacobianDFE p).charpoly.eval r) := by
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    change aeval (algebraMap ℝ ℂ r) (jacobianDFE p).charpoly = 0 at hroot
    rw [hcast] at hroot
    exact Complex.ofReal_eq_zero.mp hroot
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨v, hv, hsub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hmv : jacobianDFE p *ᵥ v = r • v := by
    have h1 : r • v - jacobianDFE p *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hsub
    exact (sub_eq_zero.mp h1).symm
  obtain ⟨y, hy0, hsol, hnot⟩ :=
    Matrix.exists_isCaputoLinearSol_not_tendsto_zero_of_nonneg_eigenvector hα0 hα1 hr.le hv hmv
  exact ⟨y, hy0 ▸ hv, hsol, hnot⟩

/-- At the critical threshold `R₀ = 1` (with nonzero transition denominators `k₂, k₃ ≠ 0`), `0` is
an eigenvalue of `jacobianDFE p`. -/
theorem zero_eigenvalue_jacobianDFE_of_basicReproNumber_eq_one {p : SIHURParams}
    (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) (hR₀ : basicReproNumber p = 1) :
    aeval (0 : ℂ) (Matrix.charpoly (jacobianDFE p)) = 0 := by
  have hk₁ : p.k₁ ≠ 0 := fun h ↦ by simp [basicReproNumber, h] at hR₀
  rw [charpoly_jacobianDFE hk₁ hk₂ hk₃, map_mul]
  have hC₃ : charCoeffC₃ p = 0 := by rw [charCoeffC₃, hR₀, sub_self, mul_zero]
  have hinf : aeval (0 : ℂ) (infectedCharPoly p) = 0 := by simp [infectedCharPoly, hC₃]
  rw [hinf, mul_zero]

/-- For every smoothness order `n : WithTop ℕ∞`, the SIHUR vector field `sihurField p` is `C^n` on
the positive total-population half-space `{P : SIHURState | 0 < totalPop P}`. -/
theorem contDiffOn_sihurField (p : SIHURParams) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (sihurField p) {P : SIHURState | 0 < totalPop P} := by
  let Ω : Set SIHURState := {P : SIHURState | 0 < totalPop P}
  have hcoord (i : Fin 5) : ContDiff ℝ n (fun P : SIHURState ↦ P i) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj i : SIHURState →L[ℝ] ℝ)
  have hS : ContDiff ℝ n susceptible := hcoord 0
  have hI : ContDiff ℝ n infected := hcoord 1
  have hH : ContDiff ℝ n hospitalized := hcoord 2
  have hU : ContDiff ℝ n icu := hcoord 3
  have hR : ContDiff ℝ n recovered := hcoord 4
  have hN : ContDiff ℝ n totalPop := (((hS.add hI).add hH).add hU).add hR
  have hnum : ContDiff ℝ n (fun P ↦ p.β * (infected P + p.q * hospitalized P + p.m * icu P)) :=
    contDiff_const.mul ((hI.add (contDiff_const.mul hH)).add (contDiff_const.mul hU))
  have hφ : ContDiffOn ℝ n (forceOfInfection p) Ω :=
    hnum.contDiffOn.div hN.contDiffOn fun P hP ↦ ne_of_gt hP
  have hf₀ : ContDiffOn ℝ n
      (fun P ↦ p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P) Ω :=
    (contDiff_const.contDiffOn.sub (hφ.mul hS.contDiffOn)).sub (contDiff_const.mul hS).contDiffOn
  have hf₁ : ContDiffOn ℝ n
      (fun P ↦ forceOfInfection p P * susceptible P - p.k₁ * infected P) Ω :=
    (hφ.mul hS.contDiffOn).sub (contDiff_const.mul hI).contDiffOn
  have hf₂ : ContDiff ℝ n (fun P ↦ p.γ₁ * infected P - p.k₂ * hospitalized P) :=
    (contDiff_const.mul hI).sub (contDiff_const.mul hH)
  have hf₃ : ContDiff ℝ n
      (fun P ↦ p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P) :=
    ((contDiff_const.mul hI).add (contDiff_const.mul hH)).sub (contDiff_const.mul hU)
  have hf₄ : ContDiff ℝ n
      (fun P ↦ p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P) :=
    (((contDiff_const.mul hI).add (contDiff_const.mul hH)).add (contDiff_const.mul hU)).sub
      (contDiff_const.mul hR)
  let L : (Fin 5 → ℝ) →L[ℝ] SIHURState :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap
  let g : SIHURState → (Fin 5 → ℝ) := fun P ↦
    ![p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P,
      forceOfInfection p P * susceptible P - p.k₁ * infected P,
      p.γ₁ * infected P - p.k₂ * hospitalized P,
      p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P,
      p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P]
  have hg : ContDiffOn ℝ n g Ω := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [g] using hf₀
    · simpa [g] using hf₁
    · simpa [g] using hf₂.contDiffOn
    · simpa [g] using hf₃.contDiffOn
    · simpa [g] using hf₄.contDiffOn
  exact L.contDiff.comp_contDiffOn hg

private lemma continuous_totalPop : Continuous totalPop :=
  ((((EuclideanSpace.proj (0 : Fin 5) : SIHURState →L[ℝ] ℝ).continuous.add
    (EuclideanSpace.proj (1 : Fin 5) : SIHURState →L[ℝ] ℝ).continuous).add
    (EuclideanSpace.proj (2 : Fin 5) : SIHURState →L[ℝ] ℝ).continuous).add
    (EuclideanSpace.proj (3 : Fin 5) : SIHURState →L[ℝ] ℝ).continuous).add
    (EuclideanSpace.proj (4 : Fin 5) : SIHURState →L[ℝ] ℝ).continuous

/-- When `Λ > 0` and `μ > 0`, `sihurField p` is `C^n` at the disease-free equilibrium `dfe p`
for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiffAt_sihurField_dfe {p : SIHURParams} (hΛ : 0 < p.Λ) (hμ : 0 < p.μ)
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (sihurField p) (dfe p) := by
  let Ω : Set SIHURState := {P : SIHURState | 0 < totalPop P}
  have hΩ_nhds : Ω ∈ 𝓝 (dfe p) :=
    (isOpen_lt continuous_const continuous_totalPop).mem_nhds
      (by simp [totalPop_dfe, div_pos hΛ hμ])
  exact (contDiffOn_sihurField p n).contDiffAt hΩ_nhds

/-- **Nonlinear local asymptotic stability of `D₀` for the Caputo fractional SIHUR system
(`0 < α < 1`, `R₀ < 1`)** (Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`,
Equations `\eqref{E100}`–`\eqref{E104}`): when `p.IsBiological`, `R₀ < 1`, and `0 < α < 1`,
the disease-free equilibrium `dfe p` is locally asymptotically stable for the nonlinear Caputo
system governed by `sihurField p`. -/
theorem isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : basicReproNumber p < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ODE.IsCaputoLocallyAsymptoticallyStable α (sihurField p) (dfe p) := by
  let Ω : Set SIHURState := {P : SIHURState | 0 < totalPop P}
  have hΩ_nhds : Ω ∈ 𝓝 (dfe p) :=
    (isOpen_lt continuous_const continuous_totalPop).mem_nhds
      (by simp [totalPop_dfe, div_pos hp.hΛ hp.hμ])
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hΩ_nhds
  exact ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable hα0 hα1 hr₀
    (jacobianDFE_isMatignonStable hp hR₀ hα1.le)
    ((contDiffOn_sihurField p 0).continuousOn.mono hr₀_sub)
    (sihurField_dfe hp.hμ.ne') (hasFDerivAt_sihurField_dfe hp.hΛ.ne' hp.hμ.ne')

/-- **Nonlinear local asymptotic stability of `D₀` for the integer-order SIHUR system
(`α = 1`, `R₀ < 1`)** (Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`,
Equations `\eqref{E099}`): when `p.IsBiological` and `R₀ < 1`, the disease-free equilibrium
`dfe p` is locally asymptotically stable for the nonlinear integer-order ODE system governed by
`sihurField p`. -/
theorem isLocallyAsymptoticallyStable_dfe_of_basicReproNumber_lt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : basicReproNumber p < 1) :
    ODE.IsLocallyAsymptoticallyStable (sihurField p) (dfe p) :=
  ODE.isLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable
    (sihurField_dfe hp.hμ.ne')
    ((hasFDerivAt_sihurField_dfe hp.hΛ.ne' hp.hμ.ne').congr_fderiv (by ext v; simp))
    (jacobianDFE_isHurwitzStable hp hR₀)

end LocalStability

/-! ### 3. Section 5 Printed NGM Matrix Discrepancy Witness -/

section Section5Erratum

/-- Erroneous transition matrix `V` printed in `arXiv:2208.07717v1`
(`SIURDmodel.tex`, Section `\ref{sec107}`, line 323). -/
def paperNgmV (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.k₂ * p.k₃
    | 1, 0 => p.γ₁ * p.k₃
    | 1, 1 => p.k₁ * p.k₃
    | 2, 0 => p.γ₁ * p.τ + p.γ₂ * p.k₂
    | 2, 1 => p.k₁ * p.τ
    | 2, 2 => p.k₁ * p.k₂
    | _, _ => 0

/-- Erroneous inverse matrix `V⁻¹` printed in `arXiv:2208.07717v1`
(`SIURDmodel.tex`, Section `\ref{sec107}`, line 327), which omits `τ` in the `(2, 1)` entry
`1 / (k₂ k₃)`. -/
noncomputable def paperNgmVInv (p : SIHURParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / p.k₁
    | 1, 0 => p.γ₁ / (p.k₁ * p.k₂)
    | 1, 1 => 1 / p.k₂
    | 2, 0 => (p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₁ * p.k₂ * p.k₃)
    | 2, 1 => 1 / (p.k₂ * p.k₃)
    | 2, 2 => 1 / p.k₃
    | _, _ => 0

/-- **Section 5 NGM matrix erratum witness (`SIURDmodel.tex`, lines 323 and 327)**:
at `sampleBiologicalParams`, the printed matrix `paperNgmV` and printed inverse `paperNgmVInv`
fail to be inverses (`paperNgmV * paperNgmVInv ≠ 1` and `ngmV * paperNgmVInv ≠ 1`), and
`paperNgmVInv` differs from the true inverse `ngmVInv` at entry `(2, 1)`, whereas the
top-left entry `(ngmF * paperNgmVInv) 0 0` still matches `basicReproNumber` because the
first column of `paperNgmVInv` is exact. -/
theorem erratum_paperNGM_matrix_mismatch :
    paperNgmV SIHURParams.sampleBiologicalParams *
        paperNgmVInv SIHURParams.sampleBiologicalParams ≠ 1 ∧
      ngmV SIHURParams.sampleBiologicalParams *
        paperNgmVInv SIHURParams.sampleBiologicalParams ≠ 1 ∧
      paperNgmVInv SIHURParams.sampleBiologicalParams 2 1 ≠
        ngmVInv SIHURParams.sampleBiologicalParams 2 1 ∧
      (ngmF SIHURParams.sampleBiologicalParams *
        paperNgmVInv SIHURParams.sampleBiologicalParams) 0 0 =
        basicReproNumber SIHURParams.sampleBiologicalParams := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp only [paperNgmV, paperNgmVInv, SIHURParams.sampleBiologicalParams_def,
      SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def, Matrix.mul_apply,
      Fin.sum_univ_three] at h00
    norm_num at h00
  · have h21 := congrFun (congrFun h 2) 1
    simp only [ngmV, paperNgmVInv, SIHURParams.sampleBiologicalParams_def,
      SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def, Matrix.mul_apply,
      Fin.sum_univ_three] at h21
    norm_num at h21
  · simp only [paperNgmVInv, ngmVInv, SIHURParams.sampleBiologicalParams_def,
      SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    norm_num
  · simp [ngmF, paperNgmVInv, basicReproNumber, Matrix.mul_apply, Fin.sum_univ_three]
    ring

end Section5Erratum

end Papers.arxiv_2208_07717
