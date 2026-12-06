module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Finite Speed of Propagation for Relaxed Compressible Navier–Stokes

Formalizes Lemma 2.2 of Johannes Bärlin, *Blow-up of solutions to relaxed compressible
Navier–Stokes equations in divergence form* (`arXiv:2202.05634v1`), under standard Lean axioms via
a Friedrichs symmetric hyperbolic energy estimate on space-time cones and Grönwall's inequality.

## Main declarations

* `charSpeed`, `charSpeed_pos`, `charSpeed_sq`: characteristic wave speed.
* `linearizedMatrix`, `linearizedMatrix_charpoly`, `linearizedMatrix_eigenvalue_iff`: linearized
  matrix and spectrum `{-\sigma, 0, \sigma}`.
* `symmetrizedA0`, `symmetrizedA1`, `symmetrizedA0_posDef`, `coneFlux_add_nonneg`,
  `coneFlux_sub_nonneg`: Friedrichs symmetrized matrices and cone flux positivity.
* `IsC1BoundedSolOn`, `finite_speed_of_propagation`: `C^1_b` solutions and finite speed.
* `printedA0`, `printedA1`, `printedA1_discrepancy`: printing discrepancy in the un-symmetrized
  system matrices of `main.tex` lines `195`–`199` (`A_1(U)` prints `u` at `(2, 2)` instead of
  `\rho u`, while `A_0(\bar U)^{-1} A_1(\bar U)` at `u = 0` is unaffected).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open MeasureTheory Filter Set Real
open scoped Interval Topology

/-! ### Characteristic speed -/

/-- Characteristic wave speed `sqrt (γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2))`. -/
@[expose, nolint defsWithUnderscore] def charSpeed (γ τ ρ_bar : ℝ) : ℝ :=
  Real.sqrt (γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2))

lemma charSpeed_def (γ τ ρ_bar : ℝ) :
    charSpeed γ τ ρ_bar = Real.sqrt (γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2)) := rfl

/-- Positivity of `charSpeed` for `γ > 0`, `τ > 0`, and `ρ_bar > 0`. -/
theorem charSpeed_pos {γ τ ρ_bar : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    0 < charSpeed γ τ ρ_bar := by
  have hr : 0 < ρ_bar ^ (γ - 1) := Real.rpow_pos_of_pos hρ _; rw [charSpeed_def]; positivity

/-- Square identity `(charSpeed γ τ ρ_bar) ^ 2 = γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2)`. -/
theorem charSpeed_sq {γ τ ρ_bar : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    (charSpeed γ τ ρ_bar) ^ 2 = γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2) := by
  have hr : 0 < ρ_bar ^ (γ - 1) := Real.rpow_pos_of_pos hρ _
  rw [charSpeed_def]; exact Real.sq_sqrt (by positivity)

/-! ### Linearized matrix and eigenvalues -/

/-- Linearized transport matrix `A_0(\bar U)^{-1} A_1(\bar U)` around `\bar U = (ρ_bar, 0, 0)`. -/
@[expose, nolint defsWithUnderscore]
def linearizedMatrix (γ τ ρ_bar : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 1 => ρ_bar | 1, 0 => γ * ρ_bar ^ (γ - 1) / ρ_bar
    | 1, 2 => -(1 / ρ_bar) | 2, 1 => -(1 / (τ * ρ_bar)) | _, _ => 0

@[simp] lemma linearizedMatrix_apply (γ τ ρ_bar : ℝ) (i j : Fin 3) :
    linearizedMatrix γ τ ρ_bar i j = match i, j with
      | 0, 1 => ρ_bar | 1, 0 => γ * ρ_bar ^ (γ - 1) / ρ_bar
      | 1, 2 => -(1 / ρ_bar) | 2, 1 => -(1 / (τ * ρ_bar)) | _, _ => 0 := rfl

/-- Characteristic polynomial of `linearizedMatrix γ τ ρ_bar`. -/
theorem linearizedMatrix_charpoly {γ τ ρ_bar : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    (linearizedMatrix γ τ ρ_bar).charpoly =
      (Polynomial.X + Polynomial.C (charSpeed γ τ ρ_bar)) * Polynomial.X *
        (Polynomial.X - Polynomial.C (charSpeed γ τ ρ_bar)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, linearizedMatrix_apply, map_zero, sub_zero, neg_zero,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), zero_mul, mul_zero, add_zero]
  have hprod : Polynomial.C ρ_bar * Polynomial.C (γ * ρ_bar ^ (γ - 1) / ρ_bar) +
      Polynomial.C (-(1 / ρ_bar)) * Polynomial.C (-(1 / (τ * ρ_bar))) =
      Polynomial.C (charSpeed γ τ ρ_bar) ^ 2 := by
    rw [← map_pow, charSpeed_sq hγ hτ hρ, ← map_mul, ← map_mul, ← map_add]
    congr 1; field_simp [hρ.ne', hτ.ne']
  linear_combination -(Polynomial.X * hprod)

private lemma linearizedMatrix_eigenvector_pm {γ τ ρ_bar s : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (hs : s ^ 2 = 1) :
    let σ := charSpeed γ τ ρ_bar; let v : Fin 3 → ℝ := ![ρ_bar, s * σ, -(1 / (τ * ρ_bar))]
    v ≠ 0 ∧ (linearizedMatrix γ τ ρ_bar).mulVec v = (s * σ) • v := by
  intro σ v; have hv0 : v 0 = ρ_bar := rfl; have hv1 : v 1 = s * σ := rfl
  have hv2 : v 2 = -(1 / (τ * ρ_bar)) := rfl
  refine ⟨fun hv ↦ hρ.ne' (by simpa [hv0] using congr_fun hv (0 : Fin 3)), ?_⟩
  have hσ2 := charSpeed_sq hγ hτ hρ; ext i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, linearizedMatrix_apply,
      Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2]
  · ring
  · rw [show s * σ * (s * σ) = s ^ 2 * σ ^ 2 by ring, hs, one_mul, hσ2]
    field_simp [hρ.ne', hτ.ne']; ring
  · ring

/-- Explicit eigenvector witness for `-charSpeed γ τ ρ_bar`. -/
theorem linearizedMatrix_eigenvector_neg {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    let v : Fin 3 → ℝ := ![ρ_bar, -charSpeed γ τ ρ_bar, -(1 / (τ * ρ_bar))]
    v ≠ 0 ∧ (linearizedMatrix γ τ ρ_bar).mulVec v = (-charSpeed γ τ ρ_bar) • v := by
  simpa using linearizedMatrix_eigenvector_pm (s := -1) hγ hτ hρ (by norm_num)

/-- Explicit eigenvector witness for `0`. -/
theorem linearizedMatrix_eigenvector_zero {γ τ ρ_bar : ℝ} (hρ : 0 < ρ_bar) :
    let v : Fin 3 → ℝ := ![1, 0, γ * ρ_bar ^ (γ - 1)]
    v ≠ 0 ∧ (linearizedMatrix γ τ ρ_bar).mulVec v = (0 : ℝ) • v := by
  refine ⟨fun hv ↦ (one_ne_zero (α := ℝ)) (by simpa using congr_fun hv (0 : Fin 3)), ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp [hρ.ne']; ring

/-- Explicit eigenvector witness for `charSpeed γ τ ρ_bar`. -/
theorem linearizedMatrix_eigenvector_pos {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    let v : Fin 3 → ℝ := ![ρ_bar, charSpeed γ τ ρ_bar, -(1 / (τ * ρ_bar))]
    v ≠ 0 ∧ (linearizedMatrix γ τ ρ_bar).mulVec v = (charSpeed γ τ ρ_bar) • v := by
  simpa using linearizedMatrix_eigenvector_pm (s := 1) hγ hτ hρ (by norm_num)

/-- Complete characterization of real eigenvalues of `linearizedMatrix γ τ ρ_bar`. -/
theorem linearizedMatrix_eigenvalue_iff {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (μ : ℝ) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (linearizedMatrix γ τ ρ_bar).mulVec v = μ • v) ↔
      μ = -charSpeed γ τ ρ_bar ∨ μ = 0 ∨ μ = charSpeed γ τ ρ_bar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv0, hmul⟩
    have h0 : ρ_bar * v 1 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hmul 0
    have h1 : (γ * ρ_bar ^ (γ - 1) / ρ_bar) * v 0 - (1 / ρ_bar) * v 2 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using congr_fun hmul 1
    have h2 : -(1 / (τ * ρ_bar)) * v 1 = μ * v 2 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hmul 2
    by_cases hv1 : v 1 = 0
    · rw [hv1, mul_zero] at h0 h2
      have hne : v 0 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hc; push Not at hc; apply hv0; ext i; fin_cases i <;> simp [hc.1, hv1, hc.2]
      exact Or.inr (Or.inl (hne.elim (mul_eq_zero.mp h0.symm).resolve_right
        (mul_eq_zero.mp h2.symm).resolve_right))
    · have hσ2 := charSpeed_sq hγ hτ hρ
      have hsq : μ ^ 2 * v 1 = (charSpeed γ τ ρ_bar) ^ 2 * v 1 := by
        calc μ ^ 2 * v 1 = μ * (μ * v 1) := by ring
          _ = (γ * ρ_bar ^ (γ - 1) / ρ_bar) * (μ * v 0) - (1 / ρ_bar) * (μ * v 2) := by
                rw [← h1]; ring
          _ = (γ * ρ_bar ^ (γ - 1) / ρ_bar) * (ρ_bar * v 1) -
                (1 / ρ_bar) * (-(1 / (τ * ρ_bar)) * v 1) := by rw [h0, h2]
          _ = (charSpeed γ τ ρ_bar) ^ 2 * v 1 := by rw [hσ2]; field_simp [hρ.ne', hτ.ne']; ring
      have hfac : (μ - charSpeed γ τ ρ_bar) * (μ + charSpeed γ τ ρ_bar) * v 1 = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hv1)).elim
        (fun hm ↦ Or.inr (Or.inr (sub_eq_zero.mp hm)))
        (fun hp ↦ Or.inl (eq_neg_of_add_eq_zero_left hp))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, linearizedMatrix_eigenvector_neg hγ hτ hρ⟩
    · exact ⟨_, linearizedMatrix_eigenvector_zero hρ⟩
    · exact ⟨_, linearizedMatrix_eigenvector_pos hγ hτ hρ⟩

/-! ### Friedrichs symmetrized matrices and cone flux positivity -/

/-- Friedrichs symmetrized time-derivative matrix `diag(γ * r^(γ - 2), r, τ * r)`. -/
@[expose, nolint defsWithUnderscore]
def symmetrizedA0 (γ τ r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![γ * r ^ (γ - 2), r, τ * r]

@[simp] lemma symmetrizedA0_apply (γ τ r : ℝ) (i j : Fin 3) :
    symmetrizedA0 γ τ r i j =
      if i = j then (![γ * r ^ (γ - 2), r, τ * r] : Fin 3 → ℝ) i else 0 := by
  simp [symmetrizedA0, Matrix.diagonal_apply]

/-- Friedrichs symmetrized space-flux matrix. -/
@[expose, nolint defsWithUnderscore]
def symmetrizedA1 (γ τ r u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => γ * r ^ (γ - 2) * u | 0, 1 => γ * r ^ (γ - 1) | 1, 0 => γ * r ^ (γ - 1)
    | 1, 1 => r * u | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => τ * r * u | _, _ => 0

@[simp] lemma symmetrizedA1_apply (γ τ r u : ℝ) (i j : Fin 3) :
    symmetrizedA1 γ τ r u i j = match i, j with
      | 0, 0 => γ * r ^ (γ - 2) * u | 0, 1 => γ * r ^ (γ - 1) | 1, 0 => γ * r ^ (γ - 1)
      | 1, 1 => r * u | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => τ * r * u | _, _ => 0 := rfl

theorem symmetrizedA0_isSymm (γ τ r : ℝ) : (symmetrizedA0 γ τ r).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem symmetrizedA1_isSymm (γ τ r u : ℝ) : (symmetrizedA1 γ τ r u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma symmetrizedA0_quadratic_eq (γ τ r : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((symmetrizedA0 γ τ r).mulVec v) =
      γ * r ^ (γ - 2) * v 0 ^ 2 + r * v 1 ^ 2 + τ * r * v 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, symmetrizedA0_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ite_true]
  norm_num [Fin.ext_iff]; ring

lemma symmetrizedA1_zero_quadratic_eq (γ τ r : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((symmetrizedA1 γ τ r 0).mulVec v) =
      2 * γ * r ^ (γ - 1) * v 0 * v 1 - 2 * v 1 * v 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, symmetrizedA1_apply]; ring

/-- Coercivity of `symmetrizedA0` at positive parameters. -/
theorem symmetrizedA0_posDef {γ τ ρ_bar : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) :
    ∃ c₀ > 0, ∀ v : Fin 3 → ℝ,
      c₀ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤
        dotProduct v ((symmetrizedA0 γ τ ρ_bar).mulVec v) := by
  let c₀ := min (γ * ρ_bar ^ (γ - 2)) (min ρ_bar (τ * ρ_bar))
  have hr : 0 < ρ_bar ^ (γ - 2) := Real.rpow_pos_of_pos hρ _
  refine ⟨c₀, lt_min (by positivity) (lt_min hρ (by positivity)), fun v ↦ ?_⟩
  rw [symmetrizedA0_quadratic_eq]
  nlinarith [min_le_left (γ * ρ_bar ^ (γ - 2)) (min ρ_bar (τ * ρ_bar)),
    (min_le_right (γ * ρ_bar ^ (γ - 2)) (min ρ_bar (τ * ρ_bar))).trans (min_le_left _ _),
    (min_le_right (γ * ρ_bar ^ (γ - 2)) (min ρ_bar (τ * ρ_bar))).trans (min_le_right _ _),
    sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma coneFlux_pm_eq {γ τ ρ_bar s : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (hs : s ^ 2 = 1) (v : Fin 3 → ℝ) :
    let σ := charSpeed γ τ ρ_bar
    dotProduct v ((σ • symmetrizedA0 γ τ ρ_bar + s • symmetrizedA1 γ τ ρ_bar 0).mulVec v) =
      σ * γ * ρ_bar ^ (γ - 2) * (v 0 + s * (ρ_bar / σ) * v 1) ^ 2 +
        σ * τ * ρ_bar * (v 2 - s * (1 / (σ * τ * ρ_bar)) * v 1) ^ 2 := by
  intro σ; have hσ : σ ≠ 0 := (charSpeed_pos hγ hτ hρ).ne'
  have hσ2 : σ ^ 2 = γ * ρ_bar ^ (γ - 1) + 1 / (τ * ρ_bar ^ 2) := charSpeed_sq hγ hτ hρ
  have hrpow : ρ_bar ^ (γ - 1) = ρ_bar ^ (γ - 2) * ρ_bar := by
    rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add hρ, Real.rpow_one]
  have h1 : σ * γ * ρ_bar ^ (γ - 2) * (s * (ρ_bar / σ)) ^ 2 +
      σ * τ * ρ_bar * (s * (1 / (σ * τ * ρ_bar))) ^ 2 = σ * ρ_bar := by
    calc σ * γ * ρ_bar ^ (γ - 2) * (s * (ρ_bar / σ)) ^ 2 +
          σ * τ * ρ_bar * (s * (1 / (σ * τ * ρ_bar))) ^ 2
        = s ^ 2 * (γ * (ρ_bar ^ (γ - 2) * ρ_bar) + 1 / (τ * ρ_bar ^ 2)) * ρ_bar / σ := by
          field_simp [hσ, hτ.ne', hρ.ne']
      _ = σ * ρ_bar := by rw [hs, one_mul, ← hrpow, ← hσ2]; field_simp [hσ]
  have h2 : σ * γ * ρ_bar ^ (γ - 2) * (2 * (s * (ρ_bar / σ))) = s * (2 * γ * ρ_bar ^ (γ - 1)) := by
    rw [hrpow]; field_simp [hσ]
  have h3 : σ * τ * ρ_bar * (2 * (s * (1 / (σ * τ * ρ_bar)))) = 2 * s := by
    field_simp [hσ, hτ.ne', hρ.ne']
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, symmetrizedA0_quadratic_eq,
    symmetrizedA1_zero_quadratic_eq]
  linear_combination -(v 1 ^ 2) * h1 - (v 0 * v 1) * h2 + (v 1 * v 2) * h3

private lemma coneFlux_pm_nonneg {γ τ ρ_bar s : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (hs : s ^ 2 = 1) (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((charSpeed γ τ ρ_bar • symmetrizedA0 γ τ ρ_bar +
      s • symmetrizedA1 γ τ ρ_bar 0).mulVec v) := by
  rw [coneFlux_pm_eq hγ hτ hρ hs]; have hσ := charSpeed_pos hγ hτ hρ
  have hr : 0 < ρ_bar ^ (γ - 2) := Real.rpow_pos_of_pos hρ _; positivity

/-- Exact sum-of-two-squares identity for `σ • symmetrizedA0 + symmetrizedA1`. -/
theorem coneFlux_add_eq {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (v : Fin 3 → ℝ) :
    let σ := charSpeed γ τ ρ_bar
    dotProduct v ((σ • symmetrizedA0 γ τ ρ_bar + symmetrizedA1 γ τ ρ_bar 0).mulVec v) =
      σ * γ * ρ_bar ^ (γ - 2) * (v 0 + (ρ_bar / σ) * v 1) ^ 2 +
        σ * τ * ρ_bar * (v 2 - (1 / (σ * τ * ρ_bar)) * v 1) ^ 2 := by
  simpa using coneFlux_pm_eq (s := 1) hγ hτ hρ (by norm_num) v

/-- Exact sum-of-two-squares identity for `σ • symmetrizedA0 - symmetrizedA1`. -/
theorem coneFlux_sub_eq {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (v : Fin 3 → ℝ) :
    let σ := charSpeed γ τ ρ_bar
    dotProduct v ((σ • symmetrizedA0 γ τ ρ_bar - symmetrizedA1 γ τ ρ_bar 0).mulVec v) =
      σ * γ * ρ_bar ^ (γ - 2) * (v 0 - (ρ_bar / σ) * v 1) ^ 2 +
        σ * τ * ρ_bar * (v 2 + (1 / (σ * τ * ρ_bar)) * v 1) ^ 2 := by
  simpa [sub_eq_add_neg, neg_smul] using coneFlux_pm_eq (s := -1) hγ hτ hρ (by norm_num) v

/-- Nonnegativity of the `+` cone boundary quadratic form. -/
theorem coneFlux_add_nonneg {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((charSpeed γ τ ρ_bar • symmetrizedA0 γ τ ρ_bar +
        symmetrizedA1 γ τ ρ_bar 0).mulVec v) := by
  simpa using coneFlux_pm_nonneg (s := 1) hγ hτ hρ (by norm_num) v

/-- Nonnegativity of the `-` cone boundary quadratic form. -/
theorem coneFlux_sub_nonneg {γ τ ρ_bar : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((charSpeed γ τ ρ_bar • symmetrizedA0 γ τ ρ_bar -
        symmetrizedA1 γ τ ρ_bar 0).mulVec v) := by
  simpa [sub_eq_add_neg, neg_smul] using coneFlux_pm_nonneg (s := -1) hγ hτ hρ (by norm_num) v

/-! ### `C^1_b` solutions and PDE system -/

/-- Time partial derivative of `f t x` within a time domain `dom`. -/
@[expose, nolint defsWithUnderscore]
def timeDerivWithin (dom : Set ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun s ↦ f s x) dom t

/-- Spatial partial derivative of `f t x`. -/
@[expose, nolint defsWithUnderscore]
def spaceDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y ↦ f t y) x

lemma timeDerivWithin_def (dom : Set ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeDerivWithin dom f t x = derivWithin (fun s ↦ f s x) dom t := rfl

lemma spaceDeriv_def (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv f t x = deriv (fun y ↦ f t y) x := rfl

/-- Classical `C^1` solution on `[0, T) × ℝ` with `C^1_b([0, t] × ℝ)` bounds on every `[0, t]`
(`t < T`) and positive density `ρ > 0`. -/
structure IsC1BoundedSolOn (γ τ : ℝ) (T : WithTop ℝ) (ρ u S : ℝ → ℝ → ℝ) : Prop where
  pos_T : (0 : WithTop ℝ) < T
  rho_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} ×ˢ Set.univ)
  u_c1 : ContDiffOn ℝ 1 (Function.uncurry u) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} ×ˢ Set.univ)
  S_c1 : ContDiffOn ℝ 1 (Function.uncurry S) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} ×ˢ Set.univ)
  rho_pos : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}, ∀ x, 0 < ρ t x
  c1_bounded : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}, ∃ M ≥ 0,
    ∀ s ∈ Set.Icc 0 t, ∀ x,
      |ρ s x| ≤ M ∧ |u s x| ≤ M ∧ |S s x| ≤ M ∧
      |timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ρ s x| ≤ M ∧
      |timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} u s x| ≤ M ∧
      |timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} S s x| ≤ M ∧
      |spaceDeriv ρ s x| ≤ M ∧ |spaceDeriv u s x| ≤ M ∧ |spaceDeriv S s x| ≤ M
  mass_eq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}, ∀ x,
    timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ρ t x +
      spaceDeriv (fun s y ↦ ρ s y * u s y) t x = 0
  momentum_eq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}, ∀ x,
    ρ t x * timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} u t x +
      ρ t x * u t x * spaceDeriv u t x + spaceDeriv (fun s y ↦ ρ s y ^ γ) t x = spaceDeriv S t x
  relax_eq : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}, ∀ x,
    τ * ρ t x * (timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} S t x +
      u t x * spaceDeriv S t x) - spaceDeriv u t x = -S t x

/-! ### Private calculus, scalar energy density, and residual bound -/

private lemma interior_mem_dom {T : WithTop ℝ} {t₀ s : ℝ}
    (ht₀ : (t₀ : WithTop ℝ) < T) (hs : s ∈ Ioo 0 t₀) :
    s ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} := ⟨hs.1.le, (WithTop.coe_lt_coe.mpr hs.2).trans ht₀⟩

private lemma differentiableAt_of_contDiffOn {T : WithTop ℝ} {f : ℝ → ℝ → ℝ} {t₀ s x : ℝ}
    (ht₀ : (t₀ : WithTop ℝ) < T) (hs : s ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ)) :
    DifferentiableAt ℝ (Function.uncurry f) (s, x) :=
  ((hf.mono (Set.prod_mono (fun _ hr ↦ interior_mem_dom ht₀ hr) Subset.rfl)).differentiableOn
    one_ne_zero (s, x) ⟨hs, trivial⟩).differentiableAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)

private lemma hasDerivAt_time_and_space {T : WithTop ℝ} {f : ℝ → ℝ → ℝ} {t₀ s x : ℝ}
    (ht₀ : (t₀ : WithTop ℝ) < T) (hs : s ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ)) :
    (HasDerivAt (fun r ↦ f r x) (timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f s x) s ∧
      fderiv ℝ (Function.uncurry f) (s, x) (1, 0) =
        timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f s x) ∧
    (HasDerivAt (fun y ↦ f s y) (spaceDeriv f s x) x ∧
      fderiv ℝ (Function.uncurry f) (s, x) (0, 1) = spaceDeriv f s x) := by
  have hda := differentiableAt_of_contDiffOn ht₀ hs hf (x := x)
  have hd1 : HasDerivAt (fun r ↦ f r x) (fderiv ℝ (Function.uncurry f) (s, x) (1, 0)) s := by
    simpa [Function.comp_def] using
      hda.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have ht_eq : timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f s x =
      fderiv ℝ (Function.uncurry f) (s, x) (1, 0) := by
    rw [timeDerivWithin, derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
      fun _ hr ↦ interior_mem_dom ht₀ hr), hd1.deriv]
  have hd2 : HasDerivAt (fun y ↦ f s y) (fderiv ℝ (Function.uncurry f) (s, x) (0, 1)) x := by
    simpa [Function.comp_def] using
      hda.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
  exact ⟨⟨by rwa [ht_eq], ht_eq.symm⟩, ⟨by rwa [show spaceDeriv f s x = _ from hd2.deriv],
    hd2.deriv.symm⟩⟩

private lemma hasDerivAt_affine_of_contDiffOn {T : WithTop ℝ} {f : ℝ → ℝ → ℝ} {t₀ s c v : ℝ}
    (ht₀ : (t₀ : WithTop ℝ) < T) (hs : s ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ)) :
    HasDerivAt (fun r ↦ f r (c + v * r))
      (timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f s (c + v * s) +
        v * spaceDeriv f s (c + v * s)) s := by
  have hcomp : HasDerivAt (fun r ↦ f r (c + v * r))
      (fderiv ℝ (Function.uncurry f) (s, c + v * s) (1, v)) s := by
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, c + v * r)) (1, v) s :=
      (hasDerivAt_id s).prodMk (by simpa using ((hasDerivAt_id s).const_mul v).const_add c)
    simpa [Function.comp_def] using
      (differentiableAt_of_contDiffOn ht₀ hs hf (x := c + v * s)).hasFDerivAt.comp_hasDerivAt
        s hpath
  have hts := hasDerivAt_time_and_space ht₀ hs hf (x := c + v * s)
  rwa [show ((1 : ℝ), v) = (1, 0) + v • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul,
    hts.1.2, hts.2.2] at hcomp

private lemma continuousOn_sol_comp {T : WithTop ℝ} {f : ℝ → ℝ → ℝ} {t₀ s₀ : ℝ}
    (ht₀ : (t₀ : WithTop ℝ) < T) (hs₀ : s₀ ∈ Ioo 0 t₀)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      ({r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ))
    {γ : ℝ → ℝ} (hγ : ContinuousOn (fun y ↦ (s₀, γ y)) [[(0 : ℝ), 1]]) :
    ContinuousOn (fun y ↦ f s₀ (γ y)) [[(0 : ℝ), 1]] ∧
    ContinuousOn (fun y ↦ timeDerivWithin {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} f s₀ (γ y))
      [[(0 : ℝ), 1]] ∧ ContinuousOn (fun y ↦ spaceDeriv f s₀ (γ y)) [[(0 : ℝ), 1]] := by
  have hfd := (hf.mono (Set.prod_mono (fun _ hr ↦ interior_mem_dom ht₀ hr)
    Subset.rfl)).continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) le_rfl
  exact ⟨hf.continuousOn.comp hγ (fun _ _ ↦ ⟨interior_mem_dom ht₀ hs₀, trivial⟩),
    ((hfd.clm_apply continuousOn_const).comp hγ
      (fun _ _ ↦ ⟨hs₀, trivial⟩)).congr fun _ _ ↦ (hasDerivAt_time_and_space ht₀ hs₀ hf).1.2.symm,
    ((hfd.clm_apply continuousOn_const).comp hγ
      (fun _ _ ↦ ⟨hs₀, trivial⟩)).congr fun _ _ ↦ (hasDerivAt_time_and_space ht₀ hs₀ hf).2.2.symm⟩

private lemma rpow_sub_abs_le {ρ_lo ρ_hi p a b : ℝ}
    (hlo : 0 < ρ_lo) (hhl : ρ_lo ≤ ρ_hi) (ha : a ∈ Icc ρ_lo ρ_hi) (hb : b ∈ Icc ρ_lo ρ_hi) :
    |a ^ p - b ^ p| ≤ |p| * max (ρ_lo ^ (p - 1)) (ρ_hi ^ (p - 1)) * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm (a ^ p), abs_sub_comm a b]; exact this hlo hhl hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨c, hc, hcslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ p)
    (fun r ↦ p * r ^ (p - 1)) hlt (fun r hr ↦ (Real.continuousAt_rpow_const r p
      (Or.inl (hlo.trans_le (ha.1.trans hr.1)).ne')).continuousWithinAt)
    (fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl (hlo.trans_le (ha.1.trans hr.1.le)).ne'))
  have hceq : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hcslope; linarith
  have hcpow : c ^ (p - 1) ≤ max (ρ_lo ^ (p - 1)) (ρ_hi ^ (p - 1)) := by
    by_cases hp1 : 0 ≤ p - 1
    · exact (Real.rpow_le_rpow (hlo.trans_le (ha.1.trans hc.1.le)).le
        (hc.2.le.trans hb.2) hp1).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hlo (ha.1.trans hc.1.le) (le_of_not_ge hp1)).trans
        (le_max_left _ _)
  rw [abs_sub_comm (a ^ p), abs_sub_comm a b, hceq, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_pos_of_pos (hlo.trans_le (ha.1.trans hc.1.le)) _).le]; gcongr

private def coneDensity (γ τ ρ_bar : ℝ) (ρ u S : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (γ * ρ_bar ^ (γ - 2) * (ρ s x - ρ_bar) ^ 2 + ρ_bar * u s x ^ 2 +
    τ * ρ_bar * S s x ^ 2)

private def coneFluxDensity (γ ρ_bar : ℝ) (ρ u S : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  γ * ρ_bar ^ (γ - 1) * (ρ s x - ρ_bar) * u s x - u s x * S s x

private def coneResidual (γ τ ρ_bar : ℝ) (dom : Set ℝ) (ρ u S : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  γ * ρ_bar ^ (γ - 2) * (ρ s x - ρ_bar) * (timeDerivWithin dom ρ s x + ρ_bar * spaceDeriv u s x) +
    u s x * (ρ_bar * timeDerivWithin dom u s x +
      γ * ρ_bar ^ (γ - 1) * spaceDeriv ρ s x - spaceDeriv S s x) +
    S s x * (τ * ρ_bar * timeDerivWithin dom S s x - spaceDeriv u s x)

private def coneEnergy (γ τ ρ_bar a₀ b₀ : ℝ) (ρ u S : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (a₀ + charSpeed γ τ ρ_bar * s)..(b₀ - charSpeed γ τ ρ_bar * s),
    coneDensity γ τ ρ_bar ρ u S s x

private lemma contDiffOn_coneDensity {γ τ ρ_bar : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) :
    ContDiffOn ℝ 1 (Function.uncurry (coneDensity γ τ ρ_bar ρ u S))
      ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} ×ˢ Set.univ) :=
  contDiffOn_const.mul (((contDiffOn_const.mul ((hsol.rho_c1.sub contDiffOn_const).pow 2)).add
    (contDiffOn_const.mul (hsol.u_c1.pow 2))).add (contDiffOn_const.mul (hsol.S_c1.pow 2)))

private lemma continuousOn_coneDensity_at {γ τ ρ_bar t₀ : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (ht₀ : t₀ ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T})
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) (s : Set ℝ) :
    ContinuousOn (fun x ↦ coneDensity γ τ ρ_bar ρ u S t₀ x) s := by
  have hg : ContinuousOn (fun x : ℝ ↦ (t₀, x)) s :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hm : ∀ x ∈ s, (t₀, x) ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ :=
    fun _ _ ↦ ⟨ht₀, trivial⟩
  exact continuousOn_const.mul (((continuousOn_const.mul
    (((hsol.rho_c1.continuousOn.comp (f := fun x : ℝ ↦ (t₀, x)) hg hm).sub
      continuousOn_const).pow 2)).add (continuousOn_const.mul
    ((hsol.u_c1.continuousOn.comp (f := fun x : ℝ ↦ (t₀, x)) hg hm).pow 2))).add
    (continuousOn_const.mul ((hsol.S_c1.continuousOn.comp (f := fun x : ℝ ↦ (t₀, x)) hg hm).pow 2)))

private lemma coneDensity_nonneg {γ τ ρ_bar : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    (ρ u S : ℝ → ℝ → ℝ) (s x : ℝ) : 0 ≤ coneDensity γ τ ρ_bar ρ u S s x := by
  have hr : 0 < ρ_bar ^ (γ - 2) := Real.rpow_pos_of_pos hρ _; unfold coneDensity; positivity

private lemma coneBoundary_pm_nonneg {γ τ ρ_bar q : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar) (hq : q ^ 2 = 1) (ρ u S : ℝ → ℝ → ℝ) (s x : ℝ) :
    0 ≤ charSpeed γ τ ρ_bar * coneDensity γ τ ρ_bar ρ u S s x +
      q * coneFluxDensity γ ρ_bar ρ u S s x := by
  have hpos := coneFlux_pm_nonneg hγ hτ hρ hq ![ρ s x - ρ_bar, u s x, S s x]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, symmetrizedA0_quadratic_eq,
    symmetrizedA1_zero_quadratic_eq] at hpos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hpos
  dsimp [coneDensity, coneFluxDensity]; linarith

private lemma hasDerivAt_coneDensity {γ τ ρ_bar : ℝ} {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (df : HasDerivAt f f' t) (dg : HasDerivAt g g' t) (dh : HasDerivAt h h' t) :
    HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (γ * ρ_bar ^ (γ - 2) * (f r - ρ_bar) ^ 2 +
        ρ_bar * g r ^ 2 + τ * ρ_bar * h r ^ 2))
      (γ * ρ_bar ^ (γ - 2) * (f t - ρ_bar) * f' + ρ_bar * g t * g' + τ * ρ_bar * h t * h') t := by
  have df' : HasDerivAt (fun r ↦ f r - ρ_bar) f' t := df.sub_const ρ_bar; simp_rw [sq]
  convert ((((df'.mul df').const_mul (γ * ρ_bar ^ (γ - 2))).add
    ((dg.mul dg).const_mul ρ_bar)).add ((dh.mul dh).const_mul (τ * ρ_bar))).const_mul (1 / 2 : ℝ)
    using 1; ring

private lemma exists_min_rho_on_rect {γ τ L t₀ : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_lt : (t₀ : WithTop ℝ) < T) (hL_pos : 0 < L)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) :
    ∃ ρ_min > 0, ∀ s ∈ Icc 0 t₀, ∀ x ∈ Icc (-L) L, ρ_min ≤ ρ s x := by
  have hsub : Icc 0 t₀ ×ˢ Icc (-L) L ⊆ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ×ˢ Set.univ :=
    Set.prod_mono (fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht₀_lt⟩)
      (Set.subset_univ _)
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, ht₀_pos.le⟩, ⟨by linarith, hL_pos.le⟩⟩⟩
    (hsol.rho_c1.continuousOn.mono hsub)
  exact ⟨ρ p.1 p.2, hsol.rho_pos p.1 (hsub hp).1 p.2,
    fun s hs x hx ↦ hmin (show (s, x) ∈ Icc 0 t₀ ×ˢ Icc (-L) L from ⟨hs, hx⟩)⟩

private lemma coneResidual_bound {γ τ ρ_bar t₀ L : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    (ht₀_pos : 0 < t₀) (ht₀_lt : (t₀ : WithTop ℝ) < T) (hL_pos : 0 < L)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) :
    ∃ K ≥ 0, ∀ s ∈ Ioo 0 t₀, ∀ x ∈ Icc (-L) L,
      coneResidual γ τ ρ_bar {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ρ u S s x ≤
        K * coneDensity γ τ ρ_bar ρ u S s x := by
  let dom : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T}
  obtain ⟨M, hM_nn, hM⟩ := hsol.c1_bounded t₀ ⟨ht₀_pos.le, ht₀_lt⟩
  obtain ⟨ρ_min, hρ_min_pos, hρ_min⟩ := exists_min_rho_on_rect ht₀_pos ht₀_lt hL_pos hsol
  obtain ⟨c₀, hc₀_pos, hco⟩ := symmetrizedA0_posDef (by linarith : 0 < γ) hτ hρ
  let Cγ : ℝ := |γ - 1| * max ((min ρ_min ρ_bar) ^ (γ - 2)) ((max M ρ_bar) ^ (γ - 2))
  let C₀ := γ * ρ_bar ^ (γ - 2) * M; let C₁ := M + γ * M * Cγ + M ^ 2
  let C₂ := τ * M + τ * M ^ 2 + 1; let K_raw := C₀ + C₁ + C₂
  have hCγ_nn : 0 ≤ Cγ := by positivity
  have hK_raw_nn : 0 ≤ K_raw := by positivity
  refine ⟨6 * K_raw / c₀, by positivity, fun s hs x hxL ↦ ?_⟩
  have hs_cc : s ∈ Icc 0 t₀ := ⟨hs.1.le, hs.2.le⟩; have hs_dom := interior_mem_dom ht₀_lt hs
  obtain ⟨hρM, huM, hSM, hρtM, hutM, hStM, hρxM, huxM, hSxM⟩ := hM s hs_cc x
  have hpow_diff : |ρ s x ^ (γ - 1) - ρ_bar ^ (γ - 1)| ≤ Cγ * |ρ s x - ρ_bar| := by
    have h := rpow_sub_abs_le (lt_min hρ_min_pos hρ) ((min_le_right _ _).trans (le_max_right _ _))
      ⟨(min_le_left _ _).trans (hρ_min s hs_cc x hxL),
        (le_abs_self _).trans (hρM.trans (le_max_left _ _))⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ (p := γ - 1)
    rwa [show γ - 1 - 1 = γ - 2 by ring] at h
  have hdρ := (hasDerivAt_time_and_space ht₀_lt hs hsol.rho_c1 (x := x)).2.1
  have hdu := (hasDerivAt_time_and_space ht₀_lt hs hsol.u_c1 (x := x)).2.1
  have heq1 :
      timeDerivWithin dom ρ s x + spaceDeriv ρ s x * u s x + ρ s x * spaceDeriv u s x = 0 := by
    have hm : spaceDeriv (fun r y ↦ ρ r y * u r y) s x =
        spaceDeriv ρ s x * u s x + ρ s x * spaceDeriv u s x := (hdρ.mul hdu).deriv
    linarith [hsol.mass_eq s hs_dom x]
  have heq2 : ρ s x * timeDerivWithin dom u s x + ρ s x * u s x * spaceDeriv u s x +
      γ * ρ s x ^ (γ - 1) * spaceDeriv ρ s x - spaceDeriv S s x = 0 := by
    have hp : spaceDeriv (fun r y ↦ ρ r y ^ γ) s x = γ * ρ s x ^ (γ - 1) * spaceDeriv ρ s x := by
      simpa [spaceDeriv, Function.comp_def, mul_assoc] using ((Real.hasDerivAt_rpow_const (p := γ)
        (Or.inl (hsol.rho_pos s hs_dom x).ne')).comp x hdρ).deriv
    linarith [hsol.momentum_eq s hs_dom x]
  let v0 := ρ s x - ρ_bar; let v1 := u s x; let v2 := S s x; let N := |v0| + |v1| + |v2|
  have h0N : |v0| ≤ N := by dsimp [N]; linarith [abs_nonneg v1, abs_nonneg v2]
  have h1N : |v1| ≤ N := by dsimp [N]; linarith [abs_nonneg v0, abs_nonneg v2]
  have h2N : |v2| ≤ N := by dsimp [N]; linarith [abs_nonneg v0, abs_nonneg v1]
  let r0 := γ * ρ_bar ^ (γ - 2) * (timeDerivWithin dom ρ s x + ρ_bar * spaceDeriv u s x)
  let r1 := ρ_bar * timeDerivWithin dom u s x +
    γ * ρ_bar ^ (γ - 1) * spaceDeriv ρ s x - spaceDeriv S s x
  let r2 := τ * ρ_bar * timeDerivWithin dom S s x - spaceDeriv u s x
  have hr0 : r0 = -(γ * ρ_bar ^ (γ - 2) * (v1 * spaceDeriv ρ s x + v0 * spaceDeriv u s x)) := by
    dsimp [r0, v0, v1]; linarith [congrArg (γ * ρ_bar ^ (γ - 2) * ·) heq1]
  have hr1 : r1 = -(v0 * timeDerivWithin dom u s x + ρ s x * spaceDeriv u s x * v1 +
      γ * (ρ s x ^ (γ - 1) - ρ_bar ^ (γ - 1)) * spaceDeriv ρ s x) := by dsimp [r1, v0, v1]; linarith
  have hr2 : r2 = -(τ * timeDerivWithin dom S s x * v0 +
      τ * ρ s x * spaceDeriv S s x * v1 + v2) := by
    dsimp [r2, v0, v1, v2]; linarith [hsol.relax_eq s hs_dom x]
  have habs0 : |r0| ≤ C₀ * N := by
    have hγb : 0 ≤ γ * ρ_bar ^ (γ - 2) := by positivity
    calc |r0| = γ * ρ_bar ^ (γ - 2) * |v1 * spaceDeriv ρ s x + v0 * spaceDeriv u s x| := by
          rw [hr0, abs_neg, abs_mul, abs_of_nonneg hγb]
      _ ≤ γ * ρ_bar ^ (γ - 2) * (|v1| * M + |v0| * M) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
      _ ≤ C₀ * N := by
          rw [show γ * ρ_bar ^ (γ - 2) * (|v1| * M + |v0| * M) = C₀ * (|v0| + |v1|) by
            dsimp [C₀]; ring]
          exact mul_le_mul_of_nonneg_left (by dsimp [N]; linarith [abs_nonneg v2]) (by positivity)
  have habs1 : |r1| ≤ C₁ * N := calc
    |r1| ≤ |v0| * M + M * M * |v1| + γ * (Cγ * |v0|) * M := by
      rw [hr1, abs_neg]; refine (abs_add_le _ _).trans ?_; gcongr
      · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_mul]; gcongr)
      · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < γ)]; gcongr
    _ ≤ C₁ * N := by
      rw [show |v0| * M + M * M * |v1| + γ * (Cγ * |v0|) * M =
          (M + γ * M * Cγ) * |v0| + M ^ 2 * |v1| by ring,
        show C₁ * N = (M + γ * M * Cγ) * N + M ^ 2 * N by dsimp [C₁]; ring]; gcongr
  have habs2 : |r2| ≤ C₂ * N := calc
    |r2| ≤ τ * M * |v0| + τ * M * M * |v1| + |v2| := by
      rw [hr2, abs_neg]; refine (abs_add_le _ _).trans ?_; gcongr
      exact (abs_add_le _ _).trans
        (by rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hτ]; gcongr)
    _ ≤ C₂ * N := by
      rw [show τ * M * |v0| + τ * M * M * |v1| + |v2| =
          τ * M * |v0| + τ * M ^ 2 * |v1| + 1 * |v2| by ring,
        show C₂ * N = τ * M * N + τ * M ^ 2 * N + 1 * N by dsimp [C₂]; ring]; gcongr
  have hsum_sq : N ^ 2 ≤ 3 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
    rw [← sq_abs v0, ← sq_abs v1, ← sq_abs v2]
    linarith [sq_nonneg (|v0| - |v1|), sq_nonneg (|v1| - |v2|), sq_nonneg (|v0| - |v2|),
      show N ^ 2 + (|v0| - |v1|) ^ 2 + (|v1| - |v2|) ^ 2 + (|v0| - |v2|) ^ 2 =
        3 * (|v0| ^ 2 + |v1| ^ 2 + |v2| ^ 2) by dsimp [N]; ring]
  have hterm : ∀ a b c : ℝ, |a| ≤ N → |b| ≤ c * N → a * b ≤ c * N ^ 2 := fun a b c ha hb ↦
    (le_abs_self _).trans_eq (abs_mul _ _) |>.trans
      ((mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg _).trans h0N)).trans_eq (by ring))
  have hdot : coneResidual γ τ ρ_bar dom ρ u S s x ≤ K_raw * N ^ 2 := by
    rw [show coneResidual γ τ ρ_bar dom ρ u S s x = v0 * r0 + v1 * r1 + v2 * r2 by
      dsimp [coneResidual, v0, v1, v2, r0, r1, r2]; ring]
    linarith [hterm v0 r0 C₀ h0N habs0, hterm v1 r1 C₁ h1N habs1, hterm v2 r2 C₂ h2N habs2,
      show C₀ * N ^ 2 + C₁ * N ^ 2 + C₂ * N ^ 2 = K_raw * N ^ 2 by dsimp [K_raw]; ring]
  have hco2 : c₀ * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) ≤ 2 * coneDensity γ τ ρ_bar ρ u S s x := by
    have h := hco ![v0, v1, v2]; rw [symmetrizedA0_quadratic_eq] at h
    simpa [coneDensity, v0, v1, v2] using h
  calc coneResidual γ τ ρ_bar dom ρ u S s x ≤ K_raw * N ^ 2 := hdot
    _ ≤ K_raw * (3 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2)) := mul_le_mul_of_nonneg_left hsum_sq hK_raw_nn
    _ = (6 * K_raw / c₀) * ((1 / 2 : ℝ) * (c₀ * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2))) := by
        field_simp [hc₀_pos.ne']; ring
    _ ≤ (6 * K_raw / c₀) * coneDensity γ τ ρ_bar ρ u S s x :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma coneEnergy_pullback {γ τ ρ_bar a₀ b₀ s : ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hlen : 0 < (b₀ - charSpeed γ τ ρ_bar * s) - (a₀ + charSpeed γ τ ρ_bar * s)) :
    coneEnergy γ τ ρ_bar a₀ b₀ ρ u S s = ((b₀ - a₀) - 2 * charSpeed γ τ ρ_bar * s) *
      ∫ y in (0 : ℝ)..1, coneDensity γ τ ρ_bar ρ u S s
        ((a₀ + y * (b₀ - a₀)) + (charSpeed γ τ ρ_bar - 2 * charSpeed γ τ ρ_bar * y) * s) := by
  let σ := charSpeed γ τ ρ_bar; let len := (b₀ - σ * s) - (a₀ + σ * s)
  have him := intervalIntegral.integral_comp_mul_add
    (fun x ↦ coneDensity γ τ ρ_bar ρ u S s x) hlen.ne' (a₀ + σ * s) (a := 0) (b := 1)
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at him
  rw [show len + (a₀ + σ * s) = b₀ - σ * s by dsimp [len]; ring] at him
  have harg : ∀ y : ℝ, len * y + (a₀ + σ * s) = (a₀ + y * (b₀ - a₀)) + (σ - 2 * σ * y) * s :=
    fun y ↦ by dsimp [len]; ring
  have heq : (∫ x in (a₀ + σ * s)..(b₀ - σ * s), coneDensity γ τ ρ_bar ρ u S s x) =
      len * ∫ y in (0 : ℝ)..1, coneDensity γ τ ρ_bar ρ u S s
        ((a₀ + y * (b₀ - a₀)) + (σ - 2 * σ * y) * s) := by
    simp_rw [← harg]; rw [him]; dsimp only [len, σ]; field_simp [hlen.ne']
  dsimp [coneEnergy]; change (∫ x in (a₀ + σ * s)..(b₀ - σ * s), _) = _
  rw [heq, show len = (b₀ - a₀) - 2 * σ * s by dsimp [len]; ring]

private lemma cone_energy_continuousOn {γ τ ρ_bar t₀ a₀ b₀ M : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    (ht₀_lt : (t₀ : WithTop ℝ) < T) (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hM : ∀ s ∈ Icc 0 t₀, ∀ x, |ρ s x| ≤ M ∧ |u s x| ≤ M ∧ |S s x| ≤ M)
    (hab_lt : a₀ + charSpeed γ τ ρ_bar * t₀ < b₀ - charSpeed γ τ ρ_bar * t₀) :
    ContinuousOn (coneEnergy γ τ ρ_bar a₀ b₀ ρ u S) (Icc 0 t₀) := by
  let dom : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T}; let σ := charSpeed γ τ ρ_bar
  let F := coneDensity γ τ ρ_bar ρ u S
  let x_aff : ℝ → ℝ → ℝ := fun s y ↦ (a₀ + y * (b₀ - a₀)) + (σ - 2 * σ * y) * s
  have hσ_pos : 0 < σ := charSpeed_pos (by linarith) hτ hρ
  have hF_cont := (contDiffOn_coneDensity (ρ_bar := ρ_bar) hsol).continuousOn
  let B : ℝ := (1 / 2 : ℝ) * (γ * ρ_bar ^ (γ - 2) * (M + ρ_bar) ^ 2 +
    ρ_bar * M ^ 2 + τ * ρ_bar * M ^ 2)
  have hg_cont : Continuous (fun q : ℝ × ℝ ↦ (q.1, x_aff q.1 q.2)) :=
    continuous_fst.prodMk ((continuous_const.add (continuous_snd.mul continuous_const)).add
      ((continuous_const.sub (continuous_const.mul continuous_snd)).mul continuous_fst))
  have hg_mem : ∀ s ∈ Icc 0 t₀, ∀ y, (s, x_aff s y) ∈ dom ×ˢ Set.univ := fun s hs _ ↦
    ⟨⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht₀_lt⟩, trivial⟩
  have hI_cont : ContinuousOn (fun s ↦ ∫ y in (0 : ℝ)..1, F s (x_aff s y)) (Icc 0 t₀) := by
    intro s₀ hs₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [uIoc_of_le zero_le_one]
      exact ((hF_cont.comp (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y _ ↦ hg_mem s hs y)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun y _ ↦ ?_
      obtain ⟨hρM, huM, hSM⟩ := hM s hs (x_aff s y)
      have hsq : ∀ z m : ℝ, |z| ≤ m → z ^ 2 ≤ m ^ 2 :=
        fun z m hm ↦ (sq_abs z).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hm 2
      have h1 := hsq (ρ s (x_aff s y) - ρ_bar) (M + ρ_bar)
        ((abs_sub _ _).trans (by linarith [abs_of_pos hρ]))
      have h2 := hsq _ _ huM; have h3 := hsq _ _ hSM
      have hγb : 0 ≤ γ * ρ_bar ^ (γ - 2) := by positivity
      have hτb : 0 ≤ τ * ρ_bar := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (coneDensity_nonneg (by linarith) hτ hρ ρ u S s _)]
      dsimp [F, B, coneDensity]
      linarith [mul_le_mul_of_nonneg_left h1 hγb, mul_le_mul_of_nonneg_left h2 hρ.le,
        mul_le_mul_of_nonneg_left h3 hτb]
    · exact Eventually.of_forall fun y _ ↦
        (hF_cont.comp (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun s hs ↦ hg_mem s hs y)) s₀ hs₀
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul
    hI_cont).congr fun s hs ↦
      coneEnergy_pullback (by have := hs.2; dsimp [σ] at *; nlinarith [hab_lt, hσ_pos])

private lemma cone_energy_hasDerivAt_le {γ τ ρ_bar t₀ L a₀ b₀ K : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    (ht₀_lt : (t₀ : WithTop ℝ) < T) (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hab_lt : a₀ + charSpeed γ τ ρ_bar * t₀ < b₀ - charSpeed γ τ ρ_bar * t₀)
    (ha_bd : ∀ s ∈ Icc 0 t₀, a₀ + charSpeed γ τ ρ_bar * s ∈ Icc (-L) L)
    (hb_bd : ∀ s ∈ Icc 0 t₀, b₀ - charSpeed γ τ ρ_bar * s ∈ Icc (-L) L)
    (hK : ∀ s ∈ Ioo 0 t₀, ∀ x ∈ Icc (-L) L,
      coneResidual γ τ ρ_bar {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} ρ u S s x ≤
        K * coneDensity γ τ ρ_bar ρ u S s x) :
    ∀ s₀ ∈ Ioo 0 t₀, ∃ d, HasDerivAt (coneEnergy γ τ ρ_bar a₀ b₀ ρ u S) d s₀ ∧
      d ≤ K * coneEnergy γ τ ρ_bar a₀ b₀ ρ u S s₀ := by
  intro s₀ hs₀
  let dom : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T}; let σ := charSpeed γ τ ρ_bar
  let a0 := a₀ + σ * s₀; let b0 := b₀ - σ * s₀; let len : ℝ → ℝ := fun s ↦ (b₀ - a₀) - 2 * σ * s
  let F := coneDensity γ τ ρ_bar ρ u S; let Q := coneFluxDensity γ ρ_bar ρ u S
  have hσ_pos : 0 < σ := charSpeed_pos (by linarith) hτ hρ
  have hF_c1 := contDiffOn_coneDensity (ρ_bar := ρ_bar) hsol
  let c : ℝ → ℝ := fun y ↦ a₀ + y * (b₀ - a₀); let v : ℝ → ℝ := fun y ↦ σ - 2 * σ * y
  let x : ℝ → ℝ := fun y ↦ c y + v y * s₀
  have haff : ∀ y, (b0 - a0) * y + a0 = x y := fun y ↦ by dsimp [a0, b0, c, v, x]; ring
  let Φ : ℝ → ℝ → ℝ := fun s y ↦ F s (c y + v y * s)
  let Φt : ℝ → ℝ := fun y ↦ γ * ρ_bar ^ (γ - 2) * (ρ s₀ (x y) - ρ_bar) *
    timeDerivWithin dom ρ s₀ (x y) + ρ_bar * u s₀ (x y) * timeDerivWithin dom u s₀ (x y) +
    τ * ρ_bar * S s₀ (x y) * timeDerivWithin dom S s₀ (x y)
  let Φx : ℝ → ℝ := fun y ↦ γ * ρ_bar ^ (γ - 2) * (ρ s₀ (x y) - ρ_bar) * spaceDeriv ρ s₀ (x y) +
    ρ_bar * u s₀ (x y) * spaceDeriv u s₀ (x y) + τ * ρ_bar * S s₀ (x y) * spaceDeriv S s₀ (x y)
  let ΦQ : ℝ → ℝ := fun y ↦ γ * ρ_bar ^ (γ - 1) * (spaceDeriv ρ s₀ (x y) * u s₀ (x y) +
    (ρ s₀ (x y) - ρ_bar) * spaceDeriv u s₀ (x y)) -
    (spaceDeriv u s₀ (x y) * S s₀ (x y) + u s₀ (x y) * spaceDeriv S s₀ (x y))
  let Φ' : ℝ → ℝ := fun y ↦ Φt y + v y * Φx y
  have hψ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ (q.1, c q.2 + v q.2 * q.1)) :=
    contDiff_fst.prodMk ((contDiff_const.add (contDiff_snd.mul contDiff_const)).add
      ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).mul contDiff_fst))
  have hΦ_c1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo 0 t₀ ×ˢ [[(0 : ℝ), 1]]) :=
    hF_c1.comp (hψ.contDiffOn.of_le le_top) fun q hq ↦ ⟨interior_mem_dom ht₀_lt hq.1, trivial⟩
  have hI_fd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hs₀) hΦ_c1).hasDerivAt
  have hΦ_diff : ∀ y, HasDerivAt (fun r ↦ Φ r y) (Φ' y) s₀ := fun y ↦
    (hasDerivAt_coneDensity (γ := γ) (τ := τ) (ρ_bar := ρ_bar)
      (hasDerivAt_affine_of_contDiffOn ht₀_lt hs₀ hsol.rho_c1 (c := c y) (v := v y))
      (hasDerivAt_affine_of_contDiffOn ht₀_lt hs₀ hsol.u_c1 (c := c y) (v := v y))
      (hasDerivAt_affine_of_contDiffOn ht₀_lt hs₀ hsol.S_c1 (c := c y) (v := v y))).congr_deriv
      (by dsimp [Φ', Φt, Φx, x]; ring)
  have hγ_cont : ContinuousOn (fun y : ℝ ↦ (s₀, x y)) [[(0 : ℝ), 1]] :=
    (continuous_const.prodMk ((continuous_const.add (continuous_id.mul continuous_const)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        continuous_const))).continuousOn
  obtain ⟨hρc, hρtc, hρxc⟩ := continuousOn_sol_comp ht₀_lt hs₀ hsol.rho_c1 hγ_cont
  obtain ⟨huc, hutc, huxc⟩ := continuousOn_sol_comp ht₀_lt hs₀ hsol.u_c1 hγ_cont
  obtain ⟨hSc, hStc, hSxc⟩ := continuousOn_sol_comp ht₀_lt hs₀ hsol.S_c1 hγ_cont
  have hΦt_cont : ContinuousOn Φt [[(0 : ℝ), 1]] :=
    ((((hρc.sub continuousOn_const).const_mul _).mul hρtc).add
      ((huc.const_mul _).mul hutc)).add ((hSc.const_mul _).mul hStc)
  have hΦx_cont : ContinuousOn Φx [[(0 : ℝ), 1]] :=
    ((((hρc.sub continuousOn_const).const_mul _).mul hρxc).add
      ((huc.const_mul _).mul huxc)).add ((hSc.const_mul _).mul hSxc)
  have hΦQ_cont : ContinuousOn ΦQ [[(0 : ℝ), 1]] :=
    ((((hρxc.mul huc).add ((hρc.sub continuousOn_const).mul huxc)).const_mul _).sub
      ((huxc.mul hSc).add (huc.mul hSxc)))
  have hv_cont : ContinuousOn v [[(0 : ℝ), 1]] :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hclm_cont : ContinuousOn (fun y ↦ fderiv ℝ (fun r ↦ Φ r y) s₀) [[(0 : ℝ), 1]] :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn
      (hΦt_cont.add (hv_cont.mul hΦx_cont))).congr fun y _ ↦ by
        rw [(hΦ_diff y).hasFDerivAt.fderiv]; rfl
  have hI_deriv : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..1, Φ s y) (∫ y in (0 : ℝ)..1, Φ' y) s₀ := by
    have heq : (∫ y in (0 : ℝ)..1, fderiv ℝ (fun r ↦ Φ r y) s₀) 1 = ∫ y in (0 : ℝ)..1, Φ' y := by
      rw [ContinuousLinearMap.intervalIntegral_apply hclm_cont.intervalIntegrable 1]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        rw [(hΦ_diff y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          one_mul]
    rwa [heq] at hI_fd
  have hlen_deriv : HasDerivAt len (-2 * σ) s₀ := by
    rw [show len = fun s ↦ (b₀ - a₀) + (-2 * σ) * s by ext s; dsimp [len]; ring]
    simpa using ((hasDerivAt_id s₀).const_mul (-2 * σ)).const_add (b₀ - a₀)
  have hE_d1 : HasDerivAt (coneEnergy γ τ ρ_bar a₀ b₀ ρ u S)
      ((-2 * σ) * (∫ y in (0 : ℝ)..1, Φ s₀ y) + len s₀ * ∫ y in (0 : ℝ)..1, Φ' y) s₀ := by
    refine (hlen_deriv.mul hI_deriv).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
    exact coneEnergy_pullback (by have := hs.2; dsimp [σ] at *; nlinarith [hab_lt, hσ_pos])
  refine ⟨(-2 * σ) * (∫ y in (0 : ℝ)..1, Φ s₀ y) + len s₀ * ∫ y in (0 : ℝ)..1, Φ' y, hE_d1, ?_⟩
  have hΦ_int : IntervalIntegrable (Φ s₀) volume 0 1 := (hF_c1.continuousOn.comp hγ_cont
    fun _ _ ↦ ⟨interior_mem_dom ht₀_lt hs₀, trivial⟩).intervalIntegrable
  have hΦt_int : IntervalIntegrable Φt volume 0 1 := hΦt_cont.intervalIntegrable
  have hvΦx_int : IntervalIntegrable (fun y ↦ v y * Φx y) volume 0 1 :=
    (hv_cont.mul hΦx_cont).intervalIntegrable
  have hΦQ_int : IntervalIntegrable ΦQ volume 0 1 := hΦQ_cont.intervalIntegrable
  have hlen_eq : len s₀ = b0 - a0 := by dsimp [len, a0, b0]; ring
  have hlen_pos : 0 < len s₀ := by have := hs₀.2; dsimp [len, σ] at *; nlinarith [hab_lt, hσ_pos]
  have hlen_s0 : 0 ≤ len s₀ := hlen_pos.le
  have hbd_ftc : ∫ y in (0 : ℝ)..1, (-2 * σ * Φ s₀ y + len s₀ * (v y * Φx y - ΦQ y)) =
      -(σ * F s₀ b0 + Q s₀ b0) - (σ * F s₀ a0 - Q s₀ a0) := by
    have hderiv_y : ∀ y ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun z ↦ v z * F s₀ (len s₀ * z + a0) - Q s₀ (len s₀ * z + a0))
          (-2 * σ * Φ s₀ y + len s₀ * (v y * Φx y - ΦQ y)) y := fun y _ ↦ by
      have hv_d : HasDerivAt v (-2 * σ) y := by
        rw [show v = fun z ↦ σ + (-2 * σ) * z by ext z; dsimp [v]; ring]
        simpa using ((hasDerivAt_id y).const_mul (-2 * σ)).const_add σ
      have hx_d : HasDerivAt (fun z ↦ len s₀ * z + a0) (len s₀) y := by
        simpa using ((hasDerivAt_id y).const_mul (len s₀)).add_const a0
      have dsp : ∀ f, ContDiffOn ℝ 1 (Function.uncurry f) (dom ×ˢ Set.univ) →
          HasDerivAt ((fun w ↦ f s₀ w) ∘ fun z ↦ len s₀ * z + a0)
            (spaceDeriv f s₀ (len s₀ * y + a0) * len s₀) y := fun f hf ↦
        (hasDerivAt_time_and_space ht₀_lt hs₀ hf (x := len s₀ * y + a0)).2.1.comp y hx_d
      have dρ := dsp ρ hsol.rho_c1; have du := dsp u hsol.u_c1; have dS := dsp S hsol.S_c1
      have hFd := hasDerivAt_coneDensity (γ := γ) (τ := τ) (ρ_bar := ρ_bar) dρ du dS
      have hQd := (((dρ.sub_const ρ_bar).mul du).const_mul (γ * ρ_bar ^ (γ - 1))).sub (du.mul dS)
      convert (hv_d.mul hFd).sub hQd using 1
      · ext z; simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, F, Q,
          coneDensity, coneFluxDensity]; ring
      · have hxy : len s₀ * y + a0 = x y := by rw [hlen_eq, haff]
        simp only [Function.comp_apply, Φ, Φx, ΦQ, F, coneDensity, x]; rw [hxy]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y
      ((hΦ_int.const_mul (-2 * σ)).add ((hvΦx_int.sub hΦQ_int).const_mul (len s₀)))]
    have hv1 : v 1 = -σ := by dsimp [v]; ring
    have hv0 : v 0 = σ := by dsimp [v]; ring
    rw [hv1, hv0, show len s₀ * 1 + a0 = b0 by rw [hlen_eq]; ring,
      show len s₀ * 0 + a0 = a0 by simp]; ring
  have hbd_b : 0 ≤ σ * F s₀ b0 + Q s₀ b0 := by
    simpa [σ, F, Q] using
      coneBoundary_pm_nonneg (by linarith : 0 < γ) hτ hρ (q := 1) (by norm_num) ρ u S s₀ b0
  have hbd_a : 0 ≤ σ * F s₀ a0 - Q s₀ a0 := by
    simpa [σ, F, Q, sub_eq_add_neg] using
      coneBoundary_pm_nonneg (by linarith : 0 < γ) hτ hρ (q := -1) (by norm_num) ρ u S s₀ a0
  have hres_le : len s₀ * ∫ y in (0 : ℝ)..1, (Φt y + ΦQ y) ≤
      K * coneEnergy γ τ ρ_bar a₀ b₀ ρ u S s₀ := by
    have hint_le : ∫ y in (0 : ℝ)..1, (Φt y + ΦQ y) ≤ ∫ y in (0 : ℝ)..1, K * Φ s₀ y := by
      refine intervalIntegral.integral_mono_on zero_le_one (hΦt_int.add hΦQ_int)
        (hΦ_int.const_mul K) fun y hy ↦ ?_
      have hx_ab : x y ∈ Icc a0 b0 := by
        rw [← haff]; refine ⟨by nlinarith [hy.1, hlen_s0], ?_⟩
        rw [← hlen_eq]; nlinarith [hy.2, hlen_s0]
      have hxL : x y ∈ Icc (-L) L := ⟨(ha_bd s₀ ⟨hs₀.1.le, hs₀.2.le⟩).1.trans hx_ab.1,
        hx_ab.2.trans (hb_bd s₀ ⟨hs₀.1.le, hs₀.2.le⟩).2⟩
      have hrpow : ρ_bar ^ (γ - 1) = ρ_bar ^ (γ - 2) * ρ_bar := by
        rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add hρ, Real.rpow_one]
      rw [show Φt y + ΦQ y = coneResidual γ τ ρ_bar dom ρ u S s₀ (x y) by
        dsimp [Φt, ΦQ, coneResidual]; rw [hrpow]; ring]
      exact hK s₀ hs₀ _ hxL
    rw [intervalIntegral.integral_const_mul] at hint_le
    calc len s₀ * ∫ y in (0 : ℝ)..1, (Φt y + ΦQ y)
        ≤ len s₀ * (K * ∫ y in (0 : ℝ)..1, Φ s₀ y) := mul_le_mul_of_nonneg_left hint_le hlen_s0
      _ = K * coneEnergy γ τ ρ_bar a₀ b₀ ρ u S s₀ := by
          rw [coneEnergy_pullback (hlen_eq ▸ hlen_pos)]; dsimp [Φ, len, x, c, v]; ring
  have hsplit : (-2 * σ) * (∫ y in (0 : ℝ)..1, Φ s₀ y) + len s₀ * ∫ y in (0 : ℝ)..1, Φ' y =
      (∫ y in (0 : ℝ)..1, (-2 * σ * Φ s₀ y + len s₀ * (v y * Φx y - ΦQ y))) +
        len s₀ * ∫ y in (0 : ℝ)..1, (Φt y + ΦQ y) := by
    have hA := intervalIntegral.integral_add hΦt_int hvΦx_int
    have hB := intervalIntegral.integral_add (hΦ_int.const_mul (-2 * σ))
      ((hvΦx_int.sub hΦQ_int).const_mul (len s₀))
    have hC := intervalIntegral.integral_sub hvΦx_int hΦQ_int
    have hD := intervalIntegral.integral_add hΦt_int hΦQ_int
    simp only [intervalIntegral.integral_const_mul] at hB
    change (-2 * σ) * (∫ y in (0 : ℝ)..1, Φ s₀ y) +
        len s₀ * ∫ y in (0 : ℝ)..1, (Φt y + v y * Φx y) = _
    rw [hA, hB, hC, hD]; ring
  linarith [hbd_ftc, hbd_b, hbd_a, hres_le, hsplit]

private lemma gronwall_zero_of_Ioo {E : ℝ → ℝ} {K t₀ : ℝ} (ht₀ : 0 < t₀)
    (hE_cont : ContinuousOn E (Icc 0 t₀)) (hE0 : E 0 = 0)
    (hE_deriv : ∀ s ∈ Ioo 0 t₀, ∃ d, HasDerivAt E d s ∧ d ≤ K * E s)
    (hE_nn : 0 ≤ E t₀) : E t₀ = 0 := by
  have hgron : ∀ ε ∈ Ioo 0 t₀, E t₀ ≤ E ε * Real.exp (K * (t₀ - ε)) := fun ε hε ↦ by
    have hb := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := fun s ↦ K * E s)
      (δ := E ε) (K := K) (ε := 0) (a := ε) (b := t₀)
      (hE_cont.mono (Icc_subset_Icc_left hε.1.le))
      (fun s hs r hr ↦ by
        obtain ⟨d, hd, hd_le⟩ := hE_deriv s ⟨hε.1.trans_le hs.1, hs.2⟩
        exact hd.hasDerivWithinAt.liminf_right_slope_le (lt_of_le_of_lt hd_le hr))
      le_rfl (fun _ _ ↦ by rw [add_zero]) t₀ ⟨hε.2.le, le_rfl⟩
    rwa [gronwallBound_ε0] at hb
  have hexp : Continuous (fun ε : ℝ ↦ Real.exp (K * (t₀ - ε))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp
  have htend : Tendsto (fun ε ↦ E ε * Real.exp (K * (t₀ - ε))) (𝓝[>] 0)
      (𝓝 (E 0 * Real.exp (K * (t₀ - 0)))) :=
    ((hE_cont 0 ⟨le_rfl, ht₀.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀) Ioo_subset_Icc_self))).mul
      (hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hE0, zero_mul] at htend
  exact le_antisymm
    (ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT ht₀] with ε hε; exact hgron ε hε))
    hE_nn

private lemma cone_energy_zero {γ τ ρ_bar t₀ L a₀ b₀ : ℝ} {T : WithTop ℝ}
    {ρ u S : ℝ → ℝ → ℝ} (hγ : 1 < γ) (hτ : 0 < τ) (hρ : 0 < ρ_bar)
    (ht₀_pos : 0 < t₀) (ht₀_lt : (t₀ : WithTop ℝ) < T)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S) (hL_pos : 0 < L)
    (hab_lt : a₀ + charSpeed γ τ ρ_bar * t₀ < b₀ - charSpeed γ τ ρ_bar * t₀)
    (ha_bd : ∀ s ∈ Icc 0 t₀, a₀ + charSpeed γ τ ρ_bar * s ∈ Icc (-L) L)
    (hb_bd : ∀ s ∈ Icc 0 t₀, b₀ - charSpeed γ τ ρ_bar * s ∈ Icc (-L) L)
    (hinit0 : ∀ x ∈ Icc a₀ b₀, ρ 0 x = ρ_bar ∧ u 0 x = 0 ∧ S 0 x = 0) :
    ∀ x ∈ Icc (a₀ + charSpeed γ τ ρ_bar * t₀) (b₀ - charSpeed γ τ ρ_bar * t₀),
      ρ t₀ x = ρ_bar ∧ u t₀ x = 0 ∧ S t₀ x = 0 := by
  have hσ_pos := charSpeed_pos (by linarith : 0 < γ) hτ hρ
  have ht₀_dom : t₀ ∈ {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < T} := ⟨ht₀_pos.le, ht₀_lt⟩
  obtain ⟨M, _, hM⟩ := hsol.c1_bounded t₀ ht₀_dom
  obtain ⟨K, _, hK⟩ := coneResidual_bound (L := L) hγ hτ hρ ht₀_pos ht₀_lt hL_pos hsol
  have hE_cont := cone_energy_continuousOn (a₀ := a₀) (b₀ := b₀) hγ hτ hρ ht₀_lt hsol
    (fun s hs x ↦ ⟨(hM s hs x).1, (hM s hs x).2.1, (hM s hs x).2.2.1⟩) hab_lt
  have hE_deriv := cone_energy_hasDerivAt_le hγ hτ hρ ht₀_lt hsol hab_lt ha_bd hb_bd hK
  have hE0 : coneEnergy γ τ ρ_bar a₀ b₀ ρ u S 0 = 0 := by
    have hab0 : a₀ ≤ b₀ := by nlinarith [hab_lt, hσ_pos]
    dsimp [coneEnergy]; simp only [mul_zero, add_zero, sub_zero]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hab0] at hx; obtain ⟨h1, h2, h3⟩ := hinit0 x hx; simp [coneDensity, h1, h2, h3]
  have hE_t0_zero := gronwall_zero_of_Ioo ht₀_pos hE_cont hE0 hE_deriv
    (intervalIntegral.integral_nonneg hab_lt.le fun x _ ↦
      coneDensity_nonneg (by linarith) hτ hρ ρ u S t₀ x)
  have hF_t0_cont := continuousOn_coneDensity_at (ρ_bar := ρ_bar) ht₀_dom hsol
    (Icc (a₀ + charSpeed γ τ ρ_bar * t₀) (b₀ - charSpeed γ τ ρ_bar * t₀))
  intro x hx
  have hFx0 : coneDensity γ τ ρ_bar ρ u S t₀ x = 0 := by
    by_contra hx0
    have hlt := lt_of_le_of_ne (coneDensity_nonneg (by linarith) hτ hρ ρ u S t₀ x) (Ne.symm hx0)
    exact (intervalIntegral.integral_pos hab_lt hF_t0_cont
      (fun y _ ↦ coneDensity_nonneg (by linarith) hτ hρ ρ u S t₀ y) ⟨x, hx, hlt⟩).ne' hE_t0_zero
  have hr : 0 < γ * ρ_bar ^ (γ - 2) := mul_pos (by linarith) (Real.rpow_pos_of_pos hρ _)
  have hτr : 0 < τ * ρ_bar := mul_pos hτ hρ; dsimp [coneDensity] at hFx0
  have ha : γ * ρ_bar ^ (γ - 2) * (ρ t₀ x - ρ_bar) ^ 2 ≤ 0 := by
    linarith [mul_nonneg hρ.le (sq_nonneg (u t₀ x)), mul_nonneg hτr.le (sq_nonneg (S t₀ x))]
  have hb : ρ_bar * u t₀ x ^ 2 ≤ 0 := by
    linarith [mul_nonneg hr.le (sq_nonneg (ρ t₀ x - ρ_bar)), mul_nonneg hτr.le (sq_nonneg (S t₀ x))]
  have hc : τ * ρ_bar * S t₀ x ^ 2 ≤ 0 := by
    linarith [mul_nonneg hr.le (sq_nonneg (ρ t₀ x - ρ_bar)), mul_nonneg hρ.le (sq_nonneg (u t₀ x))]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ha hr)
      (sq_nonneg _))),
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hb hρ) (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hc hτr) (sq_nonneg _))⟩

/-- **Finite speed of propagation**: if a `C^1_b` solution `(ρ, u, S)` satisfies
`(ρ(0, x), u(0, x), S(0, x)) = (ρ_bar, 0, 0)` for `|x| ≥ R`, then for every `t ∈ [0, T)` and every
`x` with `|x| ≥ R + charSpeed γ τ ρ_bar * t`, one has `ρ t x = ρ_bar ∧ u t x = 0 ∧ S t x = 0`. -/
theorem finite_speed_of_propagation
    {γ τ R ρ_bar : ℝ} {T : WithTop ℝ} {ρ u S : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hτ : 0 < τ) (hR : 0 < R) (hρ : 0 < ρ_bar)
    (hsol : IsC1BoundedSolOn γ τ T ρ u S)
    (hinit : ∀ x, R ≤ |x| → ρ 0 x = ρ_bar ∧ u 0 x = 0 ∧ S 0 x = 0) :
    ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T},
      ∀ x, R + charSpeed γ τ ρ_bar * t ≤ |x| →
        ρ t x = ρ_bar ∧ u t x = 0 ∧ S t x = 0 := by
  intro t ht x hx
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hinit x (by simpa using hx)
  let σ := charSpeed γ τ ρ_bar; let L := |x| + σ * t + 1
  have hσ_pos : 0 < σ := charSpeed_pos (by linarith) hτ hρ; have hL_pos : 0 < L := by positivity
  rcases le_total 0 x with hx_nn | hx_np
  · have hx_ge : R + σ * t ≤ x := by rwa [abs_of_nonneg hx_nn] at hx
    exact cone_energy_zero hγ hτ hρ ht_pos ht.2 hsol hL_pos (a₀ := R) (b₀ := L)
      (by dsimp [L, σ]; linarith)
      (fun s hs ↦ ⟨by dsimp [L, σ]; nlinarith [hs.1, hσ_pos],
        by dsimp [L, σ]; nlinarith [hs.2, hσ_pos, hR]⟩)
      (fun s hs ↦ ⟨by dsimp [L, σ]; nlinarith [hs.1, hs.2, hσ_pos],
        by dsimp [L, σ]; nlinarith [hs.1, hσ_pos]⟩)
      (fun y hy ↦ hinit y (by rw [abs_of_nonneg (hR.le.trans hy.1)]; exact hy.1))
      x ⟨hx_ge, by dsimp [L, σ]; linarith [le_abs_self x]⟩
  · have hx_le : x ≤ -(R + σ * t) := by linarith [abs_of_nonpos hx_np]
    exact cone_energy_zero hγ hτ hρ ht_pos ht.2 hsol hL_pos (a₀ := -L) (b₀ := -R)
      (by dsimp [L, σ]; linarith)
      (fun s hs ↦ ⟨by dsimp [L, σ]; nlinarith [hs.1, hσ_pos],
        by dsimp [L, σ]; nlinarith [hs.2, hσ_pos, hR, abs_nonneg x]⟩)
      (fun s hs ↦ ⟨by dsimp [L, σ]; nlinarith [hs.2, hσ_pos, hR, abs_nonneg x],
        by dsimp [L, σ]; nlinarith [hs.1, hσ_pos, hR]⟩)
      (fun y hy ↦ hinit y (by rw [abs_of_nonpos (hy.2.trans (by linarith))]; linarith [hy.2]))
      x ⟨by dsimp [L, σ]; linarith [neg_abs_le x], by dsimp [σ] at hx_le; linarith [hx_le]⟩

/-! ### Printed system matrices in the source proof -/

/-- Printed `A_0(U)` matrix from the un-symmetrized system in `main.tex` lines `195`–`197`. -/
@[expose, nolint defsWithUnderscore]
def printedA0 (τ r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, r, τ * r]

/-- Printed `A_1(U)` matrix from the un-symmetrized system in `main.tex` lines `197`–`199`, where
the `(2, 2)` (0-indexed `(1, 1)`) momentum entry is printed as `u` instead of `r * u`. -/
@[expose, nolint defsWithUnderscore]
def printedA1 (γ τ r u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => u | 0, 1 => r | 1, 0 => γ * r ^ (γ - 1) | 1, 1 => u
    | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => τ * r * u | _, _ => 0

@[simp] lemma printedA0_apply (τ r : ℝ) (i j : Fin 3) :
    printedA0 τ r i j = if i = j then (![1, r, τ * r] : Fin 3 → ℝ) i else 0 := by
  simp [printedA0, Matrix.diagonal_apply]

@[simp] lemma printedA1_apply (γ τ r u : ℝ) (i j : Fin 3) :
    printedA1 γ τ r u i j = match i, j with
      | 0, 0 => u | 0, 1 => r | 1, 0 => γ * r ^ (γ - 1) | 1, 1 => u
      | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => τ * r * u | _, _ => 0 := rfl

/-- Verification of the `(2, 2)` momentum-row printing discrepancy in `printedA0`, `printedA1`
(`main.tex` lines `195`–`199`, which write the un-symmetrized form `A_0(U) U_t + A_1(U) U_x + B U`
prior to multiplying row `0` by `γ r^(γ - 2)` for Friedrichs symmetrization): at
`(γ, τ, ρ, u, u_x) = (2, 1, 2, 1, 1)` with `dtU = 0`, `dxU = ![0, 1, 0]`, the momentum row of
`printedA0 * dtU + printedA1 * dxU` evaluates to `1` rather than `ρ * u * u_x = 2`. -/
theorem printedA1_discrepancy :
    ((printedA0 1 2).mulVec (0 : Fin 3 → ℝ) + (printedA1 2 1 2 1).mulVec ![0, 1, 0]) 1 = 1 ∧
      ((2 : ℝ) * 0 + 2 * 1 * 1 + 2 * (2 : ℝ) ^ ((2 : ℝ) - 1) * 0 - 0 : ℝ) = 2 ∧
      ((printedA0 1 2).mulVec (0 : Fin 3 → ℝ) + (printedA1 2 1 2 1).mulVec ![0, 1, 0]) 1 ≠
        ((2 : ℝ) * 0 + 2 * 1 * 1 + 2 * (2 : ℝ) ^ ((2 : ℝ) - 1) * 0 - 0 : ℝ) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, printedA1_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, printedA1_apply]

end Papers.arxiv_2202_05634
