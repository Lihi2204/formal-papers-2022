module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2201_12873.Defs
public import Papers.arxiv_2201_12873.ThreeVarEquilibria

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jacobian Linear Stability Analysis and Compiled Source Discrepancy Witnesses

Exact Fréchet derivatives (`HasFDerivAt`), Jacobian matrices, characteristic polynomial
factorizations, and linear-stability classifications for Sections 2 and 3 of Piunovskiy and
Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`, `Gumilev9.tex` lines 136–137,
204–205, 220, 227), together with standard-Lean-axioms discrepancy witnesses for compiled
errata in `Gumilev9.tex` (line 137, line 220, and equations (11)–(12) on lines 280–282, 323–332).

## Main declarations

* `Papers.arxiv_2201_12873.excitableTwoJacobian`,
  `Papers.arxiv_2201_12873.hasFDerivAt_excitableTwoField`,
  `Papers.arxiv_2201_12873.charpoly_excitableTwoJacobian_vertical`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_vertical_eigenvalues_neg`,
  `Papers.arxiv_2201_12873.charpoly_excitableTwoJacobian_origin`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_unstable`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_saddle`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_saddle_iff`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_unstableNode_counterexample`,
  `Papers.arxiv_2201_12873.charpoly_excitableTwoJacobian_horizontal`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_horizontal_smaller_unstableNode`,
  `Papers.arxiv_2201_12873.excitableTwoJacobian_horizontal_larger_saddle`:
  exact `2 × 2` Jacobian, linear-stability analysis, and origin saddle-vs-unstable-node erratum
  witness for the excitable two-variable model (`Gumilev9.tex`, lines 136–137).
* `Papers.arxiv_2201_12873.threeVarJacobian`,
  `Papers.arxiv_2201_12873.hasFDerivAt_threeVarField`,
  `Papers.arxiv_2201_12873.charpoly_threeVarJacobian_x_zero`,
  `Papers.arxiv_2201_12873.fig4Params_stable_equilibria`,
  `Papers.arxiv_2201_12873.fig4Params_unstable_equilibria`,
  `Papers.arxiv_2201_12873.fig4Params_x_ne_zero_equilibria_unstable`,
  `Papers.arxiv_2201_12873.fig6Params_stable_equilibria`:
  exact `3 × 3` Jacobian, triangular characteristic polynomial factorization on `x = 0` when
  `β₃₂ = 0`, instability of all `x ≠ 0` steady states for `fig4Params`, and linear-stability
  classifications for `fig4Params` and `fig6Params` (`Gumilev9.tex`, lines 204–205, 227).
* `Papers.arxiv_2201_12873.fig5Params_erratum_witness`:
  discrepancy witness refuting the literal claim on line 220 that all three equilibria
  `(x_{2,3,4}, y_{2,3,4}, z_{2,3,4})` coincide and `(0, 0.075, 0)` is the unique stable steady
  state for `fig5Params`.
* `Papers.arxiv_2201_12873.printedItoDrift`,
  `Papers.arxiv_2201_12873.trueItoDrift`,
  `Papers.arxiv_2201_12873.trueItoDrift_sub_printedItoDrift`,
  `Papers.arxiv_2201_12873.trueItoDrift_ne_printedItoDrift_iff`,
  `Papers.arxiv_2201_12873.fig4Params_itoDrift_discrepancy`,
  `Papers.arxiv_2201_12873.fig7_itoDrift_discrepancy`:
  exact algebraic and numerical discrepancy witnesses for equations (11) and
  (12) (`Gumilev9.tex`, lines 280–282, 323–332).

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Section 2 linear stability (lines 136–137): `excitableTwoJacobian`,
    `hasFDerivAt_excitableTwoField`, `charpoly_excitableTwoJacobian_vertical`,
    `excitableTwoJacobian_vertical_eigenvalues_neg`, `charpoly_excitableTwoJacobian_origin`,
    `excitableTwoJacobian_origin_unstable`, `excitableTwoJacobian_origin_saddle`,
    `excitableTwoJacobian_origin_saddle_iff`,
    `excitableTwoJacobian_origin_unstableNode_counterexample`, `fig2_fig3_origin_saddle`,
    `charpoly_excitableTwoJacobian_horizontal`,
    `excitableTwoJacobian_horizontal_smaller_unstableNode`,
    `excitableTwoJacobian_horizontal_larger_saddle`.
  * Section 3 linear stability (lines 204–205, 227): `threeVarJacobian`,
    `hasFDerivAt_threeVarField`, `charpoly_threeVarJacobian_x_zero`,
    `fig4Params_stable_equilibria`, `fig4Params_unstable_equilibria`,
    `fig4Params_x_ne_zero_equilibria_unstable`, `fig6Params_stable_equilibria`.
  * Erratum witnesses (lines 137, 220, 280–282, 323–332):
    `excitableTwoJacobian_origin_unstableNode_counterexample`, `fig5Params_erratum_witness`,
    `printedItoDrift`, `trueItoDrift`, `trueItoDrift_sub_printedItoDrift`,
    `trueItoDrift_ne_printedItoDrift_iff`, `fig4Params_itoDrift_discrepancy`,
    `fig7_itoDrift_discrepancy`.
-/

public section

noncomputable section

open Matrix Polynomial Set

namespace Papers.arxiv_2201_12873

/-! ### Private polynomial-root and characteristic-polynomial helpers -/

private lemma charpoly_fin_two_of_upper_or_lower (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : M 0 1 = 0 ∨ M 1 0 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
  rcases h with h01 | h10
  · simp [h01]
  · simp [h10]

private lemma charpoly_fin_three_of_triangular (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h21 : M 2 1 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    h01, h02, h21, map_zero, neg_zero]
  ring

private lemma isRoot_charpoly_fin_three_of_row1_diag (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) :
    M.charpoly.IsRoot (M 1 1) := by
  have hch : M.charpoly =
      (X - C (M 1 1)) *
        ((X - C (M 0 0)) * (X - C (M 2 2)) - C (M 0 2) * C (M 2 0)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      h10, h12, map_zero, neg_zero]
    ring
  rw [hch, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

private lemma isRoot_mul_two_linear_iff (a b r : ℝ) :
    ((X - C a) * (X - C b)).IsRoot r ↔ r = a ∨ r = b := by
  simp [Polynomial.IsRoot, sub_eq_zero]

private lemma isRoot_mul_three_linear_iff (a b c r : ℝ) :
    ((X - C a) * (X - C b) * (X - C c)).IsRoot r ↔ r = a ∨ r = b ∨ r = c := by
  simp [Polynomial.IsRoot, sub_eq_zero, or_assoc]

/-! ### 1. Section 2 Linear Stability (`Gumilev9.tex`, lines 136–137) -/

section TwoVarStability

/-- Exact `2 × 2` Jacobian matrix of the excitable two-variable vector field `excitableTwoField p`
at `u : Fin 2 → ℝ` (`Gumilev9.tex`, equation (6), lines 136–137). -/
def excitableTwoJacobian (p : TwoVarParams) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀) + u 0 * (1 + p.α - 2 * u 0),
     u 0 * p.β₁;
     p.γ * u 1 * p.β₂,
     p.γ * (p.y₀ - 2 * u 1 + p.β₂ * u 0)]

/-- Definitional unfolding of `excitableTwoJacobian`. -/
theorem excitableTwoJacobian_def (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoJacobian p u =
      !![(1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀) + u 0 * (1 + p.α - 2 * u 0),
         u 0 * p.β₁;
         p.γ * u 1 * p.β₂,
         p.γ * (p.y₀ - 2 * u 1 + p.β₂ * u 0)] := by rfl

@[simp]
theorem excitableTwoJacobian_00 (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoJacobian p u 0 0 =
      (1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀) + u 0 * (1 + p.α - 2 * u 0) := by rfl

@[simp]
theorem excitableTwoJacobian_01 (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoJacobian p u 0 1 = u 0 * p.β₁ := by rfl

@[simp]
theorem excitableTwoJacobian_10 (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoJacobian p u 1 0 = p.γ * u 1 * p.β₂ := by rfl

@[simp]
theorem excitableTwoJacobian_11 (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoJacobian p u 1 1 = p.γ * (p.y₀ - 2 * u 1 + p.β₂ * u 0) := by rfl

/-- Exact Fréchet derivative of `excitableTwoField p` at any `u : Fin 2 → ℝ`, given by
multiplication by `excitableTwoJacobian p u`. -/
theorem hasFDerivAt_excitableTwoField (p : TwoVarParams) (u : Fin 2 → ℝ) :
    HasFDerivAt (excitableTwoField p)
      (excitableTwoJacobian p u).mulVecLin.toContinuousLinearMap u := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  let π0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let π1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) π0 u := π0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) π1 u := π1.hasFDerivAt
  fin_cases i
  · have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ 1 - v 0) (-π0) u := hp0.const_sub 1
    have h2 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 - p.α) π0 u := hp0.sub_const p.α
    have h3 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ p.β₁ * (v 1 - p.y₀)) (p.β₁ • π1) u :=
      (hp1.sub_const p.y₀).const_mul p.β₁
    have hbr : HasFDerivAt
        (fun v : Fin 2 → ℝ ↦ (1 - v 0) * (v 0 - p.α) + p.β₁ * (v 1 - p.y₀))
        (((1 - u 0) • π0 + (u 0 - p.α) • (-π0)) + p.β₁ • π1) u := (h1.mul h2).add h3
    have hmul := hp0.mul hbr
    have hlin : (u 0 • (((1 - u 0) • π0 + (u 0 - p.α) • (-π0)) + p.β₁ • π1) +
        ((1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀)) • π0) =
        π0.comp (excitableTwoJacobian p u).mulVecLin.toContinuousLinearMap := by
      ext v
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, smul_eq_mul, π0, π1, ContinuousLinearMap.proj_apply,
        excitableTwoJacobian_00, excitableTwoJacobian_01]
      ring
    rw [hlin] at hmul
    exact hmul
  · have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ p.γ * v 1) (p.γ • π1) u :=
      hp1.const_mul p.γ
    have h2 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ p.y₀ - v 1 + p.β₂ * v 0)
        ((-π1) + p.β₂ • π0) u := (hp1.const_sub p.y₀).add (hp0.const_mul p.β₂)
    have hmul := h1.mul h2
    have hlin : ((p.γ * u 1) • ((-π1) + p.β₂ • π0) +
        (p.y₀ - u 1 + p.β₂ * u 0) • (p.γ • π1)) =
        π1.comp (excitableTwoJacobian p u).mulVecLin.toContinuousLinearMap := by
      ext v
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, smul_eq_mul, π0, π1, ContinuousLinearMap.proj_apply,
        excitableTwoJacobian_10, excitableTwoJacobian_11]
      ring
    rw [hlin] at hmul
    exact hmul

/-- The Fréchet derivative `fderiv ℝ (excitableTwoField p) u` equals the linear map of
`excitableTwoJacobian p u`. -/
theorem fderiv_excitableTwoField (p : TwoVarParams) (u : Fin 2 → ℝ) :
    fderiv ℝ (excitableTwoField p) u =
      (excitableTwoJacobian p u).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_excitableTwoField p u).fderiv

/-- At `(0, y₀)`, `excitableTwoJacobian p` is lower-triangular with diagonal entries `-α` and
`-γ y₀` (`Gumilev9.tex`, line 136). -/
theorem excitableTwoJacobian_vertical (p : TwoVarParams) :
    excitableTwoJacobian p ![0, p.y₀] = !![-p.α, 0; p.γ * p.y₀ * p.β₂, -p.γ * p.y₀] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Characteristic polynomial factorization of `excitableTwoJacobian p ![0, p.y₀]`:
its exact eigenvalues are `-p.α` and `-p.γ * p.y₀` (`Gumilev9.tex`, line 136). -/
theorem charpoly_excitableTwoJacobian_vertical (p : TwoVarParams) :
    (excitableTwoJacobian p ![0, p.y₀]).charpoly =
      (X - C (-p.α)) * (X - C (-p.γ * p.y₀)) := by
  rw [excitableTwoJacobian_vertical]
  simpa using charpoly_fin_two_of_upper_or_lower
    !![-p.α, 0; p.γ * p.y₀ * p.β₂, -p.γ * p.y₀] (Or.inl rfl)

/-- Under `p.IsPositiveCore` (`0 < α, y₀, γ`), both Jacobian eigenvalues `-α` and `-γ y₀` at
`(0, y₀)` are strictly negative, establishing linear asymptotic stability
(`Gumilev9.tex`, line 136). -/
theorem excitableTwoJacobian_vertical_eigenvalues_neg {p : TwoVarParams}
    (hp : p.IsPositiveCore) :
    -p.α < 0 ∧ -p.γ * p.y₀ < 0 ∧
      ∀ r : ℝ, (excitableTwoJacobian p ![0, p.y₀]).charpoly.IsRoot r → r < 0 := by
  obtain ⟨hα, hy₀, hγ⟩ := hp
  have h1 : -p.α < 0 := by linarith
  have h2 : -p.γ * p.y₀ < 0 := by nlinarith
  refine ⟨h1, h2, fun r hr ↦ ?_⟩
  rw [charpoly_excitableTwoJacobian_vertical, isRoot_mul_two_linear_iff] at hr
  rcases hr with rfl | rfl <;> assumption

/-- At `(0, 0)`, `excitableTwoJacobian p` is diagonal with entries `-α - β₁ y₀` and `γ y₀`
(`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_origin (p : TwoVarParams) :
    excitableTwoJacobian p ![0, 0] = !![-p.α - p.β₁ * p.y₀, 0; 0, p.γ * p.y₀] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Characteristic polynomial factorization of `excitableTwoJacobian p ![0, 0]`:
its exact eigenvalues are `-p.α - p.β₁ * p.y₀` and `p.γ * p.y₀` (`Gumilev9.tex`, line 137). -/
theorem charpoly_excitableTwoJacobian_origin (p : TwoVarParams) :
    (excitableTwoJacobian p ![0, 0]).charpoly =
      (X - C (-p.α - p.β₁ * p.y₀)) * (X - C (p.γ * p.y₀)) := by
  rw [excitableTwoJacobian_origin]
  simpa using charpoly_fin_two_of_upper_or_lower
    !![-p.α - p.β₁ * p.y₀, 0; 0, p.γ * p.y₀] (Or.inl rfl)

/-- Under `p.IsPositiveCore`, the origin `(0, 0)` has the strictly positive eigenvalue `γ y₀`,
hence is linearly unstable (`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_origin_unstable {p : TwoVarParams} (hp : p.IsPositiveCore) :
    0 < p.γ * p.y₀ ∧ (excitableTwoJacobian p ![0, 0]).charpoly.IsRoot (p.γ * p.y₀) := by
  obtain ⟨_, hy₀, hγ⟩ := hp
  refine ⟨mul_pos hγ hy₀, ?_⟩
  rw [charpoly_excitableTwoJacobian_origin, isRoot_mul_two_linear_iff]
  exact Or.inr rfl

/-- Under `p.IsPositiveCore` and `0 < α + β₁ y₀`, the origin `(0, 0)` is a hyperbolic saddle with
strictly opposite-sign real eigenvalues `-α - β₁ y₀ < 0 < γ y₀` (`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_origin_saddle {p : TwoVarParams} (hp : p.IsPositiveCore)
    (hpos : 0 < p.α + p.β₁ * p.y₀) :
    -p.α - p.β₁ * p.y₀ < 0 ∧
    0 < p.γ * p.y₀ ∧
    (excitableTwoJacobian p ![0, 0]).charpoly.IsRoot (-p.α - p.β₁ * p.y₀) ∧
    (excitableTwoJacobian p ![0, 0]).charpoly.IsRoot (p.γ * p.y₀) := by
  obtain ⟨_, hy₀, hγ⟩ := hp
  refine ⟨by linarith, mul_pos hγ hy₀, ?_, ?_⟩
  · rw [charpoly_excitableTwoJacobian_origin, isRoot_mul_two_linear_iff]
    exact Or.inl rfl
  · rw [charpoly_excitableTwoJacobian_origin, isRoot_mul_two_linear_iff]
    exact Or.inr rfl

/-- Exact saddle characterization at the origin `(0, 0)` (`Gumilev9.tex`, line 137): under
`p.IsPositiveCore`, the two Jacobian eigenvalues `-p.α - p.β₁ * p.y₀` and `p.γ * p.y₀` have
strictly opposite signs (hyperbolic saddle) if and only if `0 < p.α + p.β₁ * p.y₀`. -/
theorem excitableTwoJacobian_origin_saddle_iff {p : TwoVarParams} (hp : p.IsPositiveCore) :
    (-p.α - p.β₁ * p.y₀) * (p.γ * p.y₀) < 0 ↔ 0 < p.α + p.β₁ * p.y₀ := by
  obtain ⟨_, hy₀, hγ⟩ := hp
  have hpos : 0 < p.γ * p.y₀ := mul_pos hγ hy₀
  constructor <;> intro h <;> nlinarith

/-- **Erratum witness for origin stability (`Gumilev9.tex`, line 137)**:
for `p = ⟨2/100, 1/10, -1/3, 5/2, 1/10⟩`, `p.IsPositiveCore ∧ p.β₁ < 0 ∧ 0 < p.β₂` holds and the
coexistence quadratic is strictly negative everywhere (so there are no coexistence equilibria), yet
`(excitableTwoJacobian p ![0, 0]).charpoly = (X - C (1/75)) * (X - C (1/100))` has two strictly
positive eigenvalues (unstable node rather than saddle). -/
theorem excitableTwoJacobian_origin_unstableNode_counterexample :
    let p : TwoVarParams := ⟨2 / 100, 1 / 10, -1 / 3, 5 / 2, 1 / 10⟩
    p.IsPositiveCore ∧ p.β₁ < 0 ∧ 0 < p.β₂ ∧
    (∀ x : ℝ, (1 - x) * (x - p.α) + p.β₁ * p.β₂ * x < 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 → excitableTwoField p ![x, y] ≠ 0) ∧
    (excitableTwoJacobian p ![0, 0]).charpoly = (X - C (1 / 75)) * (X - C (1 / 100)) ∧
    (∀ r : ℝ, (excitableTwoJacobian p ![0, 0]).charpoly.IsRoot r → 0 < r) := by
  let p : TwoVarParams := ⟨2 / 100, 1 / 10, -1 / 3, 5 / 2, 1 / 10⟩
  have hquad : ∀ x : ℝ, (1 - x) * (x - p.α) + p.β₁ * p.β₂ * x < 0 := by
    intro x
    change (1 - x) * (x - 2 / 100) + (-1 / 3) * (5 / 2) * x < 0
    nlinarith [sq_nonneg (x - 7 / 75)]
  have hc : (excitableTwoJacobian p ![0, 0]).charpoly =
      (X - C (1 / 75)) * (X - C (1 / 100)) := by
    rw [charpoly_excitableTwoJacobian_origin]
    change (X - C (-(2 / 100 : ℝ) - (-1 / 3) * (1 / 10))) *
        (X - C ((1 / 10 : ℝ) * (1 / 10))) = (X - C (1 / 75)) * (X - C (1 / 100))
    norm_num
  refine ⟨by simp [TwoVarParams.isPositiveCore_iff],
    by norm_num [p], by norm_num [p], hquad, ?_, hc, ?_⟩
  · intro x y hx hy heq
    have h0 : excitableTwoField p ![x, y] 0 = 0 := by rw [heq]; rfl
    have h1 : excitableTwoField p ![x, y] 1 = 0 := by rw [heq]; rfl
    simp only [excitableTwoField_zero, excitableTwoField_one, Matrix.cons_val] at h0 h1
    have hγy : p.γ * y ≠ 0 := mul_ne_zero (by norm_num [p]) hy
    have hbr1 : p.y₀ - y + p.β₂ * x = 0 := (mul_eq_zero.mp h1).resolve_left hγy
    have hbr0 : (1 - x) * (x - p.α) + p.β₁ * (y - p.y₀) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hx
    have hy_sub : y - p.y₀ = p.β₂ * x := by linarith
    rw [hy_sub] at hbr0
    linarith [hquad x]
  · intro r hr
    rw [hc, isRoot_mul_two_linear_iff] at hr
    rcases hr with rfl | rfl <;> norm_num

/-- For both benchmark parameter sets `fig2Params` and `fig3Params` (`Gumilev9.tex`, lines 142,
156), the origin `(0, 0)` is a hyperbolic saddle. -/
theorem fig2_fig3_origin_saddle :
    (-fig2Params.α - fig2Params.β₁ * fig2Params.y₀ < 0 ∧
      0 < fig2Params.γ * fig2Params.y₀ ∧
      (excitableTwoJacobian fig2Params ![0, 0]).charpoly.IsRoot
        (-fig2Params.α - fig2Params.β₁ * fig2Params.y₀) ∧
      (excitableTwoJacobian fig2Params ![0, 0]).charpoly.IsRoot
        (fig2Params.γ * fig2Params.y₀)) ∧
    (-fig3Params.α - fig3Params.β₁ * fig3Params.y₀ < 0 ∧
      0 < fig3Params.γ * fig3Params.y₀ ∧
      (excitableTwoJacobian fig3Params ![0, 0]).charpoly.IsRoot
        (-fig3Params.α - fig3Params.β₁ * fig3Params.y₀) ∧
      (excitableTwoJacobian fig3Params ![0, 0]).charpoly.IsRoot
        (fig3Params.γ * fig3Params.y₀)) := by
  refine ⟨excitableTwoJacobian_origin_saddle (by simp [TwoVarParams.isPositiveCore_iff])
      (by simp; norm_num),
    excitableTwoJacobian_origin_saddle (by simp [TwoVarParams.isPositiveCore_iff])
      (by simp; norm_num)⟩

/-- At any horizontal-axis equilibrium `(x, 0)` satisfying `(1 - x)(x - α) - β₁ y₀ = 0`,
`excitableTwoJacobian p` is upper-triangular with diagonal entries `x (1 + α - 2 x)` and
`γ (y₀ + β₂ x)` (`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_horizontal (p : TwoVarParams) {x : ℝ}
    (hroot : (1 - x) * (x - p.α) - p.β₁ * p.y₀ = 0) :
    excitableTwoJacobian p ![x, 0] =
      !![x * (1 + p.α - 2 * x), x * p.β₁; 0, p.γ * (p.y₀ + p.β₂ * x)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linarith

/-- Characteristic polynomial factorization of `excitableTwoJacobian p ![x, 0]` at a horizontal
equilibrium (`Gumilev9.tex`, line 137). -/
theorem charpoly_excitableTwoJacobian_horizontal (p : TwoVarParams) {x : ℝ}
    (hroot : (1 - x) * (x - p.α) - p.β₁ * p.y₀ = 0) :
    (excitableTwoJacobian p ![x, 0]).charpoly =
      (X - C (x * (1 + p.α - 2 * x))) * (X - C (p.γ * (p.y₀ + p.β₂ * x))) := by
  rw [excitableTwoJacobian_horizontal p hroot]
  simpa using charpoly_fin_two_of_upper_or_lower
    !![x * (1 + p.α - 2 * x), x * p.β₁; 0, p.γ * (p.y₀ + p.β₂ * x)] (Or.inr rfl)

/-- For `0 < γ`, any positive horizontal equilibrium `(x, 0)` lying below the `y`-nullcline
(`0 < y₀ + β₂ x`, which holds automatically for all `x > 0` in the cap-shaped Figure 2 regime
`0 < y₀`, `0 ≤ β₂`) and to the left of the parabola vertex (`2 x < 1 + α`) has two strictly
positive Jacobian eigenvalues (unstable node) (`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_horizontal_smaller_unstableNode {p : TwoVarParams}
    (hγ : 0 < p.γ) {x : ℝ} (hx : 0 < x) (hy : 0 < p.y₀ + p.β₂ * x)
    (hroot : (1 - x) * (x - p.α) - p.β₁ * p.y₀ = 0) (hsmall : 2 * x < 1 + p.α) :
    0 < x * (1 + p.α - 2 * x) ∧ 0 < p.γ * (p.y₀ + p.β₂ * x) ∧
      ∀ r : ℝ, (excitableTwoJacobian p ![x, 0]).charpoly.IsRoot r → 0 < r := by
  have h1 : 0 < x * (1 + p.α - 2 * x) := mul_pos hx (by linarith)
  have h2 : 0 < p.γ * (p.y₀ + p.β₂ * x) := mul_pos hγ hy
  refine ⟨h1, h2, fun r hr ↦ ?_⟩
  rw [charpoly_excitableTwoJacobian_horizontal p hroot, isRoot_mul_two_linear_iff] at hr
  rcases hr with rfl | rfl <;> assumption

/-- For `0 < γ`, any positive horizontal equilibrium `(x, 0)` lying below the `y`-nullcline
(`0 < y₀ + β₂ x`, which holds automatically for all `x > 0` in the cap-shaped Figure 2 regime
`0 < y₀`, `0 ≤ β₂`) and to the right of the parabola vertex (`1 + α < 2 x`) has strictly
opposite-sign Jacobian eigenvalues (hyperbolic saddle) (`Gumilev9.tex`, line 137). -/
theorem excitableTwoJacobian_horizontal_larger_saddle {p : TwoVarParams}
    (hγ : 0 < p.γ) {x : ℝ} (hx : 0 < x) (hy : 0 < p.y₀ + p.β₂ * x)
    (hroot : (1 - x) * (x - p.α) - p.β₁ * p.y₀ = 0) (hlarge : 1 + p.α < 2 * x) :
    x * (1 + p.α - 2 * x) < 0 ∧
    0 < p.γ * (p.y₀ + p.β₂ * x) ∧
    (excitableTwoJacobian p ![x, 0]).charpoly.IsRoot (x * (1 + p.α - 2 * x)) ∧
    (excitableTwoJacobian p ![x, 0]).charpoly.IsRoot (p.γ * (p.y₀ + p.β₂ * x)) := by
  refine ⟨mul_neg_of_pos_of_neg hx (by linarith), mul_pos hγ hy, ?_, ?_⟩
  · rw [charpoly_excitableTwoJacobian_horizontal p hroot, isRoot_mul_two_linear_iff]
    exact Or.inl rfl
  · rw [charpoly_excitableTwoJacobian_horizontal p hroot, isRoot_mul_two_linear_iff]
    exact Or.inr rfl

end TwoVarStability

/-! ### 2. Section 3 Linear Stability (`Gumilev9.tex`, lines 204–205, 220, 227) -/

section ThreeVarStability

/-- Exact `3 × 3` Jacobian matrix of the three-variable vector field `threeVarField p` at
`u : Fin 3 → ℝ` (`Gumilev9.tex`, equation (7), lines 204–205, 220, 227). -/
def threeVarJacobian (p : ThreeVarParams) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.γ₁ * ((1 - u 0) * (u 0 - p.α₁) + p.β₁₂ * (u 1 - p.y₀) + p.β₁₃ * (u 2 - p.z₀) +
       u 0 * (1 + p.α₁ - 2 * u 0)),
     p.γ₁ * u 0 * p.β₁₂,
     p.γ₁ * u 0 * p.β₁₃;
     p.γ₂ * u 1 * p.β₂₁,
     p.γ₂ * (p.y₀ - 2 * u 1 + p.β₂₁ * u 0 + p.β₂₃ * (u 2 - p.z₀)),
     p.γ₂ * u 1 * p.β₂₃;
     p.γ₃ * u 2 * p.β₃₁,
     p.γ₃ * u 2 * p.β₃₂,
     p.γ₃ * ((p.z₀ - u 2) * (u 2 - p.α₂) + p.β₃₁ * u 0 + p.β₃₂ * (u 1 - p.y₀) +
       u 2 * (p.z₀ + p.α₂ - 2 * u 2))]

/-- Definitional unfolding of `threeVarJacobian`. -/
theorem threeVarJacobian_def (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    threeVarJacobian p u =
      !![p.γ₁ * ((1 - u 0) * (u 0 - p.α₁) + p.β₁₂ * (u 1 - p.y₀) + p.β₁₃ * (u 2 - p.z₀) +
           u 0 * (1 + p.α₁ - 2 * u 0)),
         p.γ₁ * u 0 * p.β₁₂,
         p.γ₁ * u 0 * p.β₁₃;
         p.γ₂ * u 1 * p.β₂₁,
         p.γ₂ * (p.y₀ - 2 * u 1 + p.β₂₁ * u 0 + p.β₂₃ * (u 2 - p.z₀)),
         p.γ₂ * u 1 * p.β₂₃;
         p.γ₃ * u 2 * p.β₃₁,
         p.γ₃ * u 2 * p.β₃₂,
         p.γ₃ * ((p.z₀ - u 2) * (u 2 - p.α₂) + p.β₃₁ * u 0 + p.β₃₂ * (u 1 - p.y₀) +
           u 2 * (p.z₀ + p.α₂ - 2 * u 2))] := by rfl

/-- Exact Fréchet derivative of `threeVarField p` at any `u : Fin 3 → ℝ`, given by multiplication
by `threeVarJacobian p u`. -/
theorem hasFDerivAt_threeVarField (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    HasFDerivAt (threeVarField p)
      (threeVarJacobian p u).mulVecLin.toContinuousLinearMap u := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  let π0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let π1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let π2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hp0 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0) π0 u := π0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 1) π1 u := π1.hasFDerivAt
  have hp2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2) π2 u := π2.hasFDerivAt
  fin_cases i
  · have ha : HasFDerivAt (fun v : Fin 3 → ℝ ↦ 1 - v 0) (-π0) u := hp0.const_sub 1
    have hb : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 - p.α₁) π0 u := hp0.sub_const p.α₁
    have hc : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₁₂ * (v 1 - p.y₀)) (p.β₁₂ • π1) u :=
      (hp1.sub_const p.y₀).const_mul p.β₁₂
    have hd : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₁₃ * (v 2 - p.z₀)) (p.β₁₃ • π2) u :=
      (hp2.sub_const p.z₀).const_mul p.β₁₃
    have hbr0 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ threeVarBracket p v 0)
        ((((1 - u 0) • π0 + (u 0 - p.α₁) • (-π0)) + p.β₁₂ • π1) + p.β₁₃ • π2) u :=
      ((ha.mul hb).add hc).add hd
    have hmul := (hp0.const_mul p.γ₁).mul hbr0
    have hlin : ((p.γ₁ * u 0) •
        ((((1 - u 0) • π0 + (u 0 - p.α₁) • (-π0)) + p.β₁₂ • π1) + p.β₁₃ • π2) +
        threeVarBracket p u 0 • (p.γ₁ • π0)) =
        π0.comp (threeVarJacobian p u).mulVecLin.toContinuousLinearMap := by
      ext v
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, smul_eq_mul, π0, π1, π2, ContinuousLinearMap.proj_apply,
        threeVarBracket_zero, threeVarJacobian, Matrix.of_apply, Matrix.cons_val]
      ring
    rw [hlin] at hmul
    exact hmul
  · have ha : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.y₀ - v 1) (-π1) u := hp1.const_sub p.y₀
    have hb : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₂₁ * v 0) (p.β₂₁ • π0) u :=
      hp0.const_mul p.β₂₁
    have hc : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₂₃ * (v 2 - p.z₀)) (p.β₂₃ • π2) u :=
      (hp2.sub_const p.z₀).const_mul p.β₂₃
    have hbr1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ threeVarBracket p v 1)
        (((-π1) + p.β₂₁ • π0) + p.β₂₃ • π2) u := (ha.add hb).add hc
    have hmul := (hp1.const_mul p.γ₂).mul hbr1
    have hlin : ((p.γ₂ * u 1) • (((-π1) + p.β₂₁ • π0) + p.β₂₃ • π2) +
        threeVarBracket p u 1 • (p.γ₂ • π1)) =
        π1.comp (threeVarJacobian p u).mulVecLin.toContinuousLinearMap := by
      ext v
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, smul_eq_mul, π0, π1, π2, ContinuousLinearMap.proj_apply,
        threeVarBracket_one, threeVarJacobian, Matrix.of_apply, Matrix.cons_val]
      ring
    rw [hlin] at hmul
    exact hmul
  · have ha : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.z₀ - v 2) (-π2) u := hp2.const_sub p.z₀
    have hb : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 - p.α₂) π2 u := hp2.sub_const p.α₂
    have hc : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₃₁ * v 0) (p.β₃₁ • π0) u :=
      hp0.const_mul p.β₃₁
    have hd : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.β₃₂ * (v 1 - p.y₀)) (p.β₃₂ • π1) u :=
      (hp1.sub_const p.y₀).const_mul p.β₃₂
    have hbr2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ threeVarBracket p v 2)
        ((((p.z₀ - u 2) • π2 + (u 2 - p.α₂) • (-π2)) + p.β₃₁ • π0) + p.β₃₂ • π1) u :=
      ((ha.mul hb).add hc).add hd
    have hmul := (hp2.const_mul p.γ₃).mul hbr2
    have hlin : ((p.γ₃ * u 2) •
        ((((p.z₀ - u 2) • π2 + (u 2 - p.α₂) • (-π2)) + p.β₃₁ • π0) + p.β₃₂ • π1) +
        threeVarBracket p u 2 • (p.γ₃ • π2)) =
        π2.comp (threeVarJacobian p u).mulVecLin.toContinuousLinearMap := by
      ext v
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, smul_eq_mul, π0, π1, π2, ContinuousLinearMap.proj_apply,
        threeVarBracket_two, threeVarJacobian, Matrix.of_apply, Matrix.cons_val]
      ring
    rw [hlin] at hmul
    exact hmul

/-- The Fréchet derivative `fderiv ℝ (threeVarField p) u` equals the linear map of
`threeVarJacobian p u`. -/
theorem fderiv_threeVarField (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    fderiv ℝ (threeVarField p) u =
      (threeVarJacobian p u).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_threeVarField p u).fderiv

/-- On the invariant plane `x = 0`, whenever `p.β₃₂ = 0`, `threeVarJacobian p ![0, y, z]` is
triangular (entries `(0, 1)`, `(0, 2)`, and `(2, 1)` vanish) and its characteristic polynomial
factors into three explicit linear factors over `ℝ` (`Gumilev9.tex`, lines 204–205, 220, 227). -/
theorem charpoly_threeVarJacobian_x_zero {p : ThreeVarParams} (hβ₃₂ : p.β₃₂ = 0) (y z : ℝ) :
    (threeVarJacobian p ![0, y, z]).charpoly =
      (X - C (p.γ₁ * (-p.α₁ + p.β₁₂ * (y - p.y₀) + p.β₁₃ * (z - p.z₀)))) *
      (X - C (p.γ₂ * (p.y₀ - 2 * y + p.β₂₃ * (z - p.z₀)))) *
      (X - C (p.γ₃ * ((p.z₀ - z) * (z - p.α₂) + z * (p.z₀ + p.α₂ - 2 * z)))) := by
  have htri := charpoly_fin_three_of_triangular (threeVarJacobian p ![0, y, z])
    (by simp [threeVarJacobian])
    (by simp [threeVarJacobian])
    (by simp [threeVarJacobian, hβ₃₂])
  rw [htri]
  have hd0 : threeVarJacobian p ![0, y, z] 0 0 =
      p.γ₁ * (-p.α₁ + p.β₁₂ * (y - p.y₀) + p.β₁₃ * (z - p.z₀)) := by
    simp only [threeVarJacobian, Matrix.of_apply, Matrix.cons_val]
    ring
  have hd1 : threeVarJacobian p ![0, y, z] 1 1 =
      p.γ₂ * (p.y₀ - 2 * y + p.β₂₃ * (z - p.z₀)) := by
    simp only [threeVarJacobian, Matrix.of_apply, Matrix.cons_val]
    ring
  have hd2 : threeVarJacobian p ![0, y, z] 2 2 =
      p.γ₃ * ((p.z₀ - z) * (z - p.α₂) + z * (p.z₀ + p.α₂ - 2 * z)) := by
    simp only [threeVarJacobian, Matrix.of_apply, Matrix.cons_val, hβ₃₂]
    ring
  rw [hd0, hd1, hd2]

/-- **`fig4Params` stable steady states (`Gumilev9.tex`, lines 204–205)**:
`(0, 53/1000, 0)` and `(0, 75/1000, 22/100)` have exact Jacobian eigenvalues
`(-3/100, -371/10000, -484/100000)` and `(-3/100, -525/10000, -484/100000)`, all strictly
negative. -/
theorem fig4Params_stable_equilibria :
    (threeVarJacobian fig4Params ![0, 53 / 1000, 0]).charpoly =
      (X - C (-3 / 100)) * (X - C (-371 / 10000)) * (X - C (-484 / 100000)) ∧
    (∀ r : ℝ,
      (threeVarJacobian fig4Params ![0, 53 / 1000, 0]).charpoly.IsRoot r → r < 0) ∧
    (threeVarJacobian fig4Params ![0, 75 / 1000, 22 / 100]).charpoly =
      (X - C (-3 / 100)) * (X - C (-525 / 10000)) * (X - C (-484 / 100000)) ∧
    (∀ r : ℝ,
      (threeVarJacobian fig4Params ![0, 75 / 1000, 22 / 100]).charpoly.IsRoot r → r < 0) := by
  have hc1 : (threeVarJacobian fig4Params ![0, 53 / 1000, 0]).charpoly =
      (X - C (-3 / 100)) * (X - C (-371 / 10000)) * (X - C (-484 / 100000)) := by
    rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂]
    simp only [fig4Params_α₁, fig4Params_α₂, fig4Params_y₀, fig4Params_z₀,
      fig4Params_β₁₂, fig4Params_β₁₃, fig4Params_β₂₃, fig4Params_γ₁, fig4Params_γ₂,
      fig4Params_γ₃]
    norm_num
  have hc2 : (threeVarJacobian fig4Params ![0, 75 / 1000, 22 / 100]).charpoly =
      (X - C (-3 / 100)) * (X - C (-525 / 10000)) * (X - C (-484 / 100000)) := by
    rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂]
    simp only [fig4Params_α₁, fig4Params_α₂, fig4Params_y₀, fig4Params_z₀,
      fig4Params_β₁₂, fig4Params_β₁₃, fig4Params_β₂₃, fig4Params_γ₁, fig4Params_γ₂,
      fig4Params_γ₃]
    norm_num
  refine ⟨hc1, ?_, hc2, ?_⟩
  · intro r hr
    rw [hc1, isRoot_mul_three_linear_iff] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro r hr
    rw [hc2, isRoot_mul_three_linear_iff] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num

/-- **`fig4Params` unstable steady states (`Gumilev9.tex`, lines 204–205)**:
each of `(0, 0, 0)`, `(0, 64/1000, 11/100)`, `(0, 0, 22/100)`, and `(0, 0, 11/100)` has a
strictly positive Jacobian eigenvalue. -/
theorem fig4Params_unstable_equilibria :
    (∃ r : ℝ, 0 < r ∧ (threeVarJacobian fig4Params ![0, 0, 0]).charpoly.IsRoot r) ∧
    (∃ r : ℝ, 0 < r ∧
      (threeVarJacobian fig4Params ![0, 64 / 1000, 11 / 100]).charpoly.IsRoot r) ∧
    (∃ r : ℝ, 0 < r ∧ (threeVarJacobian fig4Params ![0, 0, 22 / 100]).charpoly.IsRoot r) ∧
    (∃ r : ℝ, 0 < r ∧ (threeVarJacobian fig4Params ![0, 0, 11 / 100]).charpoly.IsRoot r) := by
  refine ⟨⟨371 / 10000, by norm_num, ?_⟩, ⟨242 / 100000, by norm_num, ?_⟩,
    ⟨525 / 10000, by norm_num, ?_⟩, ⟨448 / 10000, by norm_num, ?_⟩⟩
  · rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂, isRoot_mul_three_linear_iff]
    right; left
    simp only [fig4Params_y₀, fig4Params_z₀, fig4Params_β₂₃, fig4Params_γ₂]
    norm_num
  · rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂, isRoot_mul_three_linear_iff]
    right; right
    simp only [fig4Params_α₂, fig4Params_z₀, fig4Params_γ₃]
    norm_num
  · rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂, isRoot_mul_three_linear_iff]
    right; left
    simp only [fig4Params_y₀, fig4Params_z₀, fig4Params_β₂₃, fig4Params_γ₂]
    norm_num
  · rw [charpoly_threeVarJacobian_x_zero fig4Params_β₃₂, isRoot_mul_three_linear_iff]
    right; left
    simp only [fig4Params_y₀, fig4Params_z₀, fig4Params_β₂₃, fig4Params_γ₂]
    norm_num

/-- **Instability of all `x ≠ 0` steady states for `fig4Params` (`Gumilev9.tex`, line 204)**:
every equilibrium `u` of `threeVarField fig4Params` with `u 0 ≠ 0` lies in the plane `u 1 = 0`
and admits the strictly positive Jacobian eigenvalue
`lam = (7 / 10) * (53 / 1000 + (2 / 10) * u 0 + (1 / 10) * u 2) > 0`, confirming that the two
`x = 0` attractors `(0, 53/1000, 0)` and `(0, 75/1000, 22/100)` remain the only stable equilibria
in `ℝ³`. -/
theorem fig4Params_x_ne_zero_equilibria_unstable {u : Fin 3 → ℝ}
    (heq : IsEquilibrium fig4Params u) (hx : u 0 ≠ 0) :
    u 1 = 0 ∧ ∃ lam : ℝ, 0 < lam ∧ (threeVarJacobian fig4Params u).charpoly.IsRoot lam := by
  obtain ⟨hy, hcases⟩ := fig4Params_x_ne_zero_cases heq hx
  refine ⟨hy, (7 / 10) * (53 / 1000 + (2 / 10) * u 0 + (1 / 10) * u 2), ?_, ?_⟩
  · rcases hcases with ⟨hz, hquad⟩ | ⟨_, hxu, _⟩
    · rw [hz, mul_zero, add_zero]
      have hpos : 0 < 53 / 1000 + (2 / 10) * u 0 := by
        by_contra hle
        push Not at hle
        nlinarith
      linarith
    · rw [hxu]
      nlinarith [sq_nonneg (u 2 - 4 / 100)]
  · have h10 : threeVarJacobian fig4Params u 1 0 = 0 := by
      simp [threeVarJacobian, hy]
    have h12 : threeVarJacobian fig4Params u 1 2 = 0 := by
      simp [threeVarJacobian, hy]
    have h11 : threeVarJacobian fig4Params u 1 1 =
        (7 / 10) * (53 / 1000 + (2 / 10) * u 0 + (1 / 10) * u 2) := by
      simp only [threeVarJacobian, Matrix.of_apply, Matrix.cons_val, hy, fig4Params_γ₂,
        fig4Params_y₀, fig4Params_β₂₁, fig4Params_β₂₃, fig4Params_z₀]
      ring
    rw [← h11]
    exact isRoot_charpoly_fin_three_of_row1_diag (threeVarJacobian fig4Params u) h10 h12

/-- **`fig6Params` stable steady states (`Gumilev9.tex`, line 227)**:
both `(0, 12/100, 0)` and `(0, 75/1000, 6/10)` have all three Jacobian eigenvalues strictly
negative. -/
theorem fig6Params_stable_equilibria :
    (threeVarJacobian fig6Params ![0, 12 / 100, 0]).charpoly =
      (X - C (-3927 / 5000)) * (X - C (-12 / 5)) * (X - C (-9 / 250)) ∧
    (∀ r : ℝ,
      (threeVarJacobian fig6Params ![0, 12 / 100, 0]).charpoly.IsRoot r → r < 0) ∧
    (threeVarJacobian fig6Params ![0, 75 / 1000, 6 / 10]).charpoly =
      (X - C (-3 / 50)) * (X - C (-3 / 2)) * (X - C (-9 / 50)) ∧
    (∀ r : ℝ,
      (threeVarJacobian fig6Params ![0, 75 / 1000, 6 / 10]).charpoly.IsRoot r → r < 0) := by
  have hc1 : (threeVarJacobian fig6Params ![0, 12 / 100, 0]).charpoly =
      (X - C (-3927 / 5000)) * (X - C (-12 / 5)) * (X - C (-9 / 250)) := by
    rw [charpoly_threeVarJacobian_x_zero fig6Params_β₃₂]
    simp only [fig6Params_α₁, fig6Params_α₂, fig6Params_y₀, fig6Params_z₀,
      fig6Params_β₁₂, fig6Params_β₁₃, fig6Params_β₂₃, fig6Params_γ₁, fig6Params_γ₂,
      fig6Params_γ₃]
    norm_num
  have hc2 : (threeVarJacobian fig6Params ![0, 75 / 1000, 6 / 10]).charpoly =
      (X - C (-3 / 50)) * (X - C (-3 / 2)) * (X - C (-9 / 50)) := by
    rw [charpoly_threeVarJacobian_x_zero fig6Params_β₃₂]
    simp only [fig6Params_α₁, fig6Params_α₂, fig6Params_y₀, fig6Params_z₀,
      fig6Params_β₁₂, fig6Params_β₁₃, fig6Params_β₂₃, fig6Params_γ₁, fig6Params_γ₂,
      fig6Params_γ₃]
    norm_num
  refine ⟨hc1, ?_, hc2, ?_⟩
  · intro r hr
    rw [hc1, isRoot_mul_three_linear_iff] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro r hr
    rw [hc2, isRoot_mul_three_linear_iff] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num

/-- **Erratum witness for `fig5Params` (`Gumilev9.tex`, line 220)**:
for `fig5Params` (`z₀ = 0`), the third equilibrium `(0, 86/1000, 11/100)` is distinct from
`(0, 75/1000, 0)`, has all three Jacobian eigenvalues strictly negative
(`-3/100, -602/10000, -242/100000`), and for every `z ∈ (0, 11/100)` the `z`-component of
`threeVarField fig5Params ![0, 75/1000, z]` is strictly positive, showing `(0, 75/1000, 0)` is
unstable under arbitrarily small positive `z`-perturbations. -/
theorem fig5Params_erratum_witness :
    (![0, 86 / 1000, 11 / 100] : Fin 3 → ℝ) ≠ ![0, 75 / 1000, 0] ∧
    IsEquilibrium fig5Params ![0, 86 / 1000, 11 / 100] ∧
    (threeVarJacobian fig5Params ![0, 86 / 1000, 11 / 100]).charpoly =
      (X - C (-3 / 100)) * (X - C (-602 / 10000)) * (X - C (-242 / 100000)) ∧
    (∀ r : ℝ,
      (threeVarJacobian fig5Params ![0, 86 / 1000, 11 / 100]).charpoly.IsRoot r → r < 0) ∧
    (∀ z ∈ Ioo (0 : ℝ) (11 / 100), 0 < threeVarField fig5Params ![0, 75 / 1000, z] 2) := by
  have hne : (![0, 86 / 1000, 11 / 100] : Fin 3 → ℝ) ≠ ![0, 75 / 1000, 0] := by
    intro h
    have h2 : (11 / 100 : ℝ) = 0 := by simpa using congrFun h 2
    norm_num at h2
  have hc : (threeVarJacobian fig5Params ![0, 86 / 1000, 11 / 100]).charpoly =
      (X - C (-3 / 100)) * (X - C (-602 / 10000)) * (X - C (-242 / 100000)) := by
    rw [charpoly_threeVarJacobian_x_zero fig5Params_β₃₂]
    simp only [fig5Params_α₁, fig5Params_α₂, fig5Params_y₀, fig5Params_z₀,
      fig5Params_β₁₂, fig5Params_β₁₃, fig5Params_β₂₃, fig5Params_γ₁, fig5Params_γ₂,
      fig5Params_γ₃]
    norm_num
  refine ⟨hne, fig5Params_equilibria.2.2.2.2, hc, ?_, ?_⟩
  · intro r hr
    rw [hc, isRoot_mul_three_linear_iff] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro z hz
    simp only [threeVarField_apply, threeVarRate_two, threeVarBracket_two,
      fig5Params_γ₃, fig5Params_z₀, fig5Params_α₂, fig5Params_β₃₁, fig5Params_β₃₂,
      Matrix.cons_val]
    have hfac :
        (2 / 10 : ℝ) * z *
          ((0 - z) * (z - 11 / 100) + 5 / 10 * 0 + 0 * (75 / 1000 - fig5Params.y₀)) =
        (2 / 10 : ℝ) * z ^ 2 * (11 / 100 - z) := by ring
    rw [hfac]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hz.1)) (sub_pos.mpr hz.2)

end ThreeVarStability

/-! ### 3. Itô Drift Erratum Witness for Equations (11) and (12)
(`Gumilev9.tex`, lines 280–282 and 323–332) -/

section ItoDriftErratum

/-- Drift written in `Gumilev9.tex`, equations (11) (, lines 280–282) and (12)
(, lines 323–332), placing `σ_i^2 / 2` inside the `γ_i` factor. -/
def printedItoDrift (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  threeVarRate p i * u i * (threeVarBracket p u i + (σ i) ^ 2 / 2)

/-- Definitional unfolding of `printedItoDrift`. -/
theorem printedItoDrift_def (p : ThreeVarParams) (σ u : Fin 3 → ℝ) :
    printedItoDrift p σ u =
      fun i ↦ threeVarRate p i * u i * (threeVarBracket p u i + (σ i) ^ 2 / 2) := by rfl

/-- Coordinatewise evaluation of `printedItoDrift`. -/
@[grind =]
theorem printedItoDrift_apply (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) :
    printedItoDrift p σ u i =
      threeVarRate p i * u i * (threeVarBracket p u i + (σ i) ^ 2 / 2) := by rfl

/-- Exact Itô drift obtained by applying Itô's formula to `X_i = exp V_i` in equation (10)
(, `Gumilev9.tex`, lines 264–269), keeping `σ_i^2 / 2` outside the `γ_i` factor. -/
def trueItoDrift (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  u i * (threeVarRate p i * threeVarBracket p u i + (σ i) ^ 2 / 2)

/-- Definitional unfolding of `trueItoDrift`. -/
theorem trueItoDrift_def (p : ThreeVarParams) (σ u : Fin 3 → ℝ) :
    trueItoDrift p σ u =
      fun i ↦ u i * (threeVarRate p i * threeVarBracket p u i + (σ i) ^ 2 / 2) := by rfl

/-- Coordinatewise evaluation of `trueItoDrift`. -/
@[grind =]
theorem trueItoDrift_apply (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) :
    trueItoDrift p σ u i =
      u i * (threeVarRate p i * threeVarBracket p u i + (σ i) ^ 2 / 2) := by rfl

/-- Exact algebraic discrepancy between the true Itô drift of `exp V_i` from equation (10) and the
drift printed in equations (11) and (12) (`Gumilev9.tex`,
lines 280–282, 323–332). -/
theorem trueItoDrift_sub_printedItoDrift (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) :
    trueItoDrift p σ u i - printedItoDrift p σ u i =
      (1 - threeVarRate p i) * u i * ((σ i) ^ 2 / 2) := by
  simp only [trueItoDrift_apply, printedItoDrift_apply]
  ring

/-- The true Itô drift and the printed drift in equations (11)–(12) strictly disagree in coordinate
`i` if and only if `threeVarRate p i ≠ 1`, `u i ≠ 0`, and `σ i ≠ 0`. -/
theorem trueItoDrift_ne_printedItoDrift_iff (p : ThreeVarParams) (σ u : Fin 3 → ℝ) (i : Fin 3) :
    trueItoDrift p σ u i ≠ printedItoDrift p σ u i ↔
      threeVarRate p i ≠ 1 ∧ u i ≠ 0 ∧ σ i ≠ 0 := by
  rw [← sub_ne_zero, trueItoDrift_sub_printedItoDrift]
  simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, not_or]
  constructor
  · rintro ⟨⟨h1, hu⟩, hσ, _⟩
    exact ⟨Ne.symm h1, hu, hσ⟩
  · rintro ⟨h1, hu, hσ⟩
    exact ⟨⟨Ne.symm h1, hu⟩, hσ, by norm_num⟩

/-- Instantiation on `fig4Params` (`γ₂ = 7/10 ≠ 1`, `γ₃ = 1/5 ≠ 1`): for any positive state
coordinate `u i > 0` and positive noise amplitude `σ i > 0` in coordinates `1` (`Y`) or `2` (`Z`),
the printed drift strictly underestimates the true Itô drift (`Gumilev9.tex`, lines 280–282,
323–332). -/
theorem fig4Params_itoDrift_discrepancy {σ u : Fin 3 → ℝ}
    (hu1 : 0 < u 1) (hσ1 : 0 < σ 1) (hu2 : 0 < u 2) (hσ2 : 0 < σ 2) :
    printedItoDrift fig4Params σ u 1 < trueItoDrift fig4Params σ u 1 ∧
    printedItoDrift fig4Params σ u 2 < trueItoDrift fig4Params σ u 2 := by
  constructor
  · rw [← sub_pos, trueItoDrift_sub_printedItoDrift, threeVarRate_one, fig4Params_γ₂]
    have h1 : (0 : ℝ) < 1 - 7 / 10 := by norm_num
    have h2 : (0 : ℝ) < (σ 1) ^ 2 / 2 := by positivity
    exact mul_pos (mul_pos h1 hu1) h2
  · rw [← sub_pos, trueItoDrift_sub_printedItoDrift, threeVarRate_two, fig4Params_γ₃]
    have h1 : (0 : ℝ) < 1 - 2 / 10 := by norm_num
    have h2 : (0 : ℝ) < (σ 2) ^ 2 / 2 := by positivity
    exact mul_pos (mul_pos h1 hu2) h2

/-- Concrete Figure 7 instantiation (`Gumilev9.tex`, lines 302–308) with `fig4Params`, initial
state `u₀ = (0.07, 0.053, 0.05)`, and Panel A (`σ = 0.05`) / Panel B (`σ = 0.1`) noise amplitudes:
the printed and true Itô drifts strictly disagree in both `Y` (coordinate `1`) and `Z`
(coordinate `2`). -/
theorem fig7_itoDrift_discrepancy :
    let u₀ : Fin 3 → ℝ := ![7 / 100, 53 / 1000, 5 / 100]
    let σA : Fin 3 → ℝ := ![5 / 100, 5 / 100, 5 / 100]
    let σB : Fin 3 → ℝ := ![1 / 10, 1 / 10, 1 / 10]
    printedItoDrift fig4Params σA u₀ 1 < trueItoDrift fig4Params σA u₀ 1 ∧
    printedItoDrift fig4Params σA u₀ 2 < trueItoDrift fig4Params σA u₀ 2 ∧
    printedItoDrift fig4Params σB u₀ 1 < trueItoDrift fig4Params σB u₀ 1 ∧
    printedItoDrift fig4Params σB u₀ 2 < trueItoDrift fig4Params σB u₀ 2 := by
  refine ⟨(fig4Params_itoDrift_discrepancy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1,
    (fig4Params_itoDrift_discrepancy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2,
    (fig4Params_itoDrift_discrepancy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1,
    (fig4Params_itoDrift_discrepancy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2⟩

end ItoDriftErratum

end Papers.arxiv_2201_12873

end
end
