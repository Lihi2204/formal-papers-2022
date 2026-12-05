module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ArnoldiProjection

import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Original Forsythe Conjecture and Optimum $s$-Gradient Method

Formalization of Section 2 of Vance Faber, Jörg Liesen, and Petr Tichý,
*On the Forsythe conjecture* (`arXiv:2209.14579v1`):

- Quadratic objective $f(x) = \frac{1}{2} x^T A x - x^T b$ (`\eqref{eqn:f}`), gradient
  $\nabla f(x) = A x - b$, residual $r = b - A x = -\nabla f(x)$, and the $A$-energy norm identity
  $\|x_* - z\|_A^2 = 2 f(z) + x_*^T A x_*$ for symmetric positive definite $A$ and $x_* = A^{-1} b$.
- Optimum $1$-gradient (`\eqref{eqn:CG1}`–`\eqref{eqn:CG2}`) and optimum $s$-gradient
  characterization (`\eqref{eqn:forsythe}`), identifying the $s$-step steepest descent iterate with
  `Matrix.cgIterate A b x₀ s`.
- The restarted conjugate gradient / optimum $s$-gradient iteration (`\eqref{eqn:yk}`–
  `\eqref{eqn:forsythe1}`), preservation of the non-degeneracy condition $d(A, r_k) \ge s + 1$ and
  unit residual normalization $\|y_k\| = 1$ for all $k \ge 0$, and the statement of
  `ForsytheConjecture`.
- The Section 2 initial-grade discrepancy (`erratum_grade_x0_insufficient`) and its resolution in
  the homogeneous case $b = 0$ (`krylovGrade_neg_apply_eq`).

## Main declarations

- `Papers.arxiv_2209_14579.quadraticObj`, `Papers.arxiv_2209_14579.quadraticGrad`,
  `Papers.arxiv_2209_14579.residualVec`,
  `Papers.arxiv_2209_14579.sq_energyNorm_sub_eq_two_mul_quadraticObj_add`,
  `Papers.arxiv_2209_14579.quadraticObj_ge_min`,
  `Papers.arxiv_2209_14579.quadraticObj_eq_min_iff`.
- `Papers.arxiv_2209_14579.cgIterate_sub_mem_span_singleton_one`,
  `Papers.arxiv_2209_14579.cgIterate_energy_orthog`,
  `Papers.arxiv_2209_14579.existsUnique_cgIterate_energy_orthog`,
  `Papers.arxiv_2209_14579.cgIterate_le_quadraticObj`,
  `Papers.arxiv_2209_14579.isLeast_quadraticObj_cgIterate`,
  `Papers.arxiv_2209_14579.existsUnique_cgIterate_min_quadraticObj`.
- `Papers.arxiv_2209_14579.restartedCGIter`, `Papers.arxiv_2209_14579.restartedCGRes`,
  `Papers.arxiv_2209_14579.restartedCGUnitRes`,
  `Papers.arxiv_2209_14579.le_krylovGrade_restartedCGRes`,
  `Papers.arxiv_2209_14579.restartedCGRes_ne_zero`,
  `Papers.arxiv_2209_14579.norm_restartedCGUnitRes_eq_one`,
  `Papers.arxiv_2209_14579.ForsytheConjecture`.
- `Papers.arxiv_2209_14579.krylovGrade_neg_apply_eq`,
  `Papers.arxiv_2209_14579.erratum_grade_x0_insufficient`.

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 2
  (, lines 76–153):
  - Equation `\eqref{eqn:f}`: `quadraticObj`, `quadraticGrad`, `residualVec`,
    `residualVec_eq_neg_quadraticGrad`, `sq_energyNorm_sub_eq_two_mul_quadraticObj_add`,
    `quadraticObj_ge_min`, `quadraticObj_eq_min_iff`.
  - Equations `\eqref{eqn:CG1}`, `\eqref{eqn:CG2}`, and `\eqref{eqn:forsythe}`:
    `cgIterate_sub_mem_span_singleton_one`, `quadraticGrad_add_smul_residualVec`,
    `cgIterate_energy_orthog`, `existsUnique_cgIterate_energy_orthog`,
    `cgIterate_le_quadraticObj`, `isLeast_quadraticObj_cgIterate`,
    `existsUnique_cgIterate_min_quadraticObj`.
  - Equations `\eqref{eqn:yk}`–`\eqref{eqn:forsythe1}`: `restartedCGIter`, `restartedCGRes`,
    `restartedCGUnitRes`, `restartedCGIter_succ_sub_mem_krylovSubspace`,
    `restartedCGRes_succ_orthog`, `restartedCGRes_succ_eq_aeval_residualPolySet`,
    `le_krylovGrade_restartedCGRes`, `restartedCGRes_ne_zero`, `norm_restartedCGUnitRes_eq_one`.
  - Forsythe conjecture (, p. 66, line 151): `ForsytheConjecture`,
    `forsytheConjecture_def`, `exists_unit_limits_of_forsytheConjecture`.

## Formalization Notes

- In `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 2
  (line 136), the non-degeneracy assumption for `\eqref{eqn:yk}`–`\eqref{eqn:forsythe1}` is
  stated as $d(A, x_0) \ge s + 1$ rather than $d(A, r_0) \ge s + 1$ with $r_0 = b - A x_0$.
  For $b \ne 0$, taking $x_0$ with $d(A, x_0) \ge s + 1$ and $b = A x_0$ gives $r_0 = 0$ so
  $y_0 = r_0 / \|r_0\|$ degenerates (`erratum_grade_x0_insufficient`). In Forsythe's homogeneous
  setting $b = 0$, $d(A, -A x_0) = d(A, x_0)$ holds for every positive definite matrix $A$
  (`krylovGrade_neg_apply_eq`).
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace MatrixOrder

section QuadraticObjective

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_inv_apply {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]

private lemma inv_toEuclideanLin_apply {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ I) : ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

/-- The quadratic objective function $f(x) = \frac{1}{2} x^T A x - x^T b$ (`\eqref{eqn:f}`). -/
noncomputable def quadraticObj (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪x, b⟫_ℝ

/-- Definitional expansion of `quadraticObj`. -/
theorem quadraticObj_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    quadraticObj A b x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪x, b⟫_ℝ := by rfl

/-- The Euclidean gradient $\nabla f(x) = A x - b$ of `quadraticObj A b`. -/
noncomputable def quadraticGrad (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  A.toEuclideanLin x - b

/-- Definitional expansion of `quadraticGrad`. -/
theorem quadraticGrad_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    quadraticGrad A b x = A.toEuclideanLin x - b := by rfl

/-- The linear system residual $r(x) = b - A x$ associated with $A x = b$. -/
noncomputable def residualVec (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  b - A.toEuclideanLin x

/-- Definitional expansion of `residualVec`. -/
theorem residualVec_def (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    residualVec A b x = b - A.toEuclideanLin x := by rfl

/-- The residual $r(x) = b - A x$ equals the negative gradient $-\nabla f(x)$. -/
theorem residualVec_eq_neg_quadraticGrad (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    residualVec A b x = -quadraticGrad A b x := by
  simp [residualVec_def, quadraticGrad_def]

/-- For symmetric positive definite $A$ and $x_* = A^{-1} b$, the squared $A$-energy error
satisfies $\|x_* - z\|_A^2 = 2 f(z) + x_*^T A x_*$. -/
theorem sq_energyNorm_sub_eq_two_mul_quadraticObj_add {A : Matrix I I ℝ} (hA : A.PosDef)
    (b z : EuclideanSpace ℝ I) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (x_star - z) ^ 2 =
      2 * quadraticObj A b z + ⟪x_star, A.toEuclideanLin x_star⟫_ℝ := by
  intro x_star
  have hAx : A.toEuclideanLin x_star = b := toEuclideanLin_inv_apply hA.isUnit b
  have hinner_nonneg : 0 ≤ ⟪x_star - z, A.toEuclideanLin (x_star - z)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hA.posSemidef.re_dotProduct_nonneg (x_star - z).ofLp
  have hsq : A.energyNorm (x_star - z) ^ 2 = ⟪x_star - z, A.toEuclideanLin (x_star - z)⟫_ℝ := by
    rw [energyNorm_def, RCLike.re_to_real, Real.sq_sqrt hinner_nonneg]
  have hsymm : ⟪x_star, A.toEuclideanLin z⟫_ℝ = ⟪z, b⟫_ℝ := by
    rw [← inner_toEuclideanLin_symm hA.isHermitian, hAx, real_inner_comm]
  have hright : ⟪z, A.toEuclideanLin x_star⟫_ℝ = ⟪z, b⟫_ℝ := by rw [hAx]
  rw [hsq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm, hright,
    quadraticObj_def]
  ring

/-- Value of `quadraticObj A b` at the unique linear system solution $x_* = A^{-1} b$. -/
theorem quadraticObj_apply_inv_eq {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    let x_star := A⁻¹.toEuclideanLin b
    quadraticObj A b x_star = -(1 / 2 : ℝ) * ⟪x_star, A.toEuclideanLin x_star⟫_ℝ := by
  intro x_star
  have h := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b x_star
  dsimp only at h
  rw [sub_self, energyNorm_zero_right, zero_pow two_ne_zero] at h
  linarith

/-- Global lower bound: $x_* = A^{-1} b$ minimizes `quadraticObj A b` over all $z$. -/
theorem quadraticObj_ge_min {A : Matrix I I ℝ} (hA : A.PosDef) (b z : EuclideanSpace ℝ I) :
    quadraticObj A b (A⁻¹.toEuclideanLin b) ≤ quadraticObj A b z := by
  have h1 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b z
  have h2 := quadraticObj_apply_inv_eq hA b
  dsimp only at h1 h2
  linarith [sq_nonneg (A.energyNorm (A⁻¹.toEuclideanLin b - z))]

/-- Uniqueness of the global minimizer of `quadraticObj A b` for positive definite $A$. -/
theorem quadraticObj_eq_min_iff {A : Matrix I I ℝ} (hA : A.PosDef) (b z : EuclideanSpace ℝ I) :
    quadraticObj A b z = quadraticObj A b (A⁻¹.toEuclideanLin b) ↔
      z = A⁻¹.toEuclideanLin b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b z
  have h2 := quadraticObj_apply_inv_eq hA b
  dsimp only at h1 h2
  have hsq0 : A.energyNorm (A⁻¹.toEuclideanLin b - z) ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp (sq_eq_zero_iff.mp hsq0))).symm

end QuadraticObjective

section OptimumSGradient

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Optimum 1-gradient subspace containment (`\eqref{eqn:CG1}`):
$x_1 - x_0 \in \mathrm{span}\{r_0\}$. -/
theorem cgIterate_sub_mem_span_singleton_one {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) : A.cgIterate b x₀ 1 - x₀ ∈ ℝ ∙ residualVec A b x₀ := by
  rw [← Module.End.krylovSubspace_one (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))]
  exact cgIterate_sub_mem_krylovSubspace hA b x₀ 1

/-- Gradient along the line of steepest descent $x_0 + \alpha r_0$. -/
theorem quadraticGrad_add_smul_residualVec (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (α : ℝ) :
    quadraticGrad A b (x₀ + α • residualVec A b x₀) =
      -residualVec A b x₀ + α • A.toEuclideanLin (residualVec A b x₀) := by
  simp only [quadraticGrad_def, residualVec_def, map_add, map_smul]; abel

/-- $A$-orthogonality condition (`\eqref{eqn:CG2}` for $s = 1$, `\eqref{eqn:forsythe}` for general
$s$): $x_* - x_1 \perp_A \mathcal{K}_s(A, r_0)$. -/
theorem cgIterate_energy_orthog {A : Matrix I I ℝ} (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I)
    (s : ℕ) {w : EuclideanSpace ℝ I}
    (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin (residualVec A b x₀) s) :
    ⟪A⁻¹.toEuclideanLin b - A.cgIterate b x₀ s, A.toEuclideanLin w⟫_ℝ = 0 := by
  rw [← inner_toEuclideanLin_symm hA.isHermitian, map_sub, toEuclideanLin_inv_apply hA.isUnit b]
  exact cgIterate_orthog hA b x₀ s hw

/-- Existence and uniqueness of the optimum $s$-gradient iterate characterized by
$x_1 - x_0 \in \mathcal{K}_s(A, r_0)$ and $x_* - x_1 \perp_A \mathcal{K}_s(A, r_0)$
(`\eqref{eqn:forsythe}`). -/
theorem existsUnique_cgIterate_energy_orthog {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    let r₀ := residualVec A b x₀
    let x_star := A⁻¹.toEuclideanLin b
    (∃! x₁ : EuclideanSpace ℝ I,
      x₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s ∧
        ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s,
          ⟪x_star - x₁, A.toEuclideanLin w⟫_ℝ = 0) ∧
      ∀ x₁ : EuclideanSpace ℝ I,
        x₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s →
        (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s,
          ⟪x_star - x₁, A.toEuclideanLin w⟫_ℝ = 0) →
        x₁ = A.cgIterate b x₀ s := by
  intro r₀ x_star
  have horth_iff : ∀ x₁ : EuclideanSpace ℝ I,
      (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s,
        ⟪x_star - x₁, A.toEuclideanLin w⟫_ℝ = 0) ↔
      (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s,
        ⟪b - A.toEuclideanLin x₁, w⟫_ℝ = 0) := fun x₁ ↦
    forall₂_congr fun w _ ↦ by
      rw [← inner_toEuclideanLin_symm hA.isHermitian, map_sub, toEuclideanLin_inv_apply hA.isUnit b]
  have huniq : ∀ x₁ : EuclideanSpace ℝ I,
      x₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s →
      (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s,
        ⟪x_star - x₁, A.toEuclideanLin w⟫_ℝ = 0) →
      x₁ = A.cgIterate b x₀ s := fun x₁ hx₁ horth ↦
    ((existsUnique_cgIterate_orthog hA b x₀ s).2 x₁ hx₁).2.mp ((horth_iff x₁).mp horth)
  exact ⟨⟨A.cgIterate b x₀ s,
      ⟨cgIterate_sub_mem_krylovSubspace hA b x₀ s, fun _ hw ↦ cgIterate_energy_orthog hA b x₀ s hw⟩,
      fun x₁ ⟨hx₁, horth⟩ ↦ huniq x₁ hx₁ horth⟩, huniq⟩

/-- Quadratic objective minimization over the $s$-dimensional plane of steepest descent
$x_0 + \mathcal{K}_s(A, r_0)$. -/
theorem cgIterate_le_quadraticObj {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s : ℕ) {z : EuclideanSpace ℝ I}
    (hz : z - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (residualVec A b x₀) s) :
    quadraticObj A b (A.cgIterate b x₀ s) ≤ quadraticObj A b z := by
  have hmin := ((existsUnique_cgIterate_orthog hA b x₀ s).2 (A.cgIterate b x₀ s)
    (cgIterate_sub_mem_krylovSubspace hA b x₀ s)).1.mpr
      (fun _ hw ↦ cgIterate_orthog hA b x₀ s hw) z hz
  have hsq : A.energyNorm (A.cgIterate b x₀ s - A⁻¹.toEuclideanLin b) ^ 2 ≤
      A.energyNorm (z - A⁻¹.toEuclideanLin b) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (A.energyNorm_nonneg _), abs_of_nonneg (A.energyNorm_nonneg _)]; exact hmin)
  rw [← energyNorm_neg A (A.cgIterate b x₀ s - A⁻¹.toEuclideanLin b), neg_sub,
    ← energyNorm_neg A (z - A⁻¹.toEuclideanLin b), neg_sub] at hsq
  have hid1 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b (A.cgIterate b x₀ s)
  have hid2 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b z
  dsimp only at hid1 hid2; linarith

/-- `IsLeast` attainment of the minimum of `quadraticObj A b` over $x_0 + \mathcal{K}_s(A, r_0)$. -/
theorem isLeast_quadraticObj_cgIterate {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    IsLeast ((fun z ↦ quadraticObj A b z) ''
      {z : EuclideanSpace ℝ I |
        z - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (residualVec A b x₀) s})
      (quadraticObj A b (A.cgIterate b x₀ s)) :=
  ⟨⟨A.cgIterate b x₀ s, cgIterate_sub_mem_krylovSubspace hA b x₀ s, rfl⟩, by
    rintro _ ⟨z, hz, rfl⟩; exact cgIterate_le_quadraticObj hA b x₀ s hz⟩

/-- Unique minimization of `quadraticObj A b` on $x_0 + \mathcal{K}_s(A, r_0)$ characterizes
`Matrix.cgIterate A b x₀ s`. -/
theorem existsUnique_cgIterate_min_quadraticObj {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    let r₀ := residualVec A b x₀
    ∃! x₁ : EuclideanSpace ℝ I,
      x₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s ∧
        ∀ z : EuclideanSpace ℝ I,
          z - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ s →
          quadraticObj A b x₁ ≤ quadraticObj A b z := by
  intro r₀
  refine ⟨A.cgIterate b x₀ s,
    ⟨cgIterate_sub_mem_krylovSubspace hA b x₀ s, fun _ hz ↦ cgIterate_le_quadraticObj hA b x₀ s hz⟩,
    ?_⟩
  rintro x₁ ⟨hx₁, hmin⟩
  have heq_val : quadraticObj A b x₁ = quadraticObj A b (A.cgIterate b x₀ s) :=
    le_antisymm (hmin _ (cgIterate_sub_mem_krylovSubspace hA b x₀ s))
      (cgIterate_le_quadraticObj hA b x₀ s hx₁)
  have hid1 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b x₁
  have hid2 := sq_energyNorm_sub_eq_two_mul_quadraticObj_add hA b (A.cgIterate b x₀ s)
  dsimp only at hid1 hid2
  have hsq_eq : A.energyNorm (x₁ - A⁻¹.toEuclideanLin b) =
      A.energyNorm (A.cgIterate b x₀ s - A⁻¹.toEuclideanLin b) := by
    rw [← energyNorm_neg A (x₁ - A⁻¹.toEuclideanLin b), neg_sub,
      ← energyNorm_neg A (A.cgIterate b x₀ s - A⁻¹.toEuclideanLin b), neg_sub]
    have hsq2 : A.energyNorm (A⁻¹.toEuclideanLin b - x₁) ^ 2 =
        A.energyNorm (A⁻¹.toEuclideanLin b - A.cgIterate b x₀ s) ^ 2 := by linarith
    exact (sq_eq_sq₀ (A.energyNorm_nonneg _) (A.energyNorm_nonneg _)).mp hsq2
  have hchar := (existsUnique_cgIterate_orthog hA b x₀ s).2 x₁ hx₁
  refine hchar.2.mp (hchar.1.mp fun y hy ↦ ?_)
  rw [hsq_eq]
  exact ((existsUnique_cgIterate_orthog hA b x₀ s).2 (A.cgIterate b x₀ s)
    (cgIterate_sub_mem_krylovSubspace hA b x₀ s)).1.mpr
      (fun _ hw ↦ cgIterate_orthog hA b x₀ s hw) y hy

end OptimumSGradient

section RestartedCG

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Iterates $x_k$ of the restarted CG / optimum $s$-gradient method (`\eqref{eqn:forsythe1}`). -/
noncomputable def restartedCGIter (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    ℕ → EuclideanSpace ℝ I
  | 0 => x₀
  | k + 1 => A.cgIterate b (restartedCGIter A b x₀ s k) s

/-- The `0`-th restarted CG iterate is the initial vector `x₀`. -/
@[simp] theorem restartedCGIter_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    restartedCGIter A b x₀ s 0 = x₀ := by rfl

/-- Step recurrence $x_{k+1} = \mathrm{cgIterate}(A, b, x_k, s)$ for `restartedCGIter`. -/
theorem restartedCGIter_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    restartedCGIter A b x₀ s (k + 1) = A.cgIterate b (restartedCGIter A b x₀ s k) s := by rfl

/-- Residual vectors $r_k = b - A x_k$ of the restarted CG iteration. -/
noncomputable def restartedCGRes (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    EuclideanSpace ℝ I :=
  b - A.toEuclideanLin (restartedCGIter A b x₀ s k)

/-- Definitional expansion of `restartedCGRes`. -/
theorem restartedCGRes_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    restartedCGRes A b x₀ s k = b - A.toEuclideanLin (restartedCGIter A b x₀ s k) := by rfl

/-- The initial residual $r_0$ equals $b - A x_0$. -/
@[simp] theorem restartedCGRes_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s : ℕ) :
    restartedCGRes A b x₀ s 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Normalized residual vectors $y_k = r_k / \|r_k\|$ (`\eqref{eqn:yk}`). -/
noncomputable def restartedCGUnitRes (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    EuclideanSpace ℝ I :=
  ‖restartedCGRes A b x₀ s k‖⁻¹ • restartedCGRes A b x₀ s k

/-- Definitional expansion of `restartedCGUnitRes`. -/
theorem restartedCGUnitRes_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    restartedCGUnitRes A b x₀ s k =
      ‖restartedCGRes A b x₀ s k‖⁻¹ • restartedCGRes A b x₀ s k := by rfl

/-- Subspace increment $x_{k+1} - x_k \in \mathcal{K}_s(A, r_k)$ (`\eqref{eqn:forsythe1}`). -/
theorem restartedCGIter_succ_sub_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    restartedCGIter A b x₀ s (k + 1) - restartedCGIter A b x₀ s k ∈
      Module.End.krylovSubspace A.toEuclideanLin (restartedCGRes A b x₀ s k) s :=
  cgIterate_sub_mem_krylovSubspace hA b (restartedCGIter A b x₀ s k) s

/-- Orthogonal residual relation $r_{k+1} \perp \mathcal{K}_s(A, r_k)$ (`\eqref{eqn:forsythe1}`). -/
theorem restartedCGRes_succ_orthog {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) {w : EuclideanSpace ℝ I}
    (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin (restartedCGRes A b x₀ s k) s) :
    ⟪restartedCGRes A b x₀ s (k + 1), w⟫_ℝ = 0 :=
  cgIterate_orthog hA b (restartedCGIter A b x₀ s k) s hw

/-- Residual polynomial representation $r_{k+1} = q(A) r_k$ for some
$q \in \mathcal{P}_s^{(1)}(\mathbb{R})$. -/
theorem restartedCGRes_succ_eq_aeval_residualPolySet {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (s k : ℕ) :
    ∃ q ∈ Polynomial.residualPolySet ℝ s,
      restartedCGRes A b x₀ s (k + 1) =
        (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q)
          (restartedCGRes A b x₀ s k) := by
  obtain ⟨p, hp, hpx⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
    (restartedCGIter_succ_sub_mem_krylovSubspace hA b x₀ s k)
  refine ⟨1 - X * p, Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨p, hp, rfl⟩, ?_⟩
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  have hexp : (aeval f (1 - X * p)) (restartedCGRes A b x₀ s k) =
      restartedCGRes A b x₀ s k - f ((aeval f p) (restartedCGRes A b x₀ s k)) := by
    rw [show aeval f (1 - X * p) = 1 - f * aeval f p by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
  change restartedCGRes A b x₀ s (k + 1) = (aeval f (1 - X * p)) (restartedCGRes A b x₀ s k)
  rw [hexp, hpx]
  simp only [restartedCGRes_def, f, map_sub]; abel

private lemma aeval_eigenvectorBasis {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) (i : I) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) (hA.eigenvectorBasis i) =
      p.eval (hA.eigenvalues i) • hA.eigenvectorBasis i := by
  have heig : (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    simpa [toEuclideanLin, toLpLin_apply] using hA.mulVec_eigenvectorBasis i
  have hpow : ∀ n : ℕ,
      ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ n) (hA.eigenvectorBasis i) =
        (hA.eigenvalues i) ^ n • hA.eigenvectorBasis i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_smul]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, hpow n, smul_smul]

private lemma repr_aeval_eigenvectorBasis {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) (v : EuclideanSpace ℝ I) (i : I) :
    hA.eigenvectorBasis.repr
        ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v) i =
      p.eval (hA.eigenvalues i) * hA.eigenvectorBasis.repr v i := by
  have hsymm : ∀ q : ℝ[X], ∀ u w : EuclideanSpace ℝ I,
      ⟪(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) u, w⟫_ℝ =
        ⟪u, (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w⟫_ℝ := fun q u w ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [map_add, inner_add_left, inner_add_right, h₁, h₂]
    | monomial n c =>
      have hpow_symm : ∀ m : ℕ, ∀ x y : EuclideanSpace ℝ I,
          ⟪((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) x, y⟫_ℝ =
            ⟪x, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) y⟫_ℝ := fun m ↦ by
        induction m with
        | zero => intro x y; simp
        | succ m ih =>
          intro x y
          rw [pow_succ', mul_apply_eq_comp, inner_toEuclideanLin_symm hA, ih]
          conv_rhs => rw [← pow_succ', pow_succ, mul_apply_eq_comp]
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
        LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [hpow_symm n]
  rw [OrthonormalBasis.repr_apply_apply, ← hsymm p, aeval_eigenvectorBasis hA p i,
    inner_smul_left, RCLike.conj_to_real, ← OrthonormalBasis.repr_apply_apply]

private lemma inner_eq_sum_repr_eigenvectorBasis {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, v⟫_ℝ = ∑ i : I, hA.eigenvectorBasis.repr u i * hA.eigenvectorBasis.repr v i := by
  rw [← hA.eigenvectorBasis.repr.inner_map_map u v, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  simp [dotProduct]

private lemma krylovGrade_eq_card_activeEigenvalues {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) :
    Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v =
      ((Finset.univ.filter fun i : I ↦ hA.eigenvectorBasis.repr v i ≠ 0).image
        hA.eigenvalues).card := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let Λ : Finset ℝ :=
    (Finset.univ.filter fun i : I ↦ hA.eigenvectorBasis.repr v i ≠ 0).image hA.eigenvalues
  refine le_antisymm ?_ ?_
  · let P : ℝ[X] := ∏ lam ∈ Λ, (X - C lam)
    have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = Λ.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hPv : (aeval f P) v = 0 := by
      apply hA.eigenvectorBasis.repr.injective; ext i
      rw [map_zero, PiLp.zero_apply, repr_aeval_eigenvectorBasis hA P v i]
      by_cases hi : hA.eigenvectorBasis.repr v i = 0
      · simp [hi]
      · have hmem : hA.eigenvalues i ∈ Λ :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
        have hP0 : P.eval (hA.eigenvalues i) = 0 := by
          rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hmem (by simp)
        simp [hP0]
    exact (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le f v Λ.card).mp
      ⟨P, hP_mon, hP_deg, hPv⟩
  · obtain ⟨p, hp_mon, hp_deg, hpv⟩ :=
      (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le f v (f.krylovGrade v)).mpr le_rfl
    have hsub : Λ ⊆ p.roots.toFinset := by
      intro lam hlam; rcases Finset.mem_image.mp hlam with ⟨i, hi, rfl⟩
      have hne : hA.eigenvectorBasis.repr v i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hrepr0 := congr_arg (fun w : EuclideanSpace ℝ I ↦ hA.eigenvectorBasis.repr w i) hpv
      rw [repr_aeval_eigenvectorBasis hA p v i, map_zero, PiLp.zero_apply] at hrepr0
      have heval0 : p.eval (hA.eigenvalues i) = 0 := (mul_eq_zero.mp hrepr0).resolve_right hne
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_mon.ne_zero).mpr heval0)
    calc Λ.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = f.krylovGrade v := hp_deg

private lemma le_krylovGrade_of_orthog_residualPolySet {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} {r : EuclideanSpace ℝ I}
    (hr : s + 1 ≤ Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) r)
    {q : ℝ[X]} (hq : q ∈ Polynomial.residualPolySet ℝ s)
    (horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r s,
      ⟪(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) r, w⟫_ℝ = 0) :
    s + 1 ≤ Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
      ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) r) := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let r' : EuclideanSpace ℝ I := (aeval f q) r
  have hr_f : s + 1 ≤ f.krylovGrade r := hr
  change s + 1 ≤ f.krylovGrade r'
  by_contra hlt
  have hle : f.krylovGrade r' ≤ s := by omega
  have hq0 : q.eval 0 = 1 := (Polynomial.mem_residualPolySet_iff.mp hq).2
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hr'_ne : r' ≠ 0 := by
    intro hr'0
    let p : ℝ[X] := q * C q.leadingCoeff⁻¹
    have hp_mon : p.Monic := Polynomial.monic_mul_leadingCoeff_inv hq_ne
    have hp_deg : p.natDegree = q.natDegree := Polynomial.natDegree_mul_leadingCoeff_inv q hq_ne
    have hp_le : p.natDegree ≤ s := hp_deg ▸
      Polynomial.natDegree_le_of_degree_le
        (Polynomial.mem_degreeLE.mp (Polynomial.mem_residualPolySet_iff.mp hq).1)
    have hpr : (aeval f p) r = 0 := by
      change (aeval f (q * C q.leadingCoeff⁻¹)) r = 0
      rw [map_mul, mul_apply_eq_comp, aeval_C, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, map_smul]
      change q.leadingCoeff⁻¹ • r' = 0; rw [hr'0, smul_zero]
    have hgr_le : f.krylovGrade r ≤ p.natDegree :=
      (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le f r p.natDegree).mp
        ⟨p, hp_mon, rfl, hpr⟩
    omega
  have hrepr_ne : ∃ i₀ : I, hA.eigenvectorBasis.repr r' i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hr'_ne; apply hA.eigenvectorBasis.repr.injective; ext i; simpa using hall i
  rcases hrepr_ne with ⟨i₀, hi₀⟩
  let Λ' : Finset ℝ :=
    (Finset.univ.filter fun i : I ↦ hA.eigenvectorBasis.repr r' i ≠ 0).image hA.eigenvalues
  let ν₀ : ℝ := hA.eigenvalues i₀
  have hν₀_mem : ν₀ ∈ Λ' :=
    Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩, rfl⟩
  let H : Finset ℝ := Λ'.erase ν₀
  have hH_lt : H.card < s := by
    have hΛ'_card : Λ'.card ≤ s := (krylovGrade_eq_card_activeEigenvalues hA r').symm.trans_le hle
    have hcard : H.card + 1 = Λ'.card := Finset.card_erase_add_one hν₀_mem
    omega
  let g : ℝ[X] := ∏ lam ∈ H, (X - C lam)
  have hg_deg : g.natDegree = H.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hg_mem : g ∈ Polynomial.degreeLT ℝ s :=
    Polynomial.mem_degreeLT.mpr ((Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr (hg_deg ▸ hH_lt)))
  have hinner0 : ⟪r', (aeval f g) r⟫_ℝ = 0 :=
    horth _ (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨g, hg_mem, rfl⟩)
  have hsum_eq : ⟪r', (aeval f g) r⟫_ℝ =
      ∑ i : I, hA.eigenvectorBasis.repr r' i *
        (g.eval (hA.eigenvalues i) * hA.eigenvectorBasis.repr r i) := by
    rw [inner_eq_sum_repr_eigenvectorBasis hA]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_aeval_eigenvectorBasis hA g r i]
  have hsum_filter :
      ∑ i : I, hA.eigenvectorBasis.repr r' i *
        (g.eval (hA.eigenvalues i) * hA.eigenvectorBasis.repr r i) =
      ∑ i ∈ Finset.univ.filter (fun i : I ↦ hA.eigenvalues i = ν₀),
        hA.eigenvectorBasis.repr r' i *
          (g.eval (hA.eigenvalues i) * hA.eigenvectorBasis.repr r i) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not ↦ ?_
    have hne_ν₀ : hA.eigenvalues i ≠ ν₀ := by simpa using hi_not
    by_cases hri' : hA.eigenvectorBasis.repr r' i = 0
    · simp [hri']
    · have hmem_H : hA.eigenvalues i ∈ H := Finset.mem_erase.mpr ⟨hne_ν₀,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri'⟩, rfl⟩⟩
      have hg0 : g.eval (hA.eigenvalues i) = 0 := by
        rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hmem_H (by simp)
      simp [hg0]
  have hterm_eq : ∀ i ∈ Finset.univ.filter (fun i : I ↦ hA.eigenvalues i = ν₀),
      hA.eigenvectorBasis.repr r' i *
        (g.eval (hA.eigenvalues i) * hA.eigenvectorBasis.repr r i) =
      (q.eval ν₀ * g.eval ν₀) * (hA.eigenvectorBasis.repr r i) ^ 2 := fun i hi ↦ by
    have hμi : hA.eigenvalues i = ν₀ := (Finset.mem_filter.mp hi).2
    rw [repr_aeval_eigenvectorBasis hA q r i, hμi]; ring
  have hprod_eq : ⟪r', (aeval f g) r⟫_ℝ =
      (q.eval ν₀ * g.eval ν₀) *
        ∑ i ∈ Finset.univ.filter (fun i : I ↦ hA.eigenvalues i = ν₀),
          (hA.eigenvectorBasis.repr r i) ^ 2 := by
    rw [hsum_eq, hsum_filter, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  have hi₀' : hA.eigenvectorBasis.repr r' i₀ = q.eval ν₀ * hA.eigenvectorBasis.repr r i₀ :=
    repr_aeval_eigenvectorBasis hA q r i₀
  have hqν₀_ne : q.eval ν₀ ≠ 0 := fun hq0' ↦ hi₀ (by rw [hq0', zero_mul] at hi₀'; exact hi₀')
  have hgν₀_ne : g.eval ν₀ ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro lam hlam; simp [sub_ne_zero.mpr (Finset.mem_erase.mp hlam).1.symm]
  have hri₀_ne : hA.eigenvectorBasis.repr r i₀ ≠ 0 :=
    fun hr0' ↦ hi₀ (by rw [hr0', mul_zero] at hi₀'; exact hi₀')
  have hsum_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : I ↦ hA.eigenvalues i = ν₀),
      (hA.eigenvectorBasis.repr r i) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩, sq_pos_of_ne_zero hri₀_ne⟩
  rw [hinner0] at hprod_eq
  rcases mul_eq_zero.mp hprod_eq.symm with hfac | hsum0
  · rcases mul_eq_zero.mp hfac with hq0' | hg0'
    · exact hqν₀_ne hq0'
    · exact hgν₀_ne hg0'
  · linarith

/-- Persistence of the Krylov grade lower bound $d(A, r_k) \ge s + 1$ across all restarted CG
steps when $A > 0$, $1 \le s$, and $d(A, r_0) \ge s + 1$. -/
theorem le_krylovGrade_restartedCGRes {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {s : ℕ} (hs : 1 ≤ s)
    (hr₀ : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀)) :
    ∀ k : ℕ, s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (restartedCGRes A b x₀ s k)
  | 0 => by simpa [restartedCGRes_zero] using hr₀
  | k + 1 => by
    obtain ⟨q, hq, hrk1⟩ := restartedCGRes_succ_eq_aeval_residualPolySet hA b x₀ s k
    rw [hrk1]
    refine le_krylovGrade_of_orthog_residualPolySet hA.isHermitian
      (le_krylovGrade_restartedCGRes hA b x₀ hs hr₀ k) hq fun w hw ↦ ?_
    rw [← hrk1]; exact restartedCGRes_succ_orthog hA b x₀ s k hw

/-- Non-vanishing of all restarted CG residuals $r_k \ne 0$ when $A > 0$, $1 \le s$, and
$d(A, r_0) \ge s + 1$. -/
theorem restartedCGRes_ne_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {s : ℕ} (hs : 1 ≤ s)
    (hr₀ : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀))
    (k : ℕ) : restartedCGRes A b x₀ s k ≠ 0 :=
  (Module.End.krylovGrade_pos_iff _ _).mp
    (Nat.lt_of_lt_of_le (Nat.succ_pos s) (le_krylovGrade_restartedCGRes hA b x₀ hs hr₀ k))

/-- Unit Euclidean norm $\|y_k\| = 1$ of every normalized residual (`\eqref{eqn:yk}`) under
$A > 0$, $1 \le s$, and $d(A, r_0) \ge s + 1$. -/
theorem norm_restartedCGUnitRes_eq_one {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {s : ℕ} (hs : 1 ≤ s)
    (hr₀ : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀))
    (k : ℕ) : ‖restartedCGUnitRes A b x₀ s k‖ = 1 := by
  rw [restartedCGUnitRes_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (restartedCGRes_ne_zero hA b x₀ hs hr₀ k))]

end RestartedCG

section ForsytheConjecture

universe u

/-- **The Forsythe conjecture** (, p. 66, line 151): for every symmetric
positive definite matrix $A$, restart length $2 \le s < d(A)$, and initial vector $x_0$ with
$d(A, r_0) \ge s + 1$, both the even subsequence $\{y_{2k}\}$ and the odd subsequence $\{y_{2k+1}\}$
of normalized restarted CG residuals converge to single limit vectors. -/
def ForsytheConjecture : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ),
    A.PosDef →
    ∀ (b x₀ : EuclideanSpace ℝ I) (s : ℕ),
      2 ≤ s →
      s < (minpoly ℝ A).natDegree →
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀) →
      (∃ yEven : EuclideanSpace ℝ I,
          Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k))
            Filter.atTop (nhds yEven)) ∧
        (∃ yOdd : EuclideanSpace ℝ I,
          Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k + 1))
            Filter.atTop (nhds yOdd))

/-- Definitional expansion of `ForsytheConjecture`. -/
theorem forsytheConjecture_def :
    ForsytheConjecture.{u} ↔
      ∀ {I : Type u} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ),
        A.PosDef → ∀ (b x₀ : EuclideanSpace ℝ I) (s : ℕ), 2 ≤ s → s < (minpoly ℝ A).natDegree →
        s + 1 ≤ Module.End.krylovGrade
          (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀) →
        (∃ yEven : EuclideanSpace ℝ I,
          Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k))
            Filter.atTop (nhds yEven)) ∧
        (∃ yOdd : EuclideanSpace ℝ I,
          Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k + 1))
            Filter.atTop (nhds yOdd)) := by rfl

/-- Under `ForsytheConjecture`, the even and odd subsequences of normalized restarted CG
residuals converge to unit vectors `yEven` and `yOdd` (`‖yEven‖ = 1` and `‖yOdd‖ = 1`). -/
theorem exists_unit_limits_of_forsytheConjecture (hFC : ForsytheConjecture.{u})
    {I : Type u} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {s : ℕ} (hs : 2 ≤ s) (hdeg : s < (minpoly ℝ A).natDegree)
    (hr₀ : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (b - A.toEuclideanLin x₀)) :
    ∃ yEven yOdd : EuclideanSpace ℝ I,
      Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k))
        Filter.atTop (nhds yEven) ∧
      Filter.Tendsto (fun k ↦ restartedCGUnitRes A b x₀ s (2 * k + 1))
        Filter.atTop (nhds yOdd) ∧
      ‖yEven‖ = 1 ∧ ‖yOdd‖ = 1 := by
  obtain ⟨⟨yEven, hEven⟩, ⟨yOdd, hOdd⟩⟩ := hFC A hA b x₀ s hs hdeg hr₀
  have hs1 : 1 ≤ s := by omega
  have h1 : Filter.Tendsto (fun k ↦ ‖restartedCGUnitRes A b x₀ s (2 * k)‖)
      Filter.atTop (nhds ‖yEven‖) := hEven.norm
  have h2 : Filter.Tendsto (fun k ↦ ‖restartedCGUnitRes A b x₀ s (2 * k + 1)‖)
      Filter.atTop (nhds ‖yOdd‖) := hOdd.norm
  simp only [norm_restartedCGUnitRes_eq_one hA b x₀ hs1 hr₀] at h1 h2
  exact ⟨yEven, yOdd, hEven, hOdd,
    tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds⟩

end ForsytheConjecture

section InitialGradeErratum

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma krylovSubmodule_smul_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (f : Module.End K V) {c : K} (hc : c ≠ 0) (v : V) :
    f.krylovSubmodule (c • v) = f.krylovSubmodule v := by
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
    rintro _ ⟨n, rfl⟩; dsimp only; rw [map_smul]
    exact Submodule.smul_mem _ c (f.pow_apply_mem_krylovSubmodule v n)
  · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
    rintro _ ⟨n, rfl⟩; dsimp only
    have heq : (f ^ n) v = c⁻¹ • (f ^ n) (c • v) := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq]; exact Submodule.smul_mem _ c⁻¹ (f.pow_apply_mem_krylovSubmodule (c • v) n)

/-- Equivalence of $d(A, r_0) = d(A, x_0)$ in Forsythe's homogeneous case $b = 0$ for symmetric
positive definite $A$: $r_0 = 0 - A x_0 = -A x_0$ has the same Krylov grade as $x_0$. -/
theorem krylovGrade_neg_apply_eq {A : Matrix I I ℝ} (hA : A.PosDef) (x₀ : EuclideanSpace ℝ I) :
    Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (0 - A.toEuclideanLin x₀) =
      Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) x₀ := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] EuclideanSpace ℝ I :=
    LinearEquiv.ofLinearMap f A⁻¹.toEuclideanLin
      (LinearMap.ext fun v ↦ toEuclideanLin_inv_apply hA.isUnit v)
      (LinearMap.ext fun v ↦ inv_toEuclideanLin_apply hA.isUnit v)
  have hconj : e.conj f = f := by
    ext v i
    exact congr_arg (fun w : EuclideanSpace ℝ I ↦ w.ofLp i)
      (congr_arg f (toEuclideanLin_inv_apply hA.isUnit v))
  have hneg : 0 - f x₀ = (-1 : ℝ) • f x₀ := by simp
  change f.krylovGrade (0 - f x₀) = f.krylovGrade x₀
  rw [hneg, Module.End.krylovGrade_def, krylovSubmodule_smul_of_ne_zero f (by norm_num),
    ← Module.End.krylovGrade_def]
  have he : e x₀ = f x₀ := rfl
  conv_lhs => rw [← he, ← hconj]
  exact Module.End.krylovGrade_conj e f x₀

/-- Section 2 initial-grade discrepancy witness (`arXiv:2209.14579v1`, line 136): taking
$A = \mathrm{diag}(1, 2, 3)$, $s = 1$, $x_0 = (1, 1, 1)^T$, and $b = A x_0$ satisfies $A > 0$,
$1 \le s < d(A)$, and $d(A, x_0) \ge s + 1$, yet $r_0 = b - A x_0 = 0$. -/
theorem erratum_grade_x0_insufficient :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ)
    let s : ℕ := 1
    let x₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 1]
    let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin x₀
    A.PosDef ∧ 1 ≤ s ∧ s < (minpoly ℝ A).natDegree ∧
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) x₀ ∧
      b - A.toEuclideanLin x₀ = 0 ∧ restartedCGRes A b x₀ s 0 = 0 := by
  intro A s x₀ b
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAx₀ : A.toEuclideanLin x₀ = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 2, 3] := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective; ext i
    fin_cases i <;> simp [A, x₀, toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hgrade_ge : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) x₀ := by
    by_contra hlt
    have hle1 : Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) x₀ ≤ 1 := by omega
    obtain ⟨p, hp_mon, hp_deg, hpx₀⟩ :=
      (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) x₀ 1).mpr hle1
    have hp_eq : p = X + C (p.coeff 0) := by
      ext n; rcases n with _ | _ | n
      · simp
      · have hlc : p.coeff 1 = 1 := hp_deg ▸ hp_mon.leadingCoeff
        simp [hlc]
      · have hgt : p.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    have hlin : A.toEuclideanLin x₀ + p.coeff 0 • x₀ = 0 := by
      have h0 := hpx₀
      rw [hp_eq, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h0
      simpa using h0
    have hcoord0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 3) ℝ) hlin) 0
    have hcoord1 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 3) ℝ) hlin) 1
    rw [hAx₀] at hcoord0 hcoord1; simp [x₀] at hcoord0 hcoord1; linarith
  have hlin_eq : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A =
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) := by
    ext x i
    simp [Matrix.toLinAlgEquiv_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      mulVec, dotProduct, Pi.single_apply]
  have hminpoly_eq : minpoly ℝ (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) =
      minpoly ℝ A := by
    rw [← hlin_eq]
    exact minpoly.algEquiv_eq (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) A
  have hdeg_gt : s < (minpoly ℝ A).natDegree := by
    have hle_min : Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 3))) x₀ ≤
        (minpoly ℝ A).natDegree := by
      rw [← hminpoly_eq]; exact Module.End.krylovGrade_le_natDegree_minpoly _ _
    omega
  refine ⟨hA, le_rfl, hdeg_gt, hgrade_ge, sub_self _, ?_⟩
  simp [restartedCGRes_zero, b]

end InitialGradeErratum

end Papers.arxiv_2209_14579
