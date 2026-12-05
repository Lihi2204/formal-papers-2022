/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03728.Algorithm
public import Papers.arxiv_2206_03728.Eigenmatrix
public import Papers.arxiv_2206_03728.Transform

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Exact Closed-Form QDE Solution and Null Hypersurface Invariance

Formalization of Section 3, Step 4 (`\eqref{eq:sol}`) and the null-hypersurface invariance and
analytic solvability results (`\eqref{eq:sol0}`) of Ádám Bácsi and Albert Tihamér Kocsis,
*Exactly solvable quadratic differential equation systems through generalized inversion*
(`arXiv:2206.03728v1`), providing the explicit closed-form QDE solution on and off the null quadric
$\{x \mid x^T B x = 0\}$, direct ODE verification without generalized inversion on the null
hypersurface, interval and forward uniqueness, and null-hypersurface invariance via the scalar
integrating-factor theorem.

## Main declarations

- **Exact QDE solution formulas (`\eqref{eq:sol}`, `\eqref{eq:sol0}`)**:
  - `Papers.arxiv_2206_03728.qdeNum`, `Papers.arxiv_2206_03728.qdeDenom`,
    `Papers.arxiv_2206_03728.qdeSol`, `Papers.arxiv_2206_03728.qdeDenomNull`,
    `Papers.arxiv_2206_03728.qdeSolNull`: the exact numerator, denominator, and ratio formulas for
    general initial data `x₀` and the simplified null-hypersurface formula when
    `quadForm B x₀ = 0`, together with `_def`, `_zero`, `_apply`, continuity, and
    nonvanishing-near-zero APIs.
- **Matrix-exponential conjugation and direct ODE verification**:
  - `Papers.arxiv_2206_03728.exp_transpose_mul_mul_exp_eq`,
    `Papers.arxiv_2206_03728.quadForm_exp_smul_mulVec`,
    `Papers.arxiv_2206_03728.quadForm_qdeNum`, `Papers.arxiv_2206_03728.quadForm_qdeSol`,
    `Papers.arxiv_2206_03728.qdeDenom_ne_zero_iff_ldeSol_mem_nonNullQuadric`,
    `Papers.arxiv_2206_03728.qdeSol_eq_bTransform_ldeSol`: conjugation identity
    $(e^{t M})^T B e^{t M} = e^{-\lambda t} B$, quadratic form identities along `qdeNum` and
    `qdeSol`, and equivalence with `bTransform B (ldeSol M w (bTransform B x₀) t)` on
    `nonNullQuadric B`.
  - `Papers.arxiv_2206_03728.hasDerivAt_qdeNum`, `Papers.arxiv_2206_03728.hasDerivAt_qdeDenom`,
    `Papers.arxiv_2206_03728.hasDerivAt_qdeDenomNull`,
    `Papers.arxiv_2206_03728.hasDerivAt_qdeSol`,
    `Papers.arxiv_2206_03728.hasDerivAt_qdeSol_of_isBTransformLinearizable`,
    `Papers.arxiv_2206_03728.hasDerivAt_qdeSolNull`,
    `Papers.arxiv_2206_03728.hasDerivAt_qdeSolNull_of_isBTransformLinearizable`: direct
    verification that `qdeSol` and `qdeSolNull` solve the QDE `x' = qdeField A v x` everywhere
    their denominators are nonzero, uniformly for both `x₀ ∈ nonNullQuadric B` and
    `quadForm B x₀ = 0`.
- **Uniqueness and null-hypersurface invariance**:
  - `Papers.arxiv_2206_03728.eqOn_qdeSol_of_hasDerivAt`,
    `Papers.arxiv_2206_03728.eqOn_qdeSolNull_of_hasDerivAt`,
    `Papers.arxiv_2206_03728.eqOn_Ici_qdeSol_of_hasDerivAt`,
    `Papers.arxiv_2206_03728.eqOn_Ici_qdeSolNull_of_hasDerivAt`: uniqueness of QDE solutions on
    open intervals containing `0` and forward uniqueness on `[0, ∞)`.
  - `Papers.arxiv_2206_03728.hasDerivWithinAt_quadForm_of_qde`,
    `Papers.arxiv_2206_03728.quadForm_eq_exp_integral_of_qde`,
    `Papers.arxiv_2206_03728.quadForm_eq_zero_of_qde_on_null`,
    `Papers.arxiv_2206_03728.mem_nonNullQuadric_of_qde`,
    `Papers.arxiv_2206_03728.qdeSolNull_of_mulVec_eq_zero`: dynamics
    `b' = (lam - 2 * (w ⬝ᵥ B *ᵥ x)) * b` of `b(t) = quadForm B (x t)` along any QDE trajectory,
    explicit integrating-factor formula, invariance of `{x | quadForm B x = 0}` and
    `nonNullQuadric B`, and global exponential solution formula inside the nullspace `B *ᵥ x₀ = 0`.
- **Two-dimensional Section 4 witnesses**:
  - `Papers.arxiv_2206_03728.ex2d_qdeSol_offNull_witness`,
    `Papers.arxiv_2206_03728.ex2d_qdeSolNull_onNull_witness`: explicit off-null (`x₀ = ![1, 0]`)
    and on-null (`x₀ = ![2, 2]`, outside `ker B`) solution and invariance witnesses for the
    two-dimensional QDE.

## Source correspondence

Corresponds to Section 3, Step 4 and the subsequent null-hypersurface discussion (lines 243–267)
of `quadratic.tex`:
- `\eqref{eq:sol}` (lines 248–252): `Papers.arxiv_2206_03728.qdeNum`,
  `Papers.arxiv_2206_03728.qdeDenom`, `Papers.arxiv_2206_03728.qdeSol`,
  `Papers.arxiv_2206_03728.qdeSol_eq_bTransform_ldeSol`,
  `Papers.arxiv_2206_03728.hasDerivAt_qdeSol`.
- Null hypersurface invariance and `ker B` remark (lines 255–258):
  `Papers.arxiv_2206_03728.hasDerivWithinAt_quadForm_of_qde`,
  `Papers.arxiv_2206_03728.quadForm_eq_exp_integral_of_qde`,
  `Papers.arxiv_2206_03728.quadForm_eq_zero_of_qde_on_null`,
  `Papers.arxiv_2206_03728.mem_nonNullQuadric_of_qde`,
  `Papers.arxiv_2206_03728.qdeSolNull_of_mulVec_eq_zero`.
- `\eqref{eq:sol0}` and direct substitution proof (lines 259–266):
  `Papers.arxiv_2206_03728.qdeDenomNull`, `Papers.arxiv_2206_03728.qdeSolNull`,
  `Papers.arxiv_2206_03728.qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero`,
  `Papers.arxiv_2206_03728.qdeSol_eq_qdeSolNull_of_quadForm_eq_zero`,
  `Papers.arxiv_2206_03728.hasDerivAt_qdeSolNull`,
  `Papers.arxiv_2206_03728.eqOn_qdeSolNull_of_hasDerivAt`.
- Section 4 benchmarks (lines 273–418):
  `Papers.arxiv_2206_03728.ex2d_qdeSol_offNull_witness`,
  `Papers.arxiv_2206_03728.ex2d_qdeSolNull_onNull_witness`.
-/

public section

namespace Papers.arxiv_2206_03728

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Exact QDE Solution Formulas and Basic API -/

section ExactDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact numerator `NormedSpace.exp (t • M) *ᵥ x₀ + quadForm B x₀ • particularSol M w t`
appearing in the closed-form QDE solution `\eqref{eq:sol}`. -/
@[expose] noncomputable def qdeNum (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • M) *ᵥ x₀ + quadForm B x₀ • particularSol M w t

/-- Definitional unfolding of `qdeNum`. -/
theorem qdeNum_def (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) (t : ℝ) :
    qdeNum B M w x₀ t =
      NormedSpace.exp (t • M) *ᵥ x₀ + quadForm B x₀ • particularSol M w t :=
  rfl

@[simp, grind =]
theorem qdeNum_zero (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) : qdeNum B M w x₀ 0 = x₀ := by
  simp only [qdeNum_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, particularSol_zero,
    smul_zero, add_zero]

/-- Coordinatewise formula for `qdeNum`. -/
theorem qdeNum_apply (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    qdeNum B M w x₀ t i =
      (NormedSpace.exp (t • M) *ᵥ x₀) i + quadForm B x₀ * particularSol M w t i :=
  rfl

/-- Exact denominator `Real.exp (-lam * t) + 2 * (particularSol M w t ⬝ᵥ B *ᵥ (exp (t • M) *ᵥ x₀))
+ quadForm B x₀ * quadForm B (particularSol M w t)` appearing in `\eqref{eq:sol}`. -/
@[expose] noncomputable def qdeDenom (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ)
    (t : ℝ) : ℝ :=
  Real.exp (-lam * t) +
    2 * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) +
    quadForm B x₀ * quadForm B (particularSol M w t)

/-- Definitional unfolding of `qdeDenom`. -/
theorem qdeDenom_def (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    qdeDenom B M w lam x₀ t =
      Real.exp (-lam * t) +
        2 * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) +
        quadForm B x₀ * quadForm B (particularSol M w t) :=
  rfl

@[simp, grind =]
theorem qdeDenom_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    qdeDenom B M w lam x₀ 0 = 1 := by
  simp only [qdeDenom_def, mul_zero, Real.exp_zero, particularSol_zero, zero_dotProduct,
    quadForm_zero_vec, add_zero]

/-- Closed-form QDE solution `(qdeDenom B M w lam x₀ t)⁻¹ • qdeNum B M w x₀ t`
corresponding to `\eqref{eq:sol}`. -/
@[expose] noncomputable def qdeSol (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ)
    (t : ℝ) : ι → ℝ :=
  (qdeDenom B M w lam x₀ t)⁻¹ • qdeNum B M w x₀ t

/-- Definitional unfolding of `qdeSol`. -/
theorem qdeSol_def (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    qdeSol B M w lam x₀ t = (qdeDenom B M w lam x₀ t)⁻¹ • qdeNum B M w x₀ t :=
  rfl

@[simp, grind =]
theorem qdeSol_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    qdeSol B M w lam x₀ 0 = x₀ := by
  simp only [qdeSol_def, qdeDenom_zero, inv_one, qdeNum_zero, one_smul]

/-- Coordinatewise formula for `qdeSol`. -/
theorem qdeSol_apply (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    qdeSol B M w lam x₀ t i = (qdeDenom B M w lam x₀ t)⁻¹ * qdeNum B M w x₀ t i :=
  rfl

/-- Simplified denominator
`Real.exp (-lam * t) + 2 * (particularSol M w t ⬝ᵥ B *ᵥ (exp (t • M) *ᵥ x₀))`
for initial conditions on the null hypersurface `{x | quadForm B x = 0}` (`\eqref{eq:sol0}`). -/
@[expose] noncomputable def qdeDenomNull (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ)
    (t : ℝ) : ℝ :=
  Real.exp (-lam * t) + 2 * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀))

/-- Definitional unfolding of `qdeDenomNull`. -/
theorem qdeDenomNull_def (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    qdeDenomNull B M w lam x₀ t =
      Real.exp (-lam * t) +
        2 * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) :=
  rfl

@[simp, grind =]
theorem qdeDenomNull_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    qdeDenomNull B M w lam x₀ 0 = 1 := by
  simp only [qdeDenomNull_def, mul_zero, Real.exp_zero, particularSol_zero, zero_dotProduct,
    add_zero]

/-- Simplified closed-form QDE solution `(qdeDenomNull B M w lam x₀ t)⁻¹ • (exp (t • M) *ᵥ x₀)`
for initial conditions on `{x | quadForm B x = 0}` (`\eqref{eq:sol0}`). -/
@[expose] noncomputable def qdeSolNull (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ)
    (t : ℝ) : ι → ℝ :=
  (qdeDenomNull B M w lam x₀ t)⁻¹ • (NormedSpace.exp (t • M) *ᵥ x₀)

/-- Definitional unfolding of `qdeSolNull`. -/
theorem qdeSolNull_def (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    qdeSolNull B M w lam x₀ t =
      (qdeDenomNull B M w lam x₀ t)⁻¹ • (NormedSpace.exp (t • M) *ᵥ x₀) :=
  rfl

@[simp, grind =]
theorem qdeSolNull_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    qdeSolNull B M w lam x₀ 0 = x₀ := by
  simp only [qdeSolNull_def, qdeDenomNull_zero, inv_one, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mulVec, one_smul]

/-- Coordinatewise formula for `qdeSolNull`. -/
theorem qdeSolNull_apply (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) (t : ℝ)
    (i : ι) :
    qdeSolNull B M w lam x₀ t i =
      (qdeDenomNull B M w lam x₀ t)⁻¹ * (NormedSpace.exp (t • M) *ᵥ x₀) i :=
  rfl

/-- When `quadForm B x₀ = 0`, `qdeNum B M w x₀ t` reduces to `NormedSpace.exp (t • M) *ᵥ x₀`. -/
theorem qdeNum_eq_of_quadForm_eq_zero {B : Matrix ι ι ℝ} (M : Matrix ι ι ℝ) (w : ι → ℝ)
    {x₀ : ι → ℝ} (hx₀ : quadForm B x₀ = 0) (t : ℝ) :
    qdeNum B M w x₀ t = NormedSpace.exp (t • M) *ᵥ x₀ := by
  simp only [qdeNum_def, hx₀, zero_smul, add_zero]

/-- When `quadForm B x₀ = 0`, `qdeDenom` coincides with `qdeDenomNull`. -/
theorem qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero {B : Matrix ι ι ℝ} (M : Matrix ι ι ℝ)
    (w : ι → ℝ) (lam : ℝ) {x₀ : ι → ℝ} (hx₀ : quadForm B x₀ = 0) (t : ℝ) :
    qdeDenom B M w lam x₀ t = qdeDenomNull B M w lam x₀ t := by
  simp only [qdeDenom_def, qdeDenomNull_def, hx₀, zero_mul, add_zero]

/-- When `quadForm B x₀ = 0`, `qdeSol` coincides with `qdeSolNull`. -/
theorem qdeSol_eq_qdeSolNull_of_quadForm_eq_zero {B : Matrix ι ι ℝ} (M : Matrix ι ι ℝ)
    (w : ι → ℝ) (lam : ℝ) {x₀ : ι → ℝ} (hx₀ : quadForm B x₀ = 0) (t : ℝ) :
    qdeSol B M w lam x₀ t = qdeSolNull B M w lam x₀ t := by
  rw [qdeSol_def, qdeSolNull_def, qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero M w lam hx₀ t,
    qdeNum_eq_of_quadForm_eq_zero M w hx₀ t]

end ExactDefinitions

section Continuity

open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecLeftCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (Matrix.mulVecLin M).toContinuousLinearMap

private noncomputable def mulVecRightCLM {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ w
      map_add' := fun A B ↦ Matrix.add_mulVec A B w
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A w }

private lemma mulVecRightCLM_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : Matrix ι ι ℝ) :
    mulVecRightCLM w A = A *ᵥ w :=
  rfl

private lemma continuous_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma hasDerivAt_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (NormedSpace.exp (t • M) * M) t := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const M t

private lemma hasDerivAt_exp_smul_matrix' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' M t

private lemma hasDerivAt_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ x)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ x)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ mulVecRightCLM x (NormedSpace.exp (s • M)))
      (mulVecRightCLM x (M * NormedSpace.exp (t • M))) t :=
    (mulVecRightCLM x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_matrix' M t)
  simpa only [mulVecRightCLM_apply, Matrix.mulVec_mulVec] using hmul

private lemma continuous_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) *ᵥ x :=
  (mulVecRightCLM x).continuous.comp (continuous_exp_smul_matrix M)

end Continuity

section ContinuityAPIs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuity of `qdeNum B M w x₀`. -/
@[continuity, fun_prop]
theorem continuous_qdeNum (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) :
    Continuous (qdeNum B M w x₀) := by
  have he : Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) *ᵥ x₀ :=
    continuous_exp_smul_mulVec M x₀
  have hp : Continuous fun t : ℝ ↦ quadForm B x₀ • particularSol M w t :=
    (continuous_const : Continuous fun _ : ℝ ↦ quadForm B x₀).smul (continuous_particularSol M w)
  have heq : qdeNum B M w x₀ = fun t ↦
      NormedSpace.exp (t • M) *ᵥ x₀ + quadForm B x₀ • particularSol M w t :=
    funext (qdeNum_def B M w x₀)
  rw [heq]
  exact he.fun_add hp

/-- Continuity of `qdeDenomNull B M w lam x₀`. -/
@[continuity, fun_prop]
theorem continuous_qdeDenomNull (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    Continuous (qdeDenomNull B M w lam x₀) := by
  have h1 : Continuous fun t : ℝ ↦ Real.exp (-lam * t) := by fun_prop
  have h2 : Continuous fun t : ℝ ↦
      particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) :=
    (continuous_particularSol M w).dotProduct
      ((mulVecLeftCLM B).continuous.comp (continuous_exp_smul_mulVec M x₀))
  have heq : qdeDenomNull B M w lam x₀ = fun t ↦
      Real.exp (-lam * t) + 2 * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) :=
    funext (qdeDenomNull_def B M w lam x₀)
  rw [heq]
  exact h1.fun_add (continuous_const.fun_mul h2)

/-- Continuity of `qdeDenom B M w lam x₀`. -/
@[continuity, fun_prop]
theorem continuous_qdeDenom (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    Continuous (qdeDenom B M w lam x₀) := by
  have hnull : Continuous (qdeDenomNull B M w lam x₀) := continuous_qdeDenomNull B M w lam x₀
  have hquad : Continuous fun t : ℝ ↦ quadForm B x₀ * quadForm B (particularSol M w t) :=
    continuous_const.mul
      ((contDiff_quadForm B (n := 0)).continuous.comp (continuous_particularSol M w))
  have heq : qdeDenom B M w lam x₀ = fun t ↦
      qdeDenomNull B M w lam x₀ t + quadForm B x₀ * quadForm B (particularSol M w t) :=
    funext fun t ↦ by simp only [qdeDenom_def, qdeDenomNull_def]
  rw [heq]
  exact hnull.fun_add hquad

/-- Continuity of `qdeSol B M w lam x₀` at every time `t` where `qdeDenom B M w lam x₀ t ≠ 0`. -/
theorem continuousAt_qdeSol {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ}
    (ht : qdeDenom B M w lam x₀ t ≠ 0) : ContinuousAt (qdeSol B M w lam x₀) t := by
  have hinv : ContinuousAt (fun s ↦ (qdeDenom B M w lam x₀ s)⁻¹) t :=
    (continuous_qdeDenom B M w lam x₀).continuousAt.inv₀ ht
  have heq : qdeSol B M w lam x₀ = fun s ↦ (qdeDenom B M w lam x₀ s)⁻¹ • qdeNum B M w x₀ s :=
    funext (qdeSol_def B M w lam x₀)
  rw [heq]
  exact hinv.fun_smul (continuous_qdeNum B M w x₀).continuousAt

/-- Continuity of `qdeSolNull B M w lam x₀` at every time `t` where
`qdeDenomNull B M w lam x₀ t ≠ 0`. -/
theorem continuousAt_qdeSolNull {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ}
    (ht : qdeDenomNull B M w lam x₀ t ≠ 0) : ContinuousAt (qdeSolNull B M w lam x₀) t := by
  have hinv : ContinuousAt (fun s ↦ (qdeDenomNull B M w lam x₀ s)⁻¹) t :=
    (continuous_qdeDenomNull B M w lam x₀).continuousAt.inv₀ ht
  have heq : qdeSolNull B M w lam x₀ = fun s ↦
      (qdeDenomNull B M w lam x₀ s)⁻¹ • (NormedSpace.exp (s • M) *ᵥ x₀) :=
    funext (qdeSolNull_def B M w lam x₀)
  rw [heq]
  exact hinv.fun_smul (continuous_exp_smul_mulVec M x₀).continuousAt

/-- Since `qdeDenom B M w lam x₀ 0 = 1 ≠ 0`, `qdeDenom` is nonzero on some symmetric open
interval `Set.Ioo (-ε) ε` around `0`. -/
theorem qdeDenom_ne_zero_near_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, qdeDenom B M w lam x₀ t ≠ 0 := by
  have hopen : IsOpen {t : ℝ | qdeDenom B M w lam x₀ t ≠ 0} :=
    isOpen_ne.preimage (continuous_qdeDenom B M w lam x₀)
  have h0 : (0 : ℝ) ∈ {t : ℝ | qdeDenom B M w lam x₀ t ≠ 0} := by
    simp only [Set.mem_ofPred_eq, qdeDenom_zero, ne_eq, one_ne_zero, not_false_eq_true]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε, hε, fun t ht ↦ hball ?_⟩
  rwa [Real.ball_eq_Ioo, zero_sub, zero_add]

/-- Since `qdeDenomNull B M w lam x₀ 0 = 1 ≠ 0`, `qdeDenomNull` is nonzero on some symmetric
open interval `Set.Ioo (-ε) ε` around `0`. -/
theorem qdeDenomNull_ne_zero_near_zero (B M : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (x₀ : ι → ℝ) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, qdeDenomNull B M w lam x₀ t ≠ 0 := by
  have hopen : IsOpen {t : ℝ | qdeDenomNull B M w lam x₀ t ≠ 0} :=
    isOpen_ne.preimage (continuous_qdeDenomNull B M w lam x₀)
  have h0 : (0 : ℝ) ∈ {t : ℝ | qdeDenomNull B M w lam x₀ t ≠ 0} := by
    simp only [Set.mem_ofPred_eq, qdeDenomNull_zero, ne_eq, one_ne_zero, not_false_eq_true]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε, hε, fun t ht ↦ hball ?_⟩
  rwa [Real.ball_eq_Ioo, zero_sub, zero_add]

end ContinuityAPIs

/-! ### 2. Matrix-Exponential Conjugation and Direct QDE Solution Verification -/

section ConjugationAndDeriv

section MatrixConjugation

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrix-exponential conjugation identity**: if `Mᵀ * B + B * M = -(lam • B)`, then
`(NormedSpace.exp (t • M))ᵀ * B * NormedSpace.exp (t • M) = Real.exp (-lam * t) • B` for every
`t : ℝ`. -/
theorem exp_transpose_mul_mul_exp_eq {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : Mᵀ * B + B * M = -(lam • B)) (t : ℝ) :
    (NormedSpace.exp (t • M))ᵀ * B * NormedSpace.exp (t • M) = Real.exp (-lam * t) • B := by
  let F : ℝ → Matrix ι ι ℝ := fun s ↦
    Real.exp (lam * s) • (NormedSpace.exp (s • Mᵀ) * B * NormedSpace.exp (s • M))
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hconj :
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Mᵀ) * B * NormedSpace.exp (u • M))
          (-(lam • (NormedSpace.exp (s • Mᵀ) * B * NormedSpace.exp (s • M)))) s := by
      have hprod :=
        ((hasDerivAt_exp_smul_matrix Mᵀ s).mul_const B).mul (hasDerivAt_exp_smul_matrix' M s)
      refine hprod.congr_deriv ?_
      calc
        NormedSpace.exp (s • Mᵀ) * Mᵀ * B * NormedSpace.exp (s • M) +
            NormedSpace.exp (s • Mᵀ) * B * (M * NormedSpace.exp (s • M))
          = NormedSpace.exp (s • Mᵀ) * (Mᵀ * B + B * M) * NormedSpace.exp (s • M) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = -(lam • (NormedSpace.exp (s • Mᵀ) * B * NormedSpace.exp (s • M))) := by
            rw [hM, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (lam * Real.exp (lam * s)) s := by
      have h := (Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)
      refine h.congr_deriv ?_
      ring
    refine (hexp.smul hconj).congr_deriv ?_
    simp only [smul_neg, smul_smul]
    rw [mul_comm (Real.exp (lam * s)) lam, neg_add_cancel]
  have hdiff : Differentiable ℝ F := fun s ↦ (hderiv s).differentiableAt
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero hdiff (fun s ↦ (hderiv s).deriv) t 0
  have hF0 : F 0 = B := by
    simp only [F, mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      Matrix.mul_one, one_smul]
  rw [hF0] at hconst
  have hexp_t : NormedSpace.exp (t • Mᵀ) = (NormedSpace.exp (t • M))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have hscaled := congrArg (fun X : Matrix ι ι ℝ ↦ Real.exp (-lam * t) • X) hconst
  dsimp only [F] at hscaled
  rw [smul_smul, ← Real.exp_add, hexp_t] at hscaled
  have hzero : -lam * t + lam * t = 0 := by ring
  simpa only [hzero, Real.exp_zero, one_smul] using hscaled

end MatrixConjugation

section DerivativeHelpers

variable {ι : Type*} [Fintype ι]

private lemma hasDerivAt_dotProduct {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu_coord : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hv_coord : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t := hasDerivAt_pi.mp hv
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hu_coord i).fun_mul (hv_coord i)

private lemma hasDerivAt_mulVec (B : Matrix ι ι ℝ) {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ B *ᵥ x s) (B *ᵥ x') t := by
  have hx_coord : ∀ j, HasDerivAt (fun s ↦ x s j) (x' j) t := hasDerivAt_pi.mp hx
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hx_coord j).const_mul (B i j)

private lemma dotProduct_mulVec_add_dotProduct_mulVec_eq {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : Mᵀ * B + B * M = -(lam • B)) (y u : ι → ℝ) :
    (M *ᵥ y) ⬝ᵥ B *ᵥ u + y ⬝ᵥ B *ᵥ (M *ᵥ u) = -(lam * (y ⬝ᵥ B *ᵥ u)) := by
  have h1 : y ⬝ᵥ (Mᵀ * B) *ᵥ u = (M *ᵥ y) ⬝ᵥ B *ᵥ u := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : y ⬝ᵥ (B * M) *ᵥ u = y ⬝ᵥ B *ᵥ (M *ᵥ u) := by
    rw [Matrix.mulVec_mulVec]
  rw [← h1, ← h2, ← dotProduct_add, ← Matrix.add_mulVec, hM, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]

end DerivativeHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic form along the homogeneous flow: if `Mᵀ * B + B * M = -(lam • B)`, then
`quadForm B (NormedSpace.exp (t • M) *ᵥ x₀) = Real.exp (-lam * t) * quadForm B x₀`. -/
theorem quadForm_exp_smul_mulVec {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : Mᵀ * B + B * M = -(lam • B)) (x₀ : ι → ℝ) (t : ℝ) :
    quadForm B (NormedSpace.exp (t • M) *ᵥ x₀) = Real.exp (-lam * t) * quadForm B x₀ := by
  have hquad :
      x₀ ⬝ᵥ ((NormedSpace.exp (t • M))ᵀ * B * NormedSpace.exp (t • M)) *ᵥ x₀ =
        (NormedSpace.exp (t • M) *ᵥ x₀) ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) := by
    rw [← Matrix.mulVec_mulVec x₀, ← Matrix.mulVec_mulVec (NormedSpace.exp (t • M) *ᵥ x₀),
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [quadForm_def, ← hquad, exp_transpose_mul_mul_exp_eq hM t, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← quadForm_def]

/-- Quadratic form of the exact QDE numerator `qdeNum`: when `B` is symmetric and
`Mᵀ * B + B * M = -(lam • B)`,
`quadForm B (qdeNum B M w x₀ t) = quadForm B x₀ * qdeDenom B M w lam x₀ t`. -/
theorem quadForm_qdeNum {B M : Matrix ι ι ℝ} {lam : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (w x₀ : ι → ℝ) (t : ℝ) :
    quadForm B (qdeNum B M w x₀ t) = quadForm B x₀ * qdeDenom B M w lam x₀ t := by
  rw [qdeNum_def, quadForm_add_of_isSymm hSymm, quadForm_exp_smul_mulVec hM x₀ t,
    quadForm_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    hSymm.dotProduct_mulVec_comm (x := NormedSpace.exp (t • M) *ᵥ x₀) (y := particularSol M w t),
    qdeDenom_def]
  ring

/-- Quadratic form of `qdeSol`: when `B` is symmetric, `Mᵀ * B + B * M = -(lam • B)`, and
`qdeDenom B M w lam x₀ t ≠ 0`,
`quadForm B (qdeSol B M w lam x₀ t) = (qdeDenom B M w lam x₀ t)⁻¹ * quadForm B x₀`. -/
theorem quadForm_qdeSol {B M : Matrix ι ι ℝ} {lam : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) {w x₀ : ι → ℝ} {t : ℝ}
    (hdenom : qdeDenom B M w lam x₀ t ≠ 0) :
    quadForm B (qdeSol B M w lam x₀ t) = (qdeDenom B M w lam x₀ t)⁻¹ * quadForm B x₀ := by
  rw [qdeSol_def, quadForm_smul, quadForm_qdeNum hSymm hM w x₀ t]
  field_simp

/-- When `quadForm B x₀ = 0`, `quadForm B (qdeSol B M w lam x₀ t) = 0` for all `t : ℝ`. -/
theorem quadForm_qdeSol_eq_zero_of_quadForm_eq_zero {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (w : ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : quadForm B x₀ = 0) (t : ℝ) :
    quadForm B (qdeSol B M w lam x₀ t) = 0 := by
  rw [qdeSol_def, quadForm_smul, quadForm_qdeNum hSymm hM w x₀ t, hx₀, zero_mul, mul_zero]

/-- When `quadForm B x₀ = 0`, `quadForm B (qdeSolNull B M w lam x₀ t) = 0` for all `t : ℝ`. -/
theorem quadForm_qdeSolNull_eq_zero_of_quadForm_eq_zero {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (w : ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : quadForm B x₀ = 0) (t : ℝ) :
    quadForm B (qdeSolNull B M w lam x₀ t) = 0 := by
  rw [← qdeSol_eq_qdeSolNull_of_quadForm_eq_zero M w lam hx₀ t]
  exact quadForm_qdeSol_eq_zero_of_quadForm_eq_zero hSymm hM w hx₀ t

private lemma ldeSol_bTransform_eq_smul_qdeNum {B M : Matrix ι ι ℝ} (w : ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ nonNullQuadric B) (t : ℝ) :
    ldeSol M w (bTransform B x₀) t = (quadForm B x₀)⁻¹ • qdeNum B M w x₀ t := by
  have hne : quadForm B x₀ ≠ 0 := (mem_nonNullQuadric_iff B x₀).mp hx₀
  rw [ldeSol_def, bTransform_def, Matrix.mulVec_smul, qdeNum_def, smul_add, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- For `x₀ ∈ nonNullQuadric B`, `qdeDenom B M w lam x₀ t ≠ 0` if and only if
`ldeSol M w (bTransform B x₀) t ∈ nonNullQuadric B`. -/
theorem qdeDenom_ne_zero_iff_ldeSol_mem_nonNullQuadric {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (w : ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ nonNullQuadric B) (t : ℝ) :
    qdeDenom B M w lam x₀ t ≠ 0 ↔ ldeSol M w (bTransform B x₀) t ∈ nonNullQuadric B := by
  have hne : quadForm B x₀ ≠ 0 := (mem_nonNullQuadric_iff B x₀).mp hx₀
  rw [mem_nonNullQuadric_iff, ldeSol_bTransform_eq_smul_qdeNum w hx₀ t, quadForm_smul,
    quadForm_qdeNum hSymm hM w x₀ t]
  have hq : ((quadForm B x₀)⁻¹) ^ 2 * (quadForm B x₀ * qdeDenom B M w lam x₀ t) =
      (quadForm B x₀)⁻¹ * qdeDenom B M w lam x₀ t := by
    field_simp
  rw [hq]
  exact (mul_ne_zero_iff_left (inv_ne_zero hne)).symm

/-- Equivalence between the closed-form formula `qdeSol` and the inverse $B$-transformed LDE
solution `bTransform B (ldeSol M w (bTransform B x₀) t)` for `x₀ ∈ nonNullQuadric B`. -/
theorem qdeSol_eq_bTransform_ldeSol {B M : Matrix ι ι ℝ} {lam : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (w : ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ nonNullQuadric B) (t : ℝ) :
    qdeSol B M w lam x₀ t = bTransform B (ldeSol M w (bTransform B x₀) t) := by
  have hne : quadForm B x₀ ≠ 0 := (mem_nonNullQuadric_iff B x₀).mp hx₀
  rw [bTransform_def, ldeSol_bTransform_eq_smul_qdeNum w hx₀ t, quadForm_smul,
    quadForm_qdeNum hSymm hM w x₀ t, smul_smul, qdeSol_def]
  congr 1
  have hq : ((quadForm B x₀)⁻¹) ^ 2 * (quadForm B x₀ * qdeDenom B M w lam x₀ t) =
      (quadForm B x₀)⁻¹ * qdeDenom B M w lam x₀ t := by
    field_simp
  rw [hq, mul_inv, inv_inv, mul_comm (quadForm B x₀), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Derivative of `qdeNum B M w x₀` everywhere on `ℝ`:
`HasDerivAt (qdeNum B M w x₀) (M *ᵥ qdeNum B M w x₀ t + quadForm B x₀ • w) t`. -/
theorem hasDerivAt_qdeNum (B M : Matrix ι ι ℝ) (w x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (qdeNum B M w x₀) (M *ᵥ qdeNum B M w x₀ t + quadForm B x₀ • w) t := by
  have hhom := hasDerivAt_exp_smul_mulVec M x₀ t
  have hpart := (hasDerivAt_particularSol M w t).const_smul (quadForm B x₀)
  refine (hhom.fun_add hpart).congr_deriv ?_
  rw [qdeNum_def, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, add_assoc]

/-- Derivative of `qdeDenomNull B M w lam x₀` everywhere on `ℝ`:
`HasDerivAt (qdeDenomNull B M w lam x₀)`
`  (-(lam * qdeDenomNull B M w lam x₀ t) + 2 * (w ⬝ᵥ B *ᵥ (exp (t • M) *ᵥ x₀))) t`. -/
theorem hasDerivAt_qdeDenomNull {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : Mᵀ * B + B * M = -(lam • B)) (w x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (qdeDenomNull B M w lam x₀)
      (-(lam * qdeDenomNull B M w lam x₀ t) +
        2 * (w ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    have h := (Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam))
    refine h.congr_deriv ?_
    ring
  have hu := hasDerivAt_exp_smul_mulVec M x₀ t
  have hBu := hasDerivAt_mulVec B hu
  have hcross := (hasDerivAt_dotProduct (hasDerivAt_particularSol M w t) hBu).const_mul (2 : ℝ)
  refine (hexp.fun_add hcross).congr_deriv ?_
  have hdot :
      (M *ᵥ particularSol M w t + w) ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) +
          particularSol M w t ⬝ᵥ B *ᵥ (M *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) =
        -(lam * (particularSol M w t ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀))) +
          w ⬝ᵥ B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) := by
    rw [add_dotProduct]
    linear_combination
      dotProduct_mulVec_add_dotProduct_mulVec_eq hM (particularSol M w t)
        (NormedSpace.exp (t • M) *ᵥ x₀)
  rw [hdot, qdeDenomNull_def]
  ring

/-- Derivative of `qdeDenom B M w lam x₀` everywhere on `ℝ` without dividing by `quadForm B x₀`:
`HasDerivAt (qdeDenom B M w lam x₀)`
`  (-(lam * qdeDenom B M w lam x₀ t) + 2 * (w ⬝ᵥ B *ᵥ qdeNum B M w x₀ t)) t`. -/
theorem hasDerivAt_qdeDenom {B M : Matrix ι ι ℝ} {lam : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (w x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (qdeDenom B M w lam x₀)
      (-(lam * qdeDenom B M w lam x₀ t) + 2 * (w ⬝ᵥ B *ᵥ qdeNum B M w x₀ t)) t := by
  have hnull := hasDerivAt_qdeDenomNull hM w x₀ t
  have hquad :=
    (hasDerivAt_quadForm_of_isSymm hSymm (hasDerivAt_particularSol M w t)).const_mul
      (quadForm B x₀)
  refine (hnull.fun_add hquad).congr_deriv ?_
  have hsym_w :
      particularSol M w t ⬝ᵥ B *ᵥ w = w ⬝ᵥ B *ᵥ particularSol M w t :=
    hSymm.dotProduct_mulVec_comm (x := particularSol M w t) (y := w)
  have hM_diag :
      2 * (particularSol M w t ⬝ᵥ B *ᵥ (M *ᵥ particularSol M w t)) =
        -(lam * quadForm B (particularSol M w t)) := by
    have h := dotProduct_mulVec_add_dotProduct_mulVec_eq hM (particularSol M w t)
      (particularSol M w t)
    rw [hSymm.dotProduct_mulVec_comm (x := M *ᵥ particularSol M w t) (y := particularSol M w t),
      ← two_mul, ← quadForm_def] at h
    exact h
  have hterm3 :
      quadForm B x₀ * (2 * (particularSol M w t ⬝ᵥ B *ᵥ (M *ᵥ particularSol M w t + w))) =
        -(lam * (quadForm B x₀ * quadForm B (particularSol M w t))) +
          2 * (w ⬝ᵥ B *ᵥ (quadForm B x₀ • particularSol M w t)) := by
    rw [Matrix.mulVec_add, dotProduct_add, mul_add, hM_diag, hsym_w, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hterm3, qdeDenom_def, qdeDenomNull_def, qdeNum_def, Matrix.mulVec_add, dotProduct_add]
  ring

private lemma qdeField_eq_of_conditions {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hSymm : B.IsSymm)
    (hV : coeffMatrix v = M + lam • 1) (hA : ∀ i, A i = quadKernel B w i) (x : ι → ℝ) :
    qdeField A v x =
      M *ᵥ x + lam • x + quadForm B x • w - (2 * (w ⬝ᵥ B *ᵥ x)) • x := by
  ext i
  have hv_i : v i ⬝ᵥ x = (M *ᵥ x) i + lam * x i := by
    rw [← coeffMatrix_mulVec v x i, hV, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [qdeField_apply, hA i, quadForm_quadKernel_eq hSymm, hv_i,
    hSymm.dotProduct_mulVec_comm (x := x) (y := w)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Direct QDE verification for `qdeSol`: for **every** initial condition `x₀` (both off and on
the null hypersurface `{x | quadForm B x = 0}`), `qdeSol B M w lam x₀` satisfies
`HasDerivAt (qdeSol B M w lam x₀) (qdeField A v (qdeSol B M w lam x₀ t)) t` at every time `t`
where `qdeDenom B M w lam x₀ t ≠ 0`. -/
theorem hasDerivAt_qdeSol {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ}
    {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (hdenom : qdeDenom B M w lam x₀ t ≠ 0) :
    HasDerivAt (qdeSol B M w lam x₀) (qdeField A v (qdeSol B M w lam x₀ t)) t := by
  have hD := hasDerivAt_qdeDenom hSymm hM w x₀ t
  have hN := hasDerivAt_qdeNum B M w x₀ t
  have hcomp := (hD.fun_inv hdenom).fun_smul hN
  refine hcomp.congr_deriv ?_
  set D := qdeDenom B M w lam x₀ t
  set N := qdeNum B M w x₀ t
  set x := qdeSol B M w lam x₀ t
  have hN_eq : N = D • x := by
    change N = D • (D⁻¹ • N)
    rw [smul_smul, mul_inv_cancel₀ hdenom, one_smul]
  have hqx : quadForm B x = D⁻¹ * quadForm B x₀ := quadForm_qdeSol hSymm hM hdenom
  rw [qdeField_eq_of_conditions hSymm hV hA x]
  ext i
  have hD'_eq :
      -(lam * D) + 2 * (w ⬝ᵥ B *ᵥ N) = D * (-lam + 2 * (w ⬝ᵥ B *ᵥ x)) := by
    rw [hN_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [hD'_eq, hN_eq, Matrix.mulVec_smul, hqx]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Direct QDE verification for `qdeSol` under `isBTransformLinearizable`. -/
theorem hasDerivAt_qdeSol_of_isBTransformLinearizable {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hlin : isBTransformLinearizable A v B w lam)
    (hM : M = coeffMatrix v - lam • 1) (hdenom : qdeDenom B M w lam x₀ t ≠ 0) :
    HasDerivAt (qdeSol B M w lam x₀) (qdeField A v (qdeSol B M w lam x₀ t)) t := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions hA).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix v) B lam).mp hEig
  rw [← hM] at hMeig
  exact hasDerivAt_qdeSol hSymm hMeig (by rw [hM, sub_add_cancel]) hKer hdenom

/-- Direct QDE verification for `qdeSolNull` (`\eqref{eq:sol0}`) when `quadForm B x₀ = 0`, at
every time `t` where `qdeDenomNull B M w lam x₀ t ≠ 0`. -/
theorem hasDerivAt_qdeSolNull {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ}
    {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (hx₀ : quadForm B x₀ = 0)
    (hdenom : qdeDenomNull B M w lam x₀ t ≠ 0) :
    HasDerivAt (qdeSolNull B M w lam x₀) (qdeField A v (qdeSolNull B M w lam x₀ t)) t := by
  have hdenom' : qdeDenom B M w lam x₀ t ≠ 0 := by
    rwa [qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero M w lam hx₀ t]
  have hsol := hasDerivAt_qdeSol hSymm hM hV hA hdenom'
  have heq : qdeSol B M w lam x₀ = qdeSolNull B M w lam x₀ :=
    funext fun s ↦ qdeSol_eq_qdeSolNull_of_quadForm_eq_zero M w lam hx₀ s
  rwa [heq] at hsol

/-- Direct QDE verification for `qdeSolNull` under `isBTransformLinearizable` when
`quadForm B x₀ = 0`. -/
theorem hasDerivAt_qdeSolNull_of_isBTransformLinearizable {A : ι → Matrix ι ι ℝ}
    {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {t : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hlin : isBTransformLinearizable A v B w lam)
    (hM : M = coeffMatrix v - lam • 1) (hx₀ : quadForm B x₀ = 0)
    (hdenom : qdeDenomNull B M w lam x₀ t ≠ 0) :
    HasDerivAt (qdeSolNull B M w lam x₀) (qdeField A v (qdeSolNull B M w lam x₀ t)) t := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions hA).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix v) B lam).mp hEig
  rw [← hM] at hMeig
  exact hasDerivAt_qdeSolNull hSymm hMeig (by rw [hM, sub_add_cancel]) hKer hx₀ hdenom

end ConjugationAndDeriv

/-! ### 3. Uniqueness and Null Hypersurface Invariance -/

section UniquenessAndInvariance

section QuadFormWithinHelpers

variable {ι : Type*} [Fintype ι]

private lemma hasDerivWithinAt_dotProduct {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {J : Set ℝ}
    {t : ℝ} (hu : HasDerivWithinAt u u' J t) (hv : HasDerivWithinAt v v' J t) :
    HasDerivWithinAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') J t := by
  have hu_coord : ∀ i, HasDerivWithinAt (fun s ↦ u s i) (u' i) J t :=
    hasDerivWithinAt_pi.mp hu
  have hv_coord : ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' i) J t :=
    hasDerivWithinAt_pi.mp hv
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun i _ ↦ (hu_coord i).fun_mul (hv_coord i)

private lemma hasDerivWithinAt_mulVec (B : Matrix ι ι ℝ) {x : ℝ → ι → ℝ} {x' : ι → ℝ}
    {J : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' J t) :
    HasDerivWithinAt (fun s ↦ B *ᵥ x s) (B *ᵥ x') J t := by
  have hx_coord : ∀ j, HasDerivWithinAt (fun s ↦ x s j) (x' j) J t :=
    hasDerivWithinAt_pi.mp hx
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivWithinAt.fun_sum fun j _ ↦ (hx_coord j).const_mul (B i j)

private lemma hasDerivWithinAt_quadForm_of_isSymm {B : Matrix ι ι ℝ} (hSymm : B.IsSymm)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {J : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' J t) :
    HasDerivWithinAt (fun s ↦ quadForm B (x s)) (2 * (x t ⬝ᵥ B *ᵥ x')) J t := by
  have h := hasDerivWithinAt_dotProduct hx (hasDerivWithinAt_mulVec B hx)
  simp only [← quadForm_def] at h
  rwa [hSymm.dotProduct_mulVec_comm (x := x') (y := x t), ← two_mul] at h

end QuadFormWithinHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Interval uniqueness for the closed-form QDE solution: on any open interval `Set.Ioo a b`
containing `0` on which `qdeDenom B M w lam x₀` never vanishes, any QDE solution `x` with
`x 0 = x₀` coincides with `qdeSol B M w lam x₀` on `Set.Ioo a b`. -/
theorem eqOn_qdeSol_of_hasDerivAt {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {a b : ℝ} {x : ℝ → ι → ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hdenom : ∀ t ∈ Set.Ioo a b, qdeDenom B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ioo a b, HasDerivAt x (qdeField A v (x t)) t) (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSol B M w lam x₀) (Set.Ioo a b) := by
  obtain ⟨_, γ, _, _, _, _, _, huniq, _, _⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (contDiff_qdeField A v (n := 1)).contDiffOn
      (Set.mem_univ x₀)
  have hx_eq : Set.EqOn x γ (Set.Ioo a b) :=
    (huniq (Set.Ioo a b) x isOpen_Ioo ordConnected_Ioo h0 hx0
      fun t ht ↦ ⟨Set.mem_univ _, hx t ht⟩).2
  have hsol_eq : Set.EqOn (qdeSol B M w lam x₀) γ (Set.Ioo a b) :=
    (huniq (Set.Ioo a b) (qdeSol B M w lam x₀) isOpen_Ioo ordConnected_Ioo h0
      (qdeSol_zero B M w lam x₀) fun t ht ↦
      ⟨Set.mem_univ _, hasDerivAt_qdeSol hSymm hM hV hA (hdenom t ht)⟩).2
  exact fun t ht ↦ (hx_eq ht).trans (hsol_eq ht).symm

/-- Interval uniqueness under `isBTransformLinearizable`. -/
theorem eqOn_qdeSol_of_isBTransformLinearizable {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {a b : ℝ} {x : ℝ → ι → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hlin : isBTransformLinearizable A v B w lam)
    (hM : M = coeffMatrix v - lam • 1) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hdenom : ∀ t ∈ Set.Ioo a b, qdeDenom B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ioo a b, HasDerivAt x (qdeField A v (x t)) t) (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSol B M w lam x₀) (Set.Ioo a b) := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions hA).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix v) B lam).mp hEig
  rw [← hM] at hMeig
  exact eqOn_qdeSol_of_hasDerivAt hSymm hMeig (by rw [hM, sub_add_cancel]) hKer h0 hdenom hx hx0

/-- Interval uniqueness on the null hypersurface `{x | quadForm B x = 0}`: when
`quadForm B x₀ = 0` and `qdeDenomNull B M w lam x₀` never vanishes on `Set.Ioo a b ∋ 0`, any
QDE solution `x` with `x 0 = x₀` coincides with `qdeSolNull B M w lam x₀` on `Set.Ioo a b`. -/
theorem eqOn_qdeSolNull_of_hasDerivAt {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {a b : ℝ} {x : ℝ → ι → ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (hx₀ : quadForm B x₀ = 0) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hdenom : ∀ t ∈ Set.Ioo a b, qdeDenomNull B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ioo a b, HasDerivAt x (qdeField A v (x t)) t) (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSolNull B M w lam x₀) (Set.Ioo a b) := by
  have hdenom' : ∀ t ∈ Set.Ioo a b, qdeDenom B M w lam x₀ t ≠ 0 := fun t ht ↦ by
    rw [qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero M w lam hx₀ t]
    exact hdenom t ht
  have heq := eqOn_qdeSol_of_hasDerivAt hSymm hM hV hA h0 hdenom' hx hx0
  intro t ht
  rw [← qdeSol_eq_qdeSolNull_of_quadForm_eq_zero M w lam hx₀ t]
  exact heq ht

/-- Interval uniqueness for `qdeSolNull` under `isBTransformLinearizable`. -/
theorem eqOn_qdeSolNull_of_isBTransformLinearizable {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {a b : ℝ} {x : ℝ → ι → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hlin : isBTransformLinearizable A v B w lam)
    (hM : M = coeffMatrix v - lam • 1) (hx₀ : quadForm B x₀ = 0) (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hdenom : ∀ t ∈ Set.Ioo a b, qdeDenomNull B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ioo a b, HasDerivAt x (qdeField A v (x t)) t) (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSolNull B M w lam x₀) (Set.Ioo a b) := by
  obtain ⟨hEig, hKer⟩ := (isBTransformLinearizable_iff_conditions hA).mp hlin
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix v) B lam).mp hEig
  rw [← hM] at hMeig
  exact eqOn_qdeSolNull_of_hasDerivAt hSymm hMeig (by rw [hM, sub_add_cancel]) hKer hx₀ h0 hdenom
    hx hx0

/-- Forward uniqueness on `[0, ∞)` for `qdeSol`: if `qdeDenom B M w lam x₀ t ≠ 0` for all `t ≥ 0`
and `x` is a forward QDE solution on `[0, ∞)` with `x 0 = x₀`, then `x` agrees with
`qdeSol B M w lam x₀` on `Set.Ici 0`. -/
theorem eqOn_Ici_qdeSol_of_hasDerivAt {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i)
    (hdenom : ∀ t ∈ Set.Ici (0 : ℝ), qdeDenom B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (qdeField A v (x t)) (Set.Ici 0) t)
    (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSol B M w lam x₀) (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_qdeField A v (n := 1)).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, hx t ht⟩)
    (fun t ht ↦ ⟨Set.mem_univ _,
      (hasDerivAt_qdeSol hSymm hM hV hA (hdenom t ht)).hasDerivWithinAt⟩)
    (hx0.trans (qdeSol_zero B M w lam x₀).symm)

/-- Forward uniqueness on `[0, ∞)` for `qdeSolNull` when `quadForm B x₀ = 0`. -/
theorem eqOn_Ici_qdeSolNull_of_hasDerivAt {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (hx₀ : quadForm B x₀ = 0)
    (hdenom : ∀ t ∈ Set.Ici (0 : ℝ), qdeDenomNull B M w lam x₀ t ≠ 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (qdeField A v (x t)) (Set.Ici 0) t)
    (hx0 : x 0 = x₀) :
    Set.EqOn x (qdeSolNull B M w lam x₀) (Set.Ici 0) := by
  have hdenom' : ∀ t ∈ Set.Ici (0 : ℝ), qdeDenom B M w lam x₀ t ≠ 0 := fun t ht ↦ by
    rw [qdeDenom_eq_qdeDenomNull_of_quadForm_eq_zero M w lam hx₀ t]
    exact hdenom t ht
  have heq := eqOn_Ici_qdeSol_of_hasDerivAt hSymm hM hV hA hdenom' hx hx0
  intro t ht
  rw [← qdeSol_eq_qdeSolNull_of_quadForm_eq_zero M w lam hx₀ t]
  exact heq ht

/-- **Quadratic-form dynamics along a QDE solution**: for a symmetric eigenmatrix `B` of
`coeffMatrix v` with eigenvalue `lam` and `∀ i, A i = quadKernel B w i`, if `x` solves the QDE
within `J` at `t`, then `b(s) = quadForm B (x s)` satisfies
`HasDerivWithinAt b ((lam - 2 * (w ⬝ᵥ B *ᵥ x t)) * b t) J t`. -/
theorem hasDerivWithinAt_quadForm_of_qde {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x : ℝ → ι → ℝ} {J : Set ℝ} {t : ℝ}
    (hSymm : B.IsSymm) (hEig : (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B)
    (hA : ∀ i, A i = quadKernel B w i)
    (hx : HasDerivWithinAt x (qdeField A v (x t)) J t) :
    HasDerivWithinAt (fun s ↦ quadForm B (x s))
      ((lam - 2 * (w ⬝ᵥ B *ᵥ x t)) * quadForm B (x t)) J t := by
  have hq := hasDerivWithinAt_quadForm_of_isSymm hSymm hx
  refine hq.congr_deriv ?_
  have hqde : qdeField A v (x t) =
      coeffMatrix v *ᵥ x t + quadForm B (x t) • w - (2 * (w ⬝ᵥ B *ᵥ x t)) • x t := by
    ext i
    rw [qdeField_apply, hA i, quadForm_quadKernel_eq hSymm,
      hSymm.dotProduct_mulVec_comm (x := x t) (y := w)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffMatrix_mulVec]
    ring
  have hdot_V :
      2 * (x t ⬝ᵥ B *ᵥ (coeffMatrix v *ᵥ x t)) = lam * quadForm B (x t) := by
    have h1 : x t ⬝ᵥ (coeffMatrix v)ᵀ *ᵥ (B *ᵥ x t) = x t ⬝ᵥ B *ᵥ (coeffMatrix v *ᵥ x t) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        hSymm.dotProduct_mulVec_comm (x := coeffMatrix v *ᵥ x t) (y := x t)]
    have h2 : x t ⬝ᵥ ((coeffMatrix v)ᵀ * B + B * coeffMatrix v) *ᵥ x t =
        2 * (x t ⬝ᵥ B *ᵥ (coeffMatrix v *ᵥ x t)) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
        two_mul]
    rw [← h2, hEig, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← quadForm_def]
  rw [hqde, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← quadForm_def, hSymm.dotProduct_mulVec_comm (x := x t) (y := w)]
  linear_combination hdot_V

/-- **Integrating-factor identity for `quadForm B (x t)`**: along any QDE solution `x` on an
order-connected set `J : Set ℝ`, for all `s, t ∈ J`,
`quadForm B (x t) = Real.exp (∫ u in s..t, lam - 2 * (w ⬝ᵥ B *ᵥ x u)) * quadForm B (x s)`. -/
theorem quadForm_eq_exp_integral_of_qde {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x : ℝ → ι → ℝ} {J : Set ℝ}
    (hSymm : B.IsSymm) (hEig : (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B)
    (hA : ∀ i, A i = quadKernel B w i) (hJc : J.OrdConnected)
    (hx : ∀ u ∈ J, HasDerivWithinAt x (qdeField A v (x u)) J u)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    quadForm B (x t) =
      Real.exp (∫ u in s..t, lam - 2 * (w ⬝ᵥ B *ᵥ x u)) * quadForm B (x s) := by
  have hx_cont : ContinuousOn x J := fun u hu ↦ (hx u hu).continuousWithinAt
  have hg_cont : ContinuousOn (fun u ↦ lam - 2 * (w ⬝ᵥ B *ᵥ x u)) J := by
    have hdot_cont : Continuous fun z : ι → ℝ ↦ w ⬝ᵥ B *ᵥ z :=
      continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact continuousOn_const.sub (continuousOn_const.mul (hdot_cont.comp_continuousOn hx_cont))
  have hP : ∀ u ∈ J, HasDerivWithinAt (fun r ↦ quadForm B (x r))
      ((lam - 2 * (w ⬝ᵥ B *ᵥ x u)) • quadForm B (x u)) J u := fun u hu ↦ by
    simpa only [smul_eq_mul] using hasDerivWithinAt_quadForm_of_qde hSymm hEig hA (hx u hu)
  simpa only [smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg_cont hP hs ht

/-- **Null-hypersurface invariance**: if a QDE solution `x` on an order-connected set `J` touches
the null hypersurface `{z | quadForm B z = 0}` at some time `s ∈ J`, then `quadForm B (x t) = 0`
for all `t ∈ J`. -/
theorem quadForm_eq_zero_of_qde_on_null {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x : ℝ → ι → ℝ} {J : Set ℝ}
    (hSymm : B.IsSymm) (hEig : (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B)
    (hA : ∀ i, A i = quadKernel B w i) (hJc : J.OrdConnected)
    (hx : ∀ u ∈ J, HasDerivWithinAt x (qdeField A v (x u)) J u)
    {s : ℝ} (hs : s ∈ J) (hnull : quadForm B (x s) = 0) :
    ∀ t ∈ J, quadForm B (x t) = 0 := by
  intro t ht
  rw [quadForm_eq_exp_integral_of_qde hSymm hEig hA hJc hx hs ht, hnull, mul_zero]

/-- **Non-null quadric invariance**: if a QDE solution `x` on an order-connected set `J` lies in
`nonNullQuadric B` at some time `s ∈ J`, then `x t ∈ nonNullQuadric B` for all `t ∈ J`. -/
theorem mem_nonNullQuadric_of_qde {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x : ℝ → ι → ℝ} {J : Set ℝ}
    (hSymm : B.IsSymm) (hEig : (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B)
    (hA : ∀ i, A i = quadKernel B w i) (hJc : J.OrdConnected)
    (hx : ∀ u ∈ J, HasDerivWithinAt x (qdeField A v (x u)) J u)
    {s : ℝ} (hs : s ∈ J) (hne : x s ∈ nonNullQuadric B) :
    ∀ t ∈ J, x t ∈ nonNullQuadric B := by
  intro t ht
  rw [mem_nonNullQuadric_iff] at hne ⊢
  rw [quadForm_eq_exp_integral_of_qde hSymm hEig hA hJc hx hs ht]
  exact mul_ne_zero (Real.exp_pos _).ne' hne

section NullspaceFormula

open scoped Matrix.Norms.L2Operator

private lemma mulVec_exp_smul_eq_zero_of_mulVec_eq_zero {B M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : Mᵀ * B + B * M = -(lam • B)) {x₀ : ι → ℝ} (hx₀ : B *ᵥ x₀ = 0) (t : ℝ) :
    B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) = 0 := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hconj := congrArg (fun X : Matrix ι ι ℝ ↦ X *ᵥ x₀) (exp_transpose_mul_mul_exp_eq hM t)
  rw [Matrix.smul_mulVec, hx₀, smul_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hconj
  have hinv := congrArg (fun y : ι → ℝ ↦ (NormedSpace.exp (-(t • M)))ᵀ *ᵥ y) hconj
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    ← NormedSpace.exp_add_of_commute (Commute.refl (t • M)).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mulVec] at hinv
  exact hinv

/-- **Nullspace `ker B` specialization of `\eqref{eq:sol0}`**: if `x₀ ∈ ker B` (`B *ᵥ x₀ = 0`),
then `NormedSpace.exp (t • M) *ᵥ x₀ ∈ ker B` for all `t : ℝ`, the denominator `qdeDenomNull`
reduces to `Real.exp (-lam * t) ≠ 0` everywhere on `ℝ`, `qdeSolNull` simplifies to the global
exponential trajectory `Real.exp (lam * t) • (NormedSpace.exp (t • M) *ᵥ x₀) ∈ ker B`, and it
solves the QDE globally for all `t : ℝ`. -/
theorem qdeSolNull_of_mulVec_eq_zero {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)}
    {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} {x₀ : ι → ℝ} (hSymm : B.IsSymm)
    (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) (hx₀ : B *ᵥ x₀ = 0) (t : ℝ) :
    B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) = 0 ∧
      (qdeDenomNull B M w lam x₀ t = Real.exp (-lam * t) ∧ qdeDenomNull B M w lam x₀ t ≠ 0) ∧
      (qdeSolNull B M w lam x₀ t = Real.exp (lam * t) • (NormedSpace.exp (t • M) *ᵥ x₀) ∧
        B *ᵥ qdeSolNull B M w lam x₀ t = 0) ∧
      HasDerivAt (qdeSolNull B M w lam x₀) (qdeField A v (qdeSolNull B M w lam x₀ t)) t := by
  have hBexp : B *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀) = 0 :=
    mulVec_exp_smul_eq_zero_of_mulVec_eq_zero hM hx₀ t
  have hdenom_eq : qdeDenomNull B M w lam x₀ t = Real.exp (-lam * t) := by
    rw [qdeDenomNull_def, hBexp, dotProduct_zero, mul_zero, add_zero]
  have hdenom_ne : qdeDenomNull B M w lam x₀ t ≠ 0 := by
    rw [hdenom_eq]
    exact (Real.exp_pos (-lam * t)).ne'
  have hsol_eq :
      qdeSolNull B M w lam x₀ t = Real.exp (lam * t) • (NormedSpace.exp (t • M) *ᵥ x₀) := by
    rw [qdeSolNull_def, hdenom_eq, ← Real.exp_neg, neg_mul, neg_neg]
  have hBsol : B *ᵥ qdeSolNull B M w lam x₀ t = 0 := by
    rw [hsol_eq, Matrix.mulVec_smul, hBexp, smul_zero]
  have hx₀_quad : quadForm B x₀ = 0 := by
    rw [quadForm_def, hx₀, dotProduct_zero]
  exact ⟨hBexp, ⟨hdenom_eq, hdenom_ne⟩, ⟨hsol_eq, hBsol⟩,
    hasDerivAt_qdeSolNull hSymm hM hV hA hx₀_quad hdenom_ne⟩

end NullspaceFormula

end UniquenessAndInvariance

/-! ### 4. Two-Dimensional Off-Null and On-Null Benchmarks from Section 4 -/

section Witnesses

private noncomputable def ex2dA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ match i with
  | 0 => Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
  | 1 => Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)

private noncomputable def ex2dv : Fin 2 → (Fin 2 → ℝ) := fun i ↦ match i with
  | 0 => ![-1, 2]
  | 1 => ![1, 0]

private noncomputable def ex2dB : Matrix (Fin 2) (Fin 2) ℝ :=
  symmDyad (![2, -2] : Fin 2 → ℝ) ![1, 2]

private noncomputable def ex2dw : Fin 2 → ℝ := ![0, 1 / 2]

private noncomputable def ex2dM : Matrix (Fin 2) (Fin 2) ℝ :=
  coeffMatrix ex2dv - (-1 : ℝ) • 1

private lemma ex2d_isSymm_A : ∀ i : Fin 2, (ex2dA i).IsSymm := by
  intro i
  rw [Matrix.IsSymm.ext_iff]
  intro r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [ex2dA]

private lemma ex2d_linearizable : isBTransformLinearizable ex2dA ex2dv ex2dB ex2dw (-1) :=
  ex2d_isBTransformLinearizable

private lemma ex2dM_mulVec_apply (x : Fin 2 → ℝ) :
    ex2dM *ᵥ x = ![2 * x 1, x 0 + x 1] := by
  ext i
  fin_cases i <;>
    simp [ex2dM, ex2dv, coeffMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ex2dB_mulVec_22 : ex2dB *ᵥ (![2, 2] : Fin 2 → ℝ) = ![6, -6] := by
  ext i
  fin_cases i <;>
    simp [ex2dB, symmDyad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

private lemma ex2d_exp_mulVec_22 (t : ℝ) :
    NormedSpace.exp (t • ex2dM) *ᵥ (![2, 2] : Fin 2 → ℝ) =
      Real.exp (2 * t) • (![2, 2] : Fin 2 → ℝ) := by
  let γ : ℝ → Fin 2 → ℝ := fun s ↦ Real.exp (2 * s) • (![2, 2] : Fin 2 → ℝ)
  have hγ : ∀ s : ℝ, HasDerivAt γ (ldeField ex2dM 0 (γ s)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      have h := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul (2 : ℝ))
      refine h.congr_deriv ?_
      ring
    refine (hexp.smul_const (![2, 2] : Fin 2 → ℝ)).congr_deriv ?_
    ext i
    rw [ldeField_apply, ex2dM_mulVec_apply]
    fin_cases i <;> simp [γ] <;> ring
  have hγ0 : γ 0 = ![2, 2] := by simp [γ]
  have heq := congrFun (eq_ldeSol_of_hasDerivAt hγ hγ0) t
  simpa only [γ, ldeSol_def, particularSol_def, Matrix.mulVec_zero, intervalIntegral.integral_zero,
    add_zero] using heq.symm

private lemma ex2d_particularSol (t : ℝ) :
    particularSol ex2dM ex2dw t =
      ![(Real.exp (2 * t) + 2 * Real.exp (-t) - 3) / 6,
        (Real.exp (2 * t) - Real.exp (-t)) / 6] := by
  let γ : ℝ → Fin 2 → ℝ := fun s ↦
    ![(Real.exp (2 * s) + 2 * Real.exp (-s) - 3) / 6, (Real.exp (2 * s) - Real.exp (-s)) / 6]
  have hγ : ∀ s : ℝ, HasDerivAt γ (ldeField ex2dM ex2dw (γ s)) s := by
    intro s
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      have h := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul (2 : ℝ))
      refine h.congr_deriv ?_
      ring
    have hneg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
      have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      refine h.congr_deriv ?_
      ring
    have hc0 : HasDerivAt (fun u : ℝ ↦ (Real.exp (2 * u) + 2 * Real.exp (-u) - 3) / 6)
        ((2 * Real.exp (2 * s) - 2 * Real.exp (-s)) / 6) s := by
      refine (((h2.add (hneg.const_mul 2)).sub_const 3).div_const 6).congr_deriv ?_
      ring
    have hc1 : HasDerivAt (fun u : ℝ ↦ (Real.exp (2 * u) - Real.exp (-u)) / 6)
        ((2 * Real.exp (2 * s) + Real.exp (-s)) / 6) s := by
      refine ((h2.sub hneg).div_const 6).congr_deriv ?_
      ring
    have hpi : HasDerivAt γ
        ![(2 * Real.exp (2 * s) - 2 * Real.exp (-s)) / 6,
          (2 * Real.exp (2 * s) + Real.exp (-s)) / 6] s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    refine hpi.congr_deriv ?_
    ext i
    rw [ldeField_apply, ex2dM_mulVec_apply]
    fin_cases i <;> simp [γ, ex2dw] <;> ring
  have hγ0 : γ 0 = 0 := by
    ext i
    fin_cases i
    · simp [γ]
      norm_num
    · simp [γ]
  have heq := congrFun (eq_ldeSol_of_hasDerivAt hγ hγ0) t
  simpa only [γ, ldeSol_def, Matrix.mulVec_zero, zero_add] using heq.symm

/-- Off-null benchmark witness for Section 4's two-dimensional QDE: for `x₀ = ![1, 0]`,
`x₀ ∈ nonNullQuadric B` (`quadForm B x₀ = 2`), `qdeDenom B M w (-1) x₀` is nonzero on a
neighborhood of `0`, and `qdeSol` equals `bTransform B (ldeSol M w (bTransform B x₀) ·)`,
solves the QDE, stays in `nonNullQuadric B`, and uniquely characterizes QDE solutions on that
neighborhood. -/
theorem ex2d_qdeSol_offNull_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ match i with
      | 0 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
      | 1 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)
    let v : Fin 2 → (Fin 2 → ℝ) := fun i ↦ match i with
      | 0 => ![-1, 2]
      | 1 => ![1, 0]
    let B := symmDyad (![2, -2] : Fin 2 → ℝ) ![1, 2]
    let w : Fin 2 → ℝ := ![0, 1 / 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := coeffMatrix v - (-1 : ℝ) • 1
    let x₀ : Fin 2 → ℝ := ![1, 0]
    x₀ ∈ nonNullQuadric B ∧ quadForm B x₀ = 2 ∧
      ∃ ε > 0, (∀ t ∈ Set.Ioo (-ε) ε, qdeDenom B M w (-1) x₀ t ≠ 0) ∧
        (∀ t ∈ Set.Ioo (-ε) ε,
          qdeSol B M w (-1) x₀ t =
            bTransform B (ldeSol M w (bTransform B x₀) t) ∧
          qdeSol B M w (-1) x₀ t ∈ nonNullQuadric B ∧
          HasDerivAt (qdeSol B M w (-1) x₀)
            (qdeField A v (qdeSol B M w (-1) x₀ t)) t) ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 = x₀ →
          (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField A v (x t)) t) →
          Set.EqOn x (qdeSol B M w (-1) x₀) (Set.Ioo (-ε) ε) := by
  intro A v B w M x₀
  change x₀ ∈ nonNullQuadric ex2dB ∧ quadForm ex2dB x₀ = 2 ∧
    ∃ ε > 0, (∀ t ∈ Set.Ioo (-ε) ε, qdeDenom ex2dB ex2dM ex2dw (-1) x₀ t ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-ε) ε,
        qdeSol ex2dB ex2dM ex2dw (-1) x₀ t =
          bTransform ex2dB (ldeSol ex2dM ex2dw (bTransform ex2dB x₀) t) ∧
        qdeSol ex2dB ex2dM ex2dw (-1) x₀ t ∈ nonNullQuadric ex2dB ∧
        HasDerivAt (qdeSol ex2dB ex2dM ex2dw (-1) x₀)
          (qdeField ex2dA ex2dv (qdeSol ex2dB ex2dM ex2dw (-1) x₀ t)) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, x 0 = x₀ →
        (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (qdeField ex2dA ex2dv (x t)) t) →
        Set.EqOn x (qdeSol ex2dB ex2dM ex2dw (-1) x₀) (Set.Ioo (-ε) ε)
  have hq : quadForm ex2dB x₀ = 2 := by
    simp only [quadForm_def, ex2dB, x₀, Matrix.mulVec, dotProduct, symmDyad_apply,
      Fin.sum_univ_two]
    norm_num
  have hx₀ : x₀ ∈ nonNullQuadric ex2dB := by
    rw [mem_nonNullQuadric_iff, hq]
    norm_num
  obtain ⟨hEig, _⟩ := (isBTransformLinearizable_iff_conditions ex2d_isSymm_A).mp ex2d_linearizable
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix ex2dv) ex2dB (-1)).mp hEig
  rw [← show ex2dM = coeffMatrix ex2dv - (-1 : ℝ) • 1 from rfl] at hMeig
  obtain ⟨ε, hε, hdenom⟩ := qdeDenom_ne_zero_near_zero ex2dB ex2dM ex2dw (-1) x₀
  refine ⟨hx₀, hq, ε, hε, hdenom, fun t ht ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · have hdt := hdenom t ht
    have hsol :=
      hasDerivAt_qdeSol_of_isBTransformLinearizable ex2d_isSymm_A ex2d_linearizable rfl hdt
    have hmem : qdeSol ex2dB ex2dM ex2dw (-1) x₀ t ∈ nonNullQuadric ex2dB := by
      rw [mem_nonNullQuadric_iff, quadForm_qdeSol hSymm hMeig hdt, hq]
      exact mul_ne_zero (inv_ne_zero hdt) (by norm_num)
    exact ⟨qdeSol_eq_bTransform_ldeSol hSymm hMeig ex2dw hx₀ t, hmem, hsol⟩
  · exact eqOn_qdeSol_of_isBTransformLinearizable ex2d_isSymm_A ex2d_linearizable rfl
      ⟨neg_lt_zero.mpr hε, hε⟩ hdenom hx hx0

/-- On-null benchmark witness for Section 4's two-dimensional QDE: for `x₀ = ![2, 2]`,
`quadForm B x₀ = 0` while `B *ᵥ x₀ ≠ 0` (so `x₀` lies on the null hypersurface outside `ker B`),
`qdeDenomNull B M w (-1) x₀ t = Real.exp t * (7 - 6 * Real.exp t)` vanishes at
`t = Real.log (7 / 6)` and is nonzero on `Set.Ioo (-1) (Real.log (7 / 6))`, and on that interval
`qdeSolNull` is explicitly `(2 * Real.exp t / (7 - 6 * Real.exp t)) • ![1, 1]`, solves the QDE
directly, and remains on `{x | quadForm B x = 0}` for all `t : ℝ`. -/
theorem ex2d_qdeSolNull_onNull_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ match i with
      | 0 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then -1 else 2) else (if c = 0 then 2 else 0)
      | 1 => Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 2)
    let v : Fin 2 → (Fin 2 → ℝ) := fun i ↦ match i with
      | 0 => ![-1, 2]
      | 1 => ![1, 0]
    let B := symmDyad (![2, -2] : Fin 2 → ℝ) ![1, 2]
    let w : Fin 2 → ℝ := ![0, 1 / 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := coeffMatrix v - (-1 : ℝ) • 1
    let x₀ : Fin 2 → ℝ := ![2, 2]
    quadForm B x₀ = 0 ∧ B *ᵥ x₀ ≠ 0 ∧
      (∀ t : ℝ, qdeDenomNull B M w (-1) x₀ t = Real.exp t * (7 - 6 * Real.exp t)) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) (Real.log (7 / 6)),
        qdeDenomNull B M w (-1) x₀ t ≠ 0 ∧
        qdeSolNull B M w (-1) x₀ t =
          (2 * Real.exp t / (7 - 6 * Real.exp t)) • (![1, 1] : Fin 2 → ℝ) ∧
        HasDerivAt (qdeSolNull B M w (-1) x₀)
          (qdeField A v (qdeSolNull B M w (-1) x₀ t)) t) ∧
      (∀ t : ℝ, quadForm B (qdeSolNull B M w (-1) x₀ t) = 0) := by
  intro A v B w M x₀
  change quadForm ex2dB x₀ = 0 ∧ ex2dB *ᵥ x₀ ≠ 0 ∧
    (∀ t : ℝ, qdeDenomNull ex2dB ex2dM ex2dw (-1) x₀ t = Real.exp t * (7 - 6 * Real.exp t)) ∧
    (∀ t ∈ Set.Ioo (-1 : ℝ) (Real.log (7 / 6)),
      qdeDenomNull ex2dB ex2dM ex2dw (-1) x₀ t ≠ 0 ∧
      qdeSolNull ex2dB ex2dM ex2dw (-1) x₀ t =
        (2 * Real.exp t / (7 - 6 * Real.exp t)) • (![1, 1] : Fin 2 → ℝ) ∧
      HasDerivAt (qdeSolNull ex2dB ex2dM ex2dw (-1) x₀)
        (qdeField ex2dA ex2dv (qdeSolNull ex2dB ex2dM ex2dw (-1) x₀ t)) t) ∧
    (∀ t : ℝ, quadForm ex2dB (qdeSolNull ex2dB ex2dM ex2dw (-1) x₀ t) = 0)
  have hx₀ : quadForm ex2dB x₀ = 0 := by
    simp only [quadForm_def, ex2dB, x₀, Matrix.mulVec, dotProduct, symmDyad_apply,
      Fin.sum_univ_two]
    norm_num
  have hBx₀ : ex2dB *ᵥ x₀ ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    dsimp only [x₀] at h0
    rw [ex2dB_mulVec_22] at h0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hdenom_eq : ∀ t : ℝ,
      qdeDenomNull ex2dB ex2dM ex2dw (-1) x₀ t = Real.exp t * (7 - 6 * Real.exp t) := by
    intro t
    rw [qdeDenomNull_def, ex2d_exp_mulVec_22 t, Matrix.mulVec_smul, ex2dB_mulVec_22,
      ex2d_particularSol t, dotProduct_smul, smul_eq_mul]
    have hdot :
        (![(Real.exp (2 * t) + 2 * Real.exp (-t) - 3) / 6,
          (Real.exp (2 * t) - Real.exp (-t)) / 6] : Fin 2 → ℝ) ⬝ᵥ (![6, -6] : Fin 2 → ℝ) =
          3 * (Real.exp (-t) - 1) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hdot]
    have hexp_mul : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_sq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [neg_neg, one_mul]
    linear_combination 6 * hexp_mul - 6 * hexp_sq
  obtain ⟨hEig, _⟩ := (isBTransformLinearizable_iff_conditions ex2d_isSymm_A).mp ex2d_linearizable
  obtain ⟨hSymm, hMeig⟩ := (isSymmEigenmatrix_sub_smul_one (coeffMatrix ex2dv) ex2dB (-1)).mp hEig
  rw [← show ex2dM = coeffMatrix ex2dv - (-1 : ℝ) • 1 from rfl] at hMeig
  refine ⟨hx₀, hBx₀, hdenom_eq, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have h76 : 7 - 6 * Real.exp t ≠ 0 := by
      have hlt : Real.exp t < 7 / 6 := by
        simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 7 / 6)] using Real.exp_lt_exp.mpr ht.2
      linarith
    have hdt : qdeDenomNull ex2dB ex2dM ex2dw (-1) x₀ t ≠ 0 := by
      rw [hdenom_eq t]
      exact mul_ne_zero (Real.exp_pos t).ne' h76
    have hexpl :
        qdeSolNull ex2dB ex2dM ex2dw (-1) x₀ t =
          (2 * Real.exp t / (7 - 6 * Real.exp t)) • (![1, 1] : Fin 2 → ℝ) := by
      rw [qdeSolNull_def, hdenom_eq t, ex2d_exp_mulVec_22 t, smul_smul]
      have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [← Real.exp_add]
        congr 1
        ring
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, h2t] <;> field_simp <;> norm_num
    refine ⟨hdt, hexpl, ?_⟩
    exact hasDerivAt_qdeSolNull_of_isBTransformLinearizable ex2d_isSymm_A ex2d_linearizable rfl hx₀
      hdt
  · exact quadForm_qdeSolNull_eq_zero_of_quadForm_eq_zero hSymm hMeig ex2dw hx₀ t

end Witnesses

end Papers.arxiv_2206_03728
