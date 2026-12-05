module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Quadratic Losses, Finite-Rank Spectral Decomposition, and Step-Size Regimes

Real Hilbert-space quadratic optimization, ridge regression, gradient descent recurrences,
invariant-subspace spectral decomposition, attenuation ordering, and target accuracy thresholds for
`arXiv:2202.13733v1` under standard Lean axioms.

## Main declarations
- `opNormSq`, `empiricalLoss`, `empiricalQuadLoss`, `populationLoss`,
  `hasGradientAt_empiricalLoss`, `isMinOn_empiricalLoss_iff`: operator quadratic forms, losses,
  seminorm bounds, Fréchet gradient, and global minimizer characterization.
- `ridgeEmpiricalRisk`, `ridgeOperator`, `isSPD_ridgeOperator`,
  `ridgeEmpiricalRisk_eq_empiricalLoss`: finite-dimensional ridge regression and square completion.
- `gdStep`, `gdIter`, `gdIter_sub_eq`, `gdIter_sub_mem_subspace`,
  `subspaceSymm`, `subspaceEigenvalues`, `subspaceEigenbasis`, `ambientEigenvec`,
  `opNormSq_ge_last_subspaceEigenvalue`, `opNormSq_le_first_subspaceEigenvalue`,
  `inner_gdIter_sub_ambientEigenvec`, `empiricalQuadLoss_eq_sum_eigen`: gradient descent iterates
  and subspace spectral theory.
- `condNum`, `attenuation`, `StepSizeRange`, `barAb`, `barAs`, `paperBarAs`, `alpha1Big`,
  `alpha1Small`, `alpha1`, `paperAlpha1`: condition numbers, attenuations, and accuracy bounds.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (`\label{eq:intro_model}`, Example 1 lines 58–80,
  `\label{eq:gradient_descent_update}`, `\label{asmpt:notation_operator}`,
  `\label{eq:gradient_descent_update_eigen}`, `\label{asmpt:lr}`, Remark 4 line 280);
  `sections/new_proof.tex` (`\label{def:notation_estimator}`, `\label{eq:def_attenuation}`,
  Definition 9 lines 39–44, `\label{def:alpha_1}`).

## Formalization notes
1. **Example 1 (`main.tex` line 71, `arXiv:2202.13733v1`)**: Writes `T = (1 / n) (Xᵀ X + λ I_d)`;
   matching `ridgeEmpiricalRisk` requires `T = (1 / n) Xᵀ X + λ I_d` (`ridgeOperator`).
2. **Small-step attenuation (`sections/new_proof.tex` lines 42 & 72, `arXiv:2202.13733v1`)**:
   `paperBarAs` (`1 - η_s σ_{n-1}`) omits `|·|` and `|1 - η_s σ₁|`; `barAs` takes their maximum.
3. **Target accuracy bound (`sections/new_proof.tex` `\label{def:alpha_1}`,
   `arXiv:2202.13733v1`)**: `paperAlpha1` uses prefactor `(1 / 2) σ_n ι_n²` and adds reciprocal
   terms inside `log` rather than scaling the exponents; `alpha1 := min alpha1Big alpha1Small`.
-/

public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2202_13733

section QuadraticForms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Quadratic form `⟪v, A v⟫_ℝ` induced by a continuous linear operator `A : H →L[ℝ] H`. -/
def opNormSq (A : H →L[ℝ] H) (v : H) : ℝ := ⟪v, A v⟫_ℝ
/-- Definitional unfolding of `opNormSq`. -/
theorem opNormSq_def (A : H →L[ℝ] H) (v : H) : opNormSq A v = ⟪v, A v⟫_ℝ := by rfl
/-- Evaluation of `opNormSq` at zero. -/
@[simp, grind =] theorem opNormSq_zero (A : H →L[ℝ] H) : opNormSq A 0 = 0 := by simp [opNormSq_def]
/-- Evenness of `opNormSq` under negation. -/
@[simp, grind =] theorem opNormSq_neg (A : H →L[ℝ] H) (v : H) :
    opNormSq A (-v) = opNormSq A v := by simp [opNormSq_def]
/-- Quadratic homogeneity of `opNormSq` under real scalar multiplication. -/
@[simp, grind =] theorem opNormSq_smul (A : H →L[ℝ] H) (c : ℝ) (v : H) :
    opNormSq A (c • v) = c ^ 2 * opNormSq A v := by
  rw [opNormSq_def, opNormSq_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
private lemma opNormSq_add {A : H →L[ℝ] H} (hA : A.IsSymmetric) (u v : H) :
    opNormSq A (u + v) = opNormSq A u + 2 * ⟪u, A v⟫_ℝ + opNormSq A v := by
  have hsymm : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := (real_inner_comm (A u) v).trans (hA u v)
  simp only [opNormSq_def, map_add, inner_add_left, inner_add_right, hsymm]; ring
private lemma opNormSq_sub {A : H →L[ℝ] H} (hA : A.IsSymmetric) (u v : H) :
    opNormSq A (u - v) = opNormSq A u - 2 * ⟪u, A v⟫_ℝ + opNormSq A v := by
  rw [sub_eq_add_neg, opNormSq_add hA u (-v), map_neg, inner_neg_right, opNormSq_neg]; ring
/-- Nonnegativity of `opNormSq A v` when `A` is positive semidefinite. -/
theorem opNormSq_nonneg {A : H →L[ℝ] H} (hA : A.IsPositive) (v : H) : 0 ≤ opNormSq A v := by
  rw [opNormSq_def]; exact hA.inner_nonneg_right v
/-- Every symmetric positive definite operator on a real Hilbert space is positive. -/
theorem isPositive_of_isSPD [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A) :
    A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  exact ⟨hA.isSelfAdjoint, fun x ↦ by rw [← hA.inner_symm]; exact hA.inner_nonneg x⟩
/-- Nonnegativity of `opNormSq A v` for a symmetric positive definite operator `A`. -/
theorem opNormSq_nonneg_of_isSPD [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (v : H) : 0 ≤ opNormSq A v := by rw [opNormSq_def]; exact hA.inner_nonneg v
/-- Operator Cauchy–Schwarz inequality `|⟪u, A v⟫_ℝ| ≤ √(opNormSq A u) * √(opNormSq A v)`. -/
theorem inner_op_le_sqrt_opNormSq {A : H →L[ℝ] H} (hA : A.IsPositive) (u v : H) :
    |⟪u, A v⟫_ℝ| ≤ √(opNormSq A u) * √(opNormSq A v) := by
  have hq (t : ℝ) : 0 ≤ opNormSq A v * (t * t) + 2 * ⟪u, A v⟫_ℝ * t + opNormSq A u := by
    have h := opNormSq_nonneg hA (u + t • v)
    rw [opNormSq_add hA.isSymmetric, map_smul, inner_smul_right, opNormSq_smul] at h; linarith
  have hsq : ⟪u, A v⟫_ℝ ^ 2 ≤ opNormSq A u * opNormSq A v := by
    have hd := discrim_le_zero hq; rw [discrim] at hd; linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (opNormSq_nonneg hA u)]; exact Real.sqrt_le_sqrt hsq
/-- Triangle inequality for the operator seminorm `v ↦ √(opNormSq A v)` of a positive operator. -/
theorem sqrt_opNormSq_add_le {A : H →L[ℝ] H} (hA : A.IsPositive) (u v : H) :
    √(opNormSq A (u + v)) ≤ √(opNormSq A u) + √(opNormSq A v) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [opNormSq_add hA.isSymmetric, add_sq, Real.sq_sqrt (opNormSq_nonneg hA u),
    Real.sq_sqrt (opNormSq_nonneg hA v)]
  linarith [le_abs_self ⟪u, A v⟫_ℝ, inner_op_le_sqrt_opNormSq hA u v]
/-- Reverse triangle inequality `√(opNormSq A u) - √(opNormSq A v) ≤ √(opNormSq A (u - v))`. -/
theorem sqrt_opNormSq_sub_ge {A : H →L[ℝ] H} (hA : A.IsPositive) (u v : H) :
    √(opNormSq A u) - √(opNormSq A v) ≤ √(opNormSq A (u - v)) := by
  have h := sqrt_opNormSq_add_le hA (u - v) v; rw [sub_add_cancel] at h; linarith
/-- Quadratic parallelogram bound `opNormSq A (u + v) ≤ 2 * opNormSq A u + 2 * opNormSq A v`. -/
theorem opNormSq_add_le_two_mul {A : H →L[ℝ] H} (hA : A.IsPositive) (u v : H) :
    opNormSq A (u + v) ≤ 2 * opNormSq A u + 2 * opNormSq A v := by
  linarith [opNormSq_add hA.isSymmetric u v, opNormSq_sub hA.isSymmetric u v,
    opNormSq_nonneg hA (u - v)]
section EmpiricalLosses
variable (T : H →L[ℝ] H) (θStar : H)
/-- Empirical quadratic objective `F(θ) = (1 / 2) * opNormSq T (θ - θStar) + cst`. -/
noncomputable def empiricalLoss (cst : ℝ) (θ : H) : ℝ := (1 / 2 : ℝ) * opNormSq T (θ - θStar) + cst
/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def (cst : ℝ) (θ : H) :
    empiricalLoss T θStar cst θ = (1 / 2 : ℝ) * opNormSq T (θ - θStar) + cst := by rfl
/-- Excess empirical quadratic loss `(1 / 2) * opNormSq T (θ - θStar)` with zero constant offset. -/
noncomputable def empiricalQuadLoss (θ : H) : ℝ := (1 / 2 : ℝ) * opNormSq T (θ - θStar)
/-- Definitional unfolding of `empiricalQuadLoss`. -/
theorem empiricalQuadLoss_def (θ : H) :
    empiricalQuadLoss T θStar θ = (1 / 2 : ℝ) * opNormSq T (θ - θStar) := by rfl
/-- Decomposition `empiricalLoss T θStar cst θ = empiricalQuadLoss T θStar θ + cst`. -/
theorem empiricalLoss_eq_quadLoss_add (cst : ℝ) (θ : H) :
    empiricalLoss T θStar cst θ = empiricalQuadLoss T θStar θ + cst := by rfl
/-- Evaluation of `empiricalLoss` at the minimizer `θStar`. -/
@[simp, grind =] theorem empiricalLoss_self (cst : ℝ) : empiricalLoss T θStar cst θStar = cst := by
  simp [empiricalLoss_def]
/-- Evaluation of `empiricalQuadLoss` at `θStar`. -/
@[simp, grind =] theorem empiricalQuadLoss_self : empiricalQuadLoss T θStar θStar = 0 := by
  simp [empiricalQuadLoss_def]
end EmpiricalLosses
/-- Nonnegativity of `empiricalQuadLoss` for a positive operator `T`. -/
theorem empiricalQuadLoss_nonneg {T : H →L[ℝ] H} (hT : T.IsPositive) (θStar θ : H) :
    0 ≤ empiricalQuadLoss T θStar θ := by
  rw [empiricalQuadLoss_def]; exact mul_nonneg (by positivity) (opNormSq_nonneg hT _)
/-- Population excess quadratic risk `R(θ) = (1 / 2) * opNormSq U (θ - νStar)`. -/
noncomputable def populationLoss (U : H →L[ℝ] H) (νStar θ : H) : ℝ :=
  (1 / 2 : ℝ) * opNormSq U (θ - νStar)
/-- Definitional unfolding of `populationLoss`. -/
theorem populationLoss_def (U : H →L[ℝ] H) (νStar θ : H) :
    populationLoss U νStar θ = (1 / 2 : ℝ) * opNormSq U (θ - νStar) := by rfl
/-- Evaluation of `populationLoss` at the population minimizer `νStar`. -/
@[simp, grind =] theorem populationLoss_self (U : H →L[ℝ] H) (νStar : H) :
    populationLoss U νStar νStar = 0 := by simp [populationLoss_def]
/-- Nonnegativity of `populationLoss` for a positive operator `U`. -/
theorem populationLoss_nonneg {U : H →L[ℝ] H} (hU : U.IsPositive) (νStar θ : H) :
    0 ≤ populationLoss U νStar θ := by
  rw [populationLoss_def]; exact mul_nonneg (by positivity) (opNormSq_nonneg hU _)
/-- Exact Fréchet gradient `T (θ - θStar)` of `empiricalLoss T θStar cst` at `θ`. -/
theorem hasGradientAt_empiricalLoss [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (θStar : H) (cst : ℝ) (θ : H) :
    HasGradientAt (empiricalLoss T θStar cst) (T (θ - θStar)) θ := by
  have hsymm : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hfun : empiricalLoss T θStar cst = fun y : H ↦
      ((1 / 2 : ℝ) * opNormSq T θStar + cst) + Optimization.quadraticEnergy T (T θStar) y := by
    ext y; simp only [empiricalLoss_def, opNormSq_sub hsymm, Optimization.quadraticEnergy_def,
      opNormSq_def]; ring
  rw [hfun, map_sub, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.mp
    (Optimization.hasGradientAt_quadraticEnergy hT (T θStar) θ)).const_add _
/-- For an SPD operator `T`, `θ` globally minimizes `empiricalLoss T θStar cst` iff `θ = θStar`. -/
theorem isMinOn_empiricalLoss_iff [CompleteSpace H] {T : H →L[ℝ] H} (hT : Optimization.IsSPD T)
    (θStar : H) (cst : ℝ) (θ : H) :
    IsMinOn (empiricalLoss T θStar cst) Set.univ θ ↔ θ = θStar := by
  refine ⟨fun hmin ↦ ?_, fun hθ y _ ↦ ?_⟩
  · have hle : empiricalLoss T θStar cst θ ≤ empiricalLoss T θStar cst θStar :=
      hmin (Set.mem_univ θStar)
    rw [empiricalLoss_self, empiricalLoss_def, opNormSq_def] at hle
    exact sub_eq_zero.mp (hT.inner_eq_zero_iff.mp (by linarith [hT.inner_nonneg (θ - θStar)]))
  · rw [hθ]; change empiricalLoss T θStar cst θStar ≤ empiricalLoss T θStar cst y
    rw [empiricalLoss_self, empiricalLoss_def]; linarith [opNormSq_nonneg_of_isSPD hT (y - θStar)]
end QuadraticForms

section RidgeRegression
variable {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
/-- Finite-dimensional ridge regression objective on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ridgeEmpiricalRisk (y : Fin n → ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * ((∑ j : Fin d, X i j * θ j) - y i) ^ 2 +
    (lam / 2) * ‖θ‖ ^ 2
/-- Definitional unfolding of `ridgeEmpiricalRisk`. -/
theorem ridgeEmpiricalRisk_def (y : Fin n → ℝ) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ridgeEmpiricalRisk X y lam θ = (1 / (n : ℝ)) *
      ∑ i : Fin n, (1 / 2 : ℝ) * ((∑ j : Fin d, X i j * θ j) - y i) ^ 2 +
      (lam / 2) * ‖θ‖ ^ 2 := by rfl
/-- True ridge regression Hessian operator `(1 / n) • (Xᵀ X) + lam • I`. -/
noncomputable def ridgeOperator (lam : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • (Xᵀ * X).toEuclideanLin.toContinuousLinearMap +
    lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
/-- Definitional unfolding of `ridgeOperator`. -/
theorem ridgeOperator_def (lam : ℝ) :
    ridgeOperator X lam = (1 / (n : ℝ)) • (Xᵀ * X).toEuclideanLin.toContinuousLinearMap +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by rfl
private lemma gram_eq_adjoint_comp : (Xᵀ * X).toEuclideanLin.toContinuousLinearMap =
    X.toEuclideanLin.toContinuousLinearMap.adjoint.comp X.toEuclideanLin.toContinuousLinearMap := by
  rw [Optimization.adjoint_toEuclideanCLM]
  ext v j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma opNormSq_ridgeOperator (lam : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    opNormSq (ridgeOperator X lam) θ =
      (1 / (n : ℝ)) * ‖X.toEuclideanLin.toContinuousLinearMap θ‖ ^ 2 + lam * ‖θ‖ ^ 2 := by
  rw [opNormSq_def, ridgeOperator_def, gram_eq_adjoint_comp, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- For every `lam > 0`, `ridgeOperator X lam` is SPD on `EuclideanSpace ℝ (Fin d)`. -/
theorem isSPD_ridgeOperator {lam : ℝ} (hlam : 0 < lam) :
    Optimization.IsSPD (ridgeOperator X lam) := by
  have hGram : IsSelfAdjoint (Xᵀ * X).toEuclideanLin.toContinuousLinearMap :=
    gram_eq_adjoint_comp X ▸ (ContinuousLinearMap.isPositive_adjoint_comp_self _).isSelfAdjoint
  refine ⟨ridgeOperator_def X lam ▸ ((IsSelfAdjoint.all _).smul hGram).add
    ((IsSelfAdjoint.all lam).smul Optimization.isSPD_id.isSelfAdjoint), fun θ hθ ↦ ?_⟩
  rw [← opNormSq_def, opNormSq_ridgeOperator]
  have hnorm : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ); positivity
/-- Completion of squares for finite-dimensional ridge regression when `lam > 0`. -/
theorem ridgeEmpiricalRisk_eq_empiricalLoss (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ θStar : EuclideanSpace ℝ (Fin d), ∃ cst : ℝ,
      ridgeOperator X lam θStar =
        (1 / (n : ℝ)) • (Xᵀ).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 y) ∧
      ∀ θ : EuclideanSpace ℝ (Fin d),
        ridgeEmpiricalRisk X y lam θ = empiricalLoss (ridgeOperator X lam) θStar cst θ := by
  let Xv := X.toEuclideanLin.toContinuousLinearMap; let yv := WithLp.toLp 2 y
  let b : EuclideanSpace ℝ (Fin d) := (1 / (n : ℝ)) • (Xᵀ).toEuclideanLin.toContinuousLinearMap yv
  have hT := isSPD_ridgeOperator X hlam
  obtain ⟨θStar, hθStar⟩ := (LinearMap.injective_iff_surjective.mp hT.injective :
    Function.Surjective (ridgeOperator X lam).toLinearMap) b
  refine ⟨θStar, (1 / (2 * (n : ℝ))) * ‖yv‖ ^ 2 -
    (1 / 2 : ℝ) * opNormSq (ridgeOperator X lam) θStar, hθStar, fun θ ↦ ?_⟩
  have hsum : ∑ i : Fin n, (1 / 2 : ℝ) * ((∑ j : Fin d, X i j * θ j) - y i) ^ 2 =
      (1 / 2 : ℝ) * ‖Xv θ - yv‖ ^ 2 := by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Xv, yv, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  have hb : ⟪θ, b⟫_ℝ = (1 / (n : ℝ)) * ⟪Xv θ, yv⟫_ℝ := by
    dsimp only [b]; rw [inner_smul_right, ← Optimization.adjoint_toEuclideanCLM,
      ContinuousLinearMap.adjoint_inner_right]
  have hquad : opNormSq (ridgeOperator X lam) (θ - θStar) = opNormSq (ridgeOperator X lam) θ -
      2 * ⟪θ, b⟫_ℝ + opNormSq (ridgeOperator X lam) θStar := by
    rw [opNormSq_sub (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.isSelfAdjoint)]
    change _ - 2 * ⟪θ, (ridgeOperator X lam).toLinearMap θStar⟫_ℝ + _ = _; rw [hθStar]
  rw [ridgeEmpiricalRisk_def, empiricalLoss_def, hsum, norm_sub_sq_real, hquad,
    opNormSq_ridgeOperator, hb]; ring
end RidgeRegression

section GradientDescent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section IterDefs
variable (T : H →L[ℝ] H) (θStar : H) (η : ℝ)
/-- Single constant-step gradient descent update `θ ↦ θ - η • T (θ - θStar)`. -/
def gdStep (θ : H) : H := θ - η • T (θ - θStar)
/-- Definitional unfolding of `gdStep`. -/
theorem gdStep_def (θ : H) : gdStep T θStar η θ = θ - η • T (θ - θStar) := by rfl
/-- Fixed-point property `gdStep T θStar η θStar = θStar`. -/
@[simp, grind =] theorem gdStep_self : gdStep T θStar η θStar = θStar := by simp [gdStep_def]
/-- Centered single-step residual `gdStep T θStar η θ - θStar = (I - η • T) (θ - θStar)`. -/
theorem gdStep_sub (θ : H) :
    gdStep T θStar η θ - θStar = (ContinuousLinearMap.id ℝ H - η • T) (θ - θStar) := by
  rw [gdStep_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply]; abel
/-- `t`-step gradient descent iterate `θ_t = (gdStep T θStar η)^[t] θ₀`. -/
def gdIter (θ₀ : H) (t : ℕ) : H := (gdStep T θStar η)^[t] θ₀
/-- Definitional unfolding of `gdIter`. -/
theorem gdIter_def (θ₀ : H) (t : ℕ) : gdIter T θStar η θ₀ t = (gdStep T θStar η)^[t] θ₀ := by rfl
/-- Initial iterate `gdIter T θStar η θ₀ 0 = θ₀`. -/
@[simp, grind =] theorem gdIter_zero (θ₀ : H) : gdIter T θStar η θ₀ 0 = θ₀ := by rfl
/-- Step recurrence `gdIter T θStar η θ₀ (t + 1) = gdStep T θStar η (gdIter T θStar η θ₀ t)`. -/
@[simp, grind =] theorem gdIter_succ (θ₀ : H) (t : ℕ) :
    gdIter T θStar η θ₀ (t + 1) = gdStep T θStar η (gdIter T θStar η θ₀ t) :=
  Function.iterate_succ_apply' _ _ _
/-- Operator-power formula `gdIter T θStar η θ₀ t - θStar = ((I - η • T) ^ t) (θ₀ - θStar)`. -/
theorem gdIter_sub_eq (θ₀ : H) (t : ℕ) :
    gdIter T θStar η θ₀ t - θStar = ((ContinuousLinearMap.id ℝ H - η • T) ^ t) (θ₀ - θStar) := by
  induction t with
  | zero => simp
  | succ t ih => rw [gdIter_succ, gdStep_sub, ih, pow_succ', ContinuousLinearMap.mul_def]; rfl
end IterDefs
/-- Subspace invariance of centered gradient descent residuals when `H_n` is `T`-invariant. -/
theorem gdIter_sub_mem_subspace {T : H →L[ℝ] H} {H_n : Submodule ℝ H}
    (hInv : ∀ v ∈ H_n, T v ∈ H_n) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n) (η : ℝ) (t : ℕ) :
    gdIter T θStar η θ₀ t - θStar ∈ H_n := by
  induction t with
  | zero => simpa using h₀
  | succ t ih =>
    rw [gdIter_succ, gdStep_sub, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    exact H_n.sub_mem ih (H_n.smul_mem η (hInv _ ih))
end GradientDescent

section SubspaceSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Symmetry of the SPD subspace compression `reducedOp A H_n.subtypeL` as a linear map. -/
theorem subspaceSymm {A : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
    (hA : Optimization.IsSPD (Optimization.reducedOp A H_n.subtypeL)) :
    (Optimization.reducedOp A H_n.subtypeL : H_n →ₗ[ℝ] H_n).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA.isSelfAdjoint
variable (A : H →L[ℝ] H) (H_n : Submodule ℝ H) [FiniteDimensional ℝ H_n]
  (hA : Optimization.IsSPD (Optimization.reducedOp A H_n.subtypeL))
  {n : ℕ} (hn : Module.finrank ℝ H_n = n)
/-- Decreasingly sorted eigenvalues `Fin n → ℝ` of the SPD compression of `A` to `H_n`. -/
noncomputable def subspaceEigenvalues : Fin n → ℝ := (subspaceSymm hA).eigenvalues hn
/-- Definitional unfolding of `subspaceEigenvalues`. -/
theorem subspaceEigenvalues_def :
    subspaceEigenvalues A H_n hA hn = (subspaceSymm hA).eigenvalues hn := by rfl
/-- Orthonormal basis of `H_n` of eigenvectors of `reducedOp A H_n.subtypeL`. -/
noncomputable def subspaceEigenbasis : OrthonormalBasis (Fin n) ℝ H_n :=
  (subspaceSymm hA).eigenvectorBasis hn
/-- Definitional unfolding of `subspaceEigenbasis`. -/
theorem subspaceEigenbasis_def :
    subspaceEigenbasis A H_n hA hn = (subspaceSymm hA).eigenvectorBasis hn := by rfl
/-- Ambient vector in `H` corresponding to the `i`-th eigenvector in `subspaceEigenbasis`. -/
noncomputable def ambientEigenvec (i : Fin n) : H := (subspaceEigenbasis A H_n hA hn i : H)
/-- Definitional unfolding of `ambientEigenvec`. -/
theorem ambientEigenvec_def (i : Fin n) :
    ambientEigenvec A H_n hA hn i = (subspaceEigenbasis A H_n hA hn i : H) := by rfl
/-- Every `ambientEigenvec` belongs to `H_n`. -/
theorem ambientEigenvec_mem (i : Fin n) : ambientEigenvec A H_n hA hn i ∈ H_n :=
  (subspaceEigenbasis A H_n hA hn i).2
/-- The eigenvalues `subspaceEigenvalues A H_n hA hn` are sorted in `Antitone` order. -/
theorem subspaceEigenvalues_antitone : Antitone (subspaceEigenvalues A H_n hA hn) :=
  (subspaceSymm hA).eigenvalues_antitone hn
/-- Every eigenvalue of an SPD subspace compression is strictly positive. -/
theorem subspaceEigenvalues_pos (i : Fin n) : 0 < subspaceEigenvalues A H_n hA hn i :=
  eigenvalue_pos_of_pos ((subspaceSymm hA).hasEigenvalue_eigenvalues hn i) fun _ hx ↦ by
    simpa using hA.inner_pos hx
/-- Orthonormality in `H` of the embedded eigenvectors `ambientEigenvec A H_n hA hn`. -/
theorem orthonormal_ambientEigenvec : Orthonormal ℝ (ambientEigenvec A H_n hA hn) := by
  change Orthonormal ℝ (H_n.subtypeₗᵢ ∘ subspaceEigenbasis A H_n hA hn)
  exact H_n.subtypeₗᵢ.orthonormal_comp_iff.mpr (subspaceEigenbasis A H_n hA hn).orthonormal
/-- Each `ambientEigenvec` has unit norm in `H`. -/
@[simp, grind =] theorem norm_ambientEigenvec (i : Fin n) : ‖ambientEigenvec A H_n hA hn i‖ = 1 :=
  (orthonormal_ambientEigenvec A H_n hA hn).1 i
/-- Basis expansion in `H` of any vector `v ∈ H_n` along `ambientEigenvec`. -/
theorem eq_sum_ambientEigenvec {v : H} (hv : v ∈ H_n) :
    v = ∑ i : Fin n, ⟪v, ambientEigenvec A H_n hA hn i⟫_ℝ • ambientEigenvec A H_n hA hn i := by
  have hcoe := congr_arg H_n.subtype ((subspaceEigenbasis A H_n hA hn).sum_repr' ⟨v, hv⟩)
  rw [map_sum] at hcoe; refine hcoe.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, Submodule.coe_inner, real_inner_comm]; rfl
/-- Parseval identity `‖v‖ ^ 2 = ∑ i, ⟪v, ambientEigenvec A H_n hA hn i⟫_ℝ ^ 2` for `v ∈ H_n`. -/
theorem norm_sq_eq_sum_ambientEigenvec {v : H} (hv : v ∈ H_n) :
    ‖v‖ ^ 2 = ∑ i : Fin n, ⟪v, ambientEigenvec A H_n hA hn i⟫_ℝ ^ 2 := by
  have hp := (subspaceEigenbasis A H_n hA hn).sum_sq_norm_inner_right ⟨v, hv⟩
  change (∑ i : Fin n, ‖⟪subspaceEigenbasis A H_n hA hn i, ⟨v, hv⟩⟫_ℝ‖ ^ 2) = ‖v‖ ^ 2 at hp
  rw [← hp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Submodule.coe_inner, real_inner_comm, ambientEigenvec_def]
/-- Spectral diagonalization of `opNormSq A v` for `v ∈ H_n` without requiring `A`-invariance. -/
theorem opNormSq_eq_sum_subspaceEigenvalues {v : H} (hv : v ∈ H_n) :
    opNormSq A v = ∑ i : Fin n,
      subspaceEigenvalues A H_n hA hn i * ⟪v, ambientEigenvec A H_n hA hn i⟫_ℝ ^ 2 := by
  let v' : H_n := ⟨v, hv⟩; let b := subspaceEigenbasis A H_n hA hn
  have hv' : v' = ∑ i : Fin n, ⟪v, ambientEigenvec A H_n hA hn i⟫_ℝ • b i :=
    (b.sum_repr' v').symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.coe_inner, real_inner_comm]; rfl)
  have hred : opNormSq A v = ⟪v', Optimization.reducedOp A H_n.subtypeL v'⟫_ℝ := by
    simpa [opNormSq_def] using (Optimization.inner_reducedOp_right A H_n.subtypeL v' v').symm
  rw [hred]; conv_lhs => rw [hv']
  rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : Optimization.reducedOp A H_n.subtypeL (b j) =
      subspaceEigenvalues A H_n hA hn j • b j := (subspaceSymm hA).apply_eigenvectorBasis hn j
  have horth (i : Fin n) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  rw [map_smul, inner_smul_right, sum_inner, heig]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, horth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
/-- Lower Rayleigh bound `σ_{n-1} * ‖v‖ ^ 2 ≤ opNormSq A v` for `v ∈ H_n` and `0 < n`. -/
theorem opNormSq_ge_last_subspaceEigenvalue (hn_pos : 0 < n) {v : H} (hv : v ∈ H_n) :
    subspaceEigenvalues A H_n hA hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ * ‖v‖ ^ 2 ≤
      opNormSq A v := by
  rw [norm_sq_eq_sum_ambientEigenvec A H_n hA hn hv, Finset.mul_sum,
    opNormSq_eq_sum_subspaceEigenvalues A H_n hA hn hv]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (subspaceEigenvalues_antitone A H_n hA hn (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
    (sq_nonneg _)
/-- Upper Rayleigh bound `opNormSq A v ≤ σ₀ * ‖v‖ ^ 2` for `v ∈ H_n` and `0 < n`. -/
theorem opNormSq_le_first_subspaceEigenvalue (hn_pos : 0 < n) {v : H} (hv : v ∈ H_n) :
    opNormSq A v ≤ subspaceEigenvalues A H_n hA hn ⟨0, hn_pos⟩ * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_ambientEigenvec A H_n hA hn hv, Finset.mul_sum,
    opNormSq_eq_sum_subspaceEigenvalues A H_n hA hn hv]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (subspaceEigenvalues_antitone A H_n hA hn (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) (sq_nonneg _)
/-- Spectral representation of `empiricalQuadLoss` when `v - θStar ∈ H_n`. -/
theorem empiricalQuadLoss_eq_sum_eigen {θStar v : H} (hv : v - θStar ∈ H_n) :
    empiricalQuadLoss A θStar v = (1 / 2 : ℝ) * ∑ i : Fin n,
      subspaceEigenvalues A H_n hA hn i * ⟪v - θStar, ambientEigenvec A H_n hA hn i⟫_ℝ ^ 2 := by
  rw [empiricalQuadLoss_def, opNormSq_eq_sum_subspaceEigenvalues A H_n hA hn hv]
end SubspaceSpectral

section InvariantSubspaceGD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
/-- Under `T`-invariance of `H_n`, each `ambientEigenvec` is an eigenvector of ambient `T`. -/
theorem apply_ambientEigenvec (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL))
    (hInv : ∀ v ∈ H_n, T v ∈ H_n) {n : ℕ} (hn : Module.finrank ℝ H_n = n) (i : Fin n) :
    T (ambientEigenvec T H_n hT hn i) =
      subspaceEigenvalues T H_n hT hn i • ambientEigenvec T H_n hT hn i := by
  let e := subspaceEigenbasis T H_n hT hn i; let σ := subspaceEigenvalues T H_n hT hn i
  let d : H_n := ⟨T (e : H) - σ • (e : H), H_n.sub_mem (hInv _ e.2) (H_n.smul_mem σ e.2)⟩
  have heig : Optimization.reducedOp T H_n.subtypeL e = σ • e :=
    (subspaceSymm hT).apply_eigenvectorBasis hn i
  have h1 : ⟪(d : H), T (e : H)⟫_ℝ = ⟪d, Optimization.reducedOp T H_n.subtypeL e⟫_ℝ := by
    simpa using (Optimization.inner_reducedOp_right T H_n.subtypeL d e).symm
  have hd0 : ⟪(d : H), (d : H)⟫_ℝ = 0 := by
    change ⟪(d : H), T (e : H) - σ • (e : H)⟫_ℝ = 0
    rw [inner_sub_right, h1, heig, Submodule.coe_inner, Submodule.coe_smul, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
/-- Eigencomponent dynamics `⟪θ_t - θStar, e_i⟫ = (1 - η * σ_i)^t ⟪θ₀ - θStar, e_i⟫` under
`T`-invariance of `H_n` and `θ₀ - θStar ∈ H_n`. -/
theorem inner_gdIter_sub_ambientEigenvec
    (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL))
    (hInv : ∀ v ∈ H_n, T v ∈ H_n) {n : ℕ} (hn : Module.finrank ℝ H_n = n)
    {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n) (η : ℝ) (t : ℕ) (i : Fin n) :
    ⟪gdIter T θStar η θ₀ t - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ =
      (1 - η * subspaceEigenvalues T H_n hT hn i) ^ t *
        ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    let d := gdIter T θStar η θ₀ t - θStar
    let d' : H_n := ⟨d, gdIter_sub_mem_subspace hInv h₀ η t⟩
    let e' := subspaceEigenbasis T H_n hT hn i
    have hsymm : ⟪T d, ambientEigenvec T H_n hT hn i⟫_ℝ =
        ⟪d, T (ambientEigenvec T H_n hT hn i)⟫_ℝ := by
      have h1 : ⟪(e' : H), T (d' : H)⟫_ℝ = ⟪e', Optimization.reducedOp T H_n.subtypeL d'⟫_ℝ := by
        simpa using (Optimization.inner_reducedOp_right T H_n.subtypeL e' d').symm
      have h2 : ⟪d', Optimization.reducedOp T H_n.subtypeL e'⟫_ℝ = ⟪(d' : H), T (e' : H)⟫_ℝ := by
        simpa using Optimization.inner_reducedOp_right T H_n.subtypeL d' e'
      exact (real_inner_comm _ _).trans ((h1.trans (hT.inner_symm e' d')).trans
        ((real_inner_comm _ _).trans h2))
    rw [gdIter_succ, gdStep_sub, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_left, inner_smul_left]
    change ⟪d, ambientEigenvec T H_n hT hn i⟫_ℝ -
      starRingEnd ℝ η * ⟪T d, ambientEigenvec T H_n hT hn i⟫_ℝ = _
    rw [conj_trivial, hsymm, apply_ambientEigenvec hT hInv hn i, inner_smul_right,
      show d = gdIter T θStar η θ₀ t - θStar from rfl, ih, pow_succ]; ring
end InvariantSubspaceGD

section AttenuationAndThresholds
/-- Spectral condition number `σ ⟨0, hn⟩ / σ ⟨n - 1, _⟩` of a spectrum `σ : Fin n → ℝ`. -/
noncomputable def condNum {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) : ℝ :=
  σ ⟨0, hn⟩ / σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
/-- Definitional unfolding of `condNum`. -/
theorem condNum_def {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) :
    condNum hn σ = σ ⟨0, hn⟩ / σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by rfl
/-- An antitone positive spectrum has condition number at least `1`. -/
theorem condNum_ge_one {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ} (hAnti : Antitone σ)
    (hpos : 0 < σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) : 1 ≤ condNum hn σ := by
  rw [condNum_def, one_le_div hpos]; exact hAnti (Fin.mk_le_mk.mpr (Nat.zero_le _))
/-- Per-step spectral attenuation factor `|1 - η * s|` at step size `η` and eigenvalue `s`. -/
def attenuation (η s : ℝ) : ℝ := |1 - η * s|
/-- Definitional unfolding of `attenuation`. -/
theorem attenuation_def (η s : ℝ) : attenuation η s = |1 - η * s| := by rfl
/-- Nonnegativity of `attenuation`. -/
@[simp] theorem attenuation_nonneg (η s : ℝ) : 0 ≤ attenuation η s := by
  rw [attenuation_def]; exact abs_nonneg _
/-- Square of `(1 - η * s) ^ t` as `attenuation η s ^ (2 * t)`. -/
theorem sq_one_sub_mul_pow (η s : ℝ) (t : ℕ) :
    ((1 - η * s) ^ t) ^ 2 = attenuation η s ^ (2 * t) := by
  rw [← sq_abs, abs_pow, ← attenuation_def, ← pow_mul, mul_comm]
/-- Step-size regime `0 < η_s < 2 / (σ₀ + σ_{n-1}) < η_b < 2 / σ₀`. -/
def StepSizeRange {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) (η_s η_b : ℝ) : Prop :=
  0 < η_s ∧ η_s < 2 / (σ ⟨0, hn⟩ + σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ∧
    2 / (σ ⟨0, hn⟩ + σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) < η_b ∧ η_b < 2 / σ ⟨0, hn⟩
/-- Simp and grind characterization of `StepSizeRange`. -/
@[simp, grind =] theorem stepSizeRange_iff {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) (η_s η_b : ℝ) :
    StepSizeRange hn σ η_s η_b ↔
      0 < η_s ∧ η_s < 2 / (σ ⟨0, hn⟩ + σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ∧
        2 / (σ ⟨0, hn⟩ + σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) < η_b ∧
        η_b < 2 / σ ⟨0, hn⟩ := by rfl
private lemma attenuation_lt_one_aux {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ} (hAnti : Antitone σ)
    (hpos : ∀ i, 0 < σ i) {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2 / σ ⟨0, hn⟩) (i : Fin n) :
    attenuation η (σ i) < 1 := by
  rw [attenuation_def, abs_lt]
  have hle : σ i ≤ σ ⟨0, hn⟩ := hAnti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hprod : η * σ ⟨0, hn⟩ < 2 := (lt_div_iff₀ (hpos _)).mp hη2
  exact ⟨by nlinarith [hpos i], by nlinarith [hpos i]⟩
/-- Under `StepSizeRange`, both `attenuation η_s (σ i) < 1` and `attenuation η_b (σ i) < 1`. -/
theorem attenuation_lt_one_of_stepSizeRange {n : ℕ} (hn : 0 < n) {σ : Fin n → ℝ}
    (hAnti : Antitone σ) (hpos : ∀ i, 0 < σ i) {η_s η_b : ℝ}
    (hStep : StepSizeRange hn σ η_s η_b) (i : Fin n) :
    attenuation η_s (σ i) < 1 ∧ attenuation η_b (σ i) < 1 := by
  rw [stepSizeRange_iff] at hStep
  exact ⟨attenuation_lt_one_aux hn hAnti hpos hStep.1
      (hStep.2.1.trans (hStep.2.2.1.trans hStep.2.2.2)) i,
    attenuation_lt_one_aux hn hAnti hpos (hStep.1.trans (hStep.2.1.trans hStep.2.2.1))
      hStep.2.2.2 i⟩
private lemma abs_one_sub_mul_le_max {η a b s : ℝ} (hη : 0 ≤ η) (has : a ≤ s) (hsb : s ≤ b) :
    |1 - η * s| ≤ max |1 - η * b| |1 - η * a| :=
  abs_le.mpr ⟨by nlinarith [neg_abs_le (1 - η * b), le_max_left |1 - η * b| |1 - η * a|],
    by nlinarith [le_abs_self (1 - η * a), le_max_right |1 - η * b| |1 - η * a|]⟩
section SecondAttenuationAndThresholdDefs
variable {n : ℕ} (hn2 : 2 ≤ n) (σ : Fin n → ℝ)
/-- Second-largest attenuation `max |1 - η_b * σ₁| |1 - η_b * σ_{n-1}|` for `η_b` (`2 ≤ n`). -/
def barAb (η_b : ℝ) : ℝ :=
  max (attenuation η_b (σ ⟨1, hn2⟩)) (attenuation η_b (σ ⟨n - 1, by omega⟩))
/-- Definitional unfolding of `barAb`. -/
theorem barAb_def (η_b : ℝ) : barAb hn2 σ η_b =
    max (attenuation η_b (σ ⟨1, hn2⟩)) (attenuation η_b (σ ⟨n - 1, by omega⟩)) := by rfl
/-- Repaired second-largest attenuation `max |1 - η_s * σ₀| |1 - η_s * σ_{n-2}|` for `η_s`. -/
def barAs (η_s : ℝ) : ℝ :=
  max (attenuation η_s (σ ⟨0, by omega⟩)) (attenuation η_s (σ ⟨n - 2, by omega⟩))
/-- Definitional unfolding of `barAs`. -/
theorem barAs_def (η_s : ℝ) : barAs hn2 σ η_s =
    max (attenuation η_s (σ ⟨0, by omega⟩)) (attenuation η_s (σ ⟨n - 2, by omega⟩)) := by rfl
/-- Unclipped subleading expression `1 - η_s * σ_{n-2}` without leading-mode maximum. -/
def paperBarAs (η_s : ℝ) : ℝ := 1 - η_s * σ ⟨n - 2, by omega⟩
/-- Definitional unfolding of `paperBarAs`. -/
theorem paperBarAs_def (η_s : ℝ) : paperBarAs hn2 σ η_s = 1 - η_s * σ ⟨n - 2, by omega⟩ := by rfl
/-- Large-step target accuracy threshold ensuring leading-eigenvector concentration at `t_b`. -/
noncomputable def alpha1Big (κ_U η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ⟨0, by omega⟩ * ι ⟨0, by omega⟩ ^ 2 *
    Real.exp (-(Real.log (1 / (η_b * σ ⟨0, by omega⟩ - 1)) /
      Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)) *
      Real.log ((normSq / ι ⟨0, by omega⟩ ^ 2) * (4 * (n : ℝ) * κ_U)))
/-- Definitional unfolding of `alpha1Big`. -/
theorem alpha1Big_def (κ_U η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) :
    alpha1Big hn2 σ κ_U η_b ι normSq = (1 / 2 : ℝ) * σ ⟨0, by omega⟩ * ι ⟨0, by omega⟩ ^ 2 *
      Real.exp (-(Real.log (1 / (η_b * σ ⟨0, by omega⟩ - 1)) /
        Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)) *
        Real.log ((normSq / ι ⟨0, by omega⟩ ^ 2) * (4 * (n : ℝ) * κ_U))) := by rfl
/-- Small-step target accuracy threshold ensuring trailing-eigenvector concentration at `t_s`. -/
noncomputable def alpha1Small (κ_U η_s : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ * ι ⟨n - 1, by omega⟩ ^ 2 * Real.exp
    (-(Real.log (1 / (1 - η_s * σ ⟨n - 1, by omega⟩)) /
      Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s)) *
      Real.log ((normSq / ι ⟨n - 1, by omega⟩ ^ 2) *
        max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ)))
/-- Definitional unfolding of `alpha1Small`. -/
theorem alpha1Small_def (κ_U η_s : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) :
    alpha1Small hn2 σ κ_U η_s ι normSq = (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ *
      ι ⟨n - 1, by omega⟩ ^ 2 * Real.exp (-(Real.log (1 / (1 - η_s * σ ⟨n - 1, by omega⟩)) /
        Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s)) *
        Real.log ((normSq / ι ⟨n - 1, by omega⟩ ^ 2) *
          max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ))) := by rfl
/-- Combined repaired target accuracy threshold `min alpha1Big alpha1Small`. -/
noncomputable def alpha1 (κ_U η_s η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) : ℝ :=
  min (alpha1Big hn2 σ κ_U η_b ι normSq) (alpha1Small hn2 σ κ_U η_s ι normSq)
/-- Definitional unfolding of `alpha1`. -/
theorem alpha1_def (κ_U η_s η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) :
    alpha1 hn2 σ κ_U η_s η_b ι normSq =
      min (alpha1Big hn2 σ κ_U η_b ι normSq) (alpha1Small hn2 σ κ_U η_s ι normSq) := by rfl
/-- Alternative accuracy formula with trailing prefactor and additive reciprocal terms in `log`. -/
noncomputable def paperAlpha1 (κ_U η_s η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ * ι ⟨n - 1, by omega⟩ ^ 2 *
    Real.exp (-Real.log (normSq * max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ) *
        max (1 / ι ⟨0, by omega⟩ ^ 2) (1 / ι ⟨n - 1, by omega⟩ ^ 2) +
        1 / (1 - η_s * σ ⟨n - 1, by omega⟩) + 1 / (η_b * σ ⟨0, by omega⟩ - 1)) /
      min (Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / (1 - η_s * σ ⟨n - 2, by omega⟩)))
        (Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)))
/-- Definitional unfolding of `paperAlpha1`. -/
theorem paperAlpha1_def (κ_U η_s η_b : ℝ) (ι : Fin n → ℝ) (normSq : ℝ) :
    paperAlpha1 hn2 σ κ_U η_s η_b ι normSq = (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ *
      ι ⟨n - 1, by omega⟩ ^ 2 * Real.exp (-Real.log (normSq *
        max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ) *
        max (1 / ι ⟨0, by omega⟩ ^ 2) (1 / ι ⟨n - 1, by omega⟩ ^ 2) +
        1 / (1 - η_s * σ ⟨n - 1, by omega⟩) + 1 / (η_b * σ ⟨0, by omega⟩ - 1)) /
      min (Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / (1 - η_s * σ ⟨n - 2, by omega⟩)))
        (Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b))) := by rfl
end SecondAttenuationAndThresholdDefs
section SecondAttenuationOrder
variable {n : ℕ} (hn2 : 2 ≤ n) {σ : Fin n → ℝ}
/-- Under `StepSizeRange` and strictly decreasing positive eigenvalues (`2 ≤ n`), `1 / σ₀ < η_b`. -/
theorem one_div_first_lt_big_of_stepSizeRange (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    {η_s η_b : ℝ} (hStep : StepSizeRange (by omega) σ η_s η_b) : 1 / σ ⟨0, by omega⟩ < η_b := by
  rw [stepSizeRange_iff] at hStep
  have hlt : σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩ := hStrict (Fin.mk_lt_mk.mpr (by omega))
  exact ((div_lt_div_iff₀ (hpos _) (add_pos (hpos _) (hpos _))).mpr (by linarith)).trans
    hStep.2.2.1
/-- Sign-alternation inequality `1 - η_b * σ₀ < 0` along the leading eigendirection. -/
theorem one_sub_big_mul_first_lt_zero (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
    {η_s η_b : ℝ} (hStep : StepSizeRange (by omega) σ η_s η_b) :
    1 - η_b * σ ⟨0, by omega⟩ < 0 := by
  have h := one_div_first_lt_big_of_stepSizeRange hn2 hStrict hpos hStep
  linarith [(div_lt_iff₀ (hpos _)).mp h]
/-- Explicit positive evaluation `attenuation η_b (σ₀) = η_b * σ₀ - 1` for the large step size. -/
theorem attenuation_big_first_eq (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i) {η_s η_b : ℝ}
    (hStep : StepSizeRange (by omega) σ η_s η_b) :
    attenuation η_b (σ ⟨0, by omega⟩) = η_b * σ ⟨0, by omega⟩ - 1 ∧
      0 < η_b * σ ⟨0, by omega⟩ - 1 := by
  have hneg := one_sub_big_mul_first_lt_zero hn2 hStrict hpos hStep
  rw [attenuation_def, abs_of_neg hneg]; exact ⟨by ring, by linarith⟩
/-- Upper bound `attenuation η_b (σ i) ≤ barAb hn2 σ η_b` for every non-leading index `i.1 ≠ 0`. -/
theorem attenuation_le_barAb (hAnti : Antitone σ) {η_b : ℝ} (hηb : 0 ≤ η_b)
    {i : Fin n} (hi : i.1 ≠ 0) : attenuation η_b (σ i) ≤ barAb hn2 σ η_b := by
  rw [attenuation_def, barAb_def, attenuation_def, attenuation_def]
  exact abs_one_sub_mul_le_max hηb (hAnti (Fin.mk_le_mk.mpr (by omega)))
    (hAnti (Fin.mk_le_mk.mpr (by omega)))
/-- Strict dominance `barAb hn2 σ η_b < attenuation η_b (σ₀)` for the large step size. -/
theorem barAb_lt_attenuation_first (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i) {η_s η_b : ℝ}
    (hStep : StepSizeRange (by omega) σ η_s η_b) :
    barAb hn2 σ η_b < attenuation η_b (σ ⟨0, by omega⟩) := by
  rw [(attenuation_big_first_eq hn2 hStrict hpos hStep).1, barAb_def, max_lt_iff]
  rw [stepSizeRange_iff] at hStep
  have h2lt := (div_lt_iff₀ (add_pos (hpos _) (hpos _))).mp hStep.2.2.1
  have hηb : 0 < η_b := hStep.1.trans (hStep.2.1.trans hStep.2.2.1)
  have hdom {j : Fin n} (hj : (⟨0, by omega⟩ : Fin n) < j) :
      attenuation η_b (σ j) < η_b * σ ⟨0, by omega⟩ - 1 := by
    rw [attenuation_def, abs_lt]
    have hge : σ ⟨n - 1, by omega⟩ ≤ σ j := hStrict.antitone (Fin.mk_le_mk.mpr (by omega))
    exact ⟨by nlinarith [hStrict hj], by nlinarith [hStrict hj]⟩
  exact ⟨hdom (Fin.mk_lt_mk.mpr (by omega)), hdom (Fin.mk_lt_mk.mpr (by omega))⟩
/-- Explicit positive evaluation `attenuation η_s (σ_{n-1}) = 1 - η_s * σ_{n-1}` for `η_s`. -/
theorem attenuation_small_last_eq (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i) {η_s η_b : ℝ}
    (hStep : StepSizeRange (by omega) σ η_s η_b) :
    attenuation η_s (σ ⟨n - 1, by omega⟩) = 1 - η_s * σ ⟨n - 1, by omega⟩ ∧
      0 < 1 - η_s * σ ⟨n - 1, by omega⟩ := by
  rw [stepSizeRange_iff] at hStep
  have hlt : σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩ := hStrict (Fin.mk_lt_mk.mpr (by omega))
  have hprod := (lt_div_iff₀ (add_pos (hpos _) (hpos _))).mp hStep.2.1
  have hpos1 : 0 < 1 - η_s * σ ⟨n - 1, by omega⟩ := by nlinarith [hStep.1]
  rw [attenuation_def, abs_of_pos hpos1]; exact ⟨rfl, hpos1⟩
/-- Upper bound `attenuation η_s (σ i) ≤ barAs hn2 σ η_s` for every index `i.1 < n - 1`. -/
theorem attenuation_le_barAs (hAnti : Antitone σ) {η_s : ℝ} (hηs : 0 ≤ η_s)
    {i : Fin n} (hi : i.1 < n - 1) : attenuation η_s (σ i) ≤ barAs hn2 σ η_s := by
  rw [attenuation_def, barAs_def, attenuation_def, attenuation_def]
  exact abs_one_sub_mul_le_max hηs (hAnti (Fin.mk_le_mk.mpr (by omega)))
    (hAnti (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
/-- Strict dominance `barAs hn2 σ η_s < attenuation η_s (σ_{n-1})` for the small step size. -/
theorem barAs_lt_attenuation_last (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i) {η_s η_b : ℝ}
    (hStep : StepSizeRange (by omega) σ η_s η_b) :
    barAs hn2 σ η_s < attenuation η_s (σ ⟨n - 1, by omega⟩) := by
  rw [(attenuation_small_last_eq hn2 hStrict hpos hStep).1, barAs_def, max_lt_iff]
  rw [stepSizeRange_iff] at hStep
  have hprod := (lt_div_iff₀ (add_pos (hpos _) (hpos _))).mp hStep.2.1
  have hdom {j : Fin n} (hj : j < (⟨n - 1, by omega⟩ : Fin n)) :
      attenuation η_s (σ j) < 1 - η_s * σ ⟨n - 1, by omega⟩ := by
    rw [attenuation_def, abs_lt]
    have hle : σ j ≤ σ ⟨0, by omega⟩ := hStrict.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
    exact ⟨by nlinarith [hStep.1, hStrict hj], by nlinarith [hStep.1, hStrict hj]⟩
  exact ⟨hdom (Fin.mk_lt_mk.mpr (by omega)), hdom (Fin.mk_lt_mk.mpr (by omega))⟩
end SecondAttenuationOrder
/-- Strict positivity of `alpha1` when eigenvalues are positive and `ι₀, ι_{n-1} ≠ 0`. -/
theorem alpha1_pos {n : ℕ} (hn2 : 2 ≤ n) {σ : Fin n → ℝ} (hpos : ∀ i, 0 < σ i)
    (κ_U η_s η_b : ℝ) {ι : Fin n → ℝ} (hι0 : ι ⟨0, by omega⟩ ≠ 0)
    (hιn : ι ⟨n - 1, by omega⟩ ≠ 0) (normSq : ℝ) :
    0 < alpha1 hn2 σ κ_U η_s η_b ι normSq := by
  rw [alpha1_def, lt_min_iff, alpha1Big_def, alpha1Small_def]
  have h0 := hpos ⟨0, by omega⟩; have hn1 := hpos ⟨n - 1, by omega⟩
  have hsq0 := sq_pos_of_ne_zero hι0; have hsqn := sq_pos_of_ne_zero hιn
  exact ⟨by positivity, by positivity⟩
end AttenuationAndThresholds
end Papers.arxiv_2202_13733
