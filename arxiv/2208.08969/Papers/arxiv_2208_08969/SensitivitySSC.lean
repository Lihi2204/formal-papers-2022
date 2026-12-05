module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Wang and Mehran Mesbahi,
   "To charge in-flight or not: an inquiry into parallel-hybrid electric aircraft configurations
   via optimal control", arXiv:2208.08969 (v1), https://arxiv.org/abs/2208.08969.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Equality-Constrained Second-Order Sufficient Conditions and Parametric KKT Sensitivity

Equality-constrained nonlinear programming theory, numerical case-study verification, and
parametric Karush–Kuhn–Tucker (KKT) sensitivity analysis for the arc-parametrized hybrid-electric
aircraft power-allocation transcription $\min \{ G(x) \mid \Phi_i(x) = 0 \}$ on
`EuclideanSpace ℝ (Fin n)`:

1. **Equality-constrained NLP and additive-multiplier Lagrangian bridge**: `eqConstrainedNLP`,
   `eqLagrangianSum` ($L = G + \sum_{i=1}^r \rho_i \Phi_i$), `constraintJacobianMatrix` ($\Phi_x$),
   sign and Hessian bridges to `NonlinearProgram.lagrangian` and `lagrangianHessianMatrix`, tangent
   kernel characterization $\ker \Phi_x(x)$, and LICQ row-independence equivalence.
2. **Second-order sufficient conditions and square full-rank specialization**: strict local
   minimality (`isStrictLocalMinOn_of_eq_ssc`), isolated local minimality
   (`isIsolatedLocalMinOn_of_eq_ssc`), local primal-dual uniqueness
   (`exists_nhds_unique_multiplier_of_eq_ssc`), and the square $n = r$ full-rank specialization
   where $\ker \Phi_x(x) = \{0\}$ makes tangent-cone curvature automatic and isolates $x$ in the
   feasible set.
3. **Numerical case study verification and scope witnesses**: exact rational $4 \times 4$ matrices
   `caseStudyHessian` and `caseStudyJacobian`, nonzero determinant and row linear independence of
   `caseStudyJacobian`, automatic tangent-cone SSC, indefiniteness of `caseStudyHessian` on
   $\mathbb{R}^4$ (`not_posDef_caseStudyHessian`), and an explicit smooth $n = r = 4$ counterexample
   (`exists_eq_ssc_not_isMinOn_fin4`) satisfying all local SSC hypotheses while failing global
   optimality on the full feasible set.
4. **KKT block matrix nonsingularity and parametric sensitivity**: block KKT matrix `kktMatrix`,
   nonsingularity (`isUnit_kktMatrix_det`) under row independence and tangent-cone positive
   definiteness, linearized and explicit inverse parametric KKT sensitivity equations
   (`kktMatrix_mulVec_sensitivity`, `sensitivity_eq_neg_inv_kktMatrix_mulVec`,
   `sensitivity_eq_neg_inv_kktMatrix_mulVec_of_ssc`), concrete `Fin 4` parametric witness
   refuting omission of the matrix inverse (`exists_parametric_nlp_caseStudy_inv_ne_mulVec`),
   and total-derivative / envelope sensitivity formulas (`hasDerivAt_param_obj`,
   `hasDerivAt_const_param_obj`, `hasDerivAt_param_obj_envelope`,
   `deriv_scaledMassObjective_ne_grad_dot_dx`).

## Main declarations

- `Optimization.eqConstrainedNLP`, `Optimization.eqLagrangianSum`,
  `Optimization.eqLagrangianSum_eq_lagrangian`, `Optimization.hessianMatrix_eqLagrangianSum`,
  `Optimization.constraintJacobianMatrix`, `Optimization.mem_activeKernel_eqConstrainedNLP_iff`,
  `Optimization.hasLICQ_eqConstrainedNLP_iff`.
- `Optimization.isStrictLocalMinOn_of_eq_ssc`, `Optimization.isIsolatedLocalMinOn_of_eq_ssc`,
  `Optimization.exists_nhds_unique_multiplier_of_eq_ssc`,
  `Optimization.linearIndependent_constraintJacobianMatrix_of_isUnit_det`,
  `Optimization.constraintJacobianMatrix_mulVec_eq_zero_iff`,
  `Optimization.ssc_of_isUnit_det_constraintJacobianMatrix`,
  `Optimization.eventually_eq_of_feasible_of_isUnit_det`,
  `Optimization.isMinOn_inter_feasible_of_subset_singleton`.
- `Optimization.caseStudyHessian`, `Optimization.caseStudyJacobian`,
  `Optimization.caseStudyJacobian_det_ne_zero`, `Optimization.isUnit_caseStudyJacobian_det`,
  `Optimization.linearIndependent_caseStudyJacobian`,
  `Optimization.caseStudyJacobian_mulVec_eq_zero_iff`, `Optimization.caseStudy_tangent_ssc`,
  `Optimization.caseStudyHessian_quadForm_e0_neg`, `Optimization.not_posDef_caseStudyHessian`,
  `Optimization.exists_eq_ssc_not_isMinOn_fin4`.
- `Optimization.kktMatrix`, `Optimization.kktMatrix_mulVec_eq_zero`,
  `Optimization.isUnit_kktMatrix_det`, `Optimization.eqLagrangianMixedDeriv`,
  `Optimization.constraintParamDeriv`, `Optimization.kktMatrix_mulVec_sensitivity`,
  `Optimization.sensitivity_eq_neg_inv_kktMatrix_mulVec`,
  `Optimization.sensitivity_eq_neg_inv_kktMatrix_mulVec_of_ssc`,
  `Optimization.isUnit_kktMatrix_caseStudy_det`,
  `Optimization.exists_parametric_nlp_caseStudy_inv_ne_mulVec`,
  `Optimization.hasDerivAt_param_obj`, `Optimization.hasDerivAt_const_param_obj`,
  `Optimization.hasDerivAt_param_obj_envelope`, `Optimization.scaledMassObjective`,
  `Optimization.deriv_scaledMassObjective_ne_grad_dot_dx`.

## Source correspondence

Anchored to `arXiv:2208.08969v1`:
- , : `eqConstrainedNLP`, `eqLagrangianSum`,
  `constraintJacobianMatrix`, `eqLagrangianSum_eq_lagrangian`, `hessianMatrix_eqLagrangianSum`,
  `mem_activeKernel_eqConstrainedNLP_iff`, `hasLICQ_eqConstrainedNLP_iff`.
- : `isStrictLocalMinOn_of_eq_ssc`, `isIsolatedLocalMinOn_of_eq_ssc`,
  `exists_nhds_unique_multiplier_of_eq_ssc`,
  `linearIndependent_constraintJacobianMatrix_of_isUnit_det`,
  `constraintJacobianMatrix_mulVec_eq_zero_iff`, `ssc_of_isUnit_det_constraintJacobianMatrix`,
  `eventually_eq_of_feasible_of_isUnit_det`, `isMinOn_inter_feasible_of_subset_singleton`.
- : `caseStudyHessian`, `caseStudyJacobian`,
  `caseStudyJacobian_det_ne_zero`, `isUnit_caseStudyJacobian_det`,
  `linearIndependent_caseStudyJacobian`, `caseStudyJacobian_mulVec_eq_zero_iff`,
  `caseStudy_tangent_ssc`, `caseStudyHessian_quadForm_e0_neg`, `not_posDef_caseStudyHessian`,
  `exists_eq_ssc_not_isMinOn_fin4`.
- : `kktMatrix`, `kktMatrix_mulVec_eq_zero`, `isUnit_kktMatrix_det`,
  `eqLagrangianMixedDeriv`, `constraintParamDeriv`, `kktMatrix_mulVec_sensitivity`,
  `sensitivity_eq_neg_inv_kktMatrix_mulVec`, `sensitivity_eq_neg_inv_kktMatrix_mulVec_of_ssc`,
  `isUnit_kktMatrix_caseStudy_det`, `exists_parametric_nlp_caseStudy_inv_ne_mulVec`,
  `hasDerivAt_param_obj`, `hasDerivAt_const_param_obj`, `hasDerivAt_param_obj_envelope`,
  `scaledMassObjective`, `deriv_scaledMassObjective_ne_grad_dot_dx`.

## Formalization Notes

1. **Numerical case-study Hessian definiteness and local-vs-global scope**:
   The prose states that the reported $4 \times 4$ matrix $L_{xx}$ is positive definite on
   $\mathbb{R}^4$ and concludes global optimality and uniqueness from the second-order sufficient
   conditions. In fact $e_0^\top L_{xx} e_0 = -0.0186 < 0$ (`caseStudyHessian_quadForm_e0_neg`,
   `not_posDef_caseStudyHessian`), whereas SSC requires $v^\top L_{xx} v > 0$ only on
   $\{v \neq 0 \mid \Phi_x v = 0\} = \emptyset$ (`caseStudy_tangent_ssc`), and local SSC guarantees
   strict/isolated local optimality rather than global optimality when nonlinear constraints admit
   multiple feasible roots (`exists_eq_ssc_not_isMinOn_fin4`).
2. **Missing matrix inverse in the parametric KKT sensitivity display**:
   The displayed sensitivity formula omits the inverse exponent $(\cdot)^{-1}$ on the block KKT
   matrix $\begin{bmatrix} L_{xx} & \Phi_x^\top \\ \Phi_x & 0 \end{bmatrix}$. Differentiating the
   KKT system yields `kktMatrix L_xx Φ_x *ᵥ Sum.elim dx.ofLp dρ = -Sum.elim L_xp Φ_p` and hence
   `Sum.elim dx.ofLp dρ = -(kktMatrix L_xx Φ_x)⁻¹ *ᵥ Sum.elim L_xp Φ_p`
   (`sensitivity_eq_neg_inv_kktMatrix_mulVec`), which strictly differs from the uninverted product
   on the case-study KKT matrix (`exists_parametric_nlp_caseStudy_inv_ne_mulVec`).
3. **Explicit terminal-time dependence in objective sensitivity**:
   Writing $dG / dt_f = (\partial G / \partial x)(\partial x / \partial t_f)$ omits the direct
   partial derivative $\partial G / \partial t_f$. In the time-scaled objective
   $G(t_f, x) = -z - (c t_f) \xi_3$, the coefficient $k_{10} = c t_f$ depends explicitly on $t_f$,
   contributing $-c \xi_3 \neq 0$ whenever $c \neq 0$ and $\xi_3 \neq 0$
   (`hasDerivAt_param_obj`, `deriv_scaledMassObjective_ne_grad_dot_dx`).
-/

@[expose] public section

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2208_08969

namespace Optimization

/-! ### 1. Equality-Constrained NLP and Additive-Multiplier Lagrangian Bridge -/

section EqConstrainedBridge

/-- The equality-constrained nonlinear program $\min \{ G(x) \mid \Phi_i(x) = 0 \}$ on
`EuclideanSpace ℝ (Fin n)` with `r` equality constraints and `Empty` inequality constraints. -/
def eqConstrainedNLP {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin r) Empty where
  obj := G
  eqCon := Φ
  ineqCon := Empty.elim

/-- Definitional unfolding of `eqConstrainedNLP`. -/
theorem eqConstrainedNLP_def {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) :
    eqConstrainedNLP G Φ = { obj := G, eqCon := Φ, ineqCon := Empty.elim } := rfl

@[simp, grind =] theorem eqConstrainedNLP_obj {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) : (eqConstrainedNLP G Φ).obj = G := rfl

@[simp, grind =] theorem eqConstrainedNLP_eqCon {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) : (eqConstrainedNLP G Φ).eqCon = Φ := rfl

@[simp, grind =] theorem eqConstrainedNLP_ineqCon {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) :
    (eqConstrainedNLP G Φ).ineqCon = Empty.elim := rfl

@[grind =] theorem isFeasible_eqConstrainedNLP_iff {n r : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (eqConstrainedNLP G Φ).IsFeasible x ↔ ∀ i, Φ i x = 0 := by
  rw [NonlinearProgram.isFeasible_iff]
  simp

@[simp, grind =] theorem feasibleSet_eqConstrainedNLP {n r : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) :
    (eqConstrainedNLP G Φ).feasibleSet = {x | ∀ i, Φ i x = 0} := by
  ext x
  simp only [NonlinearProgram.mem_feasibleSet_iff, isFeasible_eqConstrainedNLP_iff, mem_ofPred_eq]

/-- Additive-multiplier equality-constrained Lagrangian
$L(x, \rho) = G(x) + \sum_{i=1}^r \rho_i \Phi_i(x)$. -/
def eqLagrangianSum {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ρ : Fin r → ℝ) : ℝ :=
  G x + ∑ i : Fin r, ρ i * Φ i x

/-- Definitional unfolding of `eqLagrangianSum`. -/
theorem eqLagrangianSum_def {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) :
    eqLagrangianSum G Φ = fun x ρ ↦ G x + ∑ i : Fin r, ρ i * Φ i x := rfl

@[simp, grind =] theorem eqLagrangianSum_apply {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ρ : Fin r → ℝ) :
    eqLagrangianSum G Φ x ρ = G x + ∑ i : Fin r, ρ i * Φ i x := rfl

/-- Sign bridge identifying `eqLagrangianSum G Φ x ρ` with the subtractive Lagrangian
`(eqConstrainedNLP G Φ).lagrangian x (-ρ) Empty.elim`. -/
theorem eqLagrangianSum_eq_lagrangian {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ρ : Fin r → ℝ) :
    eqLagrangianSum G Φ x ρ = (eqConstrainedNLP G Φ).lagrangian x (-ρ) Empty.elim := by
  rw [eqLagrangianSum_apply, NonlinearProgram.lagrangian_apply]
  simp [sub_neg_eq_add]

/-- Hessian bridge identifying `hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x` with
`(eqConstrainedNLP G Φ).lagrangianHessianMatrix x (-ρ) Empty.elim`. -/
theorem hessianMatrix_eqLagrangianSum {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ρ : Fin r → ℝ) :
    hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x =
      (eqConstrainedNLP G Φ).lagrangianHessianMatrix x (-ρ) Empty.elim := by
  rw [NonlinearProgram.lagrangianHessianMatrix_def]
  congr 1
  ext y
  exact eqLagrangianSum_eq_lagrangian G Φ y ρ

/-- The $r \times n$ constraint Jacobian matrix $\Phi_x(x)$ with $(i, j)$ entry
`fderiv ℝ (Φ i) x (EuclideanSpace.single j 1)`. -/
noncomputable def constraintJacobianMatrix {n r : ℕ}
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin r) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (Φ i) x (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `constraintJacobianMatrix`. -/
theorem constraintJacobianMatrix_def {n r : ℕ}
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    constraintJacobianMatrix Φ x =
      Matrix.of fun i j ↦ fderiv ℝ (Φ i) x (EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp, grind =] theorem constraintJacobianMatrix_apply {n r : ℕ}
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) (j : Fin n) :
    constraintJacobianMatrix Φ x i j = fderiv ℝ (Φ i) x (EuclideanSpace.single j (1 : ℝ)) := rfl

private lemma sum_smul_single_eq_toLp {n : ℕ} (v : Fin n → ℝ) :
    ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 v := by
  ext k
  simp [Pi.single_apply]

@[simp, grind =] theorem constraintJacobianMatrix_mulVec_apply {n r : ℕ}
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) (i : Fin r) :
    (constraintJacobianMatrix Φ x *ᵥ v) i = fderiv ℝ (Φ i) x (WithLp.toLp 2 v) := by
  conv_rhs => rw [← sum_smul_single_eq_toLp v]
  rw [map_sum]
  simp [mulVec, dotProduct, mul_comm]

/-- Tangent-kernel bridge: `WithLp.toLp 2 v` lies in `(eqConstrainedNLP G Φ).activeKernel x`
if and only if `constraintJacobianMatrix Φ x *ᵥ v = 0`. -/
theorem mem_activeKernel_eqConstrainedNLP_iff {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ (eqConstrainedNLP G Φ).activeKernel x ↔
      constraintJacobianMatrix Φ x *ᵥ v = 0 := by
  rw [NonlinearProgram.mem_activeKernel_iff, funext_iff]
  simp [← constraintJacobianMatrix_mulVec_apply]

private lemma linearIndependent_rows_iff_transpose_mulVec {n r : ℕ} (J : Matrix (Fin r) (Fin n) ℝ) :
    LinearIndependent ℝ J ↔ ∀ μ : Fin r → ℝ, J.transpose *ᵥ μ = 0 → μ = 0 := by
  refine (Fintype.linearIndependent_iff (R := ℝ) (v := fun i j ↦ J i j)).trans ?_
  refine ⟨fun h μ hμ ↦ funext (h μ ?_), fun h μ hμ i ↦ congr_fun (h μ ?_) i⟩
  · ext j
    simpa [mulVec, dotProduct, mul_comm] using congr_fun hμ j
  · ext j
    simpa [mulVec, dotProduct, mul_comm] using congr_fun hμ j

/-- LICQ row-independence bridge: `(eqConstrainedNLP G Φ).HasLICQ x` holds if and only if the rows
of `constraintJacobianMatrix Φ x` are linearly independent over `ℝ`. -/
theorem hasLICQ_eqConstrainedNLP_iff {n r : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (eqConstrainedNLP G Φ).HasLICQ x ↔ LinearIndependent ℝ (constraintJacobianMatrix Φ x) := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero,
    linearIndependent_rows_iff_transpose_mulVec]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ lam _ hsum ↦ ⟨h μ ?_, funext isEmptyElim⟩⟩
  · refine (h μ Empty.elim isEmptyElim ?_).1
    ext u
    have hu : u = WithLp.toLp 2 u.ofLp := rfl
    rw [hu]
    simp only [Fintype.sum_empty, add_zero, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, eqConstrainedNLP_eqCon, ← constraintJacobianMatrix_mulVec_apply, zero_apply]
    change μ ⬝ᵥ (constraintJacobianMatrix Φ x *ᵥ u.ofLp) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hμ, zero_dotProduct]
  · ext j
    have hev := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦
      L (EuclideanSpace.single j (1 : ℝ))) hsum
    simpa [mulVec, dotProduct, mul_comm] using hev

end EqConstrainedBridge

/-! ### 2. Second-Order Sufficient Conditions and Full-Rank Square Specialization -/

section SecondOrderSSC

private lemma isKKTPoint_eqConstrainedNLP_of_eq_stat {n r : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {ρ : Fin r → ℝ}
    (hG : DifferentiableAt ℝ G x) (hΦ : ∀ i, DifferentiableAt ℝ (Φ i) x)
    (hfeas : ∀ i, Φ i x = 0)
    (hstat : fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0) :
    (eqConstrainedNLP G Φ).IsKKTPoint x (-ρ) Empty.elim := by
  rw [(eqConstrainedNLP G Φ).isKKTPoint_iff_fderiv_lagrangian (-ρ) Empty.elim hG hΦ isEmptyElim]
  refine ⟨(isFeasible_eqConstrainedNLP_iff G Φ x).2 hfeas, isEmptyElim, isEmptyElim, ?_⟩
  simpa only [← eqLagrangianSum_eq_lagrangian] using hstat

/-- **Strict local optimality for equality-constrained NLP under SSC**: if `x` is feasible for
$\Phi(x) = 0$, satisfies additive-Lagrangian stationarity $D_x L(x, \rho) = 0$, and has strictly
positive definite Lagrangian Hessian on $\ker \Phi_x(x) \setminus \{0\}$, then `x` is a strict
local minimizer of `G` on `{y | ∀ i, Φ i y = 0}`. -/
theorem isStrictLocalMinOn_of_eq_ssc {n r : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {ρ : Fin r → ℝ}
    (hG : ContDiffAt ℝ 2 G x) (hΦ : ∀ i, ContDiffAt ℝ 2 (Φ i) x)
    (hfeas : ∀ i, Φ i x = 0)
    (hstat : fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0)
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 → constraintJacobianMatrix Φ x *ᵥ v = 0 →
      0 < v ⬝ᵥ (hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x *ᵥ v)) :
    IsStrictLocalMinOn G {y | ∀ i, Φ i y = 0} x := by
  have hkkt := isKKTPoint_eqConstrainedNLP_of_eq_stat (hG.differentiableAt (by norm_num))
    (fun i ↦ (hΦ i).differentiableAt (by norm_num)) hfeas hstat
  have hmin := (eqConstrainedNLP G Φ).isStrictLocalMinOn_of_ssosc_matrix hG hΦ isEmptyElim hkkt
    isEmptyElim fun v hv hne ↦ by
      rw [← hessianMatrix_eqLagrangianSum]
      exact hssc v hne ((mem_activeKernel_eqConstrainedNLP_iff G Φ x v).1 hv)
  simpa only [eqConstrainedNLP_obj, feasibleSet_eqConstrainedNLP] using hmin

/-- **Isolated local optimality for equality-constrained NLP under LICQ + SSC**: under $C^2$
regularity, feasibility $\Phi(x) = 0$, stationarity $D_x L(x, \rho) = 0$, row linear independence
of $\Phi_x(x)$, and tangent-cone positive definiteness of $L_{xx}(x, \rho)$, `x` is an isolated
local minimizer of `G` on `{y | ∀ i, Φ i y = 0}`. -/
theorem isIsolatedLocalMinOn_of_eq_ssc {n r : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {ρ : Fin r → ℝ}
    (hG : ContDiffAt ℝ 2 G x) (hΦ : ∀ i, ContDiffAt ℝ 2 (Φ i) x)
    (hfeas : ∀ i, Φ i x = 0)
    (hstat : fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0)
    (hlicq : LinearIndependent ℝ (constraintJacobianMatrix Φ x))
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 → constraintJacobianMatrix Φ x *ᵥ v = 0 →
      0 < v ⬝ᵥ (hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x *ᵥ v)) :
    IsIsolatedLocalMinOn G {y | ∀ i, Φ i y = 0} x := by
  have hkkt := isKKTPoint_eqConstrainedNLP_of_eq_stat (hG.differentiableAt (by norm_num))
    (fun i ↦ (hΦ i).differentiableAt (by norm_num)) hfeas hstat
  have hiso := (eqConstrainedNLP G Φ).isIsolatedLocalMinOn_of_ssosc_matrix hG hΦ isEmptyElim
    ((hasLICQ_eqConstrainedNLP_iff G Φ x).2 hlicq) hkkt isEmptyElim fun v hv hne ↦ by
      rw [← hessianMatrix_eqLagrangianSum]
      exact hssc v hne ((mem_activeKernel_eqConstrainedNLP_iff G Φ x v).1 hv)
  simpa only [eqConstrainedNLP_obj, feasibleSet_eqConstrainedNLP] using hiso

/-- **Local primal-dual uniqueness under LICQ + SSC**: in a neighborhood of `x`, `(x, ρ)` is the
unique pair satisfying feasibility $\Phi(y) = 0$ and stationarity $D_x L(y, \rho') = 0$. -/
theorem exists_nhds_unique_multiplier_of_eq_ssc {n r : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {ρ : Fin r → ℝ}
    (hG : ContDiffAt ℝ 2 G x) (hΦ : ∀ i, ContDiffAt ℝ 2 (Φ i) x)
    (hfeas : ∀ i, Φ i x = 0)
    (hstat : fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0)
    (hlicq : LinearIndependent ℝ (constraintJacobianMatrix Φ x))
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 → constraintJacobianMatrix Φ x *ᵥ v = 0 →
      0 < v ⬝ᵥ (hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x *ᵥ v)) :
    ∀ᶠ y in 𝓝 x, ∀ ρ' : Fin r → ℝ, (∀ i, Φ i y = 0) →
      fderiv ℝ (fun z ↦ eqLagrangianSum G Φ z ρ') y = 0 → y = x ∧ ρ' = ρ := by
  have hkkt := isKKTPoint_eqConstrainedNLP_of_eq_stat (hG.differentiableAt (by norm_num))
    (fun i ↦ (hΦ i).differentiableAt (by norm_num)) hfeas hstat
  have hssosc : (eqConstrainedNLP G Φ).HasSSOSC x (-ρ) Empty.elim :=
    ((eqConstrainedNLP G Φ).hasSSOSC_iff_matrix x (-ρ) Empty.elim).2 fun v hv hne ↦ by
      rw [← hessianMatrix_eqLagrangianSum]
      exact hssc v hne ((mem_activeKernel_eqConstrainedNLP_iff G Φ x v).1 hv)
  filter_upwards [(eqConstrainedNLP G Φ).exists_nhds_unique_kkt_of_ssosc hG hΦ isEmptyElim
    ((hasLICQ_eqConstrainedNLP_iff G Φ x).2 hlicq) hkkt isEmptyElim hssosc,
    (hG.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
    Filter.eventually_all.2 fun i ↦
      ((hΦ i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
    with y hyu hyG hyΦ ρ' hyfeas hystat
  obtain ⟨hyx, hneg, _⟩ := hyu (-ρ') Empty.elim
    (isKKTPoint_eqConstrainedNLP_of_eq_stat hyG hyΦ hyfeas hystat)
  exact ⟨hyx, neg_inj.1 hneg⟩

private lemma mulVec_eq_zero_iff_of_isUnit_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hdet : IsUnit M.det) (v : κ → ℝ) :
    M *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  calc
    v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hdet, one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = 0 := by rw [hv, mulVec_zero]

/-- For a square $n \times n$ equality-constraint system ($n = r$), an invertible Jacobian
determinant implies trivial tangent kernel $\ker \Phi_x(x) = \{0\}$. -/
theorem constraintJacobianMatrix_mulVec_eq_zero_iff {n : ℕ}
    {Φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit (constraintJacobianMatrix Φ x).det) (v : Fin n → ℝ) :
    constraintJacobianMatrix Φ x *ᵥ v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isUnit_det hdet v

/-- For a square $n \times n$ equality-constraint system ($n = r$), an invertible Jacobian
determinant implies row linear independence of `constraintJacobianMatrix Φ x`. -/
theorem linearIndependent_constraintJacobianMatrix_of_isUnit_det {n : ℕ}
    {Φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit (constraintJacobianMatrix Φ x).det) :
    LinearIndependent ℝ (constraintJacobianMatrix Φ x) := by
  rw [linearIndependent_rows_iff_transpose_mulVec]
  intro μ hμ
  have hdetT : IsUnit (constraintJacobianMatrix Φ x).transpose.det := by
    rwa [Matrix.det_transpose]
  exact (mulVec_eq_zero_iff_of_isUnit_det hdetT μ).1 hμ

/-- **Automatic tangent-cone SSC for square full-rank systems**: when `n = r` and
`IsUnit (constraintJacobianMatrix Φ x).det`, the tangent-space positivity condition holds
vacuously for every matrix `H : Matrix (Fin n) (Fin n) ℝ`. -/
theorem ssc_of_isUnit_det_constraintJacobianMatrix {n : ℕ}
    {Φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit (constraintJacobianMatrix Φ x).det) (H : Matrix (Fin n) (Fin n) ℝ) :
    ∀ v : Fin n → ℝ, v ≠ 0 → constraintJacobianMatrix Φ x *ᵥ v = 0 → 0 < v ⬝ᵥ (H *ᵥ v) :=
  fun v hv hJv ↦ absurd ((constraintJacobianMatrix_mulVec_eq_zero_iff hdet v).1 hJv) hv

/-- **Local isolation of full-rank square feasible points**: if `n = r`, all constraints `Φ i` are
differentiable at a feasible point `x`, and `IsUnit (constraintJacobianMatrix Φ x).det`, then `x`
is an isolated point of `{y | ∀ i, Φ i y = 0}`. -/
theorem eventually_eq_of_feasible_of_isUnit_det {n : ℕ}
    {Φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit (constraintJacobianMatrix Φ x).det)
    (hΦ : ∀ i, DifferentiableAt ℝ (Φ i) x) (hfeas : ∀ i, Φ i x = 0) :
    ∀ᶠ y in 𝓝 x, (∀ i, Φ i y = 0) → y = x := by
  let F : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun y i ↦ Φ i y
  let DF : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ fderiv ℝ (Φ i) x
  have hDF : HasFDerivAt F DF x := hasFDerivAt_pi.2 fun i ↦ (hΦ i).hasFDerivAt
  have hinj : Function.Injective DF.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have hJp : constraintJacobianMatrix Φ x *ᵥ p.ofLp = 0 := by
      ext i
      simpa [DF] using congr_fun hp i
    have hp0 : p.ofLp = 0 := (constraintJacobianMatrix_mulVec_eq_zero_iff hdet p.ofLp).1 hJp
    ext j
    exact congr_fun hp0 j
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith DF.toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  filter_upwards [Asymptotics.isLittleO_iff.1 hDF.isLittleO (half_pos (inv_pos.2 hKR))]
    with y hy hyfeas
  have hFy : F y = 0 := funext hyfeas
  have hFx : F x = 0 := funext hfeas
  have h1 : ‖y - x‖ ≤ (K : ℝ) * ‖DF (y - x)‖ := by
    have hd := hK.le_mul_dist y x
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at hd
  have hbd : (K : ℝ)⁻¹ * ‖y - x‖ ≤ ‖DF (y - x)‖ := (inv_mul_le_iff₀ hKR).2 h1
  rw [hFy, hFx, sub_zero, zero_sub, norm_neg] at hy
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (y - x), inv_pos.2 hKR]))

/-- **Global optimality on a domain of feasible uniqueness**: on any domain `D` containing `x` in
which `{y ∈ D | ∀ i, Φ i y = 0} ⊆ {x}` and `x` is feasible, the restricted feasible set equals
`{x}` and `G` attains its global minimum on `D ∩ {y | ∀ i, Φ i y = 0}` at `x`. -/
theorem isMinOn_inter_feasible_of_subset_singleton {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (Φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    {D : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hxD : x ∈ D) (hfeas : ∀ i, Φ i x = 0)
    (huniq : {y ∈ D | ∀ i, Φ i y = 0} ⊆ {x}) :
    D ∩ (eqConstrainedNLP G Φ).feasibleSet = {x} ∧
      IsMinOn G (D ∩ {y | ∀ i, Φ i y = 0}) x := by
  refine ⟨Subset.antisymm ?_ ?_, fun y hy ↦ ?_⟩
  · intro y hy
    rw [feasibleSet_eqConstrainedNLP] at hy
    exact huniq ⟨hy.1, hy.2⟩
  · intro y hy
    rw [mem_singleton_iff.1 hy, feasibleSet_eqConstrainedNLP]
    exact ⟨hxD, hfeas⟩
  · rw [mem_singleton_iff.1 (huniq ⟨hy.1, hy.2⟩)]
    exact le_rfl

end SecondOrderSSC

/-! ### 3. Numerical Case Study Verification and Discrepancy Witnesses -/

section NumericalCaseStudy

/-- Exact rational $4 \times 4$ Lagrangian Hessian matrix $L_{xx}$ reported in the numerical power
allocation case study. -/
noncomputable def caseStudyHessian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-186 / 10000, -188 / 10000, 0, 0],
    ![-188 / 10000, -144 / 10000, 0, 0],
    ![0, 0, -28 / 10000, 211 / 10000],
    ![0, 0, 211 / 10000, 2 / 10000]]

/-- Definitional unfolding of `caseStudyHessian`. -/
theorem caseStudyHessian_def :
    caseStudyHessian = Matrix.of ![
      ![-186 / 10000, -188 / 10000, 0, 0],
      ![-188 / 10000, -144 / 10000, 0, 0],
      ![0, 0, -28 / 10000, 211 / 10000],
      ![0, 0, 211 / 10000, 2 / 10000]] := rfl

/-- Exact rational $4 \times 4$ constraint Jacobian matrix $\Phi_x$ reported in the numerical power
allocation case study. -/
noncomputable def caseStudyJacobian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![16741 / 10000, 0, 0, 0],
    ![0, 0, -43085 / 10000, -231 / 10000],
    ![8907 / 10000, 6803 / 10000, 0, 1],
    ![1, 1, 1, 0]]

/-- Definitional unfolding of `caseStudyJacobian`. -/
theorem caseStudyJacobian_def :
    caseStudyJacobian = Matrix.of ![
      ![16741 / 10000, 0, 0, 0],
      ![0, 0, -43085 / 10000, -231 / 10000],
      ![8907 / 10000, 6803 / 10000, 0, 1],
      ![1, 1, 1, 0]] := rfl

/-- The numerical case-study Jacobian $\Phi_x$ has nonzero determinant
($\det \Phi_x = -7239168214313 / 10^{12} \neq 0$). -/
theorem caseStudyJacobian_det_ne_zero : caseStudyJacobian.det ≠ 0 := by
  rw [caseStudyJacobian_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num

/-- `caseStudyJacobian.det` is a unit in `ℝ`. -/
theorem isUnit_caseStudyJacobian_det : IsUnit caseStudyJacobian.det :=
  isUnit_iff_ne_zero.2 caseStudyJacobian_det_ne_zero

/-- The rows of `caseStudyJacobian` are linearly independent over `ℝ`
($\mathrm{rank}\,\Phi_x = 4$). -/
theorem linearIndependent_caseStudyJacobian : LinearIndependent ℝ caseStudyJacobian := by
  rw [linearIndependent_rows_iff_transpose_mulVec]
  intro μ hμ
  have hdetT : IsUnit caseStudyJacobian.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_caseStudyJacobian_det
  exact (mulVec_eq_zero_iff_of_isUnit_det hdetT μ).1 hμ

/-- `caseStudyJacobian` has trivial right kernel $\ker \Phi_x = \{0\}$. -/
theorem caseStudyJacobian_mulVec_eq_zero_iff (v : Fin 4 → ℝ) :
    caseStudyJacobian *ᵥ v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isUnit_det isUnit_caseStudyJacobian_det v

/-- Tangent-cone SSC holds for `(caseStudyHessian, caseStudyJacobian)` because
$\{v \in \mathbb{R}^4 \setminus \{0\} \mid \Phi_x v = 0\} = \emptyset$. -/
theorem caseStudy_tangent_ssc :
    ∀ v : Fin 4 → ℝ, v ≠ 0 → caseStudyJacobian *ᵥ v = 0 →
      0 < v ⬝ᵥ (caseStudyHessian *ᵥ v) :=
  fun v hv hJv ↦ absurd ((caseStudyJacobian_mulVec_eq_zero_iff v).1 hJv) hv

/-- `caseStudyHessian` has strictly negative $(0, 0)$ Rayleigh quotient
$e_0^\top L_{xx} e_0 = -186 / 10000 < 0$ on $\mathbb{R}^4$. -/
theorem caseStudyHessian_quadForm_e0_neg :
    Pi.single 0 (1 : ℝ) ⬝ᵥ (caseStudyHessian *ᵥ Pi.single 0 (1 : ℝ)) < 0 := by
  rw [caseStudyHessian_def]
  simp [dotProduct, mulVec, Fin.sum_univ_four]
  norm_num

/-- `caseStudyHessian` is **not** positive definite on the ambient space $\mathbb{R}^4$, clarifying
the prose remark in the numerical case study: SSC requires positivity only on $\ker \Phi_x$. -/
theorem not_posDef_caseStudyHessian : ¬ caseStudyHessian.PosDef := by
  intro hpd
  let e₀ : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
  have hne : e₀ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congr_fun h0 0
    norm_num at h1
  have hpos : 0 < star e₀ ⬝ᵥ (caseStudyHessian *ᵥ e₀) := hpd.dotProduct_mulVec_pos hne
  rw [star_trivial] at hpos
  linarith [caseStudyHessian_quadForm_e0_neg]

private noncomputable abbrev proj4 (i : Fin 4) : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj4_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : proj4 i x = x i := rfl

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (proj4 i) x :=
  (proj4 i).hasFDerivAt

/-- **Local-vs-global scope counterexample for equality-constrained SSC (`n = r = 4`)**:
there exist smooth ($C^2$) objective `G : EuclideanSpace ℝ (Fin 4) → ℝ` and four equality
constraints `Φ : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ` at `x = 0`, `ρ = ![-1, 0, 0, 0]` satisfying
feasibility, stationarity, full Jacobian rank `IsUnit (constraintJacobianMatrix Φ x).det`, and
tangent-cone SSC (hence `IsStrictLocalMinOn` and `IsIsolatedLocalMinOn`), while `x` is **not** a
global minimizer of `G` on `{y | ∀ i, Φ i y = 0}`. -/
theorem exists_eq_ssc_not_isMinOn_fin4 :
    ∃ (G : EuclideanSpace ℝ (Fin 4) → ℝ) (Φ : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ),
      ContDiff ℝ 2 G ∧ (∀ i, ContDiff ℝ 2 (Φ i)) ∧ (∀ i, Φ i x = 0) ∧
      fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0 ∧
      IsUnit (constraintJacobianMatrix Φ x).det ∧
      LinearIndependent ℝ (constraintJacobianMatrix Φ x) ∧
      (∀ v : Fin 4 → ℝ, v ≠ 0 → constraintJacobianMatrix Φ x *ᵥ v = 0 →
        0 < v ⬝ᵥ (hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x *ᵥ v)) ∧
      IsStrictLocalMinOn G {y | ∀ i, Φ i y = 0} x ∧
      IsIsolatedLocalMinOn G {y | ∀ i, Φ i y = 0} x ∧
      ¬ IsMinOn G {y | ∀ i, Φ i y = 0} x := by
  let G : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ -y 0
  let Φ : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
    ![fun y ↦ y 0 * (y 0 - 1), fun y ↦ y 1, fun y ↦ y 2, fun y ↦ y 3]
  let x : EuclideanSpace ℝ (Fin 4) := 0
  let ρ : Fin 4 → ℝ := ![-1, 0, 0, 0]
  have hG_cd : ContDiff ℝ 2 G := (proj4 0).contDiff.neg
  have hΦ_cd : ∀ i, ContDiff ℝ 2 (Φ i) := fun i ↦ by
    fin_cases i
    · exact (proj4 0).contDiff.mul ((proj4 0).contDiff.sub contDiff_const)
    · exact (proj4 1).contDiff
    · exact (proj4 2).contDiff
    · exact (proj4 3).contDiff
  have hfeas : ∀ i, Φ i x = 0 := fun i ↦ by fin_cases i <;> simp [Φ, x]
  have hL_eq : (fun y ↦ eqLagrangianSum G Φ y ρ) = fun y ↦ -(y 0) ^ 2 := by
    ext y
    simp [eqLagrangianSum_apply, Fin.sum_univ_four, G, Φ, ρ]
    ring
  have hstat : fderiv ℝ (fun y ↦ eqLagrangianSum G Φ y ρ) x = 0 := by
    rw [hL_eq]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ -(y 0) ^ 2)
        (-((2 • x 0 ^ (2 - 1)) • proj4 0)) x :=
      ((hasFDerivAt_proj4 0 x).pow 2).fun_neg
    have hx0 : x 0 = 0 := rfl
    simpa [hx0] using hd.fderiv
  have hfΦ0 : fderiv ℝ (Φ 0) x = -proj4 0 := by
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 * (y 0 - 1))
        (x 0 • proj4 0 + (x 0 - 1) • proj4 0) x := by
      simpa [mul_comm] using
        (hasFDerivAt_proj4 0 x).fun_mul ((hasFDerivAt_proj4 0 x).sub_const (1 : ℝ))
    have hx0 : x 0 = 0 := rfl
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 * (y 0 - 1)) x = -proj4 0
    simpa [hx0] using hd.fderiv
  have hJ : constraintJacobianMatrix Φ x = Matrix.diagonal ![-1, 1, 1, 1] := by
    ext i j
    rw [constraintJacobianMatrix_apply, Matrix.diagonal_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hfΦ0]; fin_cases j <;> simp
    · change fderiv ℝ (fun y ↦ y 1) x _ = _
      rw [(hasFDerivAt_proj4 1 x).fderiv]; fin_cases j <;> simp
    · change fderiv ℝ (fun y ↦ y 2) x _ = _
      rw [(hasFDerivAt_proj4 2 x).fderiv]; fin_cases j <;> simp
    · change fderiv ℝ (fun y ↦ y 3) x _ = _
      rw [(hasFDerivAt_proj4 3 x).fderiv]; fin_cases j <;> simp
  have hdet : IsUnit (constraintJacobianMatrix Φ x).det := by
    rw [hJ, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  have hlicq := linearIndependent_constraintJacobianMatrix_of_isUnit_det hdet
  have hssc := ssc_of_isUnit_det_constraintJacobianMatrix hdet
    (hessianMatrix (fun y ↦ eqLagrangianSum G Φ y ρ) x)
  have hstrict := isStrictLocalMinOn_of_eq_ssc hG_cd.contDiffAt (fun i ↦ (hΦ_cd i).contDiffAt)
    hfeas hstat hssc
  have hiso := isIsolatedLocalMinOn_of_eq_ssc hG_cd.contDiffAt (fun i ↦ (hΦ_cd i).contDiffAt)
    hfeas hstat hlicq hssc
  have hnot_glob : ¬ IsMinOn G {y | ∀ i, Φ i y = 0} x := by
    intro hmin
    let y₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
    have hy₁ : y₁ ∈ {y | ∀ i, Φ i y = 0} := fun i ↦ by fin_cases i <;> simp [Φ, y₁]
    have hle : G x ≤ G y₁ := hmin hy₁
    have hGx : G x = 0 := by simp [G, x]
    have hGy : G y₁ = -1 := by simp [G, y₁]
    linarith
  exact ⟨G, Φ, x, ρ, hG_cd, hΦ_cd, hfeas, hstat, hdet, hlicq, hssc, hstrict, hiso, hnot_glob⟩

end NumericalCaseStudy

/-! ### 4. KKT Block Matrix Nonsingularity and Parametric Sensitivity Analysis -/

section KKTSensitivity

/-- The $(n + r) \times (n + r)$ block KKT matrix
$\begin{bmatrix} H & J^\top \\ J & 0 \end{bmatrix}$ indexed by `Fin n ⊕ Fin r`. -/
def kktMatrix {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) ℝ :=
  Matrix.fromBlocks H J.transpose J 0

/-- Definitional unfolding of `kktMatrix`. -/
theorem kktMatrix_def {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin r) (Fin n) ℝ) :
    kktMatrix H J = Matrix.fromBlocks H J.transpose J 0 := rfl

@[simp, grind =] theorem kktMatrix_mulVec_elim {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin r) (Fin n) ℝ) (u : Fin n → ℝ) (μ : Fin r → ℝ) :
    kktMatrix H J *ᵥ Sum.elim u μ = Sum.elim (H *ᵥ u + J.transpose *ᵥ μ) (J *ᵥ u) := by
  rw [kktMatrix_def, Matrix.fromBlocks_mulVec]
  simp

/-- **KKT matrix kernel triviality**: if `J` has linearly independent rows and `H` is strictly
positive definite on $\ker J \setminus \{0\}$, then `kktMatrix H J` has trivial right kernel. -/
theorem kktMatrix_mulVec_eq_zero {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin r) (Fin n) ℝ} (hlicq : LinearIndependent ℝ J)
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = 0 → 0 < v ⬝ᵥ (H *ᵥ v))
    (w : Fin n ⊕ Fin r → ℝ) (hw : kktMatrix H J *ᵥ w = 0) : w = 0 := by
  let u : Fin n → ℝ := fun j ↦ w (Sum.inl j)
  let μ : Fin r → ℝ := fun i ↦ w (Sum.inr i)
  have hw_eq : Sum.elim u μ = w := by ext (j | i) <;> rfl
  rw [← hw_eq, kktMatrix_mulVec_elim] at hw
  have htop : H *ᵥ u + J.transpose *ᵥ μ = 0 := funext fun j ↦ congr_fun hw (Sum.inl j)
  have hJu : J *ᵥ u = 0 := funext fun i ↦ congr_fun hw (Sum.inr i)
  have hu : u = 0 := by
    by_contra hne
    have hdot : u ⬝ᵥ (H *ᵥ u + J.transpose *ᵥ μ) = 0 := by rw [htop, dotProduct_zero]
    rw [dotProduct_add] at hdot
    have horth : u ⬝ᵥ (J.transpose *ᵥ μ) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hJu, zero_dotProduct]
    linarith [hssc u hne hJu]
  rw [hu, mulVec_zero, zero_add] at htop
  have hμ : μ = 0 := (linearIndependent_rows_iff_transpose_mulVec J).1 hlicq μ htop
  rw [← hw_eq, hu, hμ]
  ext (j | i) <;> rfl

/-- **KKT matrix invertibility theorem**: under row linear independence of `J` and tangent-space
positive definiteness of `H` on $\ker J \setminus \{0\}$, `kktMatrix H J` has unit determinant. -/
theorem isUnit_kktMatrix_det {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {J : Matrix (Fin r) (Fin n) ℝ} (hlicq : LinearIndependent ℝ J)
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = 0 → 0 < v ⬝ᵥ (H *ᵥ v)) :
    IsUnit (kktMatrix H J).det := by
  have hinj : Function.Injective (kktMatrix H J).mulVec := fun w₁ w₂ h ↦
    sub_eq_zero.1 (kktMatrix_mulVec_eq_zero hlicq hssc (w₁ - w₂)
      (by rw [mulVec_sub, h, sub_self]))
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)

/-- Mixed primal-parameter derivative vector $L_{xp}(p_0, x_0, \rho_0) \in \mathbb{R}^n$ with
$j$-th entry $\left.\frac{\partial}{\partial p}\right|_{p_0} D_x L(p, x_0, \rho_0)(e_j)$. -/
noncomputable def eqLagrangianMixedDeriv {n r : ℕ}
    (G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ₀ : Fin r → ℝ) : Fin n → ℝ :=
  fun j ↦ deriv (fun p ↦ fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x ρ₀) x₀
    (EuclideanSpace.single j (1 : ℝ))) p₀

/-- Definitional unfolding of `eqLagrangianMixedDeriv`. -/
theorem eqLagrangianMixedDeriv_def {n r : ℕ} (G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ₀ : Fin r → ℝ) :
    eqLagrangianMixedDeriv G Φ p₀ x₀ ρ₀ = fun j ↦
      deriv (fun p ↦ fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x ρ₀) x₀
        (EuclideanSpace.single j (1 : ℝ))) p₀ := rfl

@[simp, grind =] theorem eqLagrangianMixedDeriv_apply {n r : ℕ}
    (G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ₀ : Fin r → ℝ) (j : Fin n) :
    eqLagrangianMixedDeriv G Φ p₀ x₀ ρ₀ j =
      deriv (fun p ↦ fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x ρ₀) x₀
        (EuclideanSpace.single j (1 : ℝ))) p₀ := rfl

/-- Constraint parameter partial-derivative vector $\Phi_p(p_0, x_0) \in \mathbb{R}^r$ with
$i$-th entry $\left.\frac{\partial}{\partial p}\right|_{p_0} \Phi_i(p, x_0)$. -/
noncomputable def constraintParamDeriv {n r : ℕ}
    (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Fin r → ℝ :=
  fun i ↦ deriv (fun p ↦ Φ i p x₀) p₀

/-- Definitional unfolding of `constraintParamDeriv`. -/
theorem constraintParamDeriv_def {n r : ℕ}
    (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    constraintParamDeriv Φ p₀ x₀ = fun i ↦ deriv (fun p ↦ Φ i p x₀) p₀ := rfl

@[simp, grind =] theorem constraintParamDeriv_apply {n r : ℕ}
    (Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    constraintParamDeriv Φ p₀ x₀ i = deriv (fun p ↦ Φ i p x₀) p₀ := rfl

private lemma hasDerivAt_prod_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ × E → ℝ} {DΨ : (ℝ × E) →L[ℝ] ℝ} {γ : ℝ → E} {dγ : E} {p₀ : ℝ}
    (hΨ : HasFDerivAt Ψ DΨ (p₀, γ p₀)) (hγ : HasDerivAt γ dγ p₀) :
    HasDerivAt (fun p ↦ Ψ (p, γ p)) (DΨ (1, dγ)) p₀ := by
  simpa only [Function.comp_def] using hΨ.comp_hasDerivAt p₀ ((hasDerivAt_id' p₀).prodMk hγ)

private lemma hasDerivAt_prod_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ × E → ℝ} {DΨ : (ℝ × E) →L[ℝ] ℝ} {x₀ : E} {p₀ : ℝ}
    (hΨ : HasFDerivAt Ψ DΨ (p₀, x₀)) :
    HasDerivAt (fun p ↦ Ψ (p, x₀)) (DΨ (1, 0)) p₀ :=
  hasDerivAt_prod_curve (γ := fun _ ↦ x₀) hΨ (hasDerivAt_const p₀ x₀)

private lemma partial_x_eq_fderiv_inr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ × E → ℝ} {q : ℝ × E} (hΨ : DifferentiableAt ℝ Ψ q) (v : E) :
    fderiv ℝ (fun y ↦ Ψ (q.1, y)) q.2 v = fderiv ℝ Ψ q (0, v) := by
  have hinr : HasFDerivAt (fun y : E ↦ (q.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp : HasFDerivAt (fun y : E ↦ Ψ (q.1, y))
      ((fderiv ℝ Ψ q).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.2 := by
    simpa only [Function.comp_def] using hΨ.hasFDerivAt.comp q.2 hinr
  rw [hcomp.fderiv]
  rfl

private lemma hasFDerivAt_partial_x_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : ℝ × E → ℝ} {p₀ : ℝ} {x₀ : E}
    (hΨ : ContDiffAt ℝ 2 Ψ (p₀, x₀)) (v : E) :
    ∃ Dg : (ℝ × E) →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × E ↦ fderiv ℝ (fun y ↦ Ψ (q.1, y)) q.2 v) Dg (p₀, x₀) ∧
      Dg (1, 0) = deriv (fun p ↦ fderiv ℝ (fun y ↦ Ψ (p, y)) x₀ v) p₀ ∧
      ∀ dx : E, Dg (0, dx) = fderiv ℝ (fderiv ℝ (fun y ↦ Ψ (p₀, y))) x₀ dx v := by
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) (p₀, x₀) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, v)
  have hev_eq : (fun q : ℝ × E ↦ fderiv ℝ (fun y ↦ Ψ (q.1, y)) q.2 v) =ᶠ[𝓝 (p₀, x₀)]
      fun q ↦ ev (fderiv ℝ Ψ q) := by
    filter_upwards [(hΨ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with q hq
    exact partial_x_eq_fderiv_inr hq v
  have hDg : HasFDerivAt (fun q : ℝ × E ↦ fderiv ℝ (fun y ↦ Ψ (q.1, y)) q.2 v)
      (ev.comp (fderiv ℝ (fderiv ℝ Ψ) (p₀, x₀))) (p₀, x₀) :=
    hev_eq.hasFDerivAt_iff.2 (ev.hasFDerivAt.comp (p₀, x₀) hdΨ.hasFDerivAt)
  refine ⟨_, hDg, ?_, fun dx ↦ ?_⟩
  · exact (hasDerivAt_prod_const hDg).deriv.symm
  · have hinr : HasFDerivAt (fun y : E ↦ (p₀, y)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const p₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hx1 : HasFDerivAt (fun y : E ↦ fderiv ℝ (fun z ↦ Ψ (p₀, z)) y v)
        ((ev.comp (fderiv ℝ (fderiv ℝ Ψ) (p₀, x₀))).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
      simpa only [Function.comp_def] using hDg.comp x₀ hinr
    have hΨx : ContDiffAt ℝ 2 (fun y : E ↦ Ψ (p₀, y)) x₀ :=
      hΨ.comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hdΨx : DifferentiableAt ℝ (fderiv ℝ (fun y : E ↦ Ψ (p₀, y))) x₀ :=
      (hΨx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let evE : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hx2 : HasFDerivAt (fun y : E ↦ fderiv ℝ (fun z ↦ Ψ (p₀, z)) y v)
        (evE.comp (fderiv ℝ (fderiv ℝ (fun z ↦ Ψ (p₀, z))) x₀)) x₀ := by
      simpa only [Function.comp_def, evE, ContinuousLinearMap.apply_apply] using
        evE.hasFDerivAt.comp x₀ hdΨx.hasFDerivAt
    have heq := hx1.unique hx2
    exact congr_arg (fun L : E →L[ℝ] ℝ ↦ L dx) heq

/-- **Linearized parametric KKT sensitivity equation**: along any primal-dual trajectory
`(xCurve, ρCurve)` differentiable at `p₀` that satisfies feasibility $\Phi(p, x(p)) = 0$ and
Lagrangian stationarity $D_x L(p, x(p), \rho(p)) = 0$ eventually near `p₀` for $C^2$ objective and
constraints, the sensitivity derivatives `(dx, dρ)` satisfy
$$\begin{bmatrix} L_{xx} & \Phi_x^\top \\ \Phi_x & 0 \end{bmatrix}
  \begin{bmatrix} dx \\ d\rho \end{bmatrix} = -\begin{bmatrix} L_{xp} \\ \Phi_p \end{bmatrix}.$$ -/
theorem kktMatrix_mulVec_sensitivity {n r : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {ρCurve : ℝ → Fin r → ℝ}
    {dx : EuclideanSpace ℝ (Fin n)} {dρ : Fin r → ℝ} {p₀ : ℝ}
    (hG : ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, xCurve p₀))
    (hΦ : ∀ i, ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2)
      (p₀, xCurve p₀))
    (hx : HasDerivAt xCurve dx p₀) (hρ : HasDerivAt ρCurve dρ p₀)
    (hfeas : ∀ᶠ p in 𝓝 p₀, ∀ i, Φ i p (xCurve p) = 0)
    (hstat : ∀ᶠ p in 𝓝 p₀,
      fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p)) (xCurve p) = 0) :
    kktMatrix
      (hessianMatrix
        (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀))
      (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀)) *ᵥ Sum.elim dx.ofLp dρ =
      -Sum.elim (eqLagrangianMixedDeriv G Φ p₀ (xCurve p₀) (ρCurve p₀))
        (constraintParamDeriv Φ p₀ (xCurve p₀)) := by
  let x₀ := xCurve p₀
  let ρ₀ := ρCurve p₀
  let L_xx := hessianMatrix (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x ρ₀) x₀
  let Φ_x := constraintJacobianMatrix (fun i ↦ Φ i p₀) x₀
  have hcurve : HasDerivAt (fun p ↦ (p, xCurve p)) (1, dx) p₀ := (hasDerivAt_id' p₀).prodMk hx
  rw [kktMatrix_mulVec_elim]
  ext k
  cases k with
  | inr i =>
    simp only [Sum.elim_inr, Pi.neg_apply, constraintParamDeriv_apply]
    have hdΨ : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2) (p₀, x₀) :=
      (hΦ i).differentiableAt (by norm_num)
    let DΨ := fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2) (p₀, x₀)
    have hcomp : HasDerivAt (fun p ↦ Φ i p (xCurve p)) (DΨ (1, dx)) p₀ :=
      hasDerivAt_prod_curve hdΨ.hasFDerivAt hx
    have hev_feas : (fun p ↦ Φ i p (xCurve p)) =ᶠ[𝓝 p₀] fun _ : ℝ ↦ (0 : ℝ) :=
      hfeas.mono fun p hp ↦ hp i
    have hzero : HasDerivAt (fun p ↦ Φ i p (xCurve p)) 0 p₀ :=
      hev_feas.hasDerivAt_iff.2 (hasDerivAt_const p₀ (0 : ℝ))
    have hsum0 : DΨ (1, dx) = 0 := hcomp.unique hzero
    have hp_part : deriv (fun p ↦ Φ i p x₀) p₀ = DΨ (1, 0) :=
      (hasDerivAt_prod_const hdΨ.hasFDerivAt).deriv
    have hx_part : (Φ_x *ᵥ dx.ofLp) i = DΨ (0, dx) := by
      rw [constraintJacobianMatrix_mulVec_apply]
      exact partial_x_eq_fderiv_inr hdΨ dx
    have hsplit : DΨ (1, dx) = DΨ (1, 0) + DΨ (0, dx) := by
      have h1 : ((1 : ℝ), dx) = (1, 0) + (0, dx) := by ext <;> simp
      rw [h1, map_add]
    linarith
  | inl j =>
    simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, eqLagrangianMixedDeriv_apply]
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
    let Λ₀ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q ↦ eqLagrangianSum (G q.1) (fun i ↦ Φ i q.1) q.2 ρ₀
    have hΛ₀ : ContDiffAt ℝ 2 Λ₀ (p₀, x₀) :=
      hG.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hΦ i))
    obtain ⟨Dψ₀, hDψ₀, hDψ₀_p, hDψ₀_x⟩ := hasFDerivAt_partial_x_of_contDiffAt hΛ₀ ej
    have hψ₀_curve : HasDerivAt (fun p ↦ fderiv ℝ (fun y ↦ Λ₀ (p, y)) (xCurve p) ej)
        (Dψ₀ (1, dx)) p₀ := hasDerivAt_prod_curve hDψ₀ hx
    have hL₀_cd : ContDiffAt ℝ 2 (fun y ↦ Λ₀ (p₀, y)) x₀ :=
      hΛ₀.comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hLxx_dx : Dψ₀ (0, dx) = (L_xx *ᵥ dx.ofLp) j := by
      rw [hDψ₀_x dx, hL₀_cd.isSymmSndFDerivAt (by norm_num) dx ej]
      conv_lhs =>
        arg 2
        rw [show dx = WithLp.toLp 2 dx.ofLp from rfl, ← sum_smul_single_eq_toLp dx.ofLp]
      simp only [L_xx, hessianMatrix_apply, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul,
        Λ₀, ej, mul_comm]
    have hterm_i : ∀ i : Fin r, HasDerivAt
        (fun p ↦ (ρCurve p i - ρ₀ i) * fderiv ℝ (fun y ↦ Φ i p y) (xCurve p) ej)
        (dρ i * Φ_x i j) p₀ := fun i ↦ by
      obtain ⟨Dφ, hDφ, _, _⟩ := hasFDerivAt_partial_x_of_contDiffAt (hΦ i) ej
      have hφ_curve : HasDerivAt (fun p ↦ fderiv ℝ (fun y ↦ Φ i p y) (xCurve p) ej)
          (Dφ (1, dx)) p₀ := hasDerivAt_prod_curve hDφ hx
      have hρi : HasDerivAt (fun p ↦ ρCurve p i - ρ₀ i) (dρ i) p₀ :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          p₀ hρ).sub_const (ρ₀ i))
      have hsub0 : ρCurve p₀ i - ρ₀ i = 0 := sub_self (ρ₀ i)
      have hmul := hρi.fun_mul hφ_curve
      rw [hsub0, zero_mul, add_zero] at hmul
      exact hmul
    have hsum_ρ : HasDerivAt
        (fun p ↦ ∑ i : Fin r, (ρCurve p i - ρ₀ i) * fderiv ℝ (fun y ↦ Φ i p y) (xCurve p) ej)
        ((Φ_x.transpose *ᵥ dρ) j) p₀ := by
      refine (HasDerivAt.fun_sum fun i _ ↦ hterm_i i).congr_deriv ?_
      simp [mulVec, dotProduct, mul_comm]
    have htot := hψ₀_curve.fun_add hsum_ρ
    have hev_tot : (fun p ↦ fderiv ℝ (fun y ↦ Λ₀ (p, y)) (xCurve p) ej +
        ∑ i : Fin r, (ρCurve p i - ρ₀ i) * fderiv ℝ (fun y ↦ Φ i p y) (xCurve p) ej) =ᶠ[𝓝 p₀]
        fun _ : ℝ ↦ (0 : ℝ) := by
      have hcont : ContinuousAt (fun p ↦ (p, xCurve p)) p₀ := hcurve.continuousAt
      have hevG := hcont.eventually ((hG.eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num))
      have hevΦ := Filter.eventually_all.2 fun i ↦ hcont.eventually
        (((hΦ i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
      filter_upwards [hevG, hevΦ, hstat] with p hpG hpΦ hpstat
      have hGx : DifferentiableAt ℝ (G p) (xCurve p) :=
        hpG.comp (xCurve p) (differentiableAt_const p |>.prodMk differentiableAt_id)
      have hΦx : ∀ i, DifferentiableAt ℝ (Φ i p) (xCurve p) := fun i ↦
        (hpΦ i).comp (xCurve p) (differentiableAt_const p |>.prodMk differentiableAt_id)
      have hf1 : fderiv ℝ (fun y ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) y (ρCurve p))
          (xCurve p) = fderiv ℝ (G p) (xCurve p) +
            ∑ i : Fin r, ρCurve p i • fderiv ℝ (Φ i p) (xCurve p) :=
        (hGx.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ ↦
          (hΦx i).hasFDerivAt.const_mul (ρCurve p i))).fderiv
      have hf0 : fderiv ℝ (fun y ↦ Λ₀ (p, y)) (xCurve p) =
          fderiv ℝ (G p) (xCurve p) + ∑ i : Fin r, ρ₀ i • fderiv ℝ (Φ i p) (xCurve p) :=
        (hGx.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ ↦
          (hΦx i).hasFDerivAt.const_mul (ρ₀ i))).fderiv
      have hp0 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L ej) hpstat
      rw [hf1] at hp0
      rw [hf0]
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at hp0 ⊢
      have hlin : (fderiv ℝ (G p) (xCurve p) ej +
          ∑ i : Fin r, ρ₀ i * fderiv ℝ (Φ i p) (xCurve p) ej) +
          ∑ i : Fin r, (ρCurve p i - ρ₀ i) * fderiv ℝ (Φ i p) (xCurve p) ej =
          fderiv ℝ (G p) (xCurve p) ej +
            ∑ i : Fin r, ρCurve p i * fderiv ℝ (Φ i p) (xCurve p) ej := by
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      exact hlin.trans hp0
    have htot0 : Dψ₀ (1, dx) + (Φ_x.transpose *ᵥ dρ) j = 0 :=
      htot.unique (hev_tot.hasDerivAt_iff.2 (hasDerivAt_const p₀ (0 : ℝ)))
    have hsplit : Dψ₀ (1, dx) = Dψ₀ (1, 0) + Dψ₀ (0, dx) := by
      have h1 : ((1 : ℝ), dx) = (1, 0) + (0, dx) := by ext <;> simp
      rw [h1, map_add]
    rw [hsplit, hDψ₀_p, hLxx_dx] at htot0
    linarith

/-- **Explicit inverse KKT sensitivity formula**: when the block KKT matrix at `(p₀, xCurve p₀)`
is nonsingular, the primal-dual sensitivity derivatives equal
`-(kktMatrix L_xx Φ_x)⁻¹ *ᵥ Sum.elim L_xp Φ_p` (repairing the omitted inverse in the source
display). -/
theorem sensitivity_eq_neg_inv_kktMatrix_mulVec {n r : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {ρCurve : ℝ → Fin r → ℝ}
    {dx : EuclideanSpace ℝ (Fin n)} {dρ : Fin r → ℝ} {p₀ : ℝ}
    (hG : ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, xCurve p₀))
    (hΦ : ∀ i, ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2)
      (p₀, xCurve p₀))
    (hx : HasDerivAt xCurve dx p₀) (hρ : HasDerivAt ρCurve dρ p₀)
    (hfeas : ∀ᶠ p in 𝓝 p₀, ∀ i, Φ i p (xCurve p) = 0)
    (hstat : ∀ᶠ p in 𝓝 p₀,
      fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p)) (xCurve p) = 0)
    (hdet : IsUnit (kktMatrix
      (hessianMatrix
        (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀))
      (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀))).det) :
    Sum.elim dx.ofLp dρ =
      -(kktMatrix
        (hessianMatrix
          (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀))
        (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀)))⁻¹ *ᵥ
        Sum.elim (eqLagrangianMixedDeriv G Φ p₀ (xCurve p₀) (ρCurve p₀))
          (constraintParamDeriv Φ p₀ (xCurve p₀)) := by
  let K := kktMatrix
    (hessianMatrix
      (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀))
    (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀))
  let rhs := Sum.elim (eqLagrangianMixedDeriv G Φ p₀ (xCurve p₀) (ρCurve p₀))
    (constraintParamDeriv Φ p₀ (xCurve p₀))
  have hlin : K *ᵥ Sum.elim dx.ofLp dρ = -rhs :=
    kktMatrix_mulVec_sensitivity hG hΦ hx hρ hfeas hstat
  calc
    Sum.elim dx.ofLp dρ = (K⁻¹ * K) *ᵥ Sum.elim dx.ofLp dρ := by
      rw [Matrix.nonsing_inv_mul K hdet, one_mulVec]
    _ = K⁻¹ *ᵥ (K *ᵥ Sum.elim dx.ofLp dρ) := (Matrix.mulVec_mulVec _ K⁻¹ K).symm
    _ = -K⁻¹ *ᵥ rhs := by rw [hlin, mulVec_neg, neg_mulVec]

/-- **Explicit inverse KKT sensitivity under LICQ and SSC**: combines `isUnit_kktMatrix_det` and
`sensitivity_eq_neg_inv_kktMatrix_mulVec`. -/
theorem sensitivity_eq_neg_inv_kktMatrix_mulVec_of_ssc {n r : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {ρCurve : ℝ → Fin r → ℝ}
    {dx : EuclideanSpace ℝ (Fin n)} {dρ : Fin r → ℝ} {p₀ : ℝ}
    (hG : ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, xCurve p₀))
    (hΦ : ∀ i, ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2)
      (p₀, xCurve p₀))
    (hx : HasDerivAt xCurve dx p₀) (hρ : HasDerivAt ρCurve dρ p₀)
    (hfeas : ∀ᶠ p in 𝓝 p₀, ∀ i, Φ i p (xCurve p) = 0)
    (hstat : ∀ᶠ p in 𝓝 p₀,
      fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p)) (xCurve p) = 0)
    (hlicq : LinearIndependent ℝ (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀)))
    (hssc : ∀ v : Fin n → ℝ, v ≠ 0 →
      constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀) *ᵥ v = 0 →
      0 < v ⬝ᵥ (hessianMatrix
        (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀) *ᵥ v)) :
    Sum.elim dx.ofLp dρ =
      -(kktMatrix
        (hessianMatrix
          (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x (ρCurve p₀)) (xCurve p₀))
        (constraintJacobianMatrix (fun i ↦ Φ i p₀) (xCurve p₀)))⁻¹ *ᵥ
        Sum.elim (eqLagrangianMixedDeriv G Φ p₀ (xCurve p₀) (ρCurve p₀))
          (constraintParamDeriv Φ p₀ (xCurve p₀)) :=
  sensitivity_eq_neg_inv_kktMatrix_mulVec hG hΦ hx hρ hfeas hstat
    (isUnit_kktMatrix_det hlicq hssc)

/-- The $8 \times 8$ KKT matrix built from `caseStudyHessian` and `caseStudyJacobian` is
nonsingular (`IsUnit det`). -/
theorem isUnit_kktMatrix_caseStudy_det :
    IsUnit (kktMatrix caseStudyHessian caseStudyJacobian).det :=
  isUnit_kktMatrix_det linearIndependent_caseStudyJacobian caseStudy_tangent_ssc

private lemma caseStudyHessian_isSymm : caseStudyHessian.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [caseStudyHessian_def]

private lemma hasFDerivAt_half_quadForm_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)))
      (∑ j : Fin n, (H *ᵥ x.ofLp) j • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  let Lj : Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) j
  have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp))) =
      fun y ↦ (1 / 2 : ℝ) * ∑ j : Fin n, y j * ∑ k : Fin n, H j k * y k := by
    ext y
    simp [dotProduct, mulVec]
  rw [hrew]
  have hd_inner : ∀ j : Fin n, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y j * ∑ k : Fin n, H j k * y k)
      (x j • (∑ k : Fin n, H j k • Lj k) + (∑ k : Fin n, H j k * x k) • Lj j) x := fun j ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) (Lj j) x := (Lj j).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, H j k * y k)
        (∑ k : Fin n, H j k • Lj k) x :=
      HasFDerivAt.fun_sum fun k _ ↦ ((Lj k).hasFDerivAt (x := x)).const_mul (H j k)
    exact h1.fun_mul h2
  refine ((HasFDerivAt.fun_sum fun j _ ↦ hd_inner j).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext u
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_eq_mul, mulVec,
    dotProduct]
  have hsym : ∑ j : Fin n, x j * ∑ k : Fin n, H j k * u k =
      ∑ j : Fin n, (∑ k : Fin n, H j k * x k) * u j := by
    calc
      ∑ j : Fin n, x j * ∑ k : Fin n, H j k * u k
          = ∑ j : Fin n, ∑ k : Fin n, x j * (H j k * u k) := by simp [Finset.mul_sum]
      _ = ∑ k : Fin n, ∑ j : Fin n, x j * (H j k * u k) := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ k : Fin n, H j k * x k) * u j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hjk : H k j = H j k := congr_fun (congr_fun hH j) k
          rw [hjk]
          ring
  have hLj : ∀ k : Fin n, Lj k u = u k := fun _ ↦ rfl
  have hEucl : ∀ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k) u = u k := fun _ ↦ rfl
  simp only [hLj, hEucl]
  rw [Finset.sum_add_distrib, hsym]
  ring

private lemma caseStudyKKT_inv_ne_mulVec :
    -(kktMatrix caseStudyHessian caseStudyJacobian)⁻¹ *ᵥ Sum.elim 0 (Pi.single 0 (1 : ℝ)) ≠
      -(kktMatrix caseStudyHessian caseStudyJacobian) *ᵥ Sum.elim 0 (Pi.single 0 (1 : ℝ)) := by
  let K := kktMatrix caseStudyHessian caseStudyJacobian
  let e₀ : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
  let rhs : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim 0 e₀
  intro heq
  have hmul := congr_arg (K *ᵥ ·) heq
  rw [neg_mulVec, mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv K isUnit_kktMatrix_caseStudy_det, one_mulVec,
    neg_mulVec, mulVec_neg, neg_inj] at hmul
  have hK1 : K *ᵥ rhs = Sum.elim (caseStudyJacobian.transpose *ᵥ e₀) 0 := by
    dsimp only [K, rhs]; rw [kktMatrix_mulVec_elim]; simp
  have hK2 : K *ᵥ (K *ᵥ rhs) = Sum.elim
      (caseStudyHessian *ᵥ (caseStudyJacobian.transpose *ᵥ e₀))
      (caseStudyJacobian *ᵥ (caseStudyJacobian.transpose *ᵥ e₀)) := by
    rw [hK1]; dsimp only [K]; rw [kktMatrix_mulVec_elim]; simp
  have hinr0 := congr_fun hmul.symm (Sum.inr 0)
  rw [hK2] at hinr0
  simp only [Sum.elim_inr, e₀, caseStudyJacobian_def, mulVec, dotProduct,
    Fin.sum_univ_four, Fin.isValue, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at hinr0
  norm_num at hinr0

/-- **Concrete parametric counterexample to omitting `⁻¹` on the KKT matrix**:
for `K := kktMatrix caseStudyHessian caseStudyJacobian`, there exists a smooth ($C^2$) parametric
equality-constrained `Fin 4` problem `(G, Φ)` with differentiable primal-dual KKT trajectory
`(xCurve, ρCurve)` around `p₀ = 0` whose KKT matrix at `p₀ = 0` is literally `K`, with explicit
forcing vector `rhs = Sum.elim 0 (Pi.single 0 1)` such that the true sensitivity derivative
`Sum.elim dx.ofLp dρ = -K⁻¹ *ᵥ rhs` is strictly unequal to `-K *ᵥ rhs`. -/
theorem exists_parametric_nlp_caseStudy_inv_ne_mulVec :
    let K := kktMatrix caseStudyHessian caseStudyJacobian
    IsUnit K.det ∧
    ∃ (G : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ)
      (Φ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 4) → ℝ)
      (xCurve : ℝ → EuclideanSpace ℝ (Fin 4)) (ρCurve : ℝ → Fin 4 → ℝ)
      (dx : EuclideanSpace ℝ (Fin 4)) (dρ : Fin 4 → ℝ)
      (rhs : Fin 4 ⊕ Fin 4 → ℝ),
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ G q.1 q.2) ∧
      (∀ i, ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ Φ i q.1 q.2)) ∧
      HasDerivAt xCurve dx 0 ∧ HasDerivAt ρCurve dρ 0 ∧
      (∀ p i, Φ i p (xCurve p) = 0) ∧
      (∀ p, fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p))
        (xCurve p) = 0) ∧
      hessianMatrix (fun x ↦ eqLagrangianSum (G 0) (fun i ↦ Φ i 0) x (ρCurve 0))
        (xCurve 0) = caseStudyHessian ∧
      constraintJacobianMatrix (fun i ↦ Φ i 0) (xCurve 0) = caseStudyJacobian ∧
      Sum.elim (eqLagrangianMixedDeriv G Φ 0 (xCurve 0) (ρCurve 0))
        (constraintParamDeriv Φ 0 (xCurve 0)) = rhs ∧
      Sum.elim dx.ofLp dρ = -K⁻¹ *ᵥ rhs ∧
      -K⁻¹ *ᵥ rhs ≠ -K *ᵥ rhs := by
  let K := kktMatrix caseStudyHessian caseStudyJacobian
  refine ⟨isUnit_kktMatrix_caseStudy_det, ?_⟩
  let e₀ : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
  let G : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun _ x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (caseStudyHessian *ᵥ x.ofLp))
  let Φ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun i p x ↦ (caseStudyJacobian *ᵥ x.ofLp) i + p * e₀ i
  let v₀ : Fin 4 → ℝ := -(caseStudyJacobian⁻¹ *ᵥ e₀)
  let dx : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v₀
  let w₀ : Fin 4 → ℝ := caseStudyHessian *ᵥ v₀
  let dρ : Fin 4 → ℝ := -(caseStudyJacobian.transpose⁻¹ *ᵥ w₀)
  let xCurve : ℝ → EuclideanSpace ℝ (Fin 4) := fun p ↦ p • dx
  let ρCurve : ℝ → Fin 4 → ℝ := fun p ↦ p • dρ
  let rhs : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim 0 e₀
  have hcoord : ∀ j : Fin 4,
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ q.2.ofLp j) :=
    fun j ↦ (proj4 j).contDiff.comp contDiff_snd
  have hG_cd : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ G q.1 q.2) := by
    change ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      (1 / 2 : ℝ) * ∑ j : Fin 4, q.2.ofLp j * ∑ k : Fin 4, caseStudyHessian j k * q.2.ofLp k)
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦
      (hcoord j).mul (ContDiff.sum fun k _ ↦ contDiff_const.mul (hcoord k)))
  have hΦ_cd : ∀ i, ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ Φ i q.1 q.2) := fun i ↦ by
    change ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      (∑ j : Fin 4, caseStudyJacobian i j * q.2.ofLp j) + q.1 * e₀ i)
    exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (hcoord j)).add
      (contDiff_fst.mul contDiff_const)
  have hx_deriv : HasDerivAt xCurve dx 0 := by
    simpa [xCurve] using (hasDerivAt_id' (0 : ℝ)).smul_const dx
  have hρ_deriv : HasDerivAt ρCurve dρ 0 := by
    simpa [ρCurve] using (hasDerivAt_id' (0 : ℝ)).smul_const dρ
  have hJv₀ : caseStudyJacobian *ᵥ v₀ = -e₀ := by
    simp only [v₀, mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ isUnit_caseStudyJacobian_det, one_mulVec]
  have hfeas : ∀ p i, Φ i p (xCurve p) = 0 := fun p i ↦ by
    have hxp : (xCurve p).ofLp = p • v₀ := rfl
    have hm : (caseStudyJacobian *ᵥ (p • v₀)) i = -(p * e₀ i) := by
      rw [mulVec_smul, hJv₀]
      simp
    dsimp only [Φ]
    rw [hxp, hm]
    ring
  have hΦ_fderiv : ∀ i p (x : EuclideanSpace ℝ (Fin 4)),
      HasFDerivAt (Φ i p) (∑ j : Fin 4, caseStudyJacobian i j • proj4 j) x := fun i p x ↦ by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (∑ j : Fin 4, caseStudyJacobian i j * y j) + p * e₀ i) _ x
    exact (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_proj4 j x).const_mul (caseStudyJacobian i j)).add_const (p * e₀ i)
  have hJTdρ : caseStudyJacobian.transpose *ᵥ dρ = -w₀ := by
    have hdetT : IsUnit caseStudyJacobian.transpose.det := by
      rw [Matrix.det_transpose]
      exact isUnit_caseStudyJacobian_det
    simp only [dρ, mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, one_mulVec]
  have hstat : ∀ p,
      fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p)) (xCurve p) = 0 := by
    intro p
    have hdL : HasFDerivAt (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x (ρCurve p))
        ((∑ j : Fin 4, (caseStudyHessian *ᵥ (xCurve p).ofLp) j • proj4 j) +
          ∑ i : Fin 4, ρCurve p i • ∑ j : Fin 4, caseStudyJacobian i j • proj4 j) (xCurve p) :=
      (hasFDerivAt_half_quadForm_symm caseStudyHessian_isSymm (xCurve p)).fun_add
        (HasFDerivAt.fun_sum fun i _ ↦ (hΦ_fderiv i p (xCurve p)).const_mul (ρCurve p i))
    rw [hdL.fderiv]
    ext u
    have hxp : (xCurve p).ofLp = p • v₀ := rfl
    have hρp : ρCurve p = p • dρ := rfl
    have hvec : caseStudyHessian *ᵥ (p • v₀) + caseStudyJacobian.transpose *ᵥ (p • dρ) = 0 := by
      rw [mulVec_smul, mulVec_smul, hJTdρ, smul_neg]
      exact add_neg_cancel (p • w₀)
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      proj4_apply, zero_apply]
    have hswap : ∑ i : Fin 4, ρCurve p i * ∑ j : Fin 4, caseStudyJacobian i j * u j =
        ∑ j : Fin 4, (caseStudyJacobian.transpose *ᵥ ρCurve p) j * u j := by
      calc
        ∑ i : Fin 4, ρCurve p i * ∑ j : Fin 4, caseStudyJacobian i j * u j
            = ∑ i : Fin 4, ∑ j : Fin 4, ρCurve p i * (caseStudyJacobian i j * u j) := by
              simp [Finset.mul_sum]
        _ = ∑ j : Fin 4, ∑ i : Fin 4, ρCurve p i * (caseStudyJacobian i j * u j) :=
              Finset.sum_comm
        _ = ∑ j : Fin 4, (caseStudyJacobian.transpose *ᵥ ρCurve p) j * u j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← add_mul, hxp, hρp]
    have hj0 := congr_fun hvec j
    simp only [Pi.add_apply, Pi.zero_apply] at hj0
    rw [hj0, zero_mul]
  have hx0 : xCurve 0 = 0 := by simp [xCurve]
  have hρ0 : ρCurve 0 = 0 := by simp [ρCurve]
  have hL0_eq : (fun x ↦ eqLagrangianSum (G 0) (fun i ↦ Φ i 0) x (ρCurve 0)) = G 0 := by
    ext x
    simp [eqLagrangianSum_apply, hρ0]
  have hHess : hessianMatrix (fun x ↦ eqLagrangianSum (G 0) (fun i ↦ Φ i 0) x (ρCurve 0))
      (xCurve 0) = caseStudyHessian := by
    rw [hL0_eq, hx0]
    have hfG : fderiv ℝ (G 0) =
        fun y ↦ ∑ m : Fin 4, (∑ l : Fin 4, caseStudyHessian m l * y l) • proj4 m := by
      ext y u
      rw [(hasFDerivAt_half_quadForm_symm caseStudyHessian_isSymm y).fderiv]
      simp [mulVec, dotProduct]
    ext j k
    rw [hessianMatrix_apply, hfG]
    have hd2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 4) ↦
          ∑ m : Fin 4, (∑ l : Fin 4, caseStudyHessian m l * y l) • proj4 m)
        (∑ m : Fin 4,
          (∑ l : Fin 4, caseStudyHessian m l • proj4 l).smulRight (proj4 m)) 0 :=
      HasFDerivAt.fun_sum fun m _ ↦
        (HasFDerivAt.fun_sum fun l _ ↦
          (hasFDerivAt_proj4 l 0).const_mul (caseStudyHessian m l)).smul_const (proj4 m)
    rw [hd2.fderiv]
    simpa [Pi.single_apply] using caseStudyHessian_isSymm.apply j k
  have hJac : constraintJacobianMatrix (fun i ↦ Φ i 0) (xCurve 0) = caseStudyJacobian := by
    ext i j
    rw [constraintJacobianMatrix_apply, (hΦ_fderiv i 0 (xCurve 0)).fderiv]
    simp
  have hrhs : Sum.elim (eqLagrangianMixedDeriv G Φ 0 (xCurve 0) (ρCurve 0))
      (constraintParamDeriv Φ 0 (xCurve 0)) = rhs := by
    ext (j | i)
    · simp only [Sum.elim_inl, eqLagrangianMixedDeriv_apply, hρ0, rhs, Pi.zero_apply]
      have hconst : (fun p ↦ fderiv ℝ (fun x ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) x 0)
          (xCurve 0) (EuclideanSpace.single j (1 : ℝ))) =
          fun _ ↦ fderiv ℝ (G 0) (xCurve 0) (EuclideanSpace.single j (1 : ℝ)) := by
        ext p
        congr 1
        ext x
        simp [eqLagrangianSum_apply, G]
      rw [hconst, deriv_const]
    · simp only [Sum.elim_inr, constraintParamDeriv_apply, hx0, rhs]
      have hΦ0 : (fun p ↦ Φ i p 0) = fun p ↦ p * e₀ i := by ext p; simp [Φ]
      rw [hΦ0]
      simp
  have hsens : Sum.elim dx.ofLp dρ = -K⁻¹ *ᵥ rhs := by
    have hs := sensitivity_eq_neg_inv_kktMatrix_mulVec hG_cd.contDiffAt
      (fun i ↦ (hΦ_cd i).contDiffAt) hx_deriv hρ_deriv
      (Eventually.of_forall hfeas) (Eventually.of_forall hstat)
      (by simpa only [hHess, hJac] using isUnit_kktMatrix_caseStudy_det)
    simpa only [hHess, hJac, hrhs] using hs
  exact ⟨G, Φ, xCurve, ρCurve, dx, dρ, rhs, hG_cd, hΦ_cd, hx_deriv, hρ_deriv, hfeas, hstat,
    hHess, hJac, hrhs, hsens, caseStudyKKT_inv_ne_mulVec⟩

private lemma inner_eq_dotProduct_ofLp {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- **Total-derivative sensitivity of a parameter-dependent objective**:
if `(p, x) ↦ G p x` is differentiable at `(p₀, xCurve p₀)` and `HasDerivAt xCurve dx p₀`, then
$$\left.\frac{d}{dp}\right|_{p_0} G(p, x(p)) =
  \left.\frac{\partial G}{\partial p}\right|_{(p_0, x(p_0))} +
  \nabla_x G(p_0, x(p_0)) \cdot dx.$$ -/
theorem hasDerivAt_param_obj {n : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {p₀ : ℝ}
    (hG : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, xCurve p₀))
    (hx : HasDerivAt xCurve dx p₀) :
    HasDerivAt (fun p ↦ G p (xCurve p))
      (deriv (fun p ↦ G p (xCurve p₀)) p₀ + (∇ (G p₀) (xCurve p₀)).ofLp ⬝ᵥ dx.ofLp) p₀ := by
  let x₀ := xCurve p₀
  let DG := fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, x₀)
  have hcomp : HasDerivAt (fun p ↦ G p (xCurve p)) (DG (1, dx)) p₀ :=
    hasDerivAt_prod_curve hG.hasFDerivAt hx
  have hp_part : deriv (fun p ↦ G p x₀) p₀ = DG (1, 0) :=
    (hasDerivAt_prod_const hG.hasFDerivAt).deriv
  have hx_part : (∇ (G p₀) x₀).ofLp ⬝ᵥ dx.ofLp = DG (0, dx) := by
    rw [← inner_eq_dotProduct_ofLp]
    have hgrad : ⟪∇ (G p₀) x₀, dx⟫_ℝ = fderiv ℝ (G p₀) x₀ dx := by
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (G p₀) x₀) dx = _
      simp [gradient]
    rw [hgrad]
    exact partial_x_eq_fderiv_inr hG dx
  have hsplit : DG (1, dx) = DG (1, 0) + DG (0, dx) := by
    have h1 : ((1 : ℝ), dx) = (1, 0) + (0, dx) := by ext <;> simp
    rw [h1, map_add]
  rwa [hsplit, ← hp_part, ← hx_part] at hcomp

/-- **Parameter-independent objective sensitivity specialization**: when `G₀` does not depend
explicitly on `p`, $\frac{d}{dp} G_0(x(p)) = \nabla G_0(x(p_0)) \cdot dx$. -/
theorem hasDerivAt_const_param_obj {n : ℕ} {G₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {p₀ : ℝ}
    (hG₀ : DifferentiableAt ℝ G₀ (xCurve p₀)) (hx : HasDerivAt xCurve dx p₀) :
    HasDerivAt (fun p ↦ G₀ (xCurve p)) ((∇ G₀ (xCurve p₀)).ofLp ⬝ᵥ dx.ofLp) p₀ := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G₀ q.2) (p₀, xCurve p₀) :=
    hG₀.comp (p₀, xCurve p₀) differentiableAt_snd
  simpa [deriv_const] using hasDerivAt_param_obj (G := fun _ x ↦ G₀ x) hd hx

/-- **Envelope theorem for equality-constrained parametric NLP**: along a differentiable feasible
curve `xCurve` ($\Phi(p, x(p)) = 0$ near `p₀`) satisfying Lagrangian stationarity
$D_x L(p_0, x(p_0), \rho_0) = 0$ at `p₀`, the total parameter derivative of `G(p, x(p))` equals
the fixed-state partial parameter derivative $\left.\frac{\partial}{\partial p}\right|_{p_0}
L(p, x(p_0), \rho_0)$. -/
theorem hasDerivAt_param_obj_envelope {n r : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : Fin r → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)}
    {ρ₀ : Fin r → ℝ} {p₀ : ℝ}
    (hG : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ G q.1 q.2) (p₀, xCurve p₀))
    (hΦ : ∀ i, DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ i q.1 q.2)
      (p₀, xCurve p₀))
    (hx : HasDerivAt xCurve dx p₀)
    (hfeas : ∀ᶠ p in 𝓝 p₀, ∀ i, Φ i p (xCurve p) = 0)
    (hstat : fderiv ℝ (fun x ↦ eqLagrangianSum (G p₀) (fun i ↦ Φ i p₀) x ρ₀) (xCurve p₀) = 0) :
    HasDerivAt (fun p ↦ G p (xCurve p))
      (deriv (fun p ↦ eqLagrangianSum (G p) (fun i ↦ Φ i p) (xCurve p₀) ρ₀) p₀) p₀ := by
  let x₀ := xCurve p₀
  let Λ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ eqLagrangianSum (G q.1) (fun i ↦ Φ i q.1) q.2 ρ₀
  have hΛ : DifferentiableAt ℝ Λ (p₀, x₀) :=
    hG.add (DifferentiableAt.fun_sum fun i _ ↦ (hΦ i).const_mul (ρ₀ i))
  have hcomp : HasDerivAt (fun p ↦ Λ (p, xCurve p)) (fderiv ℝ Λ (p₀, x₀) (1, dx)) p₀ :=
    hasDerivAt_prod_curve hΛ.hasFDerivAt hx
  have hp_part : deriv (fun p ↦ Λ (p, x₀)) p₀ = fderiv ℝ Λ (p₀, x₀) (1, 0) :=
    (hasDerivAt_prod_const hΛ.hasFDerivAt).deriv
  have hx_part : fderiv ℝ Λ (p₀, x₀) (0, dx) = 0 := by
    rw [← partial_x_eq_fderiv_inr hΛ dx]
    exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L dx) hstat
  have hsplit : fderiv ℝ Λ (p₀, x₀) (1, dx) = deriv (fun p ↦ Λ (p, x₀)) p₀ := by
    have h1 : ((1 : ℝ), dx) = (1, 0) + (0, dx) := by ext <;> simp
    rw [h1, map_add, ← hp_part, hx_part, add_zero]
  rw [hsplit] at hcomp
  have hev : (fun p ↦ Λ (p, xCurve p)) =ᶠ[𝓝 p₀] fun p ↦ G p (xCurve p) := by
    filter_upwards [hfeas] with p hp
    simp [Λ, eqLagrangianSum_apply, hp]
  exact hev.hasDerivAt_iff.1 hcomp

/-- Time-scaled terminal-mass objective $G(t_f, x) = -x_3 - (c t_f) x_2$ corresponding to
$-z - k_{10} \xi_3$ with $k_{10} = c t_f$. -/
def scaledMassObjective (c : ℝ) (tf : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -x 3 - (c * tf) * x 2

/-- Definitional unfolding of `scaledMassObjective`. -/
theorem scaledMassObjective_def (c : ℝ) :
    scaledMassObjective c = fun tf x ↦ -x 3 - (c * tf) * x 2 := rfl

@[simp, grind =] theorem scaledMassObjective_apply (c tf : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    scaledMassObjective c tf x = -x 3 - (c * tf) * x 2 := rfl

/-- **Explicit terminal-time dependence witness for `scaledMassObjective`**:
when `c ≠ 0` and `xCurve tf₀ 2 ≠ 0` ($\xi_3(t_{f,0}) \neq 0$), the total derivative
$\left.\frac{d}{dt_f}\right|_{t_{f,0}} G(t_f, x(t_f))$ differs strictly from the chain-rule-only
term $\nabla_x G(t_{f,0}, x(t_{f,0})) \cdot dx$ by $-c \xi_3(t_{f,0}) \neq 0$. -/
theorem deriv_scaledMassObjective_ne_grad_dot_dx {c tf₀ : ℝ}
    {xCurve : ℝ → EuclideanSpace ℝ (Fin 4)} {dx : EuclideanSpace ℝ (Fin 4)}
    (hc : c ≠ 0) (hx : HasDerivAt xCurve dx tf₀) (hx2 : xCurve tf₀ 2 ≠ 0) :
    deriv (fun tf ↦ scaledMassObjective c tf (xCurve tf)) tf₀ ≠
      (∇ (scaledMassObjective c tf₀) (xCurve tf₀)).ofLp ⬝ᵥ dx.ofLp := by
  have hd : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦ scaledMassObjective c q.1 q.2)
      (tf₀, xCurve tf₀) := by
    change DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      -(proj4 3 q.2) - (c * q.1) * proj4 2 q.2) (tf₀, xCurve tf₀)
    exact ((proj4 3).differentiableAt.comp _ differentiableAt_snd).neg.sub
      (((differentiableAt_const c).mul differentiableAt_fst).mul
        ((proj4 2).differentiableAt.comp _ differentiableAt_snd))
  have htot := (hasDerivAt_param_obj hd hx).deriv
  have hpart : HasDerivAt (fun tf ↦ scaledMassObjective c tf (xCurve tf₀))
      (-(c * xCurve tf₀ 2)) tf₀ := by
    change HasDerivAt (fun tf : ℝ ↦ -xCurve tf₀ 3 - (c * tf) * xCurve tf₀ 2) _ tf₀
    have hlin : HasDerivAt (fun tf : ℝ ↦ (c * tf) * xCurve tf₀ 2) (c * xCurve tf₀ 2) tf₀ := by
      simpa [mul_assoc] using
        (((hasDerivAt_id' tf₀).const_mul c).mul_const (xCurve tf₀ 2))
    simpa using (hasDerivAt_const tf₀ (-xCurve tf₀ 3)).fun_sub hlin
  rw [htot, hpart.deriv]
  intro heq
  have hmul0 : c * xCurve tf₀ 2 = 0 := by linarith
  exact mul_ne_zero hc hx2 hmul0

end KKTSensitivity

end Optimization

end Papers.arxiv_2208_08969
