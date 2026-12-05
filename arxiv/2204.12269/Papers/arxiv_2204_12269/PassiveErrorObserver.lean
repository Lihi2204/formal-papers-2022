module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Ecker, K. Schlacher, M. Schöberl,
   "Observer Design for an Inertia Wheel Pendulum with Static Friction", arXiv:2204.12269 (v1),
   https://arxiv.org/abs/2204.12269, DOI: https://doi.org/10.1016/j.ifacol.2022.09.114. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2204_12269.PortHamiltonianModel

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Observer with Passive Error Dynamics

Formalization of Section 3.3 and Section 4.2 (`line 806`) of L. Ecker,
K. Schlacher, and M. Schöberl, *Observer Design for an Inertia Wheel Pendulum with Static Friction*
(`arXiv:2204.12269v1`), covering the port-Hamiltonian passive error observer, exterior-wedge output
dependency, damping injection, non-sticking and sticking inertia wheel pendulum observers, global
exponential convergence, and the sticking $R_d$ definiteness discrepancy.

## Main declarations

- **General passive error observer**: `Papers.arxiv_2204_12269.phObserverField`,
  `Papers.arxiv_2204_12269.phCompensation`,
  `Papers.arxiv_2204_12269.hasDerivAt_phObserver_error`,
  `Papers.arxiv_2204_12269.hasDerivAt_phErrorHamiltonian`,
  `Papers.arxiv_2204_12269.covectorWedge`, `Papers.arxiv_2204_12269.exteriorWedgeOutput`,
  `Papers.arxiv_2204_12269.exteriorWedgeOutput_eq_zero_of_factors`,
  `Papers.arxiv_2204_12269.forall_exteriorWedgeOutput_coord_zero_iff`,
  `Papers.arxiv_2204_12269.phDampingInput`,
  `Papers.arxiv_2204_12269.ph_damping_matching_identity`,
  `Papers.arxiv_2204_12269.ph_damping_matching_neg_of_posDef`,
  `Papers.arxiv_2204_12269.isHurwitzStable_sub_mul_of_posDef`.
- **Non-sticking IWP observer**: `Papers.arxiv_2204_12269.nonStickingErrorHamiltonian`,
  `Papers.arxiv_2204_12269.nonStickingErrorHessian`,
  `Papers.arxiv_2204_12269.nonStickingErrorHamiltonianGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_nonStickingErrorHamiltonian`,
  `Papers.arxiv_2204_12269.posDef_nonStickingErrorHessian`,
  `Papers.arxiv_2204_12269.nonStickingOutputComp`,
  `Papers.arxiv_2204_12269.phCompensation_iwp_eq_nonStickingOutputComp`,
  `Papers.arxiv_2204_12269.exteriorWedgeOutput_phCompensation_iwp_eq_zero`,
  `Papers.arxiv_2204_12269.nonStickingBarR`, `Papers.arxiv_2204_12269.nonStickingDesiredR`,
  `Papers.arxiv_2204_12269.nonStickingObserverDamping`,
  `Papers.arxiv_2204_12269.phDampingInput_nonSticking_eq`,
  `Papers.arxiv_2204_12269.posDef_nonStickingDesiredR`,
  `Papers.arxiv_2204_12269.hasDerivAt_nonStickingErrorHamiltonian_neg`,
  `Papers.arxiv_2204_12269.isHurwitzStable_nonStickingPassiveClosedLoop`,
  `Papers.arxiv_2204_12269.exists_exp_decay_nonStickingPassiveObserver`,
  `Papers.arxiv_2204_12269.tendsto_nonStickingPassiveObserver_error_zero`,
  `Papers.arxiv_2204_12269.exists_exp_decay_nonStickingPassiveObserver_vel`,
  `Papers.arxiv_2204_12269.tendsto_nonStickingPassiveObserver_vel_error_zero`.
- **Sticking IWP observer and Section 4.2 gains**:
  `Papers.arxiv_2204_12269.stickingErrorHamiltonian`,
  `Papers.arxiv_2204_12269.stickingErrorHessian`,
  `Papers.arxiv_2204_12269.stickingErrorHamiltonianGrad`,
  `Papers.arxiv_2204_12269.hasFDerivAt_stickingErrorHamiltonian`,
  `Papers.arxiv_2204_12269.posDef_stickingErrorHessian`,
  `Papers.arxiv_2204_12269.stickingOutputComp`,
  `Papers.arxiv_2204_12269.phCompensation_sticking_eq`,
  `Papers.arxiv_2204_12269.exteriorWedgeOutput_phCompensation_sticking_eq_zero`,
  `Papers.arxiv_2204_12269.stickingBarR`, `Papers.arxiv_2204_12269.stickingDesiredR`,
  `Papers.arxiv_2204_12269.stickingObserverDamping`,
  `Papers.arxiv_2204_12269.phDampingInput_sticking_eq`,
  `Papers.arxiv_2204_12269.posDef_stickingDesiredR_iff`,
  `Papers.arxiv_2204_12269.hasDerivAt_stickingErrorHamiltonian_neg`,
  `Papers.arxiv_2204_12269.isHurwitzStable_stickingPassiveClosedLoop`,
  `Papers.arxiv_2204_12269.exists_exp_decay_stickingPassiveObserver`,
  `Papers.arxiv_2204_12269.tendsto_stickingPassiveObserver_error_zero`,
  `Papers.arxiv_2204_12269.exists_exp_decay_stickingPassiveObserver_vel`,
  `Papers.arxiv_2204_12269.tendsto_stickingPassiveObserver_vel_error_zero`,
  `Papers.arxiv_2204_12269.labAlpha`, `Papers.arxiv_2204_12269.labBeta`,
  `Papers.arxiv_2204_12269.not_posDef_literalStickingDesiredR`,
  `Papers.arxiv_2204_12269.not_posDef_literalStickingDesiredR_lab`,
  `Papers.arxiv_2204_12269.posDef_stickingDesiredR_lab`.

## Source correspondence

- `ifacconf.tex`, Section 3.3 (`lines 505–548`,
  ): `Papers.arxiv_2204_12269.phObserverField` through
  `Papers.arxiv_2204_12269.isHurwitzStable_sub_mul_of_posDef`.
- `ifacconf.tex`, Section 3.3 (`lines 549–598`) and Section 4.2
  (`line 806`): `Papers.arxiv_2204_12269.nonStickingErrorHamiltonian` through
  `Papers.arxiv_2204_12269.not_posDef_literalStickingDesiredR_lab`.

## Formalization notes

- **Statement discrepancy in the sticking desired dissipation matrix $R_d = R + \bar{R} > 0$**:
  Section 3.3 requires $R_d = R + \bar{R} > 0$ (`line 533`) and sets $\bar{R} = \mathrm{diag}(\beta,
  0)$ in stiction (`lines 586–589`). Combining $\bar{R}$ with the literal printed
  $R = \mathrm{diag}(d_1, 0)$ from
  (`Papers.arxiv_2204_12269.literalStickingPHDissipation`) yields $\mathrm{diag}(d_1 + \beta, 0)$,
  which is never positive definite (`Papers.arxiv_2204_12269.not_posDef_literalStickingDesiredR`,
  `Papers.arxiv_2204_12269.not_posDef_literalStickingDesiredR_lab`), whereas with
  `Papers.arxiv_2204_12269.stickingPHDissipation` ($\mathrm{diag}(0, d_1)$),
  $R_d = \mathrm{diag}(\beta, d_1) > 0$ iff $\beta > 0$ and $d_1 > 0$
  (`Papers.arxiv_2204_12269.posDef_stickingDesiredR_iff`,
  `Papers.arxiv_2204_12269.posDef_stickingDesiredR_lab`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open Filter Matrix Topology Dynamics
open scoped Matrix

/-! ### 1. General Port-Hamiltonian Passive Error Observer -/

section GeneralPassiveObserver

/-- Nonlinear port-Hamiltonian observer vector field $(J - R)(\nabla H(\hat{x}) + \Phi) + G u - u_o$
on `n → ℝ` for interconnection matrix `J`, dissipation matrix `R`, input matrix `G`, Hamiltonian
gradient `gradH`, compensation vector `Φ`, plant input `u`, damping injection `uObs`, and state
estimate `xHat`. -/
def phObserverField {n m : Type*} [Fintype n] [Fintype m] (J R : Matrix n n ℝ) (G : Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Φ : n → ℝ) (u : m → ℝ) (uObs xHat : n → ℝ) : n → ℝ :=
  (J - R) *ᵥ (gradH xHat + Φ) + G *ᵥ u - uObs
theorem phObserverField_def {n m : Type*} [Fintype n] [Fintype m] (J R : Matrix n n ℝ)
    (G : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Φ : n → ℝ) (u : m → ℝ) (uObs xHat : n → ℝ) :
    phObserverField J R G gradH Φ u uObs xHat = (J - R) *ᵥ (gradH xHat + Φ) + G *ᵥ u - uObs := rfl
@[simp, grind =] theorem phObserverField_zero_zero {n m : Type*} [Fintype n] [Fintype m]
    (J R : Matrix n n ℝ) (G : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (u : m → ℝ) (xHat : n → ℝ) :
    phObserverField J R G gradH 0 u 0 xHat = phVectorField J R G gradH xHat u := by
  rw [phObserverField_def, phVectorField_def, add_zero, sub_zero]
@[simp, grind =] theorem phObserverField_apply {n m : Type*} [Fintype n] [Fintype m]
    (J R : Matrix n n ℝ) (G : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Φ : n → ℝ) (u : m → ℝ)
    (uObs xHat : n → ℝ) (i : n) : phObserverField J R G gradH Φ u uObs xHat i =
      ((J - R) *ᵥ (gradH xHat + Φ)) i + (G *ᵥ u) i - uObs i := rfl
/-- Hamiltonian-shaping compensation vector $\Phi(x, \hat{x}) = \nabla H(x) - \nabla H(\hat{x}) -
\nabla H_d(x - \hat{x})$ on `n → ℝ` aligning the observer error dynamics with `gradHd`. -/
def phCompensation {n : Type*} (gradH gradHd : (n → ℝ) → (n → ℝ)) (x xHat : n → ℝ) : n → ℝ :=
  gradH x - gradH xHat - gradHd (x - xHat)
theorem phCompensation_def {n : Type*} (gradH gradHd : (n → ℝ) → (n → ℝ)) (x xHat : n → ℝ) :
    phCompensation gradH gradHd x xHat = gradH x - gradH xHat - gradHd (x - xHat) := rfl
@[simp, grind =] theorem phCompensation_apply {n : Type*} (gradH gradHd : (n → ℝ) → (n → ℝ))
    (x xHat : n → ℝ) (i : n) :
    phCompensation gradH gradHd x xHat i = gradH x i - gradH xHat i - gradHd (x - xHat) i := rfl
@[simp, grind =] theorem phCompensation_self {n : Type*} (gradH gradHd : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) : phCompensation gradH gradHd x x = -gradHd 0 := by
  rw [phCompensation_def, sub_self, sub_self, zero_sub]
/-- Along a port-Hamiltonian plant trajectory `x` driven by `Dynamics.phVectorField` and an observer
trajectory `xHat` driven by `Papers.arxiv_2204_12269.phObserverField` with
`Papers.arxiv_2204_12269.phCompensation`, the error $e = x - \hat{x}$ satisfies
$\dot{e}(t) = (J - R) \nabla H_d(e(t)) + u_o(t)$. -/
theorem hasDerivAt_phObserver_error {n m : Type*} [Fintype n] [Fintype m] {J R : Matrix n n ℝ}
    {G : Matrix n m ℝ} {gradH gradHd : (n → ℝ) → (n → ℝ)} {x xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {uObs : ℝ → n → ℝ} {t : ℝ} (hx : HasDerivAt x (phVectorField J R G gradH (x t) (u t)) t)
    (hxHat : HasDerivAt xHat (phObserverField J R G gradH
      (phCompensation gradH gradHd (x t) (xHat t)) (u t) (uObs t) (xHat t)) t) :
    HasDerivAt (fun s ↦ x s - xHat s) ((J - R) *ᵥ gradHd (x t - xHat t) + uObs t) t := by
  refine (hx.sub hxHat).congr_deriv ?_
  have hsub : gradH (xHat t) + phCompensation gradH gradHd (x t) (xHat t) =
      gradH (x t) - gradHd (x t - xHat t) := by rw [phCompensation_def]; abel
  rw [phVectorField_def, phObserverField_def, hsub, mulVec_sub]; abel
private lemma dotProduct_skewSymm_mulVec_self {n : Type*} [Fintype n] {J : Matrix n n ℝ}
    (hJ : Jᵀ = -J) (v : n → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ v)) := by
    calc v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = -(v ⬝ᵥ (J *ᵥ v)) := by rw [hJ, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
/-- Under skew-symmetry `Jᵀ = -J` and Fréchet differentiability of `Hd` with gradient
`gradHd (x t - xHat t)`, the desired error Hamiltonian $H_d(x - \hat{x})$ along plant and
compensated observer trajectories satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} H_d(e) = -\nabla H_d(e)^T R \nabla H_d(e) + \nabla H_d(e)^T u_o$. -/
theorem hasDerivAt_phErrorHamiltonian {n m : Type*} [Fintype n] [Fintype m] {J R : Matrix n n ℝ}
    (hJ : Jᵀ = -J) {G : Matrix n m ℝ} {Hd : (n → ℝ) → ℝ} {gradH gradHd : (n → ℝ) → (n → ℝ)}
    {x xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {uObs : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (phVectorField J R G gradH (x t) (u t)) t)
    (hxHat : HasDerivAt xHat (phObserverField J R G gradH
      (phCompensation gradH gradHd (x t) (xHat t)) (u t) (uObs t) (xHat t)) t)
    (hHd : HasFDerivAt Hd (dotProductCLM (gradHd (x t - xHat t))) (x t - xHat t)) :
    HasDerivAt (fun s ↦ Hd (x s - xHat s))
      (-(gradHd (x t - xHat t) ⬝ᵥ (R *ᵥ gradHd (x t - xHat t))) +
        gradHd (x t - xHat t) ⬝ᵥ uObs t) t := by
  refine (hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
    (hasDerivAt_phObserver_error hx hxHat) hHd).congr_deriv ?_
  rw [sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_skewSymm_mulVec_self hJ, zero_sub]
/-- Exterior wedge product of $m + 1$ covectors on `V`, realized via `Matrix.detRowAlternating`. -/
def covectorWedge {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (α₀ : V →ₗ[ℝ] ℝ)
    (β : Fin m → (V →ₗ[ℝ] ℝ)) : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi (Fin.cons α₀ β))
theorem covectorWedge_def {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (α₀ : V →ₗ[ℝ] ℝ)
    (β : Fin m → (V →ₗ[ℝ] ℝ)) :
    covectorWedge α₀ β = Matrix.detRowAlternating.compLinearMap (LinearMap.pi (Fin.cons α₀ β)) := by
  rfl
@[simp, grind =] theorem covectorWedge_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (α₀ : V →ₗ[ℝ] ℝ) (β : Fin m → (V →ₗ[ℝ] ℝ)) (v : Fin (m + 1) → V) : covectorWedge α₀ β v =
      (Matrix.of fun i j : Fin (m + 1) ↦
        (Fin.cons (α := fun _ ↦ V →ₗ[ℝ] ℝ) α₀ β j) (v i)).det := rfl
private lemma covectorWedge_eq_detRowAlternating_transpose {V : Type*} [AddCommGroup V]
    [Module ℝ V] {m : ℕ} (α₀ : V →ₗ[ℝ] ℝ) (β : Fin m → (V →ₗ[ℝ] ℝ)) (v : Fin (m + 1) → V) :
    covectorWedge α₀ β v = Matrix.detRowAlternating (fun j i : Fin (m + 1) ↦
      (Fin.cons (α := fun _ ↦ V →ₗ[ℝ] ℝ) α₀ β j) (v i)) := by
  rw [covectorWedge_apply, ← Matrix.det_transpose]; rfl
private lemma covectorWedge_eq_zero_of_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (β : Fin m → (V →ₗ[ℝ] ℝ)) (j : Fin m) : covectorWedge (β j) β = 0 := by
  ext v; rw [covectorWedge_eq_detRowAlternating_transpose, zero_apply]
  exact Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp) (Fin.succ_ne_zero j).symm
/-- If $\alpha_0 = \sum_{j=1}^m c_j \beta_j$, then `covectorWedge α₀ β = 0`. -/
theorem covectorWedge_sum_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (β : Fin m → (V →ₗ[ℝ] ℝ)) (c : Fin m → ℝ) : covectorWedge (∑ j : Fin m, c j • β j) β = 0 := by
  ext v; rw [covectorWedge_eq_detRowAlternating_transpose, zero_apply]
  let R₀ : Fin (m + 1) → Fin (m + 1) → ℝ := fun k i ↦
    (Fin.cons (α := fun _ ↦ V →ₗ[ℝ] ℝ) 0 β k) (v i)
  have hsum : (fun k i : Fin (m + 1) ↦
      (Fin.cons (α := fun _ ↦ V →ₗ[ℝ] ℝ) (∑ j : Fin m, c j • β j) β k) (v i)) =
      Function.update R₀ 0 (∑ j : Fin m, c j • fun i ↦ β j (v i)) := by
    ext k i; refine Fin.cases (by simp [R₀, LinearMap.sum_apply])
      (fun r ↦ by simp [R₀, Fin.succ_ne_zero]) k
  rw [hsum, Matrix.detRowAlternating.map_update_sum, Finset.sum_eq_zero]
  intro j _; rw [Matrix.detRowAlternating.map_update_smul]
  have hj : Function.update R₀ 0 (fun i ↦ β j (v i)) = fun k i ↦
      (Fin.cons (α := fun _ ↦ V →ₗ[ℝ] ℝ) (β j) β k) (v i) := by
    ext k i; refine Fin.cases (by simp [R₀]) (fun r ↦ by simp [R₀, Fin.succ_ne_zero]) k
  have h0 := DFunLike.congr_fun (covectorWedge_eq_zero_of_eq β j) v
  rw [covectorWedge_eq_detRowAlternating_transpose, zero_apply] at h0; rw [hj, h0, smul_zero]
/-- Alternating $(m + 1)$-form $\mathrm{d}\phi(x) \wedge \mathrm{d}h^1(x) \wedge \dots \wedge
\mathrm{d}h^m(x)$ on `ι → ℝ` built from the Fréchet derivatives of `ϕ` and the components of `h`. -/
noncomputable def exteriorWedgeOutput {ι : Type*} {m : ℕ} (ϕ : (ι → ℝ) → ℝ)
    (h : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : (ι → ℝ) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ :=
  covectorWedge (fderiv ℝ ϕ x).toLinearMap (fun j ↦ (fderiv ℝ (fun z ↦ h z j) x).toLinearMap)
theorem exteriorWedgeOutput_def {ι : Type*} {m : ℕ} (ϕ : (ι → ℝ) → ℝ)
    (h : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : exteriorWedgeOutput ϕ h x =
      covectorWedge (fderiv ℝ ϕ x).toLinearMap
        (fun j ↦ (fderiv ℝ (fun z ↦ h z j) x).toLinearMap) := rfl
@[simp, grind =] theorem exteriorWedgeOutput_apply {ι : Type*} {m : ℕ} (ϕ : (ι → ℝ) → ℝ)
    (h : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) (v : Fin (m + 1) → (ι → ℝ)) :
    exteriorWedgeOutput ϕ h x v = (Matrix.of fun i j : Fin (m + 1) ↦
      (Fin.cons (α := fun _ ↦ (ι → ℝ) →ₗ[ℝ] ℝ) (fderiv ℝ ϕ x).toLinearMap
        (fun r ↦ (fderiv ℝ (fun z ↦ h z r) x).toLinearMap) j) (v i)).det := rfl
private lemma exteriorWedgeOutput_fin_one_apply {ι : Type*} (ϕ : (ι → ℝ) → ℝ)
    (h : (ι → ℝ) → (Fin 1 → ℝ)) (x u w : ι → ℝ) : exteriorWedgeOutput ϕ h x ![u, w] =
      fderiv ℝ ϕ x u * fderiv ℝ (fun z ↦ h z 0) x w -
        fderiv ℝ ϕ x w * fderiv ℝ (fun z ↦ h z 0) x u := by
  rw [exteriorWedgeOutput_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_one, cons_val_zero, cons_val_one,
    ContinuousLinearMap.coe_coe]; ring
/-- If `ϕ : (ι → ℝ) → ℝ` on a finite-dimensional state space `[Finite ι]` factors through the output
map `h : (ι → ℝ) → (Fin m → ℝ)` via `ϕ z = ψ (h z)` with `h` differentiable at `x` and `ψ`
differentiable at `h x`, then `exteriorWedgeOutput ϕ h x = 0`. -/
theorem exteriorWedgeOutput_eq_zero_of_factors {ι : Type*} [Finite ι] {m : ℕ} {ϕ : (ι → ℝ) → ℝ}
    {h : (ι → ℝ) → (Fin m → ℝ)} {ψ : (Fin m → ℝ) → ℝ} {x : ι → ℝ} (hfac : ∀ z, ϕ z = ψ (h z))
    (hh : DifferentiableAt ℝ h x) (hψ : DifferentiableAt ℝ ψ (h x)) :
    exteriorWedgeOutput ϕ h x = 0 := by
  cases nonempty_fintype ι
  have hfderiv_ϕ : fderiv ℝ ϕ x = (fderiv ℝ ψ (h x)).comp (fderiv ℝ h x) := by
    rw [show ϕ = ψ ∘ h from funext hfac]; exact (hψ.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  have hfderiv_hj : ∀ j : Fin m, fderiv ℝ (fun z ↦ h z j) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp (fderiv ℝ h x) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp x
      hh.hasFDerivAt).fderiv
  have hspan : (fderiv ℝ ϕ x).toLinearMap = ∑ j : Fin m, (fderiv ℝ ψ (h x) (Pi.single j 1)) •
      (fderiv ℝ (fun z ↦ h z j) x).toLinearMap := LinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.coe_coe, hfderiv_ϕ, ContinuousLinearMap.comp_apply, LinearMap.sum_apply]
    have hw : fderiv ℝ h x v = ∑ j : Fin m, (fderiv ℝ h x v j) • Pi.single j (1 : ℝ) := by
      ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hw, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, hfderiv_hj j,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
  rw [exteriorWedgeOutput_def, hspan]; exact covectorWedge_sum_smul_eq_zero _ _
private lemma exteriorWedgeOutput_coord_zero_of_eq {ι : Type*} [Finite ι] (i₀ : ι)
    {ϕ : (ι → ℝ) → ℝ} {f : ℝ → ℝ} {x : ι → ℝ} (hf_eq : ∀ z, ϕ z = f (z i₀))
    (hf : DifferentiableAt ℝ f (x i₀)) :
    exteriorWedgeOutput ϕ (fun z (_ : Fin 1) ↦ z i₀) x = 0 := by
  cases nonempty_fintype ι
  let q0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hh : DifferentiableAt ℝ (fun z : ι → ℝ ↦ fun _ : Fin 1 ↦ z i₀) x :=
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i₀).differentiableAt
  exact exteriorWedgeOutput_eq_zero_of_factors (ψ := fun y ↦ f (q0 y)) hf_eq hh
    (hf.comp (fun _ ↦ x i₀) q0.differentiableAt)
/-- For any differentiable function `ϕ : (Fin (k + 1) → ℝ) → ℝ`, the exterior wedge product
`exteriorWedgeOutput ϕ (fun z _ ↦ z 0) x` vanishes at every `x` if and only if `ϕ x` depends solely
on the first coordinate `x 0` (`∀ x, ϕ x = ϕ (Pi.single 0 (x 0))`). -/
theorem forall_exteriorWedgeOutput_coord_zero_iff {k : ℕ} {ϕ : (Fin (k + 1) → ℝ) → ℝ}
    (hϕ : Differentiable ℝ ϕ) : (∀ x, exteriorWedgeOutput ϕ (fun z (_ : Fin 1) ↦ z 0) x = 0) ↔
      ∀ x, ϕ x = ϕ (Pi.single 0 (x 0)) := by
  let h : (Fin (k + 1) → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0
  let p0 : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) 0
  refine ⟨fun hw x ↦ ?_, fun hdep x ↦ ?_⟩
  · let x₀ : Fin (k + 1) → ℝ := Pi.single 0 (x 0)
    let v : Fin (k + 1) → ℝ := x - x₀; let e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
    let γ : ℝ → (Fin (k + 1) → ℝ) := fun s ↦ x₀ + s • v
    have hderiv_zero : ∀ s : ℝ, HasDerivAt (ϕ ∘ γ) 0 s := fun s ↦ by
      have hγ : HasDerivAt γ v s := hasDerivAt_pi.mpr fun i ↦ by
        simpa only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_add] using
          ((hasDerivAt_id' s).mul_const (v i)).const_add (x₀ i)
      have hcomp := (hϕ (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
      have hw_eval : exteriorWedgeOutput ϕ h (γ s) ![v, e₀] = 0 := by rw [hw (γ s), zero_apply]
      rw [exteriorWedgeOutput_fin_one_apply] at hw_eval
      change fderiv ℝ ϕ (γ s) v * fderiv ℝ (fun z ↦ z 0) (γ s) e₀ -
        fderiv ℝ ϕ (γ s) e₀ * fderiv ℝ (fun z ↦ z 0) (γ s) v = 0 at hw_eval
      rw [show fderiv ℝ (fun z : Fin (k + 1) → ℝ ↦ z 0) (γ s) = p0 from p0.fderiv,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
        show e₀ 0 = 1 by simp [e₀], show v 0 = 0 by simp [v, x₀], mul_one, mul_zero,
        sub_zero] at hw_eval
      exact hw_eval ▸ hcomp
    have hconst : ϕ (γ 1) = ϕ (γ 0) := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv_zero s).differentiableAt) (fun s ↦ (hderiv_zero s).deriv) 1 0
    rwa [show γ 1 = x by simp [γ, v, x₀], show γ 0 = x₀ by simp [γ]] at hconst
  · let s0 : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
      ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) 0
    exact exteriorWedgeOutput_coord_zero_of_eq 0 (f := fun r ↦ ϕ (s0 r)) hdep
      ((hϕ (s0 (x 0))).comp (x 0) s0.differentiableAt)
/-- Observer damping-injection input vector $u_o(e) = -\bar{R} \nabla H_d(e)$ on `n → ℝ` generated
by an injected dissipation matrix `Rbar` and error-Hamiltonian gradient `gradHd`. -/
def phDampingInput {n : Type*} [Fintype n] (Rbar : Matrix n n ℝ)
    (gradHd : (n → ℝ) → (n → ℝ)) (e : n → ℝ) : n → ℝ := -(Rbar *ᵥ gradHd e)
theorem phDampingInput_def {n : Type*} [Fintype n] (Rbar : Matrix n n ℝ)
    (gradHd : (n → ℝ) → (n → ℝ)) (e : n → ℝ) :
    phDampingInput Rbar gradHd e = -(Rbar *ᵥ gradHd e) := rfl
@[simp, grind =] theorem phDampingInput_apply {n : Type*} [Fintype n] (Rbar : Matrix n n ℝ)
    (gradHd : (n → ℝ) → (n → ℝ)) (e : n → ℝ) (i : n) :
    phDampingInput Rbar gradHd e i = -(Rbar *ᵥ gradHd e) i := rfl
@[simp, grind =] theorem phDampingInput_zero_left {n : Type*} [Fintype n]
    (gradHd : (n → ℝ) → (n → ℝ)) (e : n → ℝ) : phDampingInput (0 : Matrix n n ℝ) gradHd e = 0 := by
  rw [phDampingInput_def, zero_mulVec, neg_zero]
/-- Algebraic damping-injection matching identity: substituting
`uObs = phDampingInput Rbar gradHd e` combines plant dissipation `R` and injected dissipation `Rbar`
into the quadratic form $-\nabla H_d(e)^T (R + \bar{R}) \nabla H_d(e)$. -/
theorem ph_damping_matching_identity {n : Type*} [Fintype n] (R Rbar : Matrix n n ℝ)
    (gradHd : (n → ℝ) → (n → ℝ)) (e : n → ℝ) :
    -(gradHd e ⬝ᵥ (R *ᵥ gradHd e)) + gradHd e ⬝ᵥ phDampingInput Rbar gradHd e =
      -(gradHd e ⬝ᵥ ((R + Rbar) *ᵥ gradHd e)) := by
  rw [phDampingInput_def, dotProduct_neg, add_mulVec, dotProduct_add]; ring
/-- Whenever `(R + Rbar).PosDef` holds and `gradHd e ≠ 0`, the matched error-Hamiltonian dissipation
rate `-(gradHd e ⬝ᵥ (R *ᵥ gradHd e)) + gradHd e ⬝ᵥ phDampingInput Rbar gradHd e` is strictly
negative. -/
theorem ph_damping_matching_neg_of_posDef {n : Type*} [Fintype n] {R Rbar : Matrix n n ℝ}
    (hRd : (R + Rbar).PosDef) {gradHd : (n → ℝ) → (n → ℝ)} {e : n → ℝ} (hgrad : gradHd e ≠ 0) :
    -(gradHd e ⬝ᵥ (R *ᵥ gradHd e)) + gradHd e ⬝ᵥ phDampingInput Rbar gradHd e < 0 := by
  rw [ph_damping_matching_identity, neg_lt_zero]
  simpa only [star_trivial] using hRd.dotProduct_mulVec_pos hgrad
private lemma hasDerivAt_phObserver_error_damping {n m : Type*} [Fintype n] [Fintype m]
    {J R Rbar : Matrix n n ℝ} {G : Matrix n m ℝ} {gradH gradHd : (n → ℝ) → (n → ℝ)}
    {x xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {Φ uObs : n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (phVectorField J R G gradH (x t) (u t)) t)
    (hxHat : HasDerivAt xHat (phObserverField J R G gradH Φ (u t) uObs (xHat t)) t)
    (hΦ : Φ = phCompensation gradH gradHd (x t) (xHat t))
    (huObs : uObs = phDampingInput Rbar gradHd (x t - xHat t)) :
    HasDerivAt (fun s ↦ x s - xHat s) ((J - (R + Rbar)) *ᵥ gradHd (x t - xHat t)) t := by
  subst hΦ; subst huObs; refine (hasDerivAt_phObserver_error
    (uObs := fun _ ↦ phDampingInput Rbar gradHd (x t - xHat t)) hx hxHat).congr_deriv ?_
  rw [phDampingInput_def, sub_mulVec, sub_mulVec, add_mulVec]; abel
private lemma hasDerivAt_phErrorHamiltonian_damping {n m : Type*} [Fintype n] [Fintype m]
    {J R Rbar : Matrix n n ℝ} (hJ : Jᵀ = -J) {G : Matrix n m ℝ} {Hd : (n → ℝ) → ℝ}
    {gradH gradHd : (n → ℝ) → (n → ℝ)} {x xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {Φ uObs : n → ℝ}
    {t : ℝ} (hx : HasDerivAt x (phVectorField J R G gradH (x t) (u t)) t)
    (hxHat : HasDerivAt xHat (phObserverField J R G gradH Φ (u t) uObs (xHat t)) t)
    (hΦ : Φ = phCompensation gradH gradHd (x t) (xHat t))
    (huObs : uObs = phDampingInput Rbar gradHd (x t - xHat t))
    (hHd : HasFDerivAt Hd (dotProductCLM (gradHd (x t - xHat t))) (x t - xHat t)) :
    HasDerivAt (fun s ↦ Hd (x s - xHat s))
      (-(gradHd (x t - xHat t) ⬝ᵥ ((R + Rbar) *ᵥ gradHd (x t - xHat t)))) t := by
  subst hΦ; subst huObs
  exact (hasDerivAt_phErrorHamiltonian (uObs := fun _ ↦ phDampingInput Rbar gradHd (x t - xHat t))
    hJ hx hxHat hHd).congr_deriv (ph_damping_matching_identity R Rbar gradHd (x t - xHat t))
private lemma mulVec_ne_zero_of_posDef {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {y : n → ℝ} (hy : y ≠ 0) : P *ᵥ y ≠ 0 := fun h0 ↦ by
  have hpos : 0 < y ⬝ᵥ P *ᵥ y := by simpa [star_trivial] using hP.dotProduct_mulVec_pos hy
  rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
private lemma real_imag_mulVec_split {n : Type*} [Fintype n] {M : Matrix n n ℝ} {z : ℂ} {w : n → ℂ}
    (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] using congrArg Complex.re (congrFun hw i)
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢; linarith
/-- For any skew-symmetric matrix `J` (`Jᵀ = -J`) and positive-definite matrices `Rd.PosDef` and
`Pd.PosDef` over a finite index type `n`, the matrix `(J - Rd) * Pd` is Hurwitz stable. -/
theorem isHurwitzStable_sub_mul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {J Rd Pd : Matrix n n ℝ} (hJ : Jᵀ = -J) (hRd : Rd.PosDef) (hPd : Pd.PosDef) :
    ((J - Rd) * Pd).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z w hw hMw
  set M : Matrix n n ℝ := (J - Rd) * Pd
  set u : n → ℝ := fun i ↦ (w i).re; set v : n → ℝ := fun i ↦ (w i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by by_contra h; push Not at h; exact hw (funext fun i ↦
    Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i))
  have hPdsym : Pdᵀ = Pd := by simpa [Matrix.IsHermitian] using hPd.isHermitian
  have hcross : u ⬝ᵥ Pd *ᵥ v = v ⬝ᵥ Pd *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPdsym, dotProduct_comm]
  have hsplit := real_imag_mulVec_split hMw
  have hrate : u ⬝ᵥ Pd *ᵥ (M *ᵥ u) + v ⬝ᵥ Pd *ᵥ (M *ᵥ v) =
      z.re * (u ⬝ᵥ Pd *ᵥ u + v ⬝ᵥ Pd *ᵥ v) := by
    rw [hsplit.1, hsplit.2, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
      mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
    ring
  have hdiss : ∀ y : n → ℝ, y ⬝ᵥ Pd *ᵥ (M *ᵥ y) = -((Pd *ᵥ y) ⬝ᵥ Rd *ᵥ (Pd *ᵥ y)) := fun y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPdsym,
      show M *ᵥ y = (J - Rd) *ᵥ (Pd *ᵥ y) from (mulVec_mulVec _ _ _).symm, sub_mulVec,
      dotProduct_sub, dotProduct_skewSymm_mulVec_self hJ, zero_sub]
  have hE_pos : 0 < u ⬝ᵥ Pd *ᵥ u + v ⬝ᵥ Pd *ᵥ v := huv.elim
    (fun hu ↦ add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hPd.dotProduct_mulVec_pos hu)
      (by simpa [star_trivial] using hPd.posSemidef.dotProduct_mulVec_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hPd.posSemidef.dotProduct_mulVec_nonneg u)
      (by simpa [star_trivial] using hPd.dotProduct_mulVec_pos hv))
  have hD_pos : 0 < (Pd *ᵥ u) ⬝ᵥ Rd *ᵥ (Pd *ᵥ u) + (Pd *ᵥ v) ⬝ᵥ Rd *ᵥ (Pd *ᵥ v) := huv.elim
    (fun hu ↦ add_pos_of_pos_of_nonneg
      (by simpa [star_trivial] using hRd.dotProduct_mulVec_pos (mulVec_ne_zero_of_posDef hPd hu))
      (by simpa [star_trivial] using hRd.posSemidef.dotProduct_mulVec_nonneg (Pd *ᵥ v)))
    (fun hv ↦ add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hRd.posSemidef.dotProduct_mulVec_nonneg (Pd *ᵥ u))
      (by simpa [star_trivial] using hRd.dotProduct_mulVec_pos (mulVec_ne_zero_of_posDef hPd hv)))
  exact neg_of_mul_neg_left (by rw [← hrate, hdiss u, hdiss v]; linarith) hE_pos.le
private lemma exists_linearEquiv_pullback_bound {n : Type*} [Fintype n]
    (E : (n → ℝ) ≃ₗ[ℝ] (n → ℝ)) {Km : ℝ} (hKm : 0 < Km) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℝ}, 0 ≤ c → ∀ {x xpHat : ℝ → n → ℝ} {t : ℝ},
      ‖E (x t) - xpHat t‖ ≤ Km * c * ‖E (x 0) - xpHat 0‖ →
      ‖x t - E.symm (xpHat t)‖ ≤ K * c * ‖x 0 - E.symm (xpHat 0)‖ := by
  let Lf : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap E.toLinearMap
  let Linv : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  refine ⟨(‖Linv‖ + 1) * Km * (‖Lf‖ + 1), by positivity, fun {c} hc {x xpHat t} hmom ↦ ?_⟩
  have hb1 : ‖x t - E.symm (xpHat t)‖ ≤ (‖Linv‖ + 1) * ‖E (x t) - xpHat t‖ := by
    have h1 : x t - E.symm (xpHat t) = Linv (E (x t) - xpHat t) := by
      change x t - E.symm (xpHat t) = E.symm (E (x t) - xpHat t); rw [map_sub, E.symm_apply_apply]
    exact h1 ▸ (Linv.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hb0 : ‖E (x 0) - xpHat 0‖ ≤ (‖Lf‖ + 1) * ‖x 0 - E.symm (xpHat 0)‖ := by
    have h0 : E (x 0) - xpHat 0 = Lf (x 0 - E.symm (xpHat 0)) := by
      change E (x 0) - xpHat 0 = E (x 0 - E.symm (xpHat 0)); rw [map_sub, E.apply_symm_apply]
    exact h0 ▸ (Lf.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc ‖x t - E.symm (xpHat t)‖ ≤ (‖Linv‖ + 1) * (Km * c * ‖E (x 0) - xpHat 0‖) :=
        hb1.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
    _ ≤ (‖Linv‖ + 1) * (Km * c * ((‖Lf‖ + 1) * ‖x 0 - E.symm (xpHat 0)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb0 (by positivity)) (by positivity)
    _ = ((‖Linv‖ + 1) * Km * (‖Lf‖ + 1)) * c * ‖x 0 - E.symm (xpHat 0)‖ := by ring
private lemma tendsto_linearEquiv_pullback_zero {n : Type*} [Finite n] (E : (n → ℝ) ≃ₗ[ℝ] (n → ℝ))
    {x xpHat : ℝ → n → ℝ} (hlim : Tendsto (fun t ↦ E (x t) - xpHat t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t - E.symm (xpHat t)) atTop (𝓝 0) := by
  cases nonempty_fintype n
  let Linv : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  have h0 : Tendsto Linv (𝓝 0) (𝓝 0) := by simpa only [map_zero] using Linv.continuous.tendsto 0
  refine (h0.comp hlim).congr fun t ↦ ?_
  change E.symm (E (x t) - xpHat t) = x t - E.symm (xpHat t); rw [map_sub, E.symm_apply_apply]

end GeneralPassiveObserver

/-! ### 2. Non-Sticking Inertia Wheel Pendulum Passive Observer -/

section NonStickingPassiveObserver

/-- Desired quadratic error Hamiltonian $H_d(e) = \frac{\alpha}{2} e_0^2 + \frac{1}{2\theta_1}(e_1 -
e_2)^2 + \frac{1}{2\theta_2} e_2^2$ on `Fin 3 → ℝ` for the non-sticking inertia wheel pendulum. -/
noncomputable def nonStickingErrorHamiltonian (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) : ℝ :=
  (α / 2) * (e 0) ^ 2 + (1 / (2 * θ₁)) * (e 1 - e 2) ^ 2 + (1 / (2 * θ₂)) * (e 2) ^ 2
theorem nonStickingErrorHamiltonian_def (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ e =
      (α / 2) * (e 0) ^ 2 + (1 / (2 * θ₁)) * (e 1 - e 2) ^ 2 + (1 / (2 * θ₂)) * (e 2) ^ 2 := rfl
@[simp, grind =] theorem nonStickingErrorHamiltonian_zero (α θ₁ θ₂ : ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ 0 = 0 := by simp [nonStickingErrorHamiltonian_def]
@[simp, grind =] theorem nonStickingErrorHamiltonian_vecCons (α θ₁ θ₂ e₀ e₁ e₂ : ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ ![e₀, e₁, e₂] =
      (α / 2) * e₀ ^ 2 + (1 / (2 * θ₁)) * (e₁ - e₂) ^ 2 + (1 / (2 * θ₂)) * e₂ ^ 2 := rfl
@[simp, grind =] theorem nonStickingErrorHamiltonian_neg (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ (-e) = nonStickingErrorHamiltonian α θ₁ θ₂ e := by
  simp only [nonStickingErrorHamiltonian_def, Pi.neg_apply]; ring
/-- Symmetric $3 \times 3$ Hessian matrix of
`Papers.arxiv_2204_12269.nonStickingErrorHamiltonian`. -/
noncomputable def nonStickingErrorHessian (α θ₁ θ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α | 1, 1 => 1 / θ₁ | 1, 2 => -1 / θ₁
    | 2, 1 => -1 / θ₁ | 2, 2 => 1 / θ₁ + 1 / θ₂ | _, _ => 0
theorem nonStickingErrorHessian_def (α θ₁ θ₂ : ℝ) : nonStickingErrorHessian α θ₁ θ₂ =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => α | 1, 1 => 1 / θ₁ | 1, 2 => -1 / θ₁
      | 2, 1 => -1 / θ₁ | 2, 2 => 1 / θ₁ + 1 / θ₂ | _, _ => 0 := rfl
@[simp, grind =] theorem transpose_nonStickingErrorHessian (α θ₁ θ₂ : ℝ) :
    (nonStickingErrorHessian α θ₁ θ₂)ᵀ = nonStickingErrorHessian α θ₁ θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nonStickingErrorHessian_def]
/-- Gradient vector $\partial_e H_d(e)$ of
`Papers.arxiv_2204_12269.nonStickingErrorHamiltonian`. -/
noncomputable def nonStickingErrorHamiltonianGrad (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![α * e 0, (e 1 - e 2) / θ₁, -(e 1 - e 2) / θ₁ + e 2 / θ₂]
theorem nonStickingErrorHamiltonianGrad_def (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonianGrad α θ₁ θ₂ e =
      ![α * e 0, (e 1 - e 2) / θ₁, -(e 1 - e 2) / θ₁ + e 2 / θ₂] := rfl
@[simp, grind =] theorem nonStickingErrorHamiltonianGrad_zero (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonianGrad α θ₁ θ₂ e 0 = α * e 0 := rfl
@[simp, grind =] theorem nonStickingErrorHamiltonianGrad_one (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonianGrad α θ₁ θ₂ e 1 = (e 1 - e 2) / θ₁ := rfl
@[simp, grind =] theorem nonStickingErrorHamiltonianGrad_two (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonianGrad α θ₁ θ₂ e 2 = -(e 1 - e 2) / θ₁ + e 2 / θ₂ := rfl
@[simp, grind =] theorem nonStickingErrorHessian_mulVec (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHessian α θ₁ θ₂ *ᵥ e = nonStickingErrorHamiltonianGrad α θ₁ θ₂ e := by
  ext i; fin_cases i <;> simp [nonStickingErrorHessian_def, mulVec, dotProduct, Fin.sum_univ_three]
    <;> ring
private lemma nonStickingErrorHamiltonian_eq_quadraticForm (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ e =
      (1 / 2 : ℝ) * (e ⬝ᵥ nonStickingErrorHessian α θ₁ θ₂ *ᵥ e) := by
  rw [nonStickingErrorHamiltonian_def, nonStickingErrorHessian_mulVec]
  simp only [dotProduct, Fin.sum_univ_three, nonStickingErrorHamiltonianGrad_zero,
    nonStickingErrorHamiltonianGrad_one, nonStickingErrorHamiltonianGrad_two]; ring
/-- Fréchet derivative of `Papers.arxiv_2204_12269.nonStickingErrorHamiltonian`. -/
theorem hasFDerivAt_nonStickingErrorHamiltonian (α θ₁ θ₂ : ℝ) (e : Fin 3 → ℝ) :
    HasFDerivAt (nonStickingErrorHamiltonian α θ₁ θ₂)
      (dotProductCLM (nonStickingErrorHamiltonianGrad α θ₁ θ₂ e)) e := by
  rw [show nonStickingErrorHamiltonian α θ₁ θ₂ =
      fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ nonStickingErrorHessian α θ₁ θ₂ *ᵥ y) from
    funext (nonStickingErrorHamiltonian_eq_quadraticForm α θ₁ θ₂), ← nonStickingErrorHessian_mulVec]
  exact hasFDerivAt_quadraticForm (transpose_nonStickingErrorHessian α θ₁ θ₂) e
/-- Positive definiteness of `Papers.arxiv_2204_12269.nonStickingErrorHessian`
(`0 < α`, `0 < θ₁`, `0 < θ₂`). -/
theorem posDef_nonStickingErrorHessian {α θ₁ θ₂ : ℝ} (hα : 0 < α) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (nonStickingErrorHessian α θ₁ θ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
        transpose_nonStickingErrorHessian]) fun e he ↦ ?_
  have h2 : e ⬝ᵥ nonStickingErrorHessian α θ₁ θ₂ *ᵥ e =
      2 * nonStickingErrorHamiltonian α θ₁ θ₂ e := by
    rw [nonStickingErrorHamiltonian_eq_quadraticForm]; ring
  simp only [star_trivial, h2, nonStickingErrorHamiltonian_def]; by_cases he0 : e 0 ≠ 0
  · exact mul_pos two_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (half_pos hα) (sq_pos_of_ne_zero he0)) (by positivity)) (by positivity))
  · push Not at he0; by_cases he2 : e 2 ≠ 0
    · exact mul_pos two_pos (add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (div_pos one_pos (mul_pos two_pos hθ₂)) (sq_pos_of_ne_zero he2)))
    · push Not at he2; have he1 : e 1 ≠ 0 := fun he1 ↦ he (by ext i; fin_cases i <;> assumption)
      have hsub : e 1 - e 2 ≠ 0 := by rwa [he2, sub_zero]
      exact mul_pos two_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (div_pos one_pos (mul_pos two_pos hθ₁)) (sq_pos_of_ne_zero hsub))) (by positivity))
/-- Nonnegativity $0 \le H_d(e)$ (`0 < α`, `0 < θ₁`, `0 < θ₂`). -/
theorem nonStickingErrorHamiltonian_nonneg {α θ₁ θ₂ : ℝ} (hα : 0 < α) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (e : Fin 3 → ℝ) : 0 ≤ nonStickingErrorHamiltonian α θ₁ θ₂ e := by
  rw [nonStickingErrorHamiltonian_def]; positivity
/-- Strict positivity $0 < H_d(e)$ for `e ≠ 0` (`0 < α`, `0 < θ₁`, `0 < θ₂`). -/
theorem nonStickingErrorHamiltonian_pos_of_ne_zero {α θ₁ θ₂ : ℝ} (hα : 0 < α) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) {e : Fin 3 → ℝ} (he : e ≠ 0) : 0 < nonStickingErrorHamiltonian α θ₁ θ₂ e := by
  rw [nonStickingErrorHamiltonian_eq_quadraticForm]
  have hpos := (posDef_nonStickingErrorHessian hα hθ₁ hθ₂).dotProduct_mulVec_pos he
  simp only [star_trivial] at hpos; linarith
/-- Zero-locus characterization $H_d(e) = 0 \iff e = 0$ (`0 < α`, `0 < θ₁`, `0 < θ₂`). -/
@[simp, grind =] theorem nonStickingErrorHamiltonian_eq_zero_iff {α θ₁ θ₂ : ℝ} (hα : 0 < α)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (e : Fin 3 → ℝ) :
    nonStickingErrorHamiltonian α θ₁ θ₂ e = 0 ↔ e = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (nonStickingErrorHamiltonian_pos_of_ne_zero hα hθ₁ hθ₂ hne).ne' h0,
    fun h ↦ by rw [h, nonStickingErrorHamiltonian_zero]⟩
/-- Output-implementable compensation vector $\Phi(\hat{x}, y)$ for the non-sticking IWP. -/
noncomputable def nonStickingOutputComp (a α y : ℝ) (xpHat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0), 0, 0]
theorem nonStickingOutputComp_def (a α y : ℝ) (xpHat : Fin 3 → ℝ) : nonStickingOutputComp a α y
    xpHat = ![-a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0), 0, 0] := rfl
@[simp, grind =] theorem nonStickingOutputComp_zero (a α y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingOutputComp a α y xpHat 0 =
      -a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0) := rfl
@[simp, grind =] theorem nonStickingOutputComp_one (a α y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingOutputComp a α y xpHat 1 = 0 := rfl
@[simp, grind =] theorem nonStickingOutputComp_two (a α y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingOutputComp a α y xpHat 2 = 0 := rfl
/-- Exact cancellation of unmeasured momenta $p_1, p_2$ in
`Papers.arxiv_2204_12269.phCompensation`. -/
theorem phCompensation_iwp_eq_nonStickingOutputComp (θ₁ θ₂ a α : ℝ) (xp xpHat : Fin 3 → ℝ) :
    phCompensation (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingErrorHamiltonianGrad α θ₁ θ₂)
      xp xpHat = nonStickingOutputComp a α (xp 0) xpHat := by ext i; fin_cases i <;> simp <;> ring
/-- Every coordinate `i : Fin 3` of the non-sticking compensation vector
`z ↦ phCompensation (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingErrorHamiltonianGrad α θ₁ θ₂) z xpHat`
has vanishing exterior wedge product with the pendulum-angle output `z ↦ z 0` at every `xp`. -/
theorem exteriorWedgeOutput_phCompensation_iwp_eq_zero (θ₁ θ₂ a α : ℝ) (xpHat xp : Fin 3 → ℝ)
    (i : Fin 3) : exteriorWedgeOutput (fun z ↦ phCompensation (iwpHamiltonianGrad θ₁ θ₂ a)
      (nonStickingErrorHamiltonianGrad α θ₁ θ₂) z xpHat i) (fun z (_ : Fin 1) ↦ z 0) xp = 0 := by
  refine exteriorWedgeOutput_coord_zero_of_eq 0 (f := fun r ↦ nonStickingOutputComp a α r xpHat i)
    (fun z ↦ congr_fun (phCompensation_iwp_eq_nonStickingOutputComp θ₁ θ₂ a α z xpHat) i) ?_
  fin_cases i
  · exact (((Real.hasDerivAt_sin (xp 0)).differentiableAt.const_mul (-a)).add_const _).sub
      ((differentiableAt_id.sub_const _).const_mul α)
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
/-- Injected $3 \times 3$ observer damping matrix $\bar{R} = \mathrm{diag}(\beta, 0, 0)$. -/
def nonStickingBarR (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![β, 0, 0]
theorem nonStickingBarR_def (β : ℝ) : nonStickingBarR β = Matrix.diagonal ![β, 0, 0] := rfl
@[simp, grind =] theorem transpose_nonStickingBarR (β : ℝ) :
    (nonStickingBarR β)ᵀ = nonStickingBarR β := by rw [nonStickingBarR_def, diagonal_transpose]
@[simp, grind =] theorem nonStickingBarR_mulVec (β : ℝ) (v : Fin 3 → ℝ) :
    nonStickingBarR β *ᵥ v = ![β * v 0, 0, 0] := by
  ext i; fin_cases i <;> simp [nonStickingBarR_def, Matrix.mulVec_diagonal]
/-- Desired $3 \times 3$ error dissipation matrix $R_d = R + \bar{R} =
\mathrm{diag}(\beta, d_1, d_2)$ for the non-sticking passive observer. -/
def nonStickingDesiredR (d₁ d₂ β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  iwpPHDissipation d₁ d₂ + nonStickingBarR β
theorem nonStickingDesiredR_def (d₁ d₂ β : ℝ) :
    nonStickingDesiredR d₁ d₂ β = iwpPHDissipation d₁ d₂ + nonStickingBarR β := rfl
private lemma nonStickingDesiredR_eq_diagonal (d₁ d₂ β : ℝ) :
    nonStickingDesiredR d₁ d₂ β = Matrix.diagonal ![β, d₁, d₂] := by
  ext i j; rw [nonStickingDesiredR_def, iwpPHDissipation_def, nonStickingBarR_def]
  fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem transpose_nonStickingDesiredR (d₁ d₂ β : ℝ) :
    (nonStickingDesiredR d₁ d₂ β)ᵀ = nonStickingDesiredR d₁ d₂ β := by
  rw [nonStickingDesiredR_eq_diagonal, diagonal_transpose]
@[simp, grind =] theorem nonStickingDesiredR_mulVec (d₁ d₂ β : ℝ) (v : Fin 3 → ℝ) :
    nonStickingDesiredR d₁ d₂ β *ᵥ v = ![β * v 0, d₁ * v 1, d₂ * v 2] := by
  ext i; fin_cases i <;> simp [nonStickingDesiredR_eq_diagonal, Matrix.mulVec_diagonal]
/-- Output-implementable damping-injection vector $[-\beta \alpha (y - \hat{\varphi}_1), 0, 0]^T$
on `Fin 3 → ℝ` for the non-sticking passive observer. -/
def nonStickingObserverDamping (α β y : ℝ) (xpHat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * α * (y - xpHat 0), 0, 0]
theorem nonStickingObserverDamping_def (α β y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingObserverDamping α β y xpHat = ![-β * α * (y - xpHat 0), 0, 0] := rfl
@[simp, grind =] theorem nonStickingObserverDamping_zero (α β y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingObserverDamping α β y xpHat 0 = -β * α * (y - xpHat 0) := rfl
@[simp, grind =] theorem nonStickingObserverDamping_one (α β y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingObserverDamping α β y xpHat 1 = 0 := rfl
@[simp, grind =] theorem nonStickingObserverDamping_two (α β y : ℝ) (xpHat : Fin 3 → ℝ) :
    nonStickingObserverDamping α β y xpHat 2 = 0 := rfl
/-- Damping-injection matching identity showing that `phDampingInput (nonStickingBarR β)
(nonStickingErrorHamiltonianGrad α θ₁ θ₂) (xp - xpHat)` equals `nonStickingObserverDamping` at
output `y = xp 0`. -/
theorem phDampingInput_nonSticking_eq (α β θ₁ θ₂ : ℝ) (xp xpHat : Fin 3 → ℝ) :
    phDampingInput (nonStickingBarR β) (nonStickingErrorHamiltonianGrad α θ₁ θ₂) (xp - xpHat) =
      nonStickingObserverDamping α β (xp 0) xpHat :=
  funext <| Fin.forall_fin_succ.mpr ⟨by simp; ring, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
/-- Positive definiteness of `nonStickingDesiredR d₁ d₂ β` whenever `0 < β`, `0 < d₁`, and
`0 < d₂`. -/
theorem posDef_nonStickingDesiredR {d₁ d₂ β : ℝ} (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (nonStickingDesiredR d₁ d₂ β).PosDef := by
  rw [nonStickingDesiredR_eq_diagonal, Matrix.posDef_diagonal_iff, Fin.forall_fin_succ,
    Fin.forall_fin_two]; exact ⟨hβ, hd₁, hd₂⟩
/-- Closed-loop linear error ODE $\dot{e} = ((J - R_d) P_d) e$ for the non-sticking observer. -/
theorem hasDerivAt_nonStickingPassiveObserver_error {θ₁ θ₂ a d₁ d₂ α β : ℝ}
    {xp xpHat : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) (u t)) t)
    (hxpHat : HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (xp t 0) (xpHat t))
      (u t) (nonStickingObserverDamping α β (xp t 0) (xpHat t)) (xpHat t)) t) :
    HasDerivAt (fun s ↦ xp s - xpHat s) (((iwpPHInterconnection - nonStickingDesiredR d₁ d₂ β) *
      nonStickingErrorHessian α θ₁ θ₂) *ᵥ (xp t - xpHat t)) t := by
  have herr := hasDerivAt_phObserver_error_damping hxp hxpHat
    (phCompensation_iwp_eq_nonStickingOutputComp θ₁ θ₂ a α (xp t) (xpHat t)).symm
    (phDampingInput_nonSticking_eq α β θ₁ θ₂ (xp t) (xpHat t)).symm
  rwa [← nonStickingDesiredR_def, ← nonStickingErrorHessian_mulVec, mulVec_mulVec] at herr
/-- Strict error-Hamiltonian decay $\dot{H}_d(e) < 0$ when `xp t ≠ xpHat t`. -/
theorem hasDerivAt_nonStickingErrorHamiltonian_neg {θ₁ θ₂ a d₁ d₂ α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {xp xpHat : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp t) (u t)) t)
    (hxpHat : HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (xp t 0) (xpHat t))
      (u t) (nonStickingObserverDamping α β (xp t 0) (xpHat t)) (xpHat t)) t)
    (hne : xp t ≠ xpHat t) : let g := nonStickingErrorHamiltonianGrad α θ₁ θ₂ (xp t - xpHat t)
    let rate := -(g ⬝ᵥ (nonStickingDesiredR d₁ d₂ β *ᵥ g))
    HasDerivAt (fun s ↦ nonStickingErrorHamiltonian α θ₁ θ₂ (xp s - xpHat s)) rate t ∧
      rate < 0 := by
  dsimp only; refine ⟨nonStickingDesiredR_def d₁ d₂ β ▸ hasDerivAt_phErrorHamiltonian_damping
    transpose_iwpPHInterconnection hxp hxpHat
    (phCompensation_iwp_eq_nonStickingOutputComp θ₁ θ₂ a α (xp t) (xpHat t)).symm
    (phDampingInput_nonSticking_eq α β θ₁ θ₂ (xp t) (xpHat t)).symm
    (hasFDerivAt_nonStickingErrorHamiltonian α θ₁ θ₂ (xp t - xpHat t)), ?_⟩
  have hg : nonStickingErrorHamiltonianGrad α θ₁ θ₂ (xp t - xpHat t) ≠ 0 :=
    nonStickingErrorHessian_mulVec α θ₁ θ₂ (xp t - xpHat t) ▸
      mulVec_ne_zero_of_posDef (posDef_nonStickingErrorHessian hα hθ₁ hθ₂) (sub_ne_zero.mpr hne)
  simpa only [neg_lt_zero, star_trivial] using
    (posDef_nonStickingDesiredR hβ hd₁ hd₂).dotProduct_mulVec_pos hg
/-- **Hurwitz stability of the non-sticking passive observer closed-loop matrix**. -/
theorem isHurwitzStable_nonStickingPassiveClosedLoop {α β θ₁ θ₂ d₁ d₂ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ((iwpPHInterconnection - nonStickingDesiredR d₁ d₂ β) *
      nonStickingErrorHessian α θ₁ θ₂).IsHurwitzStable :=
  isHurwitzStable_sub_mul_of_posDef transpose_iwpPHInterconnection
    (posDef_nonStickingDesiredR hβ hd₁ hd₂) (posDef_nonStickingErrorHessian hα hθ₁ hθ₂)
/-- **Uniform exponential convergence of the non-sticking passive observer** in `xp - xpHat`. -/
theorem exists_exp_decay_nonStickingPassiveObserver {α β θ₁ θ₂ d₁ d₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t → ∀ (a : ℝ) (u : ℝ → Fin 1 → ℝ)
      (xp xpHat : ℝ → Fin 3 → ℝ), (∀ s, HasDerivAt xp (phVectorField iwpPHInterconnection
        (iwpPHDissipation d₁ d₂) iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp s) (u s)) s) →
      (∀ s, HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
        iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (xp s 0) (xpHat s))
        (u s) (nonStickingObserverDamping α β (xp s 0) (xpHat s)) (xpHat s)) s) →
      ‖xp t - xpHat t‖ ≤ K * Real.exp (-γ * t) * ‖xp 0 - xpHat 0‖ := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ :=
    (isHurwitzStable_nonStickingPassiveClosedLoop hα hβ hθ₁ hθ₂ hd₁ hd₂).exists_exp_decay
  exact ⟨K, γ, hK, hγ, fun t ht a u xp xpHat hxp hxpHat ↦ hdecay t ht (fun s ↦ xp s - xpHat s)
    fun s ↦ hasDerivAt_nonStickingPassiveObserver_error (hxp s) (hxpHat s)⟩
/-- Asymptotic convergence `xp t - xpHat t → 0` as `t → +∞` for the non-sticking observer. -/
theorem tendsto_nonStickingPassiveObserver_error_zero {α β θ₁ θ₂ d₁ d₂ a : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {u : ℝ → Fin 1 → ℝ} {xp xpHat : ℝ → Fin 3 → ℝ}
    (hxp : ∀ s, HasDerivAt xp (phVectorField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (xp s) (u s)) s)
    (hxpHat : ∀ s, HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (xp s 0) (xpHat s))
      (u s) (nonStickingObserverDamping α β (xp s 0) (xpHat s)) (xpHat s)) s) :
    Tendsto (fun t ↦ xp t - xpHat t) atTop (𝓝 0) :=
  (isHurwitzStable_nonStickingPassiveClosedLoop hα hβ hθ₁ hθ₂ hd₁ hd₂).tendsto_atTop_zero
    fun s ↦ hasDerivAt_nonStickingPassiveObserver_error (hxp s) (hxpHat s)
/-- **Uniform exponential convergence in velocity coordinates** $[\varphi_1, \omega_1, \omega_2]^T$
pulled back via `Papers.arxiv_2204_12269.iwpMomentumEquiv`. -/
theorem exists_exp_decay_nonStickingPassiveObserver_vel {α β θ₁ θ₂ d₁ d₂ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t → ∀ (a : ℝ) (M Ms : ℝ → ℝ) (x xpHat : ℝ → Fin 3 → ℝ),
      (∀ s, HasDerivAt x (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ (M s) (Ms s) (x s)) s) →
      (∀ s, HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
        iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (x s 0) (xpHat s))
        ![M s - Ms s] (nonStickingObserverDamping α β (x s 0) (xpHat s)) (xpHat s)) s) →
      let xHat := fun s ↦ (iwpMomentumEquiv hθ₁.ne' hθ₂.ne').symm (xpHat s)
      ‖x t - xHat t‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xHat 0‖ := by
  obtain ⟨Km, γ, hKm, hγ, hdecay⟩ :=
    exists_exp_decay_nonStickingPassiveObserver hα hβ hθ₁ hθ₂ hd₁ hd₂
  obtain ⟨K, hK, hpb⟩ := exists_linearEquiv_pullback_bound (iwpMomentumEquiv hθ₁.ne' hθ₂.ne') hKm
  exact ⟨K, γ, hK, hγ, fun t ht a M Ms x xpHat hx hxpH ↦ hpb (Real.exp_pos _).le (hdecay t ht a
    (fun s ↦ ![M s - Ms s]) (iwpMomentumLinearMap θ₁ θ₂ ∘ x) xpHat
    (fun s ↦ (hasDerivAt_nonAdherent_iff_phTrajectory hθ₁ hθ₂ a d₁ d₂ (M s) (Ms s) x s).mp (hx s))
    hxpH)⟩
/-- Asymptotic velocity-error convergence `x t - (iwpMomentumEquiv _ _).symm (xpHat t) → 0`. -/
theorem tendsto_nonStickingPassiveObserver_vel_error_zero {α β θ₁ θ₂ d₁ d₂ a : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {M Ms : ℝ → ℝ} {x xpHat : ℝ → Fin 3 → ℝ}
    (hx : ∀ s, HasDerivAt x (nonAdherentVectorField θ₁ θ₂ a d₁ d₂ (M s) (Ms s) (x s)) s)
    (hxpHat : ∀ s, HasDerivAt xpHat (phObserverField iwpPHInterconnection (iwpPHDissipation d₁ d₂)
      iwpPHInputMatrix (iwpHamiltonianGrad θ₁ θ₂ a) (nonStickingOutputComp a α (x s 0) (xpHat s))
      ![M s - Ms s] (nonStickingObserverDamping α β (x s 0) (xpHat s)) (xpHat s)) s) :
    Tendsto (fun t ↦ x t - (iwpMomentumEquiv hθ₁.ne' hθ₂.ne').symm (xpHat t)) atTop (𝓝 0) :=
  tendsto_linearEquiv_pullback_zero (iwpMomentumEquiv hθ₁.ne' hθ₂.ne')
    (tendsto_nonStickingPassiveObserver_error_zero hα hβ hθ₁ hθ₂ hd₁ hd₂
      (fun s ↦ (hasDerivAt_nonAdherent_iff_phTrajectory hθ₁ hθ₂ a d₁ d₂ (M s) (Ms s) x s).mp (hx s))
      hxpHat)

end NonStickingPassiveObserver

/-! ### 3. Sticking Passive Observer, Laboratory Gains, and $R_d$ Discrepancy -/

section StickingPassiveObserver

/-- Desired planar quadratic error Hamiltonian $H_d(e) = \frac{\alpha}{2} e_0^2 +
\frac{1}{2\theta} e_1^2$ on `Fin 2 → ℝ` for the inertia wheel pendulum in stiction. -/
noncomputable def stickingErrorHamiltonian (α θ : ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (α / 2) * (e 0) ^ 2 + (1 / (2 * θ)) * (e 1) ^ 2
theorem stickingErrorHamiltonian_def (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonian α θ e = (α / 2) * (e 0) ^ 2 + (1 / (2 * θ)) * (e 1) ^ 2 := rfl
@[simp, grind =] theorem stickingErrorHamiltonian_zero (α θ : ℝ) :
    stickingErrorHamiltonian α θ 0 = 0 := by simp [stickingErrorHamiltonian_def]
@[simp, grind =] theorem stickingErrorHamiltonian_vecCons (α θ e₀ e₁ : ℝ) :
    stickingErrorHamiltonian α θ ![e₀, e₁] = (α / 2) * e₀ ^ 2 + (1 / (2 * θ)) * e₁ ^ 2 := rfl
@[simp, grind =] theorem stickingErrorHamiltonian_neg (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonian α θ (-e) = stickingErrorHamiltonian α θ e := by
  simp only [stickingErrorHamiltonian_def, Pi.neg_apply]; ring
/-- Diagonal $2 \times 2$ Hessian matrix $P_d = \mathrm{diag}(\alpha, 1/\theta)$. -/
noncomputable def stickingErrorHessian (α θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![α, 1 / θ]
theorem stickingErrorHessian_def (α θ : ℝ) :
    stickingErrorHessian α θ = Matrix.diagonal ![α, 1 / θ] := rfl
@[simp, grind =] theorem transpose_stickingErrorHessian (α θ : ℝ) :
    (stickingErrorHessian α θ)ᵀ = stickingErrorHessian α θ := by
  rw [stickingErrorHessian_def, diagonal_transpose]
/-- Gradient vector $\partial_e H_d(e) = [\alpha \tilde{\varphi}_1, \tilde{p}_1 / \theta]^T$. -/
noncomputable def stickingErrorHamiltonianGrad (α θ : ℝ) (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * e 0, e 1 / θ]
theorem stickingErrorHamiltonianGrad_def (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonianGrad α θ e = ![α * e 0, e 1 / θ] := rfl
@[simp, grind =] theorem stickingErrorHamiltonianGrad_zero (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonianGrad α θ e 0 = α * e 0 := rfl
@[simp, grind =] theorem stickingErrorHamiltonianGrad_one (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonianGrad α θ e 1 = e 1 / θ := rfl
@[simp, grind =] theorem stickingErrorHessian_mulVec (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHessian α θ *ᵥ e = stickingErrorHamiltonianGrad α θ e := by
  ext i; fin_cases i <;> simp [stickingErrorHessian_def, Matrix.mulVec_diagonal, div_eq_inv_mul]
private lemma stickingErrorHamiltonian_eq_quadraticForm (α θ : ℝ) (e : Fin 2 → ℝ) :
    stickingErrorHamiltonian α θ e = (1 / 2 : ℝ) * (e ⬝ᵥ stickingErrorHessian α θ *ᵥ e) := by
  rw [stickingErrorHamiltonian_def, stickingErrorHessian_mulVec]
  simp only [dotProduct, Fin.sum_univ_two, stickingErrorHamiltonianGrad_zero,
    stickingErrorHamiltonianGrad_one]; ring
/-- Fréchet derivative of `Papers.arxiv_2204_12269.stickingErrorHamiltonian`. -/
theorem hasFDerivAt_stickingErrorHamiltonian (α θ : ℝ) (e : Fin 2 → ℝ) :
    HasFDerivAt (stickingErrorHamiltonian α θ)
      (dotProductCLM (stickingErrorHamiltonianGrad α θ e)) e := by
  rw [show stickingErrorHamiltonian α θ = fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ stickingErrorHessian α θ *ᵥ y)
      from funext (stickingErrorHamiltonian_eq_quadraticForm α θ), ← stickingErrorHessian_mulVec]
  exact hasFDerivAt_quadraticForm (transpose_stickingErrorHessian α θ) e
/-- Positive definiteness of `Papers.arxiv_2204_12269.stickingErrorHessian`
(`0 < α`, `0 < θ`). -/
theorem posDef_stickingErrorHessian {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    (stickingErrorHessian α θ).PosDef := by
  rw [stickingErrorHessian_def, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]
  exact ⟨hα, one_div_pos.mpr hθ⟩
/-- Nonnegativity $0 \le H_d(e)$ (`0 < α`, `0 < θ`). -/
theorem stickingErrorHamiltonian_nonneg {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (e : Fin 2 → ℝ) :
    0 ≤ stickingErrorHamiltonian α θ e := by rw [stickingErrorHamiltonian_def]; positivity
/-- Strict positivity $0 < H_d(e)$ for `e ≠ 0` (`0 < α`, `0 < θ`). -/
theorem stickingErrorHamiltonian_pos_of_ne_zero {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {e : Fin 2 → ℝ} (he : e ≠ 0) : 0 < stickingErrorHamiltonian α θ e := by
  rw [stickingErrorHamiltonian_eq_quadraticForm]
  have hpos := (posDef_stickingErrorHessian hα hθ).dotProduct_mulVec_pos he
  simp only [star_trivial] at hpos; linarith
/-- Zero-locus characterization $H_d(e) = 0 \iff e = 0$ (`0 < α`, `0 < θ`). -/
@[simp, grind =] theorem stickingErrorHamiltonian_eq_zero_iff {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (e : Fin 2 → ℝ) : stickingErrorHamiltonian α θ e = 0 ↔ e = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (stickingErrorHamiltonian_pos_of_ne_zero hα hθ hne).ne' h0,
    fun h ↦ by rw [h, stickingErrorHamiltonian_zero]⟩
/-- Output-implementable planar compensation vector $\Phi(\hat{x}, y)$ for the sticking observer. -/
noncomputable def stickingOutputComp (a α y : ℝ) (xpHat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0), 0]
theorem stickingOutputComp_def (a α y : ℝ) (xpHat : Fin 2 → ℝ) : stickingOutputComp a α y xpHat =
    ![-a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0), 0] := rfl
@[simp, grind =] theorem stickingOutputComp_zero (a α y : ℝ) (xpHat : Fin 2 → ℝ) :
    stickingOutputComp a α y xpHat 0 =
      -a * Real.sin y + a * Real.sin (xpHat 0) - α * (y - xpHat 0) := rfl
@[simp, grind =] theorem stickingOutputComp_one (a α y : ℝ) (xpHat : Fin 2 → ℝ) :
    stickingOutputComp a α y xpHat 1 = 0 := rfl
/-- Exact cancellation of unmeasured momentum $p_1$ in `Papers.arxiv_2204_12269.phCompensation`
for stiction. -/
theorem phCompensation_sticking_eq (θ a α : ℝ) (xp xpHat : Fin 2 → ℝ) :
    phCompensation (stickingHamiltonianGrad θ a) (stickingErrorHamiltonianGrad α θ) xp xpHat =
      stickingOutputComp a α (xp 0) xpHat :=
  funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp; ring⟩
/-- Every coordinate `i : Fin 2` of the planar sticking compensation vector
`z ↦ phCompensation (stickingHamiltonianGrad θ a) (stickingErrorHamiltonianGrad α θ) z xpHat`
has vanishing exterior wedge product with the pendulum-angle output `z ↦ z 0` at every `xp`. -/
theorem exteriorWedgeOutput_phCompensation_sticking_eq_zero (θ a α : ℝ) (xpHat xp : Fin 2 → ℝ)
    (i : Fin 2) : exteriorWedgeOutput (fun z ↦ phCompensation (stickingHamiltonianGrad θ a)
      (stickingErrorHamiltonianGrad α θ) z xpHat i) (fun z (_ : Fin 1) ↦ z 0) xp = 0 := by
  refine exteriorWedgeOutput_coord_zero_of_eq 0 (f := fun r ↦ stickingOutputComp a α r xpHat i)
    (fun z ↦ congr_fun (phCompensation_sticking_eq θ a α z xpHat) i) ?_
  fin_cases i
  · exact (((Real.hasDerivAt_sin (xp 0)).differentiableAt.const_mul (-a)).add_const _).sub
      ((differentiableAt_id.sub_const _).const_mul α)
  · exact differentiableAt_const 0
/-- Injected $2 \times 2$ planar observer damping matrix $\bar{R} = \mathrm{diag}(\beta, 0)$. -/
def stickingBarR (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![β, 0]
theorem stickingBarR_def (β : ℝ) : stickingBarR β = Matrix.diagonal ![β, 0] := rfl
@[simp, grind =] theorem transpose_stickingBarR (β : ℝ) :
    (stickingBarR β)ᵀ = stickingBarR β := by rw [stickingBarR_def, diagonal_transpose]
@[simp, grind =] theorem stickingBarR_mulVec (β : ℝ) (v : Fin 2 → ℝ) :
    stickingBarR β *ᵥ v = ![β * v 0, 0] := by
  ext i; fin_cases i <;> simp [stickingBarR_def, Matrix.mulVec_diagonal]
/-- Desired $2 \times 2$ error dissipation matrix $R_d = R + \bar{R}$. -/
def stickingDesiredR (d₁ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  stickingPHDissipation d₁ + stickingBarR β
theorem stickingDesiredR_def (d₁ β : ℝ) :
    stickingDesiredR d₁ β = stickingPHDissipation d₁ + stickingBarR β := rfl
private lemma stickingDesiredR_eq_diagonal (d₁ β : ℝ) :
    stickingDesiredR d₁ β = Matrix.diagonal ![β, d₁] := by
  ext i j; rw [stickingDesiredR_def, stickingPHDissipation_def, stickingBarR_def]
  fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem transpose_stickingDesiredR (d₁ β : ℝ) :
    (stickingDesiredR d₁ β)ᵀ = stickingDesiredR d₁ β := by
  rw [stickingDesiredR_eq_diagonal, diagonal_transpose]
@[simp, grind =] theorem stickingDesiredR_mulVec (d₁ β : ℝ) (v : Fin 2 → ℝ) :
    stickingDesiredR d₁ β *ᵥ v = ![β * v 0, d₁ * v 1] := by
  ext i; fin_cases i <;> simp [stickingDesiredR_eq_diagonal, Matrix.mulVec_diagonal]
/-- Output-implementable planar damping-injection vector $[-\beta \alpha (y - \hat{\varphi}_1),
0]^T$ on `Fin 2 → ℝ` for the sticking passive observer. -/
def stickingObserverDamping (α β y : ℝ) (xpHat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-β * α * (y - xpHat 0), 0]
theorem stickingObserverDamping_def (α β y : ℝ) (xpHat : Fin 2 → ℝ) :
    stickingObserverDamping α β y xpHat = ![-β * α * (y - xpHat 0), 0] := rfl
@[simp, grind =] theorem stickingObserverDamping_zero (α β y : ℝ) (xpHat : Fin 2 → ℝ) :
    stickingObserverDamping α β y xpHat 0 = -β * α * (y - xpHat 0) := rfl
@[simp, grind =] theorem stickingObserverDamping_one (α β y : ℝ) (xpHat : Fin 2 → ℝ) :
    stickingObserverDamping α β y xpHat 1 = 0 := rfl
/-- Planar damping-injection matching identity showing that `phDampingInput (stickingBarR β)
(stickingErrorHamiltonianGrad α θ) (xp - xpHat)` equals `stickingObserverDamping` at output
`y = xp 0`. -/
theorem phDampingInput_sticking_eq (α β θ : ℝ) (xp xpHat : Fin 2 → ℝ) :
    phDampingInput (stickingBarR β) (stickingErrorHamiltonianGrad α θ) (xp - xpHat) =
      stickingObserverDamping α β (xp 0) xpHat :=
  funext <| Fin.forall_fin_two.mpr ⟨by simp; ring, by simp⟩
/-- Exact positive-definiteness criterion `(stickingDesiredR d₁ β).PosDef ↔ 0 < β ∧ 0 < d₁`. -/
@[simp, grind =] theorem posDef_stickingDesiredR_iff {d₁ β : ℝ} :
    (stickingDesiredR d₁ β).PosDef ↔ 0 < β ∧ 0 < d₁ := by
  rw [stickingDesiredR_eq_diagonal, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]; simp
/-- Closed-loop planar error ODE $\dot{e} = ((J - R_d) P_d) e$ for the sticking observer. -/
theorem hasDerivAt_stickingPassiveObserver_error {θ a d₁ α β : ℝ} {xp xpHat : ℝ → Fin 2 → ℝ}
    {u : ℝ → Fin 0 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) (xp t) (u t)) t)
    (hxpHat : HasDerivAt xpHat (phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
      (stickingOutputComp a α (xp t 0) (xpHat t)) (u t)
      (stickingObserverDamping α β (xp t 0) (xpHat t)) (xpHat t)) t) :
    HasDerivAt (fun s ↦ xp s - xpHat s) (((stickingPHInterconnection - stickingDesiredR d₁ β) *
      stickingErrorHessian α θ) *ᵥ (xp t - xpHat t)) t := by
  have herr := hasDerivAt_phObserver_error_damping hxp hxpHat
    (phCompensation_sticking_eq θ a α (xp t) (xpHat t)).symm
    (phDampingInput_sticking_eq α β θ (xp t) (xpHat t)).symm
  rwa [← stickingDesiredR_def, ← stickingErrorHessian_mulVec, mulVec_mulVec] at herr
/-- Strict error-Hamiltonian decay $\dot{H}_d(e) < 0$ when `xp t ≠ xpHat t`. -/
theorem hasDerivAt_stickingErrorHamiltonian_neg {θ a d₁ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 < d₁) {xp xpHat : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 0 → ℝ} {t : ℝ}
    (hxp : HasDerivAt xp (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) (xp t) (u t)) t)
    (hxpHat : HasDerivAt xpHat (phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
      (stickingOutputComp a α (xp t 0) (xpHat t)) (u t)
      (stickingObserverDamping α β (xp t 0) (xpHat t)) (xpHat t)) t) (hne : xp t ≠ xpHat t) :
    let g := stickingErrorHamiltonianGrad α θ (xp t - xpHat t)
    let rate := -(g ⬝ᵥ (stickingDesiredR d₁ β *ᵥ g))
    HasDerivAt (fun s ↦ stickingErrorHamiltonian α θ (xp s - xpHat s)) rate t ∧ rate < 0 := by
  dsimp only; refine ⟨stickingDesiredR_def d₁ β ▸ hasDerivAt_phErrorHamiltonian_damping
    transpose_stickingPHInterconnection hxp hxpHat
    (phCompensation_sticking_eq θ a α (xp t) (xpHat t)).symm
    (phDampingInput_sticking_eq α β θ (xp t) (xpHat t)).symm
    (hasFDerivAt_stickingErrorHamiltonian α θ (xp t - xpHat t)), ?_⟩
  have hg : stickingErrorHamiltonianGrad α θ (xp t - xpHat t) ≠ 0 :=
    stickingErrorHessian_mulVec α θ (xp t - xpHat t) ▸
      mulVec_ne_zero_of_posDef (posDef_stickingErrorHessian hα hθ) (sub_ne_zero.mpr hne)
  simpa only [neg_lt_zero, star_trivial] using
    (posDef_stickingDesiredR_iff.mpr ⟨hβ, hd₁⟩).dotProduct_mulVec_pos hg
/-- **Hurwitz stability of the sticking passive observer closed-loop matrix** (`0 ≤ d₁`). -/
theorem isHurwitzStable_stickingPassiveClosedLoop {α β θ d₁ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) : ((stickingPHInterconnection - stickingDesiredR d₁ β) *
      stickingErrorHessian α θ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, stickingPHInterconnection_apply,
    stickingDesiredR_eq_diagonal, stickingErrorHessian_def, Matrix.diagonal_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one, and_self, and_false, false_and, cons_val_zero,
    cons_val_one]
  have hba : 0 < β * α := mul_pos hβ hα
  have hdθ : 0 ≤ d₁ * (1 / θ) := mul_nonneg hd₁ (one_div_nonneg.mpr hθ.le)
  have haθ : 0 < α * (1 / θ) := mul_pos hα (one_div_pos.mpr hθ)
  have hbadθ : 0 ≤ β * α * (d₁ * (1 / θ)) := mul_nonneg hba.le hdθ; constructor <;> nlinarith
/-- **Uniform exponential convergence of the sticking passive observer** in `xp - xpHat`. -/
theorem exists_exp_decay_stickingPassiveObserver {α β θ d₁ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) : ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (a : ℝ) (u : ℝ → Fin 0 → ℝ) (xp xpHat : ℝ → Fin 2 → ℝ),
        (∀ s, HasDerivAt xp (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) (xp s) (u s)) s) →
        (∀ s, HasDerivAt xpHat (phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
          (stickingOutputComp a α (xp s 0) (xpHat s)) (u s)
          (stickingObserverDamping α β (xp s 0) (xpHat s)) (xpHat s)) s) →
        ‖xp t - xpHat t‖ ≤ K * Real.exp (-γ * t) * ‖xp 0 - xpHat 0‖ := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ :=
    (isHurwitzStable_stickingPassiveClosedLoop hα hβ hθ hd₁).exists_exp_decay
  exact ⟨K, γ, hK, hγ, fun t ht a u xp xpHat hxp hxpHat ↦ hdecay t ht (fun s ↦ xp s - xpHat s)
    fun s ↦ hasDerivAt_stickingPassiveObserver_error (hxp s) (hxpHat s)⟩
/-- Asymptotic convergence `xp t - xpHat t → 0` as `t → +∞` for the sticking passive observer. -/
theorem tendsto_stickingPassiveObserver_error_zero {α β θ d₁ a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) {u : ℝ → Fin 0 → ℝ} {xp xpHat : ℝ → Fin 2 → ℝ}
    (hxp : ∀ s, HasDerivAt xp (phVectorField stickingPHInterconnection (stickingPHDissipation d₁)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a) (xp s) (u s)) s)
    (hxpHat : ∀ s, HasDerivAt xpHat (phObserverField stickingPHInterconnection
      (stickingPHDissipation d₁) (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
      (stickingOutputComp a α (xp s 0) (xpHat s)) (u s)
      (stickingObserverDamping α β (xp s 0) (xpHat s)) (xpHat s)) s) :
    Tendsto (fun t ↦ xp t - xpHat t) atTop (𝓝 0) :=
  (isHurwitzStable_stickingPassiveClosedLoop hα hβ hθ hd₁).tendsto_atTop_zero
    fun s ↦ hasDerivAt_stickingPassiveObserver_error (hxp s) (hxpHat s)
/-- **Uniform exponential convergence in planar velocity coordinates** $[\varphi_1, \omega_1]^T$
pulled back via `Papers.arxiv_2204_12269.stickingMomentumEquiv`. -/
theorem exists_exp_decay_stickingPassiveObserver_vel {α β θ d₁ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) : ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (a : ℝ) (u : ℝ → Fin 0 → ℝ) (x xpHat : ℝ → Fin 2 → ℝ),
        (∀ s, HasDerivAt x (stickingReducedVectorField θ a d₁ (x s)) s) →
        (∀ s, HasDerivAt xpHat (phObserverField stickingPHInterconnection (stickingPHDissipation d₁)
          (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
          (stickingOutputComp a α (x s 0) (xpHat s)) (u s)
          (stickingObserverDamping α β (x s 0) (xpHat s)) (xpHat s)) s) →
        let xHat := fun s ↦ (stickingMomentumEquiv hθ.ne').symm (xpHat s)
        ‖x t - xHat t‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xHat 0‖ := by
  obtain ⟨Km, γ, hKm, hγ, hdecay⟩ := exists_exp_decay_stickingPassiveObserver hα hβ hθ hd₁
  obtain ⟨K, hK, hpb⟩ := exists_linearEquiv_pullback_bound (stickingMomentumEquiv hθ.ne') hKm
  exact ⟨K, γ, hK, hγ, fun t ht a u x xpHat hx hxpH ↦ hpb (Real.exp_pos _).le
    (hdecay t ht a u (stickingMomentumLinearMap θ ∘ x) xpHat
      (fun s ↦ (hasDerivAt_stickingReduced_iff_phTrajectory hθ a d₁ x u s).mp (hx s)) hxpH)⟩
/-- Asymptotic velocity-error convergence `x t - (stickingMomentumEquiv _).symm (xpHat t) → 0`. -/
theorem tendsto_stickingPassiveObserver_vel_error_zero {α β θ d₁ a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθ : 0 < θ) (hd₁ : 0 ≤ d₁) {u : ℝ → Fin 0 → ℝ} {x xpHat : ℝ → Fin 2 → ℝ}
    (hx : ∀ s, HasDerivAt x (stickingReducedVectorField θ a d₁ (x s)) s)
    (hxpHat : ∀ s, HasDerivAt xpHat (phObserverField stickingPHInterconnection
      (stickingPHDissipation d₁) (0 : Matrix (Fin 2) (Fin 0) ℝ) (stickingHamiltonianGrad θ a)
      (stickingOutputComp a α (x s 0) (xpHat s)) (u s)
      (stickingObserverDamping α β (x s 0) (xpHat s)) (xpHat s)) s) :
    Tendsto (fun t ↦ x t - (stickingMomentumEquiv hθ.ne').symm (xpHat t)) atTop (𝓝 0) :=
  tendsto_linearEquiv_pullback_zero (stickingMomentumEquiv hθ.ne')
    (tendsto_stickingPassiveObserver_error_zero hα hβ hθ hd₁
      (fun s ↦ (hasDerivAt_stickingReduced_iff_phTrajectory hθ a d₁ x u s).mp (hx s)) hxpHat)
/-- Laboratory passive-observer error-Hamiltonian stiffness gain $\alpha = 10$. -/
def labAlpha : ℝ := 10
theorem labAlpha_def : labAlpha = 10 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labAlpha`. -/
theorem labAlpha_pos : 0 < labAlpha := by norm_num [labAlpha_def]
/-- Laboratory passive-observer damping-injection gain $\beta = 5$. -/
def labBeta : ℝ := 5
theorem labBeta_def : labBeta = 5 := rfl
/-- Positivity of `Papers.arxiv_2204_12269.labBeta`. -/
theorem labBeta_pos : 0 < labBeta := by norm_num [labBeta_def]
/-- Positive definiteness of `stickingDesiredR labD1 labBeta` at `(labD1, labBeta)`. -/
theorem posDef_stickingDesiredR_lab : (stickingDesiredR labD1 labBeta).PosDef :=
  posDef_stickingDesiredR_iff.mpr ⟨labBeta_pos, labD1_pos⟩
/-- Hurwitz stability of both non-sticking and sticking passive observer matrices at `(labAlpha,
labBeta)`. -/
theorem isHurwitzStable_passiveClosedLoop_lab :
    ((iwpPHInterconnection - nonStickingDesiredR labD1 labD2 labBeta) *
        nonStickingErrorHessian labAlpha labTheta1 labTheta2).IsHurwitzStable ∧
      ((stickingPHInterconnection - stickingDesiredR labD1 labBeta) *
        stickingErrorHessian labAlpha labTheta1).IsHurwitzStable ∧
      ((stickingPHInterconnection - stickingDesiredR labD1 labBeta) *
        stickingErrorHessian labAlpha (labTheta1 + labTheta2)).IsHurwitzStable :=
  ⟨isHurwitzStable_nonStickingPassiveClosedLoop labAlpha_pos labBeta_pos labTheta1_pos
      labTheta2_pos labD1_pos labD2_pos,
    isHurwitzStable_stickingPassiveClosedLoop labAlpha_pos labBeta_pos labTheta1_pos labD1_pos.le,
    isHurwitzStable_stickingPassiveClosedLoop labAlpha_pos labBeta_pos
      (add_pos labTheta1_pos labTheta2_pos) labD1_pos.le⟩
/-- For all `d₁, β : ℝ`, the sum `literalStickingPHDissipation d₁ + stickingBarR β =
diag(d₁ + β, 0)` has a zero `(1, 1)` entry and is therefore never positive definite. -/
theorem not_posDef_literalStickingDesiredR (d₁ β : ℝ) :
    ¬ (literalStickingPHDissipation d₁ + stickingBarR β).PosDef := fun hpd ↦ by
  have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h0 (1 : Fin 2))
  have hpos := hpd.dotProduct_mulVec_pos hv
  simp only [star_trivial, add_mulVec, literalStickingPHDissipation_mulVec, stickingBarR_mulVec,
    cons_val_zero, mul_zero] at hpos
  have hzero : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (![0, 0] + ![0, 0]) = 0 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hzero] at hpos; exact lt_irrefl 0 hpos
/-- At `(labD1, labBeta)`, `literalStickingPHDissipation labD1 + stickingBarR labBeta` fails to be
positive definite, in contrast to `Papers.arxiv_2204_12269.posDef_stickingDesiredR_lab`. -/
theorem not_posDef_literalStickingDesiredR_lab :
    ¬ (literalStickingPHDissipation labD1 + stickingBarR labBeta).PosDef :=
  not_posDef_literalStickingDesiredR labD1 labBeta

end StickingPassiveObserver

end Papers.arxiv_2204_12269
