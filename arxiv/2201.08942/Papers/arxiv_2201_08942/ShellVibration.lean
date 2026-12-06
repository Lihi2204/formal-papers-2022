module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2201_08942.ShellEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unconstrained Discrete and Distributed Spherical-Shell Equations of Motion

Formalization of the Section 3 introduction and Subsections 3.1–3.2 (prior to Rayleigh–Ritz modal
discretization) of Mohamed A. Shabara and Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape
Wave Energy Converters* (`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`).

## Main declarations

- **Subsection 3.1 (Discrete rigid-body Lagrangian & Euler–Lagrange)**:
  `dotProductCLM`, `discreteLagrangian`, `hasFDerivAt_discreteLagrangian_pos`,
  `hasFDerivAt_discreteLagrangian_vel`, `hasFDerivAt_discreteLagrangian_omega`,
  `hasDerivAt_transMomentum`, `hasDerivAt_rotMomentum`, `isotropic_gyroscopic_cross_eq_zero`,
  `IsDiscreteUnconstrainedEOM`, `IsDiscreteDampedEOM`,
  `discrete_eulerLagrange_iff_unconstrainedEOM`.
- **Subsection 3.2 (Distributed shell Lagrangian density & membrane PDEs)**:
  `shellLagrangianDensity`, `integral_shellLagrangianDensity_eq_sub`,
  `discreteLagrangian_add_integral_shellLagrangianDensity`,
  `printedShellLagrangianDensity`, `printedShellLagrangianDensity_integral_ne`,
  `repairedMeridionalShellPDE`, `repairedRadialShellPDE`,
  `shellPDE_eq_eulerLagrange_of_shellLagrangianDensity`,
  `breathingMode_solves_repairedShellPDE`, `rigidTranslation_solves_repairedShellPDE`,
  `printedEq49_6`, `printedEq49_6_ne_zero_on_rigidTranslation`,
  `printedEq50_5`, `printedEq50_5_ne_zero_on_breathingMode`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eq. (26): `discreteLagrangian_add_integral_shellLagrangianDensity`.
- Eqs. (27)–(35): `discreteLagrangian`, `hasFDerivAt_discreteLagrangian_pos`,
  `hasFDerivAt_discreteLagrangian_vel`, `hasFDerivAt_discreteLagrangian_omega`,
  `isotropic_gyroscopic_cross_eq_zero`, `IsDiscreteUnconstrainedEOM`, `IsDiscreteDampedEOM`,
  `discrete_eulerLagrange_iff_unconstrainedEOM`.
- Eqs. (36)–(47): `shellLagrangianDensity`, `integral_shellLagrangianDensity_eq_sub`,
  `printedShellLagrangianDensity_integral_ne`, `repairedMeridionalShellPDE`,
  `repairedRadialShellPDE`, `shellPDE_eq_eulerLagrange_of_shellLagrangianDensity`,
  `breathingMode_solves_repairedShellPDE`, `rigidTranslation_solves_repairedShellPDE`,
  `printedEq49_6_ne_zero_on_rigidTranslation`, `printedEq50_5_ne_zero_on_breathingMode`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix MeasureTheory
open scoped Matrix

section DiscreteCoordinates

/-- Continuous linear functional `w ↦ u ⬝ᵥ w` representing a finite-dimensional covector. -/
def dotProductCLM {n : Type*} [Fintype n] (u : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) i

theorem dotProductCLM_def {n : Type*} [Fintype n] (u : n → ℝ) :
    dotProductCLM u = ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) i  := by rfl

@[simp, grind =] theorem dotProductCLM_apply {n : Type*} [Fintype n] (u w : n → ℝ) :
    dotProductCLM u w = dotProduct u w := by simp [dotProductCLM, dotProduct]

private lemma dotProductCLM_injective {n : Type*} [Fintype n] :
    Function.Injective (dotProductCLM (n := n)) := fun _ _ huv ↦ by
  classical ext i; simpa using congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) huv

private lemma hasFDerivAt_half_quadForm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : Mᵀ = M) (x : n → ℝ) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) (dotProductCLM (M *ᵥ x)) x := by
  let P (i : n) : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  rw [show (fun y : n → ℝ ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) =
      fun y ↦ ∑ i, ∑ j, ((1 / 2 : ℝ) * M i j) * (P i y * P j y) from funext fun y ↦ by
    simp only [P, ContinuousLinearMap.proj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((P i).hasFDerivAt (x := x)).mul ((P j).hasFDerivAt (x := x))).const_mul
      ((1 / 2 : ℝ) * M i j)).congr_fderiv ?_
  ext w; simp only [P, FunLike.coe_sum, FunLike.coe_smul, add_apply, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProductCLM_apply, dotProduct,
    Matrix.mulVec]
  have hswap : (∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x i * w j)) =
      ∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x j * w i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M j i = M i j by simpa using congrFun₂ hM i j]
  simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete rigid-body Lagrangian `T_x + T_ω - G`. -/
noncomputable def discreteLagrangian (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : ℝ :=
  transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa - gravPotentialEnergy m g r_sa

theorem discreteLagrangian_def (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : discreteLagrangian m J_s g r_sa v_sa ω_sa =
    transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa - gravPotentialEnergy m g r_sa  := by rfl

@[simp, grind =] theorem discreteLagrangian_apply (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : discreteLagrangian m J_s g r_sa v_sa ω_sa =
    transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa - gravPotentialEnergy m g r_sa  := by rfl

/-- Explicit inner-product expansion of `discreteLagrangian`. -/
theorem discreteLagrangian_eq_dotProduct (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : discreteLagrangian m J_s g r_sa v_sa ω_sa =
    (1 / 2 : ℝ) * dotProduct v_sa ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa) +
      (1 / 2 : ℝ) * dotProduct ω_sa (J_s *ᵥ ω_sa) - m * g * dotProduct ![0, 0, 1] r_sa := by
  rw [discreteLagrangian_apply, transKineticEnergy_apply, rotKineticEnergy_apply,
    gravPotentialEnergy_apply]; simp [dotProduct, Fin.sum_univ_three]

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to $r_{sa}$. -/
theorem hasFDerivAt_discreteLagrangian_pos (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : HasFDerivAt (fun r ↦ discreteLagrangian m J_s g r v_sa ω_sa)
    (dotProductCLM (-(m * g) • ![0, 0, 1])) r_sa := by
  rw [show (fun r : Fin 3 → ℝ ↦ discreteLagrangian m J_s g r v_sa ω_sa) =
      fun r ↦ (transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa) +
        dotProductCLM (-(m * g) • ![0, 0, 1]) r from funext fun r ↦ by
    rw [discreteLagrangian_apply, gravPotentialEnergy_apply, dotProductCLM_apply]
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring]
  exact ((dotProductCLM (-(m * g) • ![0, 0, 1])).hasFDerivAt (x := r_sa)).const_add _

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to $v_{sa}$. -/
theorem hasFDerivAt_discreteLagrangian_vel (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (r_sa v_sa ω_sa : Fin 3 → ℝ) : HasFDerivAt (fun v ↦ discreteLagrangian m J_s g r_sa v ω_sa)
    (dotProductCLM ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa)) v_sa := by
  simp_rw [discreteLagrangian_apply, transKineticEnergy_apply]
  exact ((hasFDerivAt_half_quadForm (by simp) v_sa).add_const _).sub_const _

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to $\omega_{sa}$ for symmetric
$J_s$. -/
theorem hasFDerivAt_discreteLagrangian_omega (m : ℝ) {J_s : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J_sᵀ = J_s) (g : ℝ) (r_sa v_sa ω_sa : Fin 3 → ℝ) :
    HasFDerivAt (fun ω ↦ discreteLagrangian m J_s g r_sa v_sa ω)
      (dotProductCLM (J_s *ᵥ ω_sa)) ω_sa := by
  simp_rw [discreteLagrangian_apply, rotKineticEnergy_apply]
  exact ((hasFDerivAt_half_quadForm hJ ω_sa).const_add _).sub_const _

/-- Time derivative of translational momentum $(m I_3) v_{sa}(t)$. -/
theorem hasDerivAt_transMomentum (m : ℝ) {v_sa : ℝ → Fin 3 → ℝ} {a_sa : Fin 3 → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v_sa s i) (a_sa i) t) (i : Fin 3) :
    HasDerivAt (fun s ↦ ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa s) i)
      (((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa) i) t := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  exact (hv i).const_mul m

/-- Product-rule time derivative of rotational angular momentum $\mathcal{J}_s(t)\omega_{sa}(t)$. -/
theorem hasDerivAt_rotMomentum {J_s : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {J_s_dot : Matrix (Fin 3) (Fin 3) ℝ} {ω_sa : ℝ → Fin 3 → ℝ} {α_sa : Fin 3 → ℝ} {t : ℝ}
    (hJ : ∀ i j, HasDerivAt (fun s ↦ J_s s i j) (J_s_dot i j) t)
    (hω : ∀ i, HasDerivAt (fun s ↦ ω_sa s i) (α_sa i) t) (i : Fin 3) :
    HasDerivAt (fun s ↦ (J_s s *ᵥ ω_sa s) i) ((J_s t *ᵥ α_sa + J_s_dot *ᵥ ω_sa t) i) t := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (show HasDerivAt (fun s ↦ J_s s i j * ω_sa s j) _ t from (hJ i j).mul (hω j))).congr_deriv ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Isotropic gyroscopic cross product $\omega \times (J I_3 \omega) = 0$ vanishes identically. -/
theorem isotropic_gyroscopic_cross_eq_zero (J : ℝ) (ω : Fin 3 → ℝ) :
    ω ⨯₃ ((J • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ω) = 0 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, cross_self, smul_zero]

/-- Undamped discrete translational and rotational equations of motion. -/
def IsDiscreteUnconstrainedEOM (m g : ℝ) (J_s J_s_dot : Matrix (Fin 3) (Fin 3) ℝ)
    (a_sa ω_sa α_sa : Fin 3 → ℝ) : Prop :=
  (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + (m * g) • ![0, 0, 1] = 0 ∧
    J_s *ᵥ α_sa + J_s_dot *ᵥ ω_sa = 0

theorem isDiscreteUnconstrainedEOM_def (m g : ℝ) (J_s J_s_dot : Matrix (Fin 3) (Fin 3) ℝ)
    (a_sa ω_sa α_sa : Fin 3 → ℝ) :
    IsDiscreteUnconstrainedEOM m g J_s J_s_dot a_sa ω_sa α_sa =
      ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ α_sa + J_s_dot *ᵥ ω_sa = 0)  := by rfl

@[grind =] theorem isDiscreteUnconstrainedEOM_iff {m g : ℝ}
    {J_s J_s_dot : Matrix (Fin 3) (Fin 3) ℝ} {a_sa ω_sa α_sa : Fin 3 → ℝ} :
    IsDiscreteUnconstrainedEOM m g J_s J_s_dot a_sa ω_sa α_sa ↔
      (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ α_sa + J_s_dot *ᵥ ω_sa = 0  := by exact Iff.rfl

/-- Damped discrete equations of motion with damping matrices $D_x$ and $D_\omega$. -/
def IsDiscreteDampedEOM (m g : ℝ) (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa a_sa ω_sa α_sa : Fin 3 → ℝ) : Prop :=
  (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + D_x *ᵥ v_sa + (m * g) • ![0, 0, 1] = 0 ∧
    J_s *ᵥ α_sa + (J_s_dot + D_ω) *ᵥ ω_sa = 0

theorem isDiscreteDampedEOM_def (m g : ℝ) (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa a_sa ω_sa α_sa : Fin 3 → ℝ) :
    IsDiscreteDampedEOM m g J_s J_s_dot D_x D_ω v_sa a_sa ω_sa α_sa =
      ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + D_x *ᵥ v_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ α_sa + (J_s_dot + D_ω) *ᵥ ω_sa = 0)  := by rfl

@[grind =] theorem isDiscreteDampedEOM_iff {m g : ℝ}
    {J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ} {v_sa a_sa ω_sa α_sa : Fin 3 → ℝ} :
    IsDiscreteDampedEOM m g J_s J_s_dot D_x D_ω v_sa a_sa ω_sa α_sa ↔
      (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa + D_x *ᵥ v_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ α_sa + (J_s_dot + D_ω) *ᵥ ω_sa = 0  := by exact Iff.rfl

/-- **Discrete Euler–Lagrange equivalence** for symmetric $\mathcal{J}_s(s)$ at time $t$. -/
theorem discrete_eulerLagrange_iff_unconstrainedEOM {m g t : ℝ}
    {J_s : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {J_s_dot : Matrix (Fin 3) (Fin 3) ℝ}
    {r_sa v_sa ω_sa p_x p_ω : ℝ → Fin 3 → ℝ} {a_sa α_sa f_x dp_x dp_ω : Fin 3 → ℝ}
    (hJ_symm : ∀ s, (J_s s)ᵀ = J_s s)
    (hp_x : ∀ s, HasFDerivAt (fun v ↦ discreteLagrangian m (J_s s) g (r_sa s) v (ω_sa s))
      (dotProductCLM (p_x s)) (v_sa s))
    (hp_ω : ∀ s, HasFDerivAt (fun ω ↦ discreteLagrangian m (J_s s) g (r_sa s) (v_sa s) ω)
      (dotProductCLM (p_ω s)) (ω_sa s))
    (hf_x : HasFDerivAt (fun r ↦ discreteLagrangian m (J_s t) g r (v_sa t) (ω_sa t))
      (dotProductCLM f_x) (r_sa t))
    (hv : ∀ i, HasDerivAt (fun s ↦ v_sa s i) (a_sa i) t)
    (hJ : ∀ i j, HasDerivAt (fun s ↦ J_s s i j) (J_s_dot i j) t)
    (hω : ∀ i, HasDerivAt (fun s ↦ ω_sa s i) (α_sa i) t)
    (hdp_x : ∀ i, HasDerivAt (fun s ↦ p_x s i) (dp_x i) t)
    (hdp_ω : ∀ i, HasDerivAt (fun s ↦ p_ω s i) (dp_ω i) t) :
    (dp_x - f_x = 0 ∧ dp_ω = 0) ↔
      IsDiscreteUnconstrainedEOM m g (J_s t) J_s_dot a_sa (ω_sa t) α_sa := by
  have hp_x_eq : p_x = fun s ↦ (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa s := funext fun s ↦
    dotProductCLM_injective ((hp_x s).unique (hasFDerivAt_discreteLagrangian_vel _ _ _ _ _ _))
  have hp_ω_eq : p_ω = fun s ↦ J_s s *ᵥ ω_sa s := funext fun s ↦ dotProductCLM_injective
    ((hp_ω s).unique (hasFDerivAt_discreteLagrangian_omega m (hJ_symm s) _ _ _ _))
  rw [show dp_x = (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ a_sa from
      funext fun i ↦ (hdp_x i).unique (hp_x_eq ▸ hasDerivAt_transMomentum m hv i),
    dotProductCLM_injective (hf_x.unique (hasFDerivAt_discreteLagrangian_pos _ _ _ _ _ _)),
    show dp_ω = J_s t *ᵥ α_sa + J_s_dot *ᵥ ω_sa t from
      funext fun i ↦ (hdp_ω i).unique (hp_ω_eq ▸ hasDerivAt_rotMomentum hJ hω i),
    neg_smul, sub_neg_eq_add, isDiscreteUnconstrainedEOM_iff]

end DiscreteCoordinates

section DistributedShellPDE

/-- Repaired axisymmetric spherical-shell Lagrangian density per unit polar angle $\phi$. -/
noncomputable def shellLagrangianDensity (ρ E h ν r φ u v u_phi u_dot v_dot : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) * (u_dot ^ 2 + v_dot ^ 2) * r ^ 2 * Real.sin φ -
    (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ((u_phi + v) ^ 2 + (u * Real.cot φ + v) ^ 2 +
        2 * ν * (u_phi + v) * (u * Real.cot φ + v)) * Real.sin φ

theorem shellLagrangianDensity_def (ρ E h ν r φ u v u_phi u_dot v_dot : ℝ) :
    shellLagrangianDensity ρ E h ν r φ u v u_phi u_dot v_dot =
      (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) * (u_dot ^ 2 + v_dot ^ 2) * r ^ 2 * Real.sin φ -
        (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
          ((u_phi + v) ^ 2 + (u * Real.cot φ + v) ^ 2 +
            2 * ν * (u_phi + v) * (u * Real.cot φ + v)) * Real.sin φ  := by rfl

/-- Integrating `shellLagrangianDensity` over $[0, \pi]$ for $r \neq 0$ yields `T_s - U_s`. -/
theorem integral_shellLagrangianDensity_eq_sub {ρ E h ν r : ℝ} (hr : r ≠ 0)
    {u v u_dot v_dot : ℝ → ℝ}
    (hkin : IntervalIntegrable (fun φ ↦ (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ)
      volume 0 Real.pi)
    (hstr : IntervalIntegrable (fun φ ↦ ((deriv u φ + v φ) ^ 2 + (u φ * Real.cot φ + v φ) ^ 2 +
      2 * ν * (deriv u φ + v φ) * (u φ * Real.cot φ + v φ)) * Real.sin φ) volume 0 Real.pi) :
    (∫ φ in (0 : ℝ)..Real.pi,
        shellLagrangianDensity ρ E h ν r φ (u φ) (v φ) (deriv u φ) (u_dot φ) (v_dot φ)) =
      shellDeformKineticEnergy ρ h r u_dot v_dot - shellStrainEnergy E h ν r u v := by
  let f₁ (φ : ℝ) := (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ
  let f₂ (φ : ℝ) := ((deriv u φ + v φ) ^ 2 + (u φ * Real.cot φ + v φ) ^ 2 +
    2 * ν * (deriv u φ + v φ) * (u φ * Real.cot φ + v φ)) * Real.sin φ
  rw [show (fun φ ↦
        shellLagrangianDensity ρ E h ν r φ (u φ) (v φ) (deriv u φ) (u_dot φ) (v_dot φ)) =
      fun φ ↦ ((1 / 2 : ℝ) * (2 * Real.pi * ρ * h)) * f₁ φ -
        ((1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2))) * f₂ φ from
      funext fun _ ↦ by dsimp [shellLagrangianDensity, f₁, f₂]; ring,
    intervalIntegral.integral_sub (hkin.const_mul _) (hstr.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    shellDeformKineticEnergy_apply, shellStrainEnergy_eq_cancelled_radius hr]

/-- Total continuous buoy Lagrangian decomposition $\mathcal{L}_D + \mathcal{L}_B +
\int_0^\pi \hat{\mathcal{L}}\,d\phi = \mathcal{T} - \Pi$ with vanishing boundary term
$\mathcal{L}_B = 0$. -/
theorem discreteLagrangian_add_integral_shellLagrangianDensity {m g ρ E h ν r : ℝ}
    (J_s : Matrix (Fin 3) (Fin 3) ℝ) (r_sa v_sa ω_sa : Fin 3 → ℝ) (hr : r ≠ 0)
    {u v u_dot v_dot : ℝ → ℝ}
    (hkin : IntervalIntegrable (fun φ ↦ (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ)
      volume 0 Real.pi)
    (hstr : IntervalIntegrable (fun φ ↦ ((deriv u φ + v φ) ^ 2 + (u φ * Real.cot φ + v φ) ^ 2 +
      2 * ν * (deriv u φ + v φ) * (u φ * Real.cot φ + v φ)) * Real.sin φ) volume 0 Real.pi) :
    discreteLagrangian m J_s g r_sa v_sa ω_sa + 0 +
        (∫ φ in (0 : ℝ)..Real.pi,
          shellLagrangianDensity ρ E h ν r φ (u φ) (v φ) (deriv u φ) (u_dot φ) (v_dot φ)) =
      decoupledBuoyKineticEnergy m J_s ρ h r v_sa ω_sa u_dot v_dot -
        totalBuoyPotentialEnergy E h ν r m g r_sa u v := by
  rw [integral_shellLagrangianDensity_eq_sub hr hkin hstr, discreteLagrangian_apply,
    decoupledBuoyKineticEnergy_apply, totalBuoyPotentialEnergy_apply]
  ring

/-- Literal Lagrangian density retaining an uncancelled $r^2$ factor on the strain density term. -/
noncomputable def printedShellLagrangianDensity (ρ E h ν r φ u v u_phi u_dot v_dot : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) * (u_dot ^ 2 + v_dot ^ 2) * r ^ 2 * Real.sin φ -
    (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ((u_phi + v) ^ 2 + (u * Real.cot φ + v) ^ 2 +
        2 * ν * (u_phi + v) * (u * Real.cot φ + v)) * r ^ 2 * Real.sin φ

theorem printedShellLagrangianDensity_def (ρ E h ν r φ u v u_phi u_dot v_dot : ℝ) :
    printedShellLagrangianDensity ρ E h ν r φ u v u_phi u_dot v_dot =
      (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) * (u_dot ^ 2 + v_dot ^ 2) * r ^ 2 * Real.sin φ -
        (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
          ((u_phi + v) ^ 2 + (u * Real.cot φ + v) ^ 2 +
            2 * ν * (u_phi + v) * (u * Real.cot φ + v)) * r ^ 2 * Real.sin φ  := by rfl

private lemma integral_sin_zero_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  simp only [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

/-- **Counterexample to `printedShellLagrangianDensity`**: differs from `T_s - U_s` at $r = 2$. -/
theorem printedShellLagrangianDensity_integral_ne :
    (∫ φ in (0 : ℝ)..Real.pi, printedShellLagrangianDensity 2700 (10 ^ 7) (1 / 100) (3 / 10) 2 φ
        0 1 (deriv (fun _ : ℝ ↦ (0 : ℝ)) φ) 0 0) ≠
      shellDeformKineticEnergy 2700 (1 / 100) 2 (fun _ ↦ 0) (fun _ ↦ 0) -
        shellStrainEnergy (10 ^ 7) (1 / 100) (3 / 10) 2 (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [show (fun φ : ℝ ↦ printedShellLagrangianDensity 2700 (10 ^ 7) (1 / 100) (3 / 10) 2 φ
      0 1 (deriv (fun _ : ℝ ↦ (0 : ℝ)) φ) 0 0) =
      fun φ ↦ (-(8000000 / 7 : ℝ) * Real.pi) * Real.sin φ from
      funext fun _ ↦ by simp only [printedShellLagrangianDensity, deriv_const]; ring,
    intervalIntegral.integral_const_mul, integral_sin_zero_pi, shellDeformKineticEnergy_apply,
    shellStrainEnergy_eq_cancelled_radius (by norm_num)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    intervalIntegral.integral_zero, deriv_const]
  rw [show (fun φ : ℝ ↦ ((0 + 1) ^ 2 + (0 + 1) ^ 2 + 2 * (3 / 10 : ℝ) * (0 + 1) * (0 + 1)) *
      Real.sin φ) = fun φ ↦ (13 / 5 : ℝ) * Real.sin φ from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_sin_zero_pi]
  intro heq; norm_num at heq; linarith [Real.pi_pos]

/-- Repaired meridional Euler–Lagrange PDE residual for axisymmetric spherical-shell vibration. -/
noncomputable def repairedMeridionalShellPDE (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) : ℝ :=
  2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ u φ τ) s) t -
    (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ((deriv (fun ψ ↦ deriv (fun ξ ↦ u ξ t) ψ) φ + deriv (fun ψ ↦ v ψ t) φ +
          ν * (deriv (fun ψ ↦ u ψ t) φ * Real.cot φ - u φ t / Real.sin φ ^ 2 +
            deriv (fun ψ ↦ v ψ t) φ)) * Real.sin φ +
        (deriv (fun ψ ↦ u ψ t) φ + v φ t + ν * (u φ t * Real.cot φ + v φ t)) * Real.cos φ -
        (u φ t * Real.cot φ + v φ t + ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t)) *
          Real.cot φ * Real.sin φ)

theorem repairedMeridionalShellPDE_def (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) :
    repairedMeridionalShellPDE ρ E h ν r u v φ t =
      2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ u φ τ) s) t -
        (2 * Real.pi * E * h / (1 - ν ^ 2)) *
          ((deriv (fun ψ ↦ deriv (fun ξ ↦ u ξ t) ψ) φ + deriv (fun ψ ↦ v ψ t) φ +
              ν * (deriv (fun ψ ↦ u ψ t) φ * Real.cot φ - u φ t / Real.sin φ ^ 2 +
                deriv (fun ψ ↦ v ψ t) φ)) * Real.sin φ +
            (deriv (fun ψ ↦ u ψ t) φ + v φ t + ν * (u φ t * Real.cot φ + v φ t)) * Real.cos φ -
            (u φ t * Real.cot φ + v φ t + ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t)) *
              Real.cot φ * Real.sin φ)  := by rfl

/-- Repaired radial Euler–Lagrange PDE residual for axisymmetric spherical-shell vibration. -/
noncomputable def repairedRadialShellPDE (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) : ℝ :=
  2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ v φ τ) s) t +
    (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t) +
        ν * ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t))) * Real.sin φ

theorem repairedRadialShellPDE_def (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) :
    repairedRadialShellPDE ρ E h ν r u v φ t =
      2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ v φ τ) s) t +
        (2 * Real.pi * E * h / (1 - ν ^ 2)) *
          ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t) +
            ν * ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t))) * Real.sin φ :=
  by rfl

private lemma deriv_quad {f : ℝ → ℝ} (a b x : ℝ) (hf : ∀ y, f y = a * y ^ 2 + (b * y + f 0)) :
    deriv f x = 2 * a * x + b := by
  rw [funext hf]
  exact (((((hasDerivAt_id x).pow 2).const_mul a).congr_deriv (by simp; ring)).fun_add
    ((((hasDerivAt_id x).const_mul b).add_const (f 0)).congr_deriv (by simp))).deriv

private lemma hasDerivAt_cot_of_sin_ne_zero {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin φ ^ 2) φ := by
  rw [show Real.cot = fun x ↦ Real.cos x / Real.sin x from funext Real.cot_eq_cos_div_sin]
  exact ((Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin).congr_deriv (by
    rw [show -Real.sin φ * Real.sin φ - Real.cos φ * Real.cos φ = -1 by
      linear_combination -(Real.sin_sq_add_cos_sq φ)])

/-- **Variational derivation of the repaired shell PDEs** from `shellLagrangianDensity`. -/
theorem shellPDE_eq_eulerLagrange_of_shellLagrangianDensity {ρ E h ν r φ t : ℝ}
    {u v : ℝ → ℝ → ℝ} (hsin : Real.sin φ ≠ 0) (hu_φ : DifferentiableAt ℝ (fun ψ ↦ u ψ t) φ)
    (hu_φφ : DifferentiableAt ℝ (fun ψ ↦ deriv (fun ξ ↦ u ξ t) ψ) φ)
    (hv_φ : DifferentiableAt ℝ (fun ψ ↦ v ψ t) φ)
    (hu_tt : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ u φ τ) s) t)
    (hv_tt : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ v φ τ) s) t) :
    let L := shellLagrangianDensity ρ E h ν r; let u_t (ψ s : ℝ) := deriv (fun τ ↦ u ψ τ) s
    let v_t (ψ s : ℝ) := deriv (fun τ ↦ v ψ τ) s; let u_x (ψ s : ℝ) := deriv (fun ξ ↦ u ξ s) ψ
    deriv (fun s ↦ deriv (fun ud ↦ L φ (u φ s) (v φ s) (u_x φ s) ud (v_t φ s)) (u_t φ s)) t +
        deriv (fun ψ ↦ deriv (fun up ↦ L ψ (u ψ t) (v ψ t) up (u_t ψ t) (v_t ψ t)) (u_x ψ t)) φ -
        deriv (fun u₀ ↦ L φ u₀ (v φ t) (u_x φ t) (u_t φ t) (v_t φ t)) (u φ t) =
          repairedMeridionalShellPDE ρ E h ν r u v φ t ∧
      deriv (fun s ↦ deriv (fun vd ↦ L φ (u φ s) (v φ s) (u_x φ s) (u_t φ s) vd) (v_t φ s)) t -
        deriv (fun v₀ ↦ L φ (u φ t) v₀ (u_x φ t) (u_t φ t) (v_t φ t)) (v φ t) =
          repairedRadialShellPDE ρ E h ν r u v φ t := by
  intro L u_t v_t u_x; let K := 2 * Real.pi * E * h / (1 - ν ^ 2)
  have hd_ud (s) := (deriv_quad (Real.pi * ρ * h * r ^ 2 * Real.sin φ) 0 (u_t φ s) (f := fun ud ↦
    L φ (u φ s) (v φ s) (u_x φ s) ud (v_t φ s))
    (fun _ ↦ by dsimp [L, shellLagrangianDensity]; ring)).trans (add_zero _)
  have hd_vd (s) := (deriv_quad (Real.pi * ρ * h * r ^ 2 * Real.sin φ) 0 (v_t φ s) (f := fun vd ↦
    L φ (u φ s) (v φ s) (u_x φ s) (u_t φ s) vd)
    (fun _ ↦ by dsimp [L, shellLagrangianDensity]; ring)).trans (add_zero _)
  have hd_up (ψ) : deriv (fun up ↦ L ψ (u ψ t) (v ψ t) up (u_t ψ t) (v_t ψ t)) (u_x ψ t) =
      -K * ((u_x ψ t + v ψ t + ν * (u ψ t * Real.cot ψ + v ψ t)) * Real.sin ψ) :=
    (deriv_quad (-(1 / 2 : ℝ) * K * Real.sin ψ)
      (-K * (v ψ t + ν * (u ψ t * Real.cot ψ + v ψ t)) * Real.sin ψ) (u_x ψ t)
      (fun _ ↦ by dsimp [L, shellLagrangianDensity, K]; ring)).trans (by ring)
  rw [deriv_quad (-(1 / 2 : ℝ) * K * Real.cot φ ^ 2 * Real.sin φ)
      (-K * (v φ t + ν * (u_x φ t + v φ t)) * Real.cot φ * Real.sin φ) (u φ t)
      (fun _ ↦ by dsimp [L, shellLagrangianDensity, K]; ring),
    deriv_quad (-K * (1 + ν) * Real.sin φ)
      (-K * (1 + ν) * (u_x φ t + u φ t * Real.cot φ) * Real.sin φ) (v φ t)
      (fun _ ↦ by dsimp [L, shellLagrangianDensity, K]; ring)]
  simp_rw [hd_ud, hd_vd, hd_up]
  have hNphi : HasDerivAt (fun ψ ↦ u_x ψ t + v ψ t + ν * (u ψ t * Real.cot ψ + v ψ t))
      (deriv (fun ψ ↦ u_x ψ t) φ + deriv (fun ψ ↦ v ψ t) φ +
        ν * (u_x φ t * Real.cot φ - u φ t / Real.sin φ ^ 2 + deriv (fun ψ ↦ v ψ t) φ)) φ :=
    ((hu_φφ.hasDerivAt.fun_add hv_φ.hasDerivAt).fun_add
      (((hu_φ.hasDerivAt.mul (hasDerivAt_cot_of_sin_ne_zero hsin)).fun_add
        hv_φ.hasDerivAt).const_mul ν)).congr_deriv (by ring)
  have hd_phi := ((show HasDerivAt (fun ψ ↦ (u_x ψ t + v ψ t + ν * (u ψ t * Real.cot ψ + v ψ t)) *
      Real.sin ψ) _ φ from hNphi.mul (Real.hasDerivAt_sin φ)).const_mul (-K)).deriv
  dsimp [u_t, v_t, u_x] at hd_phi ⊢
  rw [(hu_tt.hasDerivAt.const_mul _).deriv, (hv_tt.hasDerivAt.const_mul _).deriv, hd_phi,
    repairedMeridionalShellPDE, repairedRadialShellPDE]; dsimp [K]; constructor <;> ring

private lemma deriv_deriv_cos_mul (ω₀ t : ℝ) :
    deriv (fun s ↦ deriv (fun τ ↦ Real.cos (ω₀ * τ)) s) t = -ω₀ ^ 2 * Real.cos (ω₀ * t) := by
  simp_rw [show ∀ s, deriv (fun τ ↦ Real.cos (ω₀ * τ)) s = -ω₀ * Real.sin (ω₀ * s) from fun s ↦
    (((Real.hasDerivAt_cos (ω₀ * s)).comp s ((hasDerivAt_id s).const_mul ω₀)).congr_deriv
      (by simp; ring)).deriv]
  exact ((((Real.hasDerivAt_sin (ω₀ * t)).comp t
    ((hasDerivAt_id t).const_mul ω₀)).const_mul (-ω₀)).congr_deriv (by simp; ring)).deriv

/-- **Exact breathing-mode solution of the repaired spherical-shell PDEs**. -/
theorem breathingMode_solves_repairedShellPDE {ρ E h ν r ω₀ φ t : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hν : |ν| < 1) (hsin : Real.sin φ ≠ 0)
    (hω₀ : ω₀ ^ 2 = 2 * E / (ρ * r ^ 2 * (1 - ν))) :
    repairedMeridionalShellPDE ρ E h ν r (fun _ _ ↦ 0) (fun _ s ↦ Real.cos (ω₀ * s)) φ t = 0 ∧
      repairedRadialShellPDE ρ E h ν r (fun _ _ ↦ 0) (fun _ s ↦ Real.cos (ω₀ * s)) φ t = 0 := by
  obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν; refine ⟨?_, ?_⟩
  · simp only [repairedMeridionalShellPDE, deriv_const, zero_mul, mul_zero, zero_div, sub_zero,
      add_zero, zero_add]
    rw [mul_assoc (Real.cos (ω₀ * t) + ν * Real.cos (ω₀ * t)), Real.cot_eq_cos_div_sin,
      div_mul_cancel₀ _ hsin]; ring
  · simp only [repairedRadialShellPDE, deriv_deriv_cos_mul, hω₀, deriv_const, zero_mul, zero_add]
    rw [show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]
    field_simp [hρ, hr, show 1 - ν ≠ 0 by linarith, show 1 + ν ≠ 0 by linarith]; ring

/-- **Zero-strain static rigid-translation solution**: a static vertical rigid-body translation
$u(\phi, t) = -\sin\phi$, $v(\phi, t) = \cos\phi$ satisfies both `repairedMeridionalShellPDE = 0`
and `repairedRadialShellPDE = 0` away from the poles ($\sin\phi \neq 0$). -/
theorem rigidTranslation_solves_repairedShellPDE (ρ E h ν r : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0)
    (t : ℝ) :
    repairedMeridionalShellPDE ρ E h ν r (fun ψ _ ↦ -Real.sin ψ) (fun ψ _ ↦ Real.cos ψ) φ t = 0 ∧
      repairedRadialShellPDE ρ E h ν r (fun ψ _ ↦ -Real.sin ψ) (fun ψ _ ↦ Real.cos ψ) φ t = 0 := by
  have hdu : ∀ ψ, deriv (fun ξ ↦ -Real.sin ξ) ψ = -Real.cos ψ :=
    fun ψ ↦ (Real.hasDerivAt_sin ψ).neg.deriv
  have hddu : deriv (fun ψ ↦ deriv (fun ξ ↦ -Real.sin ξ) ψ) φ = Real.sin φ := by
    rw [funext hdu]; exact ((Real.hasDerivAt_cos φ).neg.congr_deriv (neg_neg _)).deriv
  have hdv : deriv (fun ψ ↦ Real.cos ψ) φ = -Real.sin φ := (Real.hasDerivAt_cos φ).deriv
  have hcot : -Real.sin φ * Real.cot φ + Real.cos φ = 0 := by
    rw [Real.cot_eq_cos_div_sin]; field_simp [hsin]; ring
  refine ⟨?_, ?_⟩
  · have htrig : -Real.cos φ * Real.cot φ - -Real.sin φ / Real.sin φ ^ 2 + -Real.sin φ = 0 := by
      rw [Real.cot_eq_cos_div_sin]
      field_simp [hsin]
      linear_combination -(Real.sin_sq_add_cos_sq φ)
    simp only [repairedMeridionalShellPDE, deriv_const, hddu, hdv, hdu φ, hcot, htrig]
    ring
  · simp only [repairedRadialShellPDE, deriv_const, mul_zero, zero_add, hdu φ, hcot,
      neg_add_cancel]
    ring

/-- Literal meridional PDE residual from Eq. (46) of `bare_jrnl_new_sample4.tex`, retaining the
$1/(r\cos\phi)$ spatial factor, uncancelled $r^2$, and $+u\csc\phi + v$ derivative term. -/
noncomputable def printedEq49_6 (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) : ℝ :=
  2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ u φ τ) s) t -
    (2 * Real.pi * E * h / (1 - ν ^ 2)) * Real.cot φ *
      ((u φ t * Real.cot φ + v φ t) + ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t)) *
      r ^ 2 * Real.sin φ -
    (Real.pi * E * h / (1 - ν ^ 2)) *
      ((deriv (fun ψ ↦ deriv (fun ξ ↦ u ξ t) ψ) φ + deriv (fun ψ ↦ v ψ t) φ) +
        ν * (deriv (fun ψ ↦ u ψ t) φ * Real.cot φ + u φ t * (1 / Real.sin φ) + v φ t)) *
      r -
    (r * Real.pi * E * h / (1 - ν ^ 2)) *
      ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + ν * (u φ t * Real.cot φ + v φ t)) *
      Real.tan φ

theorem printedEq49_6_def (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) :
    printedEq49_6 ρ E h ν r u v φ t =
      2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ u φ τ) s) t -
        (2 * Real.pi * E * h / (1 - ν ^ 2)) * Real.cot φ *
          ((u φ t * Real.cot φ + v φ t) + ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t)) *
          r ^ 2 * Real.sin φ -
        (Real.pi * E * h / (1 - ν ^ 2)) *
          ((deriv (fun ψ ↦ deriv (fun ξ ↦ u ξ t) ψ) φ + deriv (fun ψ ↦ v ψ t) φ) +
            ν * (deriv (fun ψ ↦ u ψ t) φ * Real.cot φ + u φ t * (1 / Real.sin φ) + v φ t)) *
          r -
        (r * Real.pi * E * h / (1 - ν ^ 2)) *
          ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + ν * (u φ t * Real.cot φ + v φ t)) *
          Real.tan φ  := by rfl

/-- **Counterexample to `printedEq49_6` (Eq. (46)) on zero-strain rigid translation** at
$\phi = \pi / 4, t = 0$. -/
theorem printedEq49_6_ne_zero_on_rigidTranslation :
    let val := printedEq49_6 2700 (10 ^ 7) (1 / 100) (3 / 10) 2
      (fun ψ _ ↦ -Real.sin ψ) (fun ψ _ ↦ Real.cos ψ) (Real.pi / 4) 0
    0 < val ∧ val ≠ 0 := by
  intro val
  have hdu : ∀ ψ, deriv (fun ξ ↦ -Real.sin ξ) ψ = -Real.cos ψ :=
    fun ψ ↦ (Real.hasDerivAt_sin ψ).neg.deriv
  have hddu : deriv (fun ψ ↦ deriv (fun ξ ↦ -Real.sin ξ) ψ) (Real.pi / 4) =
      Real.sin (Real.pi / 4) := by
    rw [funext hdu]; exact ((Real.hasDerivAt_cos (Real.pi / 4)).neg.congr_deriv (neg_neg _)).deriv
  have hdv : deriv (fun ψ ↦ Real.cos ψ) (Real.pi / 4) = -Real.sin (Real.pi / 4) :=
    (Real.hasDerivAt_cos (Real.pi / 4)).deriv
  have hcot4 : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hpos : 0 < val := by
    have hrt2_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have hinv : -(Real.sqrt 2 / 2) * (1 / (Real.sqrt 2 / 2)) = -1 := by
      rw [neg_mul, one_div, mul_inv_cancel₀ hrt2_ne]
    simp only [val, printedEq49_6, deriv_const, mul_zero, hddu, hdv, hdu (Real.pi / 4), hcot4,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, hinv]
    ring_nf
    linarith [Real.pi_pos]
  exact ⟨hpos, ne_of_gt hpos⟩

/-- Literal radial PDE residual from Eq. (47) retaining the negative restoring sign, unscaled
second `u * cot φ + v` term, and uncancelled $r^2$ factor. -/
noncomputable def printedEq50_5 (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) : ℝ :=
  2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ v φ τ) s) t -
    (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t) +
        (ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t))) *
      r ^ 2 * Real.sin φ

theorem printedEq50_5_def (ρ E h ν r : ℝ) (u v : ℝ → ℝ → ℝ) (φ t : ℝ) :
    printedEq50_5 ρ E h ν r u v φ t =
      2 * Real.pi * ρ * h * r ^ 2 * Real.sin φ * deriv (fun s ↦ deriv (fun τ ↦ v φ τ) s) t -
        (2 * Real.pi * E * h / (1 - ν ^ 2)) *
          ((deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t) +
            (ν * (deriv (fun ψ ↦ u ψ t) φ + v φ t) + (u φ t * Real.cot φ + v φ t))) *
          r ^ 2 * Real.sin φ  := by rfl

/-- **Counterexample to `printedEq50_5` (Eq. (47)) on the breathing mode** at
$\phi = \pi/2, t = 0$. -/
theorem printedEq50_5_ne_zero_on_breathingMode {ω₀ : ℝ}
    (hω₀ : ω₀ ^ 2 = 2 * (10 ^ 7 : ℝ) / (2700 * 2 ^ 2 * (1 - 3 / 10))) :
    let val := printedEq50_5 2700 (10 ^ 7) (1 / 100) (3 / 10) 2
      (fun _ _ ↦ 0) (fun _ s ↦ Real.cos (ω₀ * s)) (Real.pi / 2) 0
    val < 0 ∧ val ≠ 0 := by
  intro val; have hlt : val < 0 := by
    simp only [val, printedEq50_5, deriv_deriv_cos_mul, hω₀, deriv_const, mul_zero, zero_mul,
      zero_add, Real.cos_zero, Real.sin_pi_div_two]; ring_nf; linarith [Real.pi_pos]
  exact ⟨hlt, ne_of_lt hlt⟩

end DistributedShellPDE

attribute [nolint defsWithUnderscore]
  dotProductCLM discreteLagrangian IsDiscreteUnconstrainedEOM IsDiscreteDampedEOM
  shellLagrangianDensity printedShellLagrangianDensity repairedMeridionalShellPDE
  repairedRadialShellPDE printedEq49_6 printedEq50_5

end Papers.arxiv_2201_08942
