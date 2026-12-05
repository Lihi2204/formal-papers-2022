module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Svanberg, "Theories with
   higher-order time derivatives and the Ostrogradsky ghost", arXiv:2211.14319 (v1),
   https://arxiv.org/abs/2211.14319. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14319.SecondOrderAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Analysis of Non-Degenerate Coupled Second-Order Lagrangians

Formalization under standard Lean axioms of Section 4.3 (`\label{sec:nondegcouple}`, lines
569–611) of Eleonora Svanberg's thesis *Theories with higher-order time derivatives and the
Ostrogradsky ghost* (`arXiv:2211.14319v1`). Single-variable second-order systems (Sections 4.1
and 4.2) are formalized in `Papers.arxiv-2211.14319.SecondOrderAnalysis`, and degenerate coupled
second-order systems (Section 4.4) are formalized in
`Papers.arxiv-2211.14319.DegenerateCoupledAnalysis`.

The module covers:
1. **Augmented Lagrangian & canonical momenta** (Eqs. (575)–(581)): coupling $(\phi, q, \lambda)$
   to a regular coordinate $x$ via $L_{\mathrm{aug}} = L(\phi, q, \dot{q}; x, \dot{x}) +
   \lambda(\dot{\phi} - q)$, computing $(P_\phi, p, P_\lambda, p_x) = (\lambda,
   \partial_{\dot{q}} L, 0, \partial_{\dot{x}} L)$, and proving that the primary constraint pair
   $(\Lambda, \psi) = (P_\lambda, P_\phi - \lambda)$ has invertible Dirac bracket matrix
   $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ ($\det = 1$).
2. **Kinetic Hessian & local velocity inversion** (Eq. (587)): defining the $2 \times 2$ kinetic
   Hessian $\mathbf{K}$, proving symmetry and $\det \mathbf{K} = (\partial_{\dot{q}} p)
   (\partial_{\dot{x}} p_x) - (\partial_{\dot{x}} p)^2$, and inverting $(\dot{q}, \dot{x})(p, p_x,
   q, \phi, x)$ locally via the multi-DOF parametric inverse function theorem when $\det \mathbf{K}
   \neq 0$.
3. **Total Hamiltonian, Dirac consistency & Ostrogradsky instability** (`\label{eq:Hcouple}`,
   Eqs. (596)–(610)): proving the Legendre identity for $H_T = H_{\mathrm{can}} + P_\phi q +
   (\dot{\lambda} + \mu)\Lambda + (\dot{\phi} - q + \nu)\psi$, proving that consistency of
   $(\Lambda, \psi)$ uniquely fixes $(\mu, \nu)$ without constraining $P_\phi$, and proving
   unboundedness from below in $P_\phi$ whenever $q \neq 0$.

## Main declarations

- **Augmented Lagrangian, momenta & primary constraints**: `coupledAugLagrangian`,
  `coupledAugLagrangian_def`, `coupledAugLagrangian_apply`,
  `canonicalMomenta_coupledAugLagrangian`, `coupledLambdaConstraint`, `coupledPsiConstraint`,
  `coupledPrimaryConstraints`, `diracBracketMatrix_coupledPrimaryConstraints`,
  `det_diracBracketMatrix_coupledPrimaryConstraints`.
- **Kinetic Hessian & velocity inversion**: `coupledVelLagrangian`, `coupledKineticMatrix`,
  `coupledKineticMatrix_entries`, `isSymm_coupledKineticMatrix`, `det_coupledKineticMatrix_eq`,
  `exists_local_coupled_velocity_inverse`.
- **Hamiltonians, Dirac consistency & instability**: `coupledCanHamiltonian`,
  `coupledBaseHamiltonian`, `coupledTotalHamiltonian`, `coupledTotalHamiltonian_eq_legendre`,
  `coupledTotalHamiltonian_dirac_consistency`,
  `coupledTotalHamiltonian_not_bddBelow_on_constraintSurface`.

## Source correspondence

Corresponds to `text.tex`, Section 4.3 (`\label{sec:nondegcouple}`,
`\label{eq:Hcouple}`, lines 569–611):
- Eqs. (575)–(581): `coupledAugLagrangian`, `canonicalMomenta_coupledAugLagrangian`,
  `diracBracketMatrix_coupledPrimaryConstraints`.
- Eq. (587): `coupledKineticMatrix`, `isSymm_coupledKineticMatrix`,
  `det_coupledKineticMatrix_eq`, `exists_local_coupled_velocity_inverse`.
- Eqs. (596)–(610): `coupledTotalHamiltonian`, `coupledTotalHamiltonian_eq_legendre`,
  `coupledTotalHamiltonian_dirac_consistency`,
  `coupledTotalHamiltonian_not_bddBelow_on_constraintSurface`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Helpers -/

private lemma deriv_lin_coupled (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']; ring

private lemma diffAt_fst4 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd4 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

private lemma coordPosPartial_const4 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (Function.update w.1 i s, w.2) = F w) :
    coordPosPartial i F w = 0 := by
  rw [coordPosPartial_apply, funext h, deriv_const]

private lemma coordVelPartial_const4 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (w.1, Function.update w.2 i s) = F w) :
    coordVelPartial i F w = 0 := by
  rw [coordVelPartial_apply, funext h, deriv_const]

/-! ### Section 4.3: Non-Degenerate Coupling (`\label{sec:nondegcouple}`) -/

section NonDegenerateCoupling

/-- Coupled augmented first-order Lagrangian
$L_{\mathrm{aug}}(\phi, q, \lambda, x; \dot{\phi}, \dot{q}, \dot{\lambda}, \dot{x}) =
L(\phi, q, \dot{q}; x, \dot{x}) + \lambda(\dot{\phi} - q)$ on `(Fin 4 → ℝ) × (Fin 4 → ℝ)`,
with coordinates `(φ, q, λ, x)` and velocities `(φ̇, q̇, λ̇, ẋ)`. -/
noncomputable def coupledAugLagrangian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  L ![z.1 0, z.1 1, z.2 1] (z.1 3, z.2 3) + z.1 2 * (z.2 0 - z.1 1)

/-- Unfolding `coupledAugLagrangian`. -/
theorem coupledAugLagrangian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    coupledAugLagrangian L z =
      L ![z.1 0, z.1 1, z.2 1] (z.1 3, z.2 3) + z.1 2 * (z.2 0 - z.1 1) :=
  (rfl)

/-- Evaluation formula for `coupledAugLagrangian`. -/
@[simp]
theorem coupledAugLagrangian_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    coupledAugLagrangian L z =
      L ![z.1 0, z.1 1, z.2 1] (z.1 3, z.2 3) + z.1 2 * (z.2 0 - z.1 1) :=
  (rfl)

/-- Canonical momenta of `coupledAugLagrangian L` (Eqs. (579)–(581)): $P_\phi = \lambda$,
$p = \partial_{\dot{q}} L$, $P_\lambda = 0$, and $p_x = \partial_{\dot{x}} L$. -/
theorem canonicalMomenta_coupledAugLagrangian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    canonicalMomenta (coupledAugLagrangian L) z 0 = z.1 2 ∧
      canonicalMomenta (coupledAugLagrangian L) z 1 =
        scalarJetPartial (fun j ↦ L j (z.1 3, z.2 3)) ![z.1 0, z.1 1, z.2 1] 2 ∧
      canonicalMomenta (coupledAugLagrangian L) z 2 = 0 ∧
      canonicalMomenta (coupledAugLagrangian L) z 3 =
        deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, z.2 1] (z.1 3, v)) (z.2 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [canonicalMomenta_apply, coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ coupledAugLagrangian L (z.1, Function.update z.2 0 s)) =
        fun s ↦ z.1 2 * s +
          (L ![z.1 0, z.1 1, z.2 1] (z.1 3, z.2 3) - z.1 2 * z.1 1) := funext fun s ↦ by
      rw [coupledAugLagrangian_apply]
      have h1 : Function.update z.2 0 s 1 = z.2 1 := Function.update_of_ne (by decide) _ _
      have h3 : Function.update z.2 0 s 3 = z.2 3 := Function.update_of_ne (by decide) _ _
      change L ![z.1 0, z.1 1, Function.update z.2 0 s 1]
          (z.1 3, Function.update z.2 0 s 3) +
        z.1 2 * (Function.update z.2 0 s 0 - z.1 1) = _
      rw [h1, h3, Function.update_self]; ring
    rw [heq, deriv_lin_coupled]
  · rw [canonicalMomenta_apply, coordVelPartial_apply, scalarJetPartial_apply]
    have heq : (fun s : ℝ ↦ coupledAugLagrangian L (z.1, Function.update z.2 1 s)) =
        fun s ↦ L (Function.update ![z.1 0, z.1 1, z.2 1] 2 s) (z.1 3, z.2 3) +
          z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
      rw [coupledAugLagrangian_apply]
      have hvec : ![z.1 0, z.1 1, Function.update z.2 1 s 1] =
          Function.update ![z.1 0, z.1 1, z.2 1] 2 s := by
        ext i; fin_cases i <;> rfl
      have h0 : Function.update z.2 1 s 0 = z.2 0 := Function.update_of_ne (by decide) _ _
      have h3 : Function.update z.2 1 s 3 = z.2 3 := Function.update_of_ne (by decide) _ _
      change L ![z.1 0, z.1 1, Function.update z.2 1 s 1]
          (z.1 3, Function.update z.2 1 s 3) +
        z.1 2 * (Function.update z.2 1 s 0 - z.1 1) = _
      rw [hvec, h0, h3]
    rw [heq, deriv_add_const]; rfl
  · rw [canonicalMomenta_apply, coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ coupledAugLagrangian L (z.1, Function.update z.2 2 s)) =
        fun _ ↦ L ![z.1 0, z.1 1, z.2 1] (z.1 3, z.2 3) +
          z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
      rw [coupledAugLagrangian_apply]
      have h0 : Function.update z.2 2 s 0 = z.2 0 := Function.update_of_ne (by decide) _ _
      have h1 : Function.update z.2 2 s 1 = z.2 1 := Function.update_of_ne (by decide) _ _
      have h3 : Function.update z.2 2 s 3 = z.2 3 := Function.update_of_ne (by decide) _ _
      change L ![z.1 0, z.1 1, Function.update z.2 2 s 1]
          (z.1 3, Function.update z.2 2 s 3) +
        z.1 2 * (Function.update z.2 2 s 0 - z.1 1) = _
      rw [h0, h1, h3]
    rw [heq, deriv_const]
  · rw [canonicalMomenta_apply, coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ coupledAugLagrangian L (z.1, Function.update z.2 3 s)) =
        fun s ↦ L ![z.1 0, z.1 1, z.2 1] (z.1 3, s) +
          z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
      rw [coupledAugLagrangian_apply]
      have h0 : Function.update z.2 3 s 0 = z.2 0 := Function.update_of_ne (by decide) _ _
      have h1 : Function.update z.2 3 s 1 = z.2 1 := Function.update_of_ne (by decide) _ _
      change L ![z.1 0, z.1 1, Function.update z.2 3 s 1]
          (z.1 3, Function.update z.2 3 s 3) +
        z.1 2 * (Function.update z.2 3 s 0 - z.1 1) = _
      rw [h0, h1, Function.update_self]
    rw [heq, deriv_add_const]

/-- Primary constraint $\Lambda := P_\lambda \approx 0$ on 4-DOF coupled phase space
`(Fin 4 → ℝ) × (Fin 4 → ℝ)`. -/
def coupledLambdaConstraint (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := w.2 2

/-- Primary constraint $\psi := P_\phi - \lambda \approx 0$ on 4-DOF coupled phase space
`(Fin 4 → ℝ) × (Fin 4 → ℝ)`. -/
def coupledPsiConstraint (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := w.2 0 - w.1 2

/-- Primary constraint pair $(\Lambda, \psi)$ for the coupled second-order system. -/
def coupledPrimaryConstraints : Fin 2 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
  ![coupledLambdaConstraint, coupledPsiConstraint]

private lemma bracket_coupledLambda (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    phasePoissonBracket coupledLambdaConstraint G w = -coordPosPartial 2 G w := by
  rw [phasePoissonBracket_def, Fin.sum_univ_four]
  have hp : ∀ i : Fin 4, coordPosPartial i coupledLambdaConstraint w = 0 := fun i ↦
    coordPosPartial_coordVel i 2 w
  have hv0 : coordVelPartial 0 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv1 : coordVelPartial 1 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 1 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv2 : coordVelPartial 2 coupledLambdaConstraint w = 1 := by
    change coordVelPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 1
    rw [coordVelPartial_coordVel]; simp
  have hv3 : coordVelPartial 3 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 3 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  rw [hp 0, hp 1, hp 2, hp 3, hv0, hv1, hv2, hv3]
  ring

private lemma bracket_coupledPsi (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    phasePoissonBracket coupledPsiConstraint G w =
      -coordPosPartial 0 G w - coordVelPartial 2 G w := by
  have hd : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w :=
    diffAt_snd4 w 0
  have hd' : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 2) w :=
    diffAt_fst4 w 2
  have hsub : coupledPsiConstraint = fun w' ↦ w'.2 0 - w'.1 2 := rfl
  rw [hsub, phasePoissonBracket_sub_left hd hd', phasePoissonBracket_def, phasePoissonBracket_def,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp

/-- The Dirac bracket matrix of the coupled primary constraints $(\Lambda, \psi)$ is
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ everywhere on phase space. -/
theorem diracBracketMatrix_coupledPrimaryConstraints (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    diracBracketMatrix coupledPrimaryConstraints w = !![0, 1; -1, 0] := by
  ext r s; fin_cases r <;> fin_cases s
  · simp [diracBracketMatrix_apply, coupledPrimaryConstraints]
  · change phasePoissonBracket coupledLambdaConstraint coupledPsiConstraint w = 1
    rw [bracket_coupledLambda]
    change -coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd4 w 0) (diffAt_fst4 w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  · change phasePoissonBracket coupledPsiConstraint coupledLambdaConstraint w = -1
    rw [bracket_coupledPsi]
    change -coordPosPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w -
      coordVelPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = -1
    rw [coordPosPartial_coordVel, coordVelPartial_coordVel]
    norm_num
  · simp [diracBracketMatrix_apply, coupledPrimaryConstraints]

/-- The Dirac bracket matrix of $(\Lambda, \psi)$ on coupled phase space has determinant
$1 \neq 0$ everywhere. -/
theorem det_diracBracketMatrix_coupledPrimaryConstraints (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    (diracBracketMatrix coupledPrimaryConstraints w).det = 1 := by
  rw [diracBracketMatrix_coupledPrimaryConstraints, Matrix.det_fin_two]
  norm_num

/-- Auxiliary 2-DOF velocity Lagrangian $z = ((q, x), (v, u)) \mapsto L(\phi, q, v; x, u)$
used to form the $2 \times 2$ kinetic Hessian matrix $\mathbf{K}$ in Sections 4.3 and 4.4. -/
noncomputable def coupledVelLagrangian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (φ q x : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  L ![φ, q, z.2 0] (x, z.2 1)

/-- The $2 \times 2$ kinetic Hessian matrix $\mathbf{K}$ (Eqs. (622)–(649)) of
$L(\phi, q, \dot{q}; x, \dot{x})$ with respect to $(\dot{q}, \dot{x}) = (v, u)$. -/
noncomputable def coupledKineticMatrix (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (φ q v x u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kineticMatrix (coupledVelLagrangian L φ q x) (![q, x], ![v, u])

/-- Entrywise expansion of `coupledKineticMatrix L φ q v x u`. -/
theorem coupledKineticMatrix_entries (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (φ q v x u : ℝ) :
    coupledKineticMatrix L φ q v x u 0 0 =
        deriv (fun s ↦ deriv (fun r ↦ L ![φ, q, r] (x, u)) s) v ∧
      coupledKineticMatrix L φ q v x u 0 1 =
        deriv (fun s ↦ deriv (fun r ↦ L ![φ, q, r] (x, s)) v) u ∧
      coupledKineticMatrix L φ q v x u 1 0 =
        deriv (fun s ↦ deriv (fun r ↦ L ![φ, q, s] (x, r)) u) v ∧
      coupledKineticMatrix L φ q v x u 1 1 =
        deriv (fun s ↦ deriv (fun r ↦ L ![φ, q, v] (x, r)) s) u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coupledKineticMatrix, kineticMatrix_apply, coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦
        coordVelPartial 0 (coupledVelLagrangian L φ q x) (![q, x], Function.update ![v, u] 0 s)) =
        fun s ↦ deriv (fun r ↦ L ![φ, q, r] (x, u)) s := funext fun s ↦ by
      rw [coordVelPartial_apply]
      have h1 : Function.update (![q, x], Function.update ![v, u] 0 s).2 0 =
          fun r ↦ ![r, u] := funext fun r ↦ by
        ext i; fin_cases i <;> simp [Function.update_of_ne]
      have heq : (fun r : ℝ ↦ coupledVelLagrangian L φ q x
          (![q, x], Function.update (![q, x], Function.update ![v, u] 0 s).2 0 r)) =
          fun r ↦ L ![φ, q, r] (x, u) := funext fun r ↦ by
        simp [coupledVelLagrangian, Function.update_of_ne]
      rw [heq]; simp
    rw [hfun]; simp
  · rw [coupledKineticMatrix, kineticMatrix_apply, coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦
        coordVelPartial 0 (coupledVelLagrangian L φ q x) (![q, x], Function.update ![v, u] 1 s)) =
        fun s ↦ deriv (fun r ↦ L ![φ, q, r] (x, s)) v := funext fun s ↦ by
      rw [coordVelPartial_apply]
      have heq : (fun r : ℝ ↦ coupledVelLagrangian L φ q x
          (![q, x], Function.update (![q, x], Function.update ![v, u] 1 s).2 0 r)) =
          fun r ↦ L ![φ, q, r] (x, s) := funext fun r ↦ by
        simp [coupledVelLagrangian, Function.update_of_ne]
      rw [heq]; simp [Function.update_of_ne]
    rw [hfun]; simp
  · rw [coupledKineticMatrix, kineticMatrix_apply, coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦
        coordVelPartial 1 (coupledVelLagrangian L φ q x) (![q, x], Function.update ![v, u] 0 s)) =
        fun s ↦ deriv (fun r ↦ L ![φ, q, s] (x, r)) u := funext fun s ↦ by
      rw [coordVelPartial_apply]
      have heq : (fun r : ℝ ↦ coupledVelLagrangian L φ q x
          (![q, x], Function.update (![q, x], Function.update ![v, u] 0 s).2 1 r)) =
          fun r ↦ L ![φ, q, s] (x, r) := funext fun r ↦ by
        simp [coupledVelLagrangian, Function.update_of_ne]
      rw [heq]; simp [Function.update_of_ne]
    rw [hfun]; simp
  · rw [coupledKineticMatrix, kineticMatrix_apply, coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦
        coordVelPartial 1 (coupledVelLagrangian L φ q x) (![q, x], Function.update ![v, u] 1 s)) =
        fun s ↦ deriv (fun r ↦ L ![φ, q, v] (x, r)) s := funext fun s ↦ by
      rw [coordVelPartial_apply]
      have heq : (fun r : ℝ ↦ coupledVelLagrangian L φ q x
          (![q, x], Function.update (![q, x], Function.update ![v, u] 1 s).2 1 r)) =
          fun r ↦ L ![φ, q, v] (x, r) := funext fun r ↦ by
        simp [coupledVelLagrangian, Function.update_of_ne]
      rw [heq]; simp
    rw [hfun]; simp

/-- Symmetry of the $2 \times 2$ coupled kinetic matrix $\mathbf{K}$ (line 650) for $C^2$
Lagrangians. -/
theorem isSymm_coupledKineticMatrix {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hL : ContDiffAt ℝ 2 (coupledVelLagrangian L φ q x) (![q, x], ![v, u])) :
    (coupledKineticMatrix L φ q v x u).IsSymm :=
  isSymm_kineticMatrix hL

/-- Explicit determinant formula $\det \mathbf{K} = (\partial_{\dot{q}} p)(\partial_{\dot{x}} p_x) -
(\partial_{\dot{x}} p)^2$ (Eq. (653)) for $C^2$ coupled Lagrangians. -/
theorem det_coupledKineticMatrix_eq {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hL : ContDiffAt ℝ 2 (coupledVelLagrangian L φ q x) (![q, x], ![v, u])) :
    (coupledKineticMatrix L φ q v x u).det =
      coupledKineticMatrix L φ q v x u 0 0 * coupledKineticMatrix L φ q v x u 1 1 -
        (coupledKineticMatrix L φ q v x u 0 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  have hsym : coupledKineticMatrix L φ q v x u 1 0 = coupledKineticMatrix L φ q v x u 0 1 :=
    congrFun (congrFun (isSymm_coupledKineticMatrix hL).eq 0) 1
  rw [hsym]; ring

/-- Local velocity inversion for the non-degenerate coupled system (`\label{sec:nondegcouple}`,
Eq. (587)): when $L \in C^{r+1}$ ($1 \le r$) and $\det \mathbf{K}(\phi_0, q_0, v_0, x_0, u_0)
\neq 0$, the momentum map $(\dot{q}, \dot{x}) \mapsto (p, p_x)$ admits a local $C^r$ inverse
`vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)` on an open neighborhood $W$ of
$((\phi_0, q_0, x_0), (p_0, p_{x,0}))$. -/
theorem exists_local_coupled_velocity_inverse {r : ℕ} (hr : 1 ≤ r)
    {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ₀ q₀ v₀ x₀ u₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1)
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![φ₀, q₀, x₀], ![v₀, u₀]))
    (hdet : (coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀).det ≠ 0) :
    ∃ (W : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ)))
      (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen W ∧
      (![φ₀, q₀, x₀], ![
        deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
        deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀]) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry vel) W ∧
      (∀ z ∈ W,
        deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, v] (z.1 2, vel z.1 z.2 1)) (vel z.1 z.2 0) = z.2 0 ∧
        deriv (fun u : ℝ ↦ L ![z.1 0, z.1 1, vel z.1 z.2 0] (z.1 2, u)) (vel z.1 z.2 1) = z.2 1) ∧
      vel ![φ₀, q₀, x₀] ![
        deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
        deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀] = ![v₀, u₀] := by
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  let L_aux : (Fin 3 → (Fin 2 → ℝ)) → ℝ := fun j ↦ L ![j 0 0, j 0 1, j 2 0] (j 1 0, j 2 1)
  let Q₀ : Fin 2 → (Fin 2 → ℝ) := ![![φ₀, q₀], ![x₀, 0] ]
  let v_vec : Fin 2 → ℝ := ![v₀, u₀]
  let unpack : (Fin 3 → (Fin 2 → ℝ)) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun j ↦ (![j 0 0, j 0 1, j 1 0], j 2)
  have hunpack_cd : ContDiff ℝ ⊤ unpack := by
    refine ContDiff.prodMk ?_ (contDiff_apply ℝ (fun _ : Fin 3 ↦ (Fin 2 → ℝ)) 2)
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ (Fin 2 → ℝ)) 0)
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ (Fin 2 → ℝ)) 0)
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ (Fin 2 → ℝ)) 1)
  have hpt : unpack (Fin.snoc Q₀ v_vec) = (![φ₀, q₀, x₀], ![v₀, u₀]) := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  have hL_pt : ContDiffAt ℝ (r + 1) F (unpack (Fin.snoc Q₀ v_vec)) := by rwa [hpt]
  have hL_aux : ContDiffAt ℝ (r + 1) L_aux (Fin.snoc Q₀ v_vec) :=
    hL_pt.comp (Fin.snoc Q₀ v_vec) (hunpack_cd.of_le le_top).contDiffAt
  have hF_ev : ∀ᶠ p in 𝓝 (![φ₀, q₀, x₀], ![v₀, u₀]), ContDiffAt ℝ (r + 1) F p :=
    hL.eventually (by simp)
  have hjet_ev : ∀ (y : Fin 3 → ℝ) (w : Fin 2 → ℝ), DifferentiableAt ℝ F (y, w) →
      ∀ i : Fin 2,
        jetSlotDeriv L_aux (Fin.snoc ![![y 0, y 1], ![y 2, 0] ] w) (Fin.last 2) (Pi.single i 1) =
          if i = 0 then deriv (fun v : ℝ ↦ L ![y 0, y 1, v] (y 2, w 1)) (w 0)
          else deriv (fun u : ℝ ↦ L ![y 0, y 1, w 0] (y 2, u)) (w 1) := by
    intro y w hF_yw i
    let Qy : Fin 2 → (Fin 2 → ℝ) := ![![y 0, y 1], ![y 2, 0] ]
    let j₀ : Fin 3 → (Fin 2 → ℝ) := Fin.snoc Qy w
    change jetSlotDeriv L_aux j₀ (Fin.last 2) (Pi.single i 1) = _
    have hslice : DifferentiableAt ℝ (fun w' : Fin 2 → ℝ ↦
        L_aux (Function.update j₀ (Fin.last 2) w')) w := by
      have heq_f : (fun w' : Fin 2 → ℝ ↦
          L_aux (Function.update j₀ (Fin.last 2) w')) =
          fun w' ↦ F (y, w') := funext fun w' ↦ by
        have h2 : (Fin.last 2 : Fin 3) = 2 := rfl
        change L ![Function.update j₀ (Fin.last 2) w' 0 0,
            Function.update j₀ (Fin.last 2) w' 0 1,
            Function.update j₀ (Fin.last 2) w' 2 0]
          (Function.update j₀ (Fin.last 2) w' 1 0,
            Function.update j₀ (Fin.last 2) w' 2 1) = _
        rw [h2, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
        rfl
      rw [heq_f]
      exact hF_yw.comp w ((differentiableAt_const y).prodMk differentiableAt_id)
    have hj_last : j₀ (Fin.last 2) = w := rfl
    rw [jetSlotDeriv_apply, hj_last]
    have hFw : HasFDerivAt (fun w' : Fin 2 → ℝ ↦
        L_aux (Function.update j₀ (Fin.last 2) w'))
        (fderiv ℝ (fun w' ↦ L_aux (Function.update j₀ (Fin.last 2) w')) w)
        (Function.update w i (w i)) := by
      rw [Function.update_eq_self]; exact hslice.hasFDerivAt
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update w i s) (Pi.single i 1) (w i) := by
      convert (hasFDerivAt_update w (i := i) (w i)).hasDerivAt using 1
      ext r; by_cases hri : r = i <;> simp [hri]
    have hdir := (hFw.comp_hasDerivAt (w i) hupd).deriv.symm
    rw [hdir]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
    · have hfun : ((fun w' : Fin 2 → ℝ ↦
          L_aux (Function.update j₀ (Fin.last 2) w')) ∘ Function.update w 0) =
          fun v : ℝ ↦ L ![y 0, y 1, v] (y 2, w 1) := funext fun v ↦ by
        have h2 : (Fin.last 2 : Fin 3) = 2 := rfl
        change L ![Function.update j₀ (Fin.last 2) (Function.update w 0 v) 0 0,
            Function.update j₀ (Fin.last 2) (Function.update w 0 v) 0 1,
            Function.update j₀ (Fin.last 2) (Function.update w 0 v) 2 0]
          (Function.update j₀ (Fin.last 2) (Function.update w 0 v) 1 0,
            Function.update j₀ (Fin.last 2) (Function.update w 0 v) 2 1) = _
        rw [h2, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
        simp [j₀, Qy, Function.update_of_ne]
      rw [hfun]
    · have hfun : ((fun w' : Fin 2 → ℝ ↦
          L_aux (Function.update j₀ (Fin.last 2) w')) ∘ Function.update w 1) =
          fun u : ℝ ↦ L ![y 0, y 1, w 0] (y 2, u) := funext fun u ↦ by
        have h2 : (Fin.last 2 : Fin 3) = 2 := rfl
        change L ![Function.update j₀ (Fin.last 2) (Function.update w 1 u) 0 0,
            Function.update j₀ (Fin.last 2) (Function.update w 1 u) 0 1,
            Function.update j₀ (Fin.last 2) (Function.update w 1 u) 2 0]
          (Function.update j₀ (Fin.last 2) (Function.update w 1 u) 1 0,
            Function.update j₀ (Fin.last 2) (Function.update w 1 u) 2 1) = _
        rw [h2, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
        simp [j₀, Qy, Function.update_of_ne]
      rw [hfun]
  have hhess : highestJetHessianMatrix L_aux Q₀ v_vec = coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀ := by
    obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ₀ q₀ v₀ x₀ u₀
    have hcont : ContinuousAt (fun w : Fin 2 → ℝ ↦ ((![φ₀, q₀, x₀] : Fin 3 → ℝ), w)) v_vec :=
      continuousAt_const.prodMk continuousAt_id
    have hev_w : ∀ᶠ w in 𝓝 v_vec, DifferentiableAt ℝ F (![φ₀, q₀, x₀], w) := by
      filter_upwards [hcont.preimage_mem_nhds hF_ev] with w hw
      have hcw : ContDiffAt ℝ (r + 1) F (![φ₀, q₀, x₀], w) := hw
      exact hcw.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
    ext i j
    have hev_s : (fun s : ℝ ↦
        jetSlotDeriv L_aux (Fin.snoc Q₀ (Function.update v_vec j s)) (Fin.last 2)
          (Pi.single i 1)) =ᶠ[𝓝 (v_vec j)]
        fun s : ℝ ↦
          if i = 0 then deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, Function.update v_vec j s 1))
            (Function.update v_vec j s 0)
          else deriv (fun u : ℝ ↦ L ![φ₀, q₀, Function.update v_vec j s 0] (x₀, u))
            (Function.update v_vec j s 1) := by
      have hupd_at : ContinuousAt (fun s : ℝ ↦ Function.update v_vec j s) (v_vec j) := by
        rw [continuousAt_pi]; intro k; by_cases hkj : k = j
        · subst hkj; simpa using continuousAt_id' (v_vec k)
        · simp [hkj, continuousAt_const]
      have hupd_tend : Tendsto (fun s : ℝ ↦ Function.update v_vec j s) (𝓝 (v_vec j)) (𝓝 v_vec) := by
        simpa [Function.update_eq_self] using hupd_at.tendsto
      filter_upwards [hupd_tend hev_w] with s hs
      exact hjet_ev ![φ₀, q₀, x₀] (Function.update v_vec j s) hs i
    rw [highestJetHessianMatrix_apply, Filter.EventuallyEq.deriv_eq hev_s]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hk00]; simp [v_vec, Function.update_of_ne]
    · rw [hk01]; simp [v_vec, Function.update_of_ne]
    · rw [hk10]; simp [v_vec, Function.update_of_ne]
    · rw [hk11]; simp [v_vec, Function.update_of_ne]
  have hdet' : (highestJetHessianMatrix L_aux Q₀ v_vec).det ≠ 0 := by rwa [hhess]
  obtain ⟨W_d, A_d, hWd_open, hp₀_Wd, hAd_cd, hAd_inv, hAd_base⟩ :=
    exists_local_ostrogradskyInverse_of_det_ne_zero (m := 1) (d := 2) hr hL_aux hdet'
  let liftDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ) :=
    fun p ↦ p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let lift : (Fin 3 → ℝ) × (Fin 2 → ℝ) →
      (Fin 2 → (Fin 2 → ℝ)) × StrongDual ℝ (Fin 2 → ℝ) :=
    fun z ↦ (![![z.1 0, z.1 1], ![z.1 2, 0] ], liftDual z.2)
  have hlift_cd : ContDiff ℝ ⊤ lift := by
    refine ContDiff.prodMk ?_ ?_
    · rw [contDiff_pi]; intro i; fin_cases i
      · rw [contDiff_pi]; intro j; fin_cases j
        · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_fst
        · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_fst
      · rw [contDiff_pi]; intro j; fin_cases j
        · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_fst
        · exact contDiff_const
    · exact (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).smul
        contDiff_const).add
        (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd).smul contDiff_const)
  let W₀ : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ)) := lift ⁻¹' W_d
  let vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun y p ↦ A_d ![![y 0, y 1], ![y 2, 0] ] (liftDual p)
  have hW₀_open : IsOpen W₀ := hWd_open.preimage hlift_cd.continuous
  have hvel_cd₀ : ContDiffOn ℝ r (Function.uncurry vel) W₀ :=
    hAd_cd.comp (hlift_cd.of_le le_top).contDiffOn (mapsTo_preimage lift W_d)
  let p₀ : Fin 2 → ℝ := ![
    deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
    deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀]
  have hF_diff₀ : DifferentiableAt ℝ F (![φ₀, q₀, x₀], v_vec) :=
    hL.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
  have hp₀_dual : liftDual p₀ = jetSlotDeriv L_aux (Fin.snoc Q₀ v_vec) (Fin.last 2) := by
    ext w
    have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    have hQ : ![![![φ₀, q₀, x₀] 0, ![φ₀, q₀, x₀] 1], ![![φ₀, q₀, x₀] 2, 0] ] = Q₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    conv_rhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hQ]
    rw [hjet_ev ![φ₀, q₀, x₀] v_vec hF_diff₀ 0, hjet_ev ![φ₀, q₀, x₀] v_vec hF_diff₀ 1]
    simp [liftDual, p₀, v_vec]; ring
  have hlift_z₀ : lift (![φ₀, q₀, x₀], p₀) =
      (Q₀, jetSlotDeriv L_aux (Fin.snoc Q₀ v_vec) (Fin.last 2)) := by
    refine Prod.ext ?_ hp₀_dual
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz₀_W₀ : (![φ₀, q₀, x₀], p₀) ∈ W₀ := by
    change lift (![φ₀, q₀, x₀], p₀) ∈ W_d
    rw [hlift_z₀]; exact hp₀_Wd
  have hvel_z₀ : vel ![φ₀, q₀, x₀] p₀ = ![v₀, u₀] := by
    change A_d ![![φ₀, q₀], ![x₀, 0] ] (liftDual p₀) = v_vec
    have hQ : ![![φ₀, q₀], ![x₀, 0] ] = Q₀ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hQ, hp₀_dual]; exact hAd_base
  obtain ⟨U_F, hU_sub, hU_open, hp₀_U⟩ := mem_nhds_iff.mp hF_ev
  let chartMap : (Fin 3 → ℝ) × (Fin 2 → ℝ) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun z ↦ (z.1, vel z.1 z.2)
  have hchart_cont : ContinuousOn chartMap W₀ :=
    continuousOn_fst.prodMk hvel_cd₀.continuousOn
  let W : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ)) := W₀ ∩ chartMap ⁻¹' U_F
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    have hcont : ContinuousAt chartMap z :=
      (hchart_cont z hz.1).continuousAt (hW₀_open.mem_nhds hz.1)
    exact Filter.inter_mem (hW₀_open.mem_nhds hz.1)
      (hcont.preimage_mem_nhds (hU_open.mem_nhds hz.2))
  refine ⟨W, vel, hW_open, ⟨hz₀_W₀, ?_⟩, hvel_cd₀.mono inter_subset_left, fun z hz ↦ ?_, hvel_z₀⟩
  · change (![φ₀, q₀, x₀], vel ![φ₀, q₀, x₀] p₀) ∈ U_F
    rw [hvel_z₀]; exact hp₀_U
  · have hcz : ContDiffAt ℝ (r + 1) F (z.1, vel z.1 z.2) := hU_sub hz.2
    have hFz : DifferentiableAt ℝ F (z.1, vel z.1 z.2) :=
      hcz.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
    have hinv_z := hAd_inv (lift z) hz.1
    have h0 := congrArg (fun ℓ : StrongDual ℝ (Fin 2 → ℝ) ↦ ℓ (Pi.single 0 1)) hinv_z
    have h1 := congrArg (fun ℓ : StrongDual ℝ (Fin 2 → ℝ) ↦ ℓ (Pi.single 1 1)) hinv_z
    change jetSlotDeriv L_aux (Fin.snoc ![![z.1 0, z.1 1], ![z.1 2, 0] ] (vel z.1 z.2))
      (Fin.last 2) (Pi.single 0 1) = liftDual z.2 (Pi.single 0 1) at h0
    change jetSlotDeriv L_aux (Fin.snoc ![![z.1 0, z.1 1], ![z.1 2, 0] ] (vel z.1 z.2))
      (Fin.last 2) (Pi.single 1 1) = liftDual z.2 (Pi.single 1 1) at h1
    rw [hjet_ev z.1 (vel z.1 z.2) hFz 0] at h0
    rw [hjet_ev z.1 (vel z.1 z.2) hFz 1] at h1
    simp only [↓reduceIte, liftDual, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one,
      mul_zero, add_zero] at h0
    simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, liftDual, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
      zero_add] at h1
    exact ⟨h0, h1⟩

private lemma fderiv_coupledL_apply {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {y : Fin 3 → ℝ} {v : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)) (y, v))
    (dy : Fin 3 → ℝ) (dv : Fin 2 → ℝ) :
    fderiv ℝ (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (y, v) (dy, dv) =
      deriv (fun φ' : ℝ ↦ L ![φ', y 1, v 0] (y 2, v 1)) (y 0) * dy 0 +
      deriv (fun q' : ℝ ↦ L ![y 0, q', v 0] (y 2, v 1)) (y 1) * dy 1 +
      deriv (fun x' : ℝ ↦ L ![y 0, y 1, v 0] (x', v 1)) (y 2) * dy 2 +
      deriv (fun v' : ℝ ↦ L ![y 0, y 1, v'] (y 2, v 1)) (v 0) * dv 0 +
      deriv (fun u' : ℝ ↦ L ![y 0, y 1, v 0] (y 2, u')) (v 1) * dv 1 := by
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  have hvec : (dy, dv) =
      dy 0 • (Pi.single 0 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dy 1 • (Pi.single 1 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dy 2 • (Pi.single 2 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dv 0 • ((0 : Fin 3 → ℝ), Pi.single 0 (1 : ℝ)) +
      dv 1 • ((0 : Fin 3 → ℝ), Pi.single 1 (1 : ℝ)) := by
    ext i
    · change dy i = _; fin_cases i <;> simp
    · change dv i = _; fin_cases i <;> simp
  have hFy : HasFDerivAt F (fderiv ℝ F (y, v)) (y, v) := hF.hasFDerivAt
  have hd_y : ∀ k : Fin 3, fderiv ℝ F (y, v) (Pi.single k 1, 0) =
      deriv (fun s : ℝ ↦ F (Function.update y k s, v)) (y k) := fun k ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ (Function.update y k s, v)) (Pi.single k 1, 0) (y k) := by
      simpa using (hasDerivAt_update y k (y k)).prodMk (hasDerivAt_const (y k) v)
    have hFy' : HasFDerivAt F (fderiv ℝ F (y, v)) (Function.update y k (y k), v) := by
      rwa [Function.update_eq_self]
    exact (hFy'.comp_hasDerivAt (y k) hupd).deriv.symm
  have hd_v : ∀ k : Fin 2, fderiv ℝ F (y, v) (0, Pi.single k 1) =
      deriv (fun s : ℝ ↦ F (y, Function.update v k s)) (v k) := fun k ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ (y, Function.update v k s)) (0, Pi.single k 1) (v k) := by
      simpa using (hasDerivAt_const (v k) y).prodMk (hasDerivAt_update v k (v k))
    have hFy' : HasFDerivAt F (fderiv ℝ F (y, v)) (y, Function.update v k (v k)) := by
      rwa [Function.update_eq_self]
    exact (hFy'.comp_hasDerivAt (v k) hupd).deriv.symm
  change fderiv ℝ F (y, v) (dy, dv) = _
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, hd_y 0, hd_y 1, hd_y 2, hd_v 0, hd_v 1]
  have hy0 : (fun s : ℝ ↦ F (Function.update y 0 s, v)) =
      fun φ' : ℝ ↦ L ![φ', y 1, v 0] (y 2, v 1) := funext fun φ' ↦ by
    simp [F, Function.update_of_ne]
  have hy1 : (fun s : ℝ ↦ F (Function.update y 1 s, v)) =
      fun q' : ℝ ↦ L ![y 0, q', v 0] (y 2, v 1) := funext fun q' ↦ by
    simp [F, Function.update_of_ne]
  have hy2 : (fun s : ℝ ↦ F (Function.update y 2 s, v)) =
      fun x' : ℝ ↦ L ![y 0, y 1, v 0] (x', v 1) := funext fun x' ↦ by
    simp [F, Function.update_of_ne]
  have hv0 : (fun s : ℝ ↦ F (y, Function.update v 0 s)) =
      fun v' : ℝ ↦ L ![y 0, y 1, v'] (y 2, v 1) := funext fun v' ↦ by
    simp [F, Function.update_of_ne]
  have hv1 : (fun s : ℝ ↦ F (y, Function.update v 1 s)) =
      fun u' : ℝ ↦ L ![y 0, y 1, v 0] (y 2, u') := funext fun u' ↦ by
    simp [F, Function.update_of_ne]
  rw [hy0, hy1, hy2, hv0, hv1]; ring

/-- Canonical reduced Hamiltonian $H(\phi, q, x, p, p_x) = p\dot{q} + p_x \dot{x} -
L(\phi, q, \dot{q}; x, \dot{x})$ (Eq. (600)) for the coupled second-order system. -/
noncomputable def coupledCanHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  let v := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 0
  let u := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 1
  w.2 1 * v + w.2 3 * u - L ![w.1 0, w.1 1, v] (w.1 3, u)

/-- Base Hamiltonian $H_{\mathrm{base}} = H_{\mathrm{can}} + P_\phi q$ (Eq. (598)) on 4-DOF
coupled phase space. -/
noncomputable def coupledBaseHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  coupledCanHamiltonian L vel w + w.2 0 * w.1 1

/-- Total Hamiltonian $H_T = H_{\mathrm{can}} + P_\phi q + (\dot{\lambda} + \mu)\Lambda +
(\dot{\phi} - q + \nu)\psi$ (`\eqref{eq:Hcouple}`, Eqs. (597)–(598)). -/
noncomputable def coupledTotalHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (φDot lamDot μ ν : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  diracTotalHamiltonian (coupledBaseHamiltonian L vel)
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w']
    coupledPrimaryConstraints w

/-- Exact Legendre-to-total-Hamiltonian identity (`\eqref{eq:Hcouple}`, Eqs. (596)–(598)):
$P_\phi \dot{\phi} + p\dot{q} + p_x \dot{x} + P_\lambda \dot{\lambda} -
(L(\phi, q, \dot{q}; x, \dot{x}) + \lambda(\dot{\phi} - q)) + \mu\Lambda + \nu\psi = H_T$. -/
theorem coupledTotalHamiltonian_eq_legendre (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (φDot lamDot μ ν : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    let v := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 0
    let u := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 1
    w.2 0 * φDot w + w.2 1 * v + w.2 3 * u + w.2 2 * lamDot w -
      (L ![w.1 0, w.1 1, v] (w.1 3, u) + w.1 2 * (φDot w - w.1 1)) +
      μ w * coupledLambdaConstraint w + ν w * coupledPsiConstraint w =
      coupledTotalHamiltonian L vel φDot lamDot μ ν w := by
  simp only [coupledTotalHamiltonian, diracTotalHamiltonian_apply, coupledBaseHamiltonian,
    coupledCanHamiltonian, coupledPrimaryConstraints, coupledLambdaConstraint,
    coupledPsiConstraint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Dirac consistency of $(\Lambda, \psi)$ for `coupledTotalHamiltonian` (Eqs. (605)–(608)):
on the primary constraint surface inside the inversion chart $W$, $\{\Lambda, H_T\} = 0$ and
$\{\psi, H_T\} = 0$ uniquely fix $(\mu, \nu)$ without constraining $P_\phi$. -/
theorem coupledTotalHamiltonian_dirac_consistency {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {W : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ))}
    {φDot lamDot μ ν : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
    {w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hwC : w ∈ constraintSurface coupledPrimaryConstraints)
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1, w.1 3], ![w.2 1, w.2 3]) ∈ W)
    (hvel : ContDiffOn ℝ 1 (Function.uncurry vel) W)
    (hL : ContDiffAt ℝ 2
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![w.1 0, w.1 1, w.1 3], vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3]))
    (hinv : ∀ z ∈ W,
      deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, v] (z.1 2, vel z.1 z.2 1)) (vel z.1 z.2 0) = z.2 0 ∧
      deriv (fun u : ℝ ↦ L ![z.1 0, z.1 1, vel z.1 z.2 0] (z.1 2, u)) (vel z.1 z.2 1) = z.2 1)
    (hφDot : DifferentiableAt ℝ φDot w) (hlamDot : DifferentiableAt ℝ lamDot w)
    (hμ : DifferentiableAt ℝ μ w) (hν : DifferentiableAt ℝ ν w) :
    let v := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 0
    let u := vel ![w.1 0, w.1 1, w.1 3] ![w.2 1, w.2 3] 1
    (phasePoissonBracket coupledLambdaConstraint
        (coupledTotalHamiltonian L vel φDot lamDot μ ν) w = 0 ∧
      phasePoissonBracket coupledPsiConstraint
        (coupledTotalHamiltonian L vel φDot lamDot μ ν) w = 0) ↔
    (ν w = w.1 1 - φDot w ∧
      μ w = deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u)) (w.1 0) - lamDot w) := by
  intro v u
  let arg : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun w' ↦ (![w'.1 0, w'.1 1, w'.1 3], ![w'.2 1, w'.2 3])
  have harg_diff : DifferentiableAt ℝ arg w := by
    refine DifferentiableAt.prodMk ?_ ?_
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact diffAt_fst4 w 0
      · exact diffAt_fst4 w 1
      · exact diffAt_fst4 w 3
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact diffAt_snd4 w 1
      · exact diffAt_snd4 w 3
  have hvel_at : ContDiffAt ℝ 1 (Function.uncurry vel) (arg w) :=
    hvel.contDiffAt (hW.mem_nhds hwW)
  have hvel_diff :
      DifferentiableAt ℝ (fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3]) w :=
    (hvel_at.differentiableAt one_ne_zero).comp w harg_diff
  have hv_diff :
      DifferentiableAt ℝ (fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 0) w :=
    (differentiableAt_pi.mp hvel_diff) 0
  have hu_diff :
      DifferentiableAt ℝ (fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 1) w :=
    (differentiableAt_pi.mp hvel_diff) 1
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  let pack : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun w' ↦ (![w'.1 0, w'.1 1, w'.1 3], vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3])
  have hpack_diff : DifferentiableAt ℝ pack w := by
    refine DifferentiableAt.prodMk ?_ hvel_diff
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact diffAt_fst4 w 0
    · exact diffAt_fst4 w 1
    · exact diffAt_fst4 w 3
  have hF_diff : DifferentiableAt ℝ F (pack w) := hL.differentiableAt (by norm_num)
  let f1 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    fun w' ↦ w'.2 1 * vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 0
  let f2 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    fun w' ↦ w'.2 3 * vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 1
  let f12 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ f1 w' + f2 w'
  let f3 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ F (pack w')
  let fCan : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ f12 w' - f3 w'
  let f4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ w'.2 0 * w'.1 1
  have h1 : DifferentiableAt ℝ f1 w := (diffAt_snd4 w 1).mul hv_diff
  have h2 : DifferentiableAt ℝ f2 w := (diffAt_snd4 w 3).mul hu_diff
  have h3 : DifferentiableAt ℝ f3 w := hF_diff.comp w hpack_diff
  have h4 : DifferentiableAt ℝ f4 w := (diffAt_snd4 w 0).mul (diffAt_fst4 w 1)
  have hH_diff : DifferentiableAt ℝ (coupledBaseHamiltonian L vel) w := ((h1.add h2).sub h3).add h4
  have hpos2 : coordPosPartial 2 (coupledBaseHamiltonian L vel) w = 0 :=
    coordPosPartial_const4 2 _ w fun s ↦ by
      simp [coupledBaseHamiltonian, coupledCanHamiltonian, Function.update_of_ne]
  have hvel2 : coordVelPartial 2 (coupledBaseHamiltonian L vel) w = 0 :=
    coordVelPartial_const4 2 _ w fun s ↦ by
      simp [coupledBaseHamiltonian, coupledCanHamiltonian, Function.update_of_ne]
  obtain ⟨hinv0, hinv1⟩ := hinv (arg w) hwW
  have hpos0 : coordPosPartial 0 (coupledBaseHamiltonian L vel) w =
      -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u)) (w.1 0) := by
    have hF_pos0 : coordPosPartial 0 f3 w =
        deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u)) (w.1 0) +
          w.2 1 * coordPosPartial 0
            (fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 0) w +
          w.2 3 * coordPosPartial 0
            (fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 1) w := by
      let v_fn : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
        fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 0
      let u_fn : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
        fun w' ↦ vel ![w'.1 0, w'.1 1, w'.1 3] ![w'.2 1, w'.2 3] 1
      have hw_upd : (Function.update w.1 0 (w.1 0), w.2) = w :=
        Prod.ext (Function.update_eq_self 0 w.1) rfl
      have hcurve : HasDerivAt (fun s : ℝ ↦ (Function.update w.1 0 s, w.2))
          (Pi.single 0 (1 : ℝ), (0 : Fin 4 → ℝ)) (w.1 0) :=
        (hasDerivAt_update w.1 0 (w.1 0)).prodMk (hasDerivAt_const (w.1 0) w.2)
      have hv_at : HasFDerivAt v_fn (fderiv ℝ v_fn w) (Function.update w.1 0 (w.1 0), w.2) := by
        rw [hw_upd]; exact hv_diff.hasFDerivAt
      have hu_at : HasFDerivAt u_fn (fderiv ℝ u_fn w) (Function.update w.1 0 (w.1 0), w.2) := by
        rw [hw_upd]; exact hu_diff.hasFDerivAt
      have hdv : HasDerivAt (fun s : ℝ ↦ v_fn (Function.update w.1 0 s, w.2))
          (coordPosPartial 0 v_fn w) (w.1 0) := by
        rw [coordPosPartial_eq_fderiv hv_diff 0]; exact hv_at.comp_hasDerivAt (w.1 0) hcurve
      have hdu : HasDerivAt (fun s : ℝ ↦ u_fn (Function.update w.1 0 s, w.2))
          (coordPosPartial 0 u_fn w) (w.1 0) := by
        rw [coordPosPartial_eq_fderiv hu_diff 0]; exact hu_at.comp_hasDerivAt (w.1 0) hcurve
      have hslice : HasDerivAt (fun s : ℝ ↦ pack (Function.update w.1 0 s, w.2))
          (![1, 0, 0], ![coordPosPartial 0 v_fn w, coordPosPartial 0 u_fn w]) (w.1 0) := by
        refine HasDerivAt.prodMk ?_ ?_
        · rw [hasDerivAt_pi]; intro i; fin_cases i
          · simpa using hasDerivAt_id' (w.1 0)
          · simpa [Function.update_of_ne] using hasDerivAt_const (w.1 0) (w.1 1)
          · simpa [Function.update_of_ne] using hasDerivAt_const (w.1 0) (w.1 3)
        · rw [hasDerivAt_pi]; intro i; fin_cases i
          · exact hdv
          · exact hdu
      have hF' :
          HasFDerivAt F (fderiv ℝ F (pack w)) (pack (Function.update w.1 0 (w.1 0), w.2)) := by
        rw [hw_upd]; exact hF_diff.hasFDerivAt
      have hd := (hF'.comp_hasDerivAt (w.1 0) hslice).deriv
      change coordPosPartial 0 f3 w = _
      rw [coordPosPartial_apply]
      change deriv (F ∘ fun s ↦ pack (Function.update w.1 0 s, w.2)) (w.1 0) = _
      rw [hd, fderiv_coupledL_apply hF_diff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hp0_eq : deriv (fun v' ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u)) v = w.2 1 := hinv0
      have hp1_eq : deriv (fun u' ↦ L ![w.1 0, w.1 1, v] (w.1 3, u')) u = w.2 3 := hinv1
      change deriv (fun φ' ↦ L ![φ', w.1 1, v] (w.1 3, u)) (w.1 0) * 1 +
          deriv (fun q' ↦ L ![w.1 0, q', v] (w.1 3, u)) (w.1 1) * 0 +
          deriv (fun x' ↦ L ![w.1 0, w.1 1, v] (x', u)) (w.1 3) * 0 +
          deriv (fun v' ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u)) v * _ +
          deriv (fun u' ↦ L ![w.1 0, w.1 1, v] (w.1 3, u')) u * _ = _
      rw [hp0_eq, hp1_eq]; ring
    change coordPosPartial 0 (fun w' ↦ fCan w' + f4 w') w = _
    rw [coordPosPartial_add 0 (F := fCan) (G := f4) ((h1.add h2).sub h3) h4]
    change coordPosPartial 0 (fun w' ↦ f12 w' - f3 w') w + coordPosPartial 0 f4 w = _
    rw [coordPosPartial_sub 0 (F := f12) (G := f3) (h1.add h2) h3]
    change coordPosPartial 0 (fun w' ↦ f1 w' + f2 w') w - coordPosPartial 0 f3 w +
      coordPosPartial 0 f4 w = _
    rw [coordPosPartial_add 0 (F := f1) (G := f2) h1 h2]
    dsimp only [f1, f2, f4]
    rw [coordPosPartial_mul 0 (diffAt_snd4 w 1) hv_diff,
      coordPosPartial_mul 0 (diffAt_snd4 w 3) hu_diff,
      coordPosPartial_mul 0 (diffAt_snd4 w 0) (diffAt_fst4 w 1),
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_coordVel,
      coordPosPartial_coordPos, hF_pos0]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    ring
  let mult : Fin 2 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w']
  have hmult_diff : ∀ s : Fin 2, DifferentiableAt ℝ (mult s) w := fun s ↦ by
    fin_cases s
    · exact hlamDot.add hμ
    · exact (hφDot.sub (diffAt_fst4 w 1)).add hν
  have hψ_diff : ∀ s : Fin 2, DifferentiableAt ℝ (coupledPrimaryConstraints s) w := fun s ↦ by
    fin_cases s
    · exact diffAt_snd4 w 2
    · exact (diffAt_snd4 w 0).sub (diffAt_fst4 w 2)
  have hbr0 : phasePoissonBracket (coupledPrimaryConstraints 0)
      (diracTotalHamiltonian (coupledBaseHamiltonian L vel) mult coupledPrimaryConstraints) w =
      φDot w - w.1 1 + ν w := by
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 0,
      Fin.sum_univ_two, diracBracketMatrix_coupledPrimaryConstraints]
    change phasePoissonBracket coupledLambdaConstraint (coupledBaseHamiltonian L vel) w +
      (!![0, 1; -1, 0] 0 0 * mult 0 w + !![0, 1; -1, 0] 0 1 * mult 1 w) = _
    rw [bracket_coupledLambda, hpos2]
    simp [mult, Matrix.of_apply]
  have hbr1 : phasePoissonBracket (coupledPrimaryConstraints 1)
      (diracTotalHamiltonian (coupledBaseHamiltonian L vel) mult coupledPrimaryConstraints) w =
      deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u)) (w.1 0) - lamDot w - μ w := by
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 1,
      Fin.sum_univ_two, diracBracketMatrix_coupledPrimaryConstraints]
    change phasePoissonBracket coupledPsiConstraint (coupledBaseHamiltonian L vel) w +
      (!![0, 1; -1, 0] 1 0 * mult 0 w + !![0, 1; -1, 0] 1 1 * mult 1 w) = _
    rw [bracket_coupledPsi, hpos0, hvel2]
    simp [mult, Matrix.of_apply]; ring
  change phasePoissonBracket (coupledPrimaryConstraints 0)
      (diracTotalHamiltonian (coupledBaseHamiltonian L vel) mult coupledPrimaryConstraints) w =
      0 ∧
    phasePoissonBracket (coupledPrimaryConstraints 1)
      (diracTotalHamiltonian (coupledBaseHamiltonian L vel) mult coupledPrimaryConstraints) w =
      0 ↔ _
  rw [hbr0, hbr1]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hν_eq, hμ_eq⟩; exact ⟨by linarith, by linarith⟩

/-- Ostrogradsky instability in the non-degenerate coupled system (Section 4.3, line 610):
for any $((\phi, q, x), (p, p_x))$ with $q \neq 0$, varying $(P_\phi, \lambda)$ along the primary
constraint surface $\Lambda = \psi = 0$ drives `coupledTotalHamiltonian` below any $B \in
\mathbb{R}$. -/
theorem coupledTotalHamiltonian_not_bddBelow_on_constraintSurface
    (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (vel : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (φDot lamDot μ ν : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (φ q x p px : ℝ) (hq : q ≠ 0) (B : ℝ) :
    ∃ w : (Fin 4 → ℝ) × (Fin 4 → ℝ),
      w ∈ constraintSurface coupledPrimaryConstraints ∧
      w.1 0 = φ ∧ w.1 1 = q ∧ w.1 3 = x ∧ w.2 1 = p ∧ w.2 3 = px ∧
      coupledTotalHamiltonian L vel φDot lamDot μ ν w < B := by
  let v := vel ![φ, q, x] ![p, px] 0
  let u := vel ![φ, q, x] ![p, px] 1
  let H₀ := p * v + px * u - L ![φ, q, v] (x, u)
  let P_φ := (B - H₀ - 1) / q
  let w : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (![φ, q, P_φ, x], ![P_φ, p, 0, px])
  have hwC : w ∈ constraintSurface coupledPrimaryConstraints := by
    rw [mem_constraintSurface]; intro s; fin_cases s <;>
      simp [coupledPrimaryConstraints, coupledLambdaConstraint, coupledPsiConstraint, w]
  refine ⟨w, hwC, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hval : coupledTotalHamiltonian L vel φDot lamDot μ ν w = P_φ * q + H₀ := by
    simp only [coupledTotalHamiltonian, diracTotalHamiltonian_apply, coupledBaseHamiltonian,
      coupledCanHamiltonian, mem_constraintSurface.mp hwC, mul_zero, Finset.sum_const_zero,
      add_zero, w, H₀, v, u]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hval]
  have hmul : P_φ * q = B - H₀ - 1 := div_mul_cancel₀ _ hq
  linarith

end NonDegenerateCoupling

end Papers.arxiv_2211_14319
