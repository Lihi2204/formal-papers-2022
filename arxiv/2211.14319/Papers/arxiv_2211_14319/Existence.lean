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

public import PaperLib.Dynamics.Hamiltonian.HigherEulerLagrange
public import PaperLib.Dynamics.Hamiltonian.DegenerateLagrangian
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of the Ostrogradsky Ghost

Formalization under standard Lean axioms of Section 2 (`\label{sec:existence}`) of Eleonora
Svanberg's thesis *Theories with higher-order time derivatives and the Ostrogradsky ghost*
(`arXiv:2211.14319v1`).

Using the prototype second-order Lagrangian $L(\ddot{\phi}, \dot{\phi}, \phi) =
\frac{1}{2}\ddot{\phi}^2$, the module establishes the two manifestations of the Ostrogradsky
instability:
1. **Negative kinetic energy** (Section 2.1): introducing an auxiliary coordinate
   $\psi = \ddot{\phi}$ and integrating by parts yields an equivalent first-order system
   $\tilde{L}(\dot{\phi}, \phi, \dot{\psi}, \psi) = -\dot{\phi}\dot{\psi} - \frac{1}{2}\psi^2$
   whose orthogonal rotation separates into one positive-kinetic coordinate $\Phi$ and one
   negative-kinetic ghost coordinate $\Psi$, producing a conserved Hamiltonian
   $H = \frac{1}{2}P_\Phi^2 - \frac{1}{2}P_\Psi^2 + \frac{1}{4}(\Phi - \Psi)^2$ unbounded from
   below.
2. **Linear physical momenta** (Section 2.2): deriving the physical Ostrogradsky momentum
   $P_0 = \partial_{\dot{\phi}} L - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}} L$,
   proving its conservation under shift invariance, establishing the first-order
   Lagrange-multiplier equivalence for general second-order Lagrangians, and specializing to
   $L_\lambda = \frac{1}{2}\dot{q}^2 + \lambda(\dot{\phi} - q)$ to obtain the linear-in-$P_\phi$
   Hamiltonian $H = P_\phi q + \frac{1}{2}p^2$ unbounded from below.

## Main declarations

- **Prototype second-order Lagrangian**: `exampleLagrangian`, `exampleLagrangian_def`,
  `exampleLagrangian_jetProlongation`, `scalarJetPartial_exampleLagrangian_zero`,
  `scalarJetPartial_exampleLagrangian_one`, `scalarJetPartial_exampleLagrangian_two`,
  `exampleLagrangian_eulerLagrange_eq`, `exampleLagrangian_eulerLagrange_eq_zero_iff`.
- **Auxiliary-variable reduction & diagonalization**: `auxiliaryLagrangian`,
  `auxiliaryLagrangian_def`, `contDiff_auxiliaryLagrangian`,
  `exampleAction_eq_auxiliaryAction_add_boundary`, `auxiliaryLagrangian_eulerLagrange_zero_eq`,
  `auxiliaryLagrangian_eulerLagrange_one_eq`, `auxiliaryLagrangian_eulerLagrange_eq`,
  `auxiliaryLagrangian_eulerLagrange_iff`, `auxiliaryLagrangian_el_iff_exampleLagrangian_el`,
  `diagTransform`, `diagTransform_def`, `invDiagTransform`, `invDiagTransform_def`,
  `invDiagTransform_diagTransform`, `diagTransform_invDiagTransform`, `diagLagrangian`,
  `diagLagrangian_def`, `auxiliaryLagrangian_invDiagTransform`, `diagLagrangian_diagTransform`,
  `diagCanonicalMomenta_zero`, `diagCanonicalMomenta_one`, `diagCanonicalMomenta`,
  `diagHamiltonian`, `diagHamiltonian_def`, `diagHamiltonian_legendre_eq`,
  `diagHamiltonian_eq_legendre`, `diagLagrangian_eulerLagrange_eq`,
  `hasDerivAt_diagHamiltonian_along_el`, `diagHamiltonian_const_along_el`,
  `diagHamiltonian_not_bddBelow`.
- **Physical momenta & Lagrange-multiplier reduction**: `secondOrderPhysicalMomentum_eq`,
  `hasDerivAt_secondOrderPhysicalMomentum`, `deriv_secondOrderPhysicalMomentum`,
  `hasDerivAt_secondOrderPhysicalMomentum_eq_zero`, `packSecondOrderMultiplier`,
  `unpackSecondOrderMultiplier`, `lagrangeMultiplier3`, `lagrangeMultiplier3_def`,
  `canonicalMomenta_lagrangeMultiplier3`, `lagrangeMultiplier3_eulerLagrange_zero_eq`,
  `lagrangeMultiplier3_eulerLagrange_one_eq`, `lagrangeMultiplier3_eulerLagrange_two_eq`,
  `lagrangeMultiplier3_eulerLagrange_iff`, `secondOrder_lagrangeMultiplier_el_iff`,
  `exampleLagrangeMultiplierLagrangian`, `exampleLagrangeMultiplierLagrangian_def`,
  `exampleLagrangeMultiplierLagrangian_apply`, `exampleLagrangeMultiplierLagrangian_el_iff`,
  `exampleLagrangeMultiplier3`, `exampleLagrangeMultiplier3_def`,
  `exampleLagrangeMultiplier3_apply`, `exampleLagrangeMultiplier3_eulerLagrange_zero_eq`,
  `exampleLagrangeMultiplier3_eulerLagrange_one_eq`,
  `exampleLagrangeMultiplier3_eulerLagrange_two_eq`,
  `exampleLagrangeMultiplier3_eulerLagrange_iff`, `exampleLagrangeMultiplier3_canonicalMomenta`,
  `exampleLinearHamiltonian`, `exampleLinearHamiltonian_def`,
  `exampleLinearHamiltonian_legendre_eq`, `exampleLinearHamiltonian_not_bddBelow`.

## Source correspondence

Corresponds to `text.tex`, Section 2 (`\label{sec:existence}`,
lines 87–223):
- `\label{eq:example}`: `exampleLagrangian`, `exampleLagrangian_jetProlongation`.
- `\label{eq:ELexmp}`: `exampleLagrangian_eulerLagrange_eq`,
  `exampleLagrangian_eulerLagrange_eq_zero_iff`.
- Section 2.1 (Negative kinetic energy, Eqs. (114)–(150)): `auxiliaryLagrangian`,
  `exampleAction_eq_auxiliaryAction_add_boundary`, `auxiliaryLagrangian_eulerLagrange_eq`,
  `auxiliaryLagrangian_eulerLagrange_iff`, `diagTransform`, `invDiagTransform`,
  `diagLagrangian`, `auxiliaryLagrangian_invDiagTransform`, `diagCanonicalMomenta`,
  `diagHamiltonian`, `diagHamiltonian_legendre_eq`, `diagHamiltonian_const_along_el`,
  `diagHamiltonian_not_bddBelow`.
- Section 2.2 (`\label{sec:physicalmomenta}`, Linear physical momenta):
  - `\label{eq:physical momentum}`: `secondOrderPhysicalMomentum_eq`,
    `hasDerivAt_secondOrderPhysicalMomentum`, `hasDerivAt_secondOrderPhysicalMomentum_eq_zero`.
  - `\label{eq:star1}` and `\label{eq:star2}` (Eqs. (166)–(188)):
    `lagrangeMultiplier3_eulerLagrange_zero_eq`, `lagrangeMultiplier3_eulerLagrange_one_eq`,
    `lagrangeMultiplier3_eulerLagrange_two_eq`, `lagrangeMultiplier3_eulerLagrange_iff`,
    `secondOrder_lagrangeMultiplier_el_iff`, `canonicalMomenta_lagrangeMultiplier3`.
  - `\label{eq:Hamexp}` and Eqs. (201)–(220): `exampleLagrangeMultiplierLagrangian`,
    `exampleLagrangeMultiplierLagrangian_el_iff`, `exampleLagrangeMultiplier3`,
    `exampleLagrangeMultiplier3_eulerLagrange_iff`,
    `exampleLagrangeMultiplier3_canonicalMomenta`, `exampleLinearHamiltonian`,
    `exampleLinearHamiltonian_legendre_eq`, `exampleLinearHamiltonian_not_bddBelow`.

- Note on Section 2.1, Eq. (8b): the second subequation displays
  $\frac{\partial \tilde{L}}{\partial \psi} - \frac{\mathrm{d}}{\mathrm{d}t}
  \left(\frac{\partial \tilde{L}}{\partial \dot{\psi}}\right) = \psi - \ddot{\phi} = 0$
  for $\tilde{L} = -\dot{\phi}\dot{\psi} - \frac{1}{2}\psi^2$; the direct Euler--Lagrange
  expression has the opposite overall sign, $-\psi + \ddot{\phi} = \ddot{\phi} - \psi$, which
  is equivalent to $\psi - \ddot{\phi} = 0$ when equated to zero.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
open Dynamics

namespace Papers.arxiv_2211_14319

private lemma iteratedDeriv_two_eq (φ : ℝ → ℝ) :
    iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_linear (a b x : ℝ) :
    deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']
  ring

private lemma deriv_half_sq (x : ℝ) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x = x := by
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s) :=
    funext fun s ↦ by ring
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s))
      ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
  rw [heq, hd.deriv]
  ring

private lemma deriv_quarter_sub_sq (a b : ℝ) :
    deriv (fun s : ℝ ↦ -(1 / 4 : ℝ) * (s - b) ^ 2) a = -(1 / 2 : ℝ) * (a - b) := by
  have heq : (fun s : ℝ ↦ -(1 / 4 : ℝ) * (s - b) ^ 2) =
      fun s ↦ -(1 / 4 : ℝ) * ((s - b) * (s - b)) := funext fun s ↦ by ring
  have hlin : HasDerivAt (fun s : ℝ ↦ s - b) (1 - 0) a :=
    (hasDerivAt_id a).sub (hasDerivAt_const a b)
  have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 4 : ℝ) * ((s - b) * (s - b)))
      (-(1 / 4 : ℝ) * ((1 - 0) * (a - b) + (a - b) * (1 - 0))) a :=
    (hlin.mul hlin).const_mul (-(1 / 4 : ℝ))
  rw [heq, hd.deriv]
  ring

private lemma deriv_coord_eq {m : ℕ} {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (i : Fin m) :
    deriv (fun s ↦ q s i) t = deriv q t i :=
  (hasDerivAt_pi.mp hq.hasDerivAt i).deriv

private lemma contDiff_coord {m : ℕ} {n : WithTop ℕ∞} {q : ℝ → Fin m → ℝ}
    (hq : ContDiff ℝ n q) (i : Fin m) :
    ContDiff ℝ n (fun s ↦ q s i) :=
  (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp hq

/-! ### Prototype Second-Order Lagrangian -/

section PrototypeExample

/-- The prototype second-order Lagrangian
$L(\ddot{\phi}, \dot{\phi}, \phi) = \frac{1}{2}\ddot{\phi}^2$
on $2$-jets $j = (\phi, \dot{\phi}, \ddot{\phi}) \in \mathbb{R}^3$. -/
noncomputable def exampleLagrangian (j : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (j 2) ^ 2

/-- Unfolding `exampleLagrangian`. -/
theorem exampleLagrangian_def (j : Fin 3 → ℝ) :
    exampleLagrangian j = (1 / 2 : ℝ) * (j 2) ^ 2 :=
  (rfl)

/-- Evaluation of `exampleLagrangian` along a $2$-jet prolongation. -/
@[simp, grind =]
theorem exampleLagrangian_jetProlongation (φ : ℝ → ℝ) (t : ℝ) :
    exampleLagrangian (jetProlongation 2 φ t) = (1 / 2 : ℝ) * (iteratedDeriv 2 φ t) ^ 2 := by
  rw [exampleLagrangian_def, jetProlongation_apply]
  rfl

/-- The zeroth jet partial $\partial_\phi L$ of `exampleLagrangian` vanishes identically. -/
theorem scalarJetPartial_exampleLagrangian_zero (j : Fin 3 → ℝ) :
    scalarJetPartial exampleLagrangian j 0 = 0 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [scalarJetPartial_apply, exampleLagrangian_def, Function.update_of_ne h20, deriv_const]

/-- The first jet partial $\partial_{\dot{\phi}} L$ of `exampleLagrangian` vanishes identically. -/
theorem scalarJetPartial_exampleLagrangian_one (j : Fin 3 → ℝ) :
    scalarJetPartial exampleLagrangian j 1 = 0 := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [scalarJetPartial_apply, exampleLagrangian_def, Function.update_of_ne h21, deriv_const]

/-- The second jet partial $\partial_{\ddot{\phi}} L$ of `exampleLagrangian` equals $j_2$. -/
theorem scalarJetPartial_exampleLagrangian_two (j : Fin 3 → ℝ) :
    scalarJetPartial exampleLagrangian j 2 = j 2 := by
  simp only [scalarJetPartial_apply, exampleLagrangian_def, Function.update_self]
  exact deriv_half_sq (j 2)

/-- The second-order Euler--Lagrange expression of `exampleLagrangian` at $\phi \in C^4(\mathbb{R})$
equals the fourth time derivative $\phi^{(4)}(t)$. -/
theorem exampleLagrangian_eulerLagrange_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) (t : ℝ) :
    scalarHigherEulerLagrange exampleLagrangian φ t = iteratedDeriv 4 φ t := by
  rw [scalarHigherEulerLagrange_fin_three]
  simp only [scalarJetPartial_exampleLagrangian_zero, scalarJetPartial_exampleLagrangian_one,
    scalarJetPartial_exampleLagrangian_two, jetProlongation_apply]
  have h2_eq : (fun s : ℝ ↦ iteratedDeriv (2 : Fin 3).1 φ s) = iteratedDeriv 2 φ := rfl
  rw [deriv_const, sub_zero, zero_add, h2_eq, iteratedDeriv_two_eq]
  have hd2 : ∀ s : ℝ, HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ s) s := fun s ↦ by
    convert (hφ.differentiable_iteratedDeriv 2 (by norm_num) s).hasDerivAt using 1
    rw [iteratedDeriv_succ]
  have hd3 : HasDerivAt (iteratedDeriv 3 φ) (iteratedDeriv 4 φ t) t := by
    convert (hφ.differentiable_iteratedDeriv 3 (by norm_num) t).hasDerivAt using 1
    rw [iteratedDeriv_succ]
  rw [show deriv (iteratedDeriv 2 φ) = iteratedDeriv 3 φ from funext fun s ↦ (hd2 s).deriv,
    hd3.deriv]

/-- The Euler--Lagrange equation for `exampleLagrangian` holds at $t$ if and only if
$\phi^{(4)}(t) = 0$. -/
theorem exampleLagrangian_eulerLagrange_eq_zero_iff {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) (t : ℝ) :
    scalarHigherEulerLagrange exampleLagrangian φ t = 0 ↔ iteratedDeriv 4 φ t = 0 := by
  rw [exampleLagrangian_eulerLagrange_eq hφ t]

end PrototypeExample

/-! ### Auxiliary-Variable Reduction and Negative Kinetic Energy -/

section NegativeKineticEnergy

/-- The first-order auxiliary Lagrangian
$\tilde{L}(\dot{\phi}, \phi, \dot{\psi}, \psi) = -\dot{\phi}\dot{\psi} - \frac{1}{2}\psi^2$
on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`, where `z.1 = (φ, ψ)` and `z.2 = (φ̇, ψ̇)`. -/
noncomputable def auxiliaryLagrangian (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  -z.2 0 * z.2 1 - (1 / 2 : ℝ) * (z.1 1) ^ 2

/-- Unfolding `auxiliaryLagrangian`. -/
theorem auxiliaryLagrangian_def (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    auxiliaryLagrangian z = -z.2 0 * z.2 1 - (1 / 2 : ℝ) * (z.1 1) ^ 2 :=
  (rfl)

/-- Smoothness of `auxiliaryLagrangian`. -/
theorem contDiff_auxiliaryLagrangian : ContDiff ℝ ∞ auxiliaryLagrangian := by
  unfold auxiliaryLagrangian
  exact (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).neg.mul
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd)).sub
    (contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst).pow 2))

/-- Algebraic identity $\frac{1}{2}\ddot{\phi}^2 = \ddot{\phi}\psi - \frac{1}{2}\psi^2 +
\frac{1}{2}(\ddot{\phi} - \psi)^2$ underlying the auxiliary-variable substitution. -/
theorem exampleLagrangian_sub_auxiliary_sq (φ ψ : ℝ → ℝ) (t : ℝ) :
    exampleLagrangian (jetProlongation 2 φ t) =
      deriv (deriv φ) t * ψ t - (1 / 2 : ℝ) * (ψ t) ^ 2 +
        (1 / 2 : ℝ) * (deriv (deriv φ) t - ψ t) ^ 2 := by
  rw [exampleLagrangian_jetProlongation, iteratedDeriv_two_eq]
  ring

/-- Integration-by-parts action identity relating `higherLagrangianAction exampleLagrangian φ a b`
to the first-order action of `auxiliaryLagrangian` along $(\phi, \psi) = (\phi, \ddot{\phi})$
plus the boundary term $[\dot{\phi}\psi]_a^b$. -/
theorem exampleAction_eq_auxiliaryAction_add_boundary {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (a b : ℝ) :
    let ψ : ℝ → ℝ := deriv (deriv φ)
    higherLagrangianAction exampleLagrangian φ a b =
      (∫ t in a..b, auxiliaryLagrangian
        (fun i ↦ if i = 0 then φ t else ψ t, fun i ↦ if i = 0 then deriv φ t else deriv ψ t)) +
        (deriv φ b * ψ b - deriv φ a * ψ a) := by
  intro ψ
  have hφ1_cd : ContDiff ℝ 2 (deriv φ) := hφ.deriv' (n := 2)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ1_cd.deriv' (n := 1)
  have hd_prod : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ deriv φ s * ψ s) (ψ t * ψ t + deriv φ t * deriv ψ t) t := fun t _ ↦
    (hφ1_cd.differentiable (by norm_num) t).hasDerivAt.mul
      (hψ_cd.differentiable one_ne_zero t).hasDerivAt
  have hint_prod : IntervalIntegrable (fun t ↦ ψ t * ψ t + deriv φ t * deriv ψ t) volume a b :=
    Continuous.intervalIntegrable ((hψ_cd.continuous.mul hψ_cd.continuous).add
      (hφ1_cd.continuous.mul hψ_cd.continuous_deriv_one)) a b
  have haux_eq : (fun t ↦ auxiliaryLagrangian
      (fun i ↦ if i = 0 then φ t else ψ t, fun i ↦ if i = 0 then deriv φ t else deriv ψ t)) =
      fun t ↦ -deriv φ t * deriv ψ t - (1 / 2 : ℝ) * (ψ t) ^ 2 := by
    ext t; rw [auxiliaryLagrangian_def]; simp
  have hint_aux : IntervalIntegrable (fun t ↦ auxiliaryLagrangian
      (fun i ↦ if i = 0 then φ t else ψ t, fun i ↦ if i = 0 then deriv φ t else deriv ψ t))
      volume a b := by
    rw [haux_eq]
    exact Continuous.intervalIntegrable
      ((hφ1_cd.continuous.neg.mul hψ_cd.continuous_deriv_one).sub
        (continuous_const.mul (hψ_cd.continuous.pow 2))) a b
  have hintegrand : (fun t ↦ auxiliaryLagrangian
      (fun i ↦ if i = 0 then φ t else ψ t, fun i ↦ if i = 0 then deriv φ t else deriv ψ t) +
      (ψ t * ψ t + deriv φ t * deriv ψ t)) =
      fun t ↦ exampleLagrangian (jetProlongation 2 φ t) := by
    ext t
    rw [congrFun haux_eq t, exampleLagrangian_jetProlongation, iteratedDeriv_two_eq]
    change -deriv φ t * deriv ψ t - (1 / 2 : ℝ) * (ψ t) ^ 2 +
      (ψ t * ψ t + deriv φ t * deriv ψ t) = (1 / 2 : ℝ) * (ψ t) ^ 2
    ring
  rw [higherLagrangianAction_def, ← hintegrand, intervalIntegral.integral_add hint_aux hint_prod,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod hint_prod]

/-- Position partial derivative $\partial_\phi \tilde{L} = 0$. -/
theorem coordPosPartial_auxiliaryLagrangian_zero (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordPosPartial 0 auxiliaryLagrangian z = 0 := by
  rw [coordPosPartial_apply]
  have heq : (fun s : ℝ ↦ auxiliaryLagrangian (Function.update z.1 0 s, z.2)) =
      fun _ ↦ -z.2 0 * z.2 1 - (1 / 2 : ℝ) * (z.1 1) ^ 2 :=
    funext fun s ↦ by rw [auxiliaryLagrangian_def]; simp [Function.update_of_ne]
  rw [heq, deriv_const]

/-- Position partial derivative $\partial_\psi \tilde{L} = -\psi$. -/
theorem coordPosPartial_auxiliaryLagrangian_one (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordPosPartial 1 auxiliaryLagrangian z = -z.1 1 := by
  rw [coordPosPartial_apply]
  have heq : (fun s : ℝ ↦ auxiliaryLagrangian (Function.update z.1 1 s, z.2)) =
      fun s ↦ -((1 / 2 : ℝ) * s ^ 2) + (-z.2 0 * z.2 1) :=
    funext fun s ↦ by rw [auxiliaryLagrangian_def]; simp; ring
  rw [heq, deriv_add_const, deriv.fun_neg, deriv_half_sq]

/-- Velocity partial derivative $\partial_{\dot{\phi}} \tilde{L} = -\dot{\psi}$. -/
theorem coordVelPartial_auxiliaryLagrangian_zero (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 0 auxiliaryLagrangian z = -z.2 1 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ auxiliaryLagrangian (z.1, Function.update z.2 0 s)) =
      fun s ↦ (-z.2 1) * s + (-(1 / 2 : ℝ) * (z.1 1) ^ 2) :=
    funext fun s ↦ by rw [auxiliaryLagrangian_def]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_linear]

/-- Velocity partial derivative $\partial_{\dot{\psi}} \tilde{L} = -\dot{\phi}$. -/
theorem coordVelPartial_auxiliaryLagrangian_one (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 1 auxiliaryLagrangian z = -z.2 0 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ auxiliaryLagrangian (z.1, Function.update z.2 1 s)) =
      fun s ↦ (-z.2 0) * s + (-(1 / 2 : ℝ) * (z.1 1) ^ 2) :=
    funext fun s ↦ by rw [auxiliaryLagrangian_def]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_linear]

/-- The $\phi$-component first-order Euler--Lagrange expression for `auxiliaryLagrangian` equals
$\ddot{\psi}(t)$. -/
theorem auxiliaryLagrangian_eulerLagrange_zero_eq {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) :
    coordPosPartial 0 auxiliaryLagrangian (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial 0 auxiliaryLagrangian (q s, deriv q s)) t =
      deriv (deriv (fun s ↦ q s 1)) t := by
  have hvel : (fun s ↦ coordVelPartial 0 auxiliaryLagrangian (q s, deriv q s)) =
      fun s ↦ -deriv (fun r ↦ q r 1) s := funext fun s ↦ by
    rw [coordVelPartial_auxiliaryLagrangian_zero]; dsimp only
    rw [← deriv_coord_eq (hq.differentiable (by norm_num) s) 1]
  rw [coordPosPartial_auxiliaryLagrangian_zero, hvel, deriv.fun_neg, zero_sub, neg_neg]

/-- The $\psi$-component first-order Euler--Lagrange expression for `auxiliaryLagrangian` equals
$\ddot{\phi}(t) - \psi(t) = -\psi(t) + \ddot{\phi}(t)$. -/
theorem auxiliaryLagrangian_eulerLagrange_one_eq {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) :
    coordPosPartial 1 auxiliaryLagrangian (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial 1 auxiliaryLagrangian (q s, deriv q s)) t =
      deriv (deriv (fun s ↦ q s 0)) t - q t 1 := by
  have hvel : (fun s ↦ coordVelPartial 1 auxiliaryLagrangian (q s, deriv q s)) =
      fun s ↦ -deriv (fun r ↦ q r 0) s := funext fun s ↦ by
    rw [coordVelPartial_auxiliaryLagrangian_one]; dsimp only
    rw [← deriv_coord_eq (hq.differentiable (by norm_num) s) 0]
  rw [coordPosPartial_auxiliaryLagrangian_one, hvel, deriv.fun_neg]
  dsimp only
  ring

/-- Combined first-order Euler--Lagrange expressions for `auxiliaryLagrangian`. -/
theorem auxiliaryLagrangian_eulerLagrange_eq {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) :
    (coordPosPartial 0 auxiliaryLagrangian (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial 0 auxiliaryLagrangian (q s, deriv q s)) t =
      deriv (deriv (fun s ↦ q s 1)) t) ∧
    (coordPosPartial 1 auxiliaryLagrangian (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial 1 auxiliaryLagrangian (q s, deriv q s)) t =
      deriv (deriv (fun s ↦ q s 0)) t - q t 1) :=
  ⟨auxiliaryLagrangian_eulerLagrange_zero_eq hq t,
    auxiliaryLagrangian_eulerLagrange_one_eq hq t⟩

/-- Equivalence of the first-order Euler--Lagrange system for `auxiliaryLagrangian` with
$\psi = \ddot{\phi}$ and $\phi^{(4)} = 0$. -/
theorem auxiliaryLagrangian_eulerLagrange_iff {q : ℝ → Fin 2 → ℝ} (hq : ContDiff ℝ 2 q) :
    (∀ t : ℝ, ∀ i : Fin 2,
      coordPosPartial i auxiliaryLagrangian (q t, deriv q t) -
        deriv (fun s ↦ coordVelPartial i auxiliaryLagrangian (q s, deriv q s)) t = 0) ↔
    (∀ t : ℝ, q t 1 = deriv (deriv (fun s ↦ q s 0)) t) ∧
      (∀ t : ℝ, iteratedDeriv 4 (fun s ↦ q s 0) t = 0) := by
  simp_rw [Fin.forall_fin_two, auxiliaryLagrangian_eulerLagrange_zero_eq hq,
    auxiliaryLagrangian_eulerLagrange_one_eq hq]
  constructor
  · intro h
    have hpsi : (fun s ↦ q s 1) = iteratedDeriv 2 (fun s ↦ q s 0) :=
      funext fun s ↦ by rw [iteratedDeriv_two_eq]; linarith [(h s).2]
    refine ⟨fun t ↦ by linarith [(h t).2], fun t ↦ ?_⟩
    have h0 := (h t).1
    rw [hpsi, ← iteratedDeriv_two_eq, iteratedDeriv_two_eq, ← iteratedDeriv_succ,
      ← iteratedDeriv_succ] at h0
    exact h0
  · rintro ⟨hpsi, h4⟩ t
    have hpsi_fn : (fun s ↦ q s 1) = iteratedDeriv 2 (fun s ↦ q s 0) :=
      funext fun s ↦ by rw [iteratedDeriv_two_eq]; exact hpsi s
    refine ⟨?_, by linarith [hpsi t]⟩
    rw [hpsi_fn, ← iteratedDeriv_two_eq, iteratedDeriv_two_eq, ← iteratedDeriv_succ,
      ← iteratedDeriv_succ]
    exact h4 t

/-- A $C^4$ curve $\phi$ solves the fourth-order Euler--Lagrange equation of `exampleLagrangian`
if and only if $(\phi, \ddot{\phi})$ solves the first-order Euler--Lagrange equations of
`auxiliaryLagrangian`. -/
theorem auxiliaryLagrangian_el_iff_exampleLagrangian_el {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) :
    let q : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then φ t else deriv (deriv φ) t
    (∀ t : ℝ, ∀ i : Fin 2,
      coordPosPartial i auxiliaryLagrangian (q t, deriv q t) -
        deriv (fun s ↦ coordVelPartial i auxiliaryLagrangian (q s, deriv q s)) t = 0) ↔
    (∀ t : ℝ, scalarHigherEulerLagrange exampleLagrangian φ t = 0) := by
  intro q
  have hq : ContDiff ℝ 2 q := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa [q] using hφ.of_le (by norm_num)
    · have heq : (fun t ↦ q t (1 : Fin 2)) = iteratedDeriv 2 φ :=
        funext fun t ↦ by simp [q, iteratedDeriv_two_eq]
      change ContDiff ℝ 2 (fun t ↦ q t (1 : Fin 2))
      rw [heq, iteratedDeriv_eq_iterate]
      exact hφ.iterate_deriv' 2 2
  rw [auxiliaryLagrangian_eulerLagrange_iff hq]
  have hq0 : (fun s ↦ q s 0) = φ := funext fun _ ↦ rfl
  simp_rw [hq0, exampleLagrangian_eulerLagrange_eq_zero_iff hφ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩

/-- Orthogonal diagonalizing coordinate change $(\Phi, \Psi) =
\left(\frac{\phi - \psi}{\sqrt{2}}, \frac{\phi + \psi}{\sqrt{2}}\right)$. -/
noncomputable def diagTransform (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (u 0 - u 1) / Real.sqrt 2 else (u 0 + u 1) / Real.sqrt 2

/-- Unfolding `diagTransform`. -/
theorem diagTransform_def (u : Fin 2 → ℝ) :
    diagTransform u =
      fun i ↦ if i = 0 then (u 0 - u 1) / Real.sqrt 2 else (u 0 + u 1) / Real.sqrt 2 :=
  (rfl)

/-- Inverse diagonalizing coordinate change $(\phi, \psi) =
\left(\frac{\Phi + \Psi}{\sqrt{2}}, \frac{\Psi - \Phi}{\sqrt{2}}\right)$. -/
noncomputable def invDiagTransform (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (w 0 + w 1) / Real.sqrt 2 else (w 1 - w 0) / Real.sqrt 2

/-- Unfolding `invDiagTransform`. -/
theorem invDiagTransform_def (w : Fin 2 → ℝ) :
    invDiagTransform w =
      fun i ↦ if i = 0 then (w 0 + w 1) / Real.sqrt 2 else (w 1 - w 0) / Real.sqrt 2 :=
  (rfl)

/-- `invDiagTransform` is a left inverse to `diagTransform`. -/
@[simp]
theorem invDiagTransform_diagTransform (u : Fin 2 → ℝ) :
    invDiagTransform (diagTransform u) = u := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i; fin_cases i
  · change (((u 0 - u 1) / Real.sqrt 2) + ((u 0 + u 1) / Real.sqrt 2)) / Real.sqrt 2 = u 0
    field_simp [hne]; rw [hsq]; ring
  · change (((u 0 + u 1) / Real.sqrt 2) - ((u 0 - u 1) / Real.sqrt 2)) / Real.sqrt 2 = u 1
    field_simp [hne]; rw [hsq]; ring

/-- `invDiagTransform` is a right inverse to `diagTransform`. -/
@[simp]
theorem diagTransform_invDiagTransform (w : Fin 2 → ℝ) :
    diagTransform (invDiagTransform w) = w := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i; fin_cases i
  · change (((w 0 + w 1) / Real.sqrt 2) - ((w 1 - w 0) / Real.sqrt 2)) / Real.sqrt 2 = w 0
    field_simp [hne]; rw [hsq]; ring
  · change (((w 0 + w 1) / Real.sqrt 2) + ((w 1 - w 0) / Real.sqrt 2)) / Real.sqrt 2 = w 1
    field_simp [hne]; rw [hsq]; ring

/-- The diagonalized Lagrangian
$\widetilde{L}(\dot{\Phi}, \Phi, \dot{\Psi}, \Psi) =
\frac{1}{2}\dot{\Phi}^2 - \frac{1}{2}\dot{\Psi}^2 - \frac{1}{4}(\Phi - \Psi)^2$
displaying one positive kinetic term and one negative-kinetic ghost term. -/
noncomputable def diagLagrangian (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (w.2 0) ^ 2 - (1 / 2 : ℝ) * (w.2 1) ^ 2 - (1 / 4 : ℝ) * (w.1 0 - w.1 1) ^ 2

/-- Unfolding `diagLagrangian`. -/
theorem diagLagrangian_def (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    diagLagrangian w =
      (1 / 2 : ℝ) * (w.2 0) ^ 2 - (1 / 2 : ℝ) * (w.2 1) ^ 2 - (1 / 4 : ℝ) * (w.1 0 - w.1 1) ^ 2 :=
  (rfl)

/-- Substituting the inverse orthogonal transformation into `auxiliaryLagrangian` yields
`diagLagrangian`. -/
theorem auxiliaryLagrangian_invDiagTransform (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    auxiliaryLagrangian (invDiagTransform w.1, invDiagTransform w.2) = diagLagrangian w := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [auxiliaryLagrangian_def, diagLagrangian_def]
  dsimp only [invDiagTransform]
  simp only [↓reduceIte, h10]
  have h1 : ((w.2 0 + w.2 1) / Real.sqrt 2) * ((w.2 1 - w.2 0) / Real.sqrt 2) =
      (w.2 1 ^ 2 - w.2 0 ^ 2) / 2 := by
    field_simp [hne]; rw [hsq]; ring
  have h2 : ((w.1 1 - w.1 0) / Real.sqrt 2) ^ 2 = (w.1 0 - w.1 1) ^ 2 / 2 := by
    rw [div_pow, hsq]; ring
  rw [neg_mul, h1, h2]
  ring

/-- Evaluating `diagLagrangian` along `diagTransform` recovers `auxiliaryLagrangian`. -/
theorem diagLagrangian_diagTransform (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    diagLagrangian (diagTransform u.1, diagTransform u.2) = auxiliaryLagrangian u := by
  rw [← auxiliaryLagrangian_invDiagTransform, invDiagTransform_diagTransform,
    invDiagTransform_diagTransform]

/-- Position partial derivative $\partial_\Phi \widetilde{L} = -\frac{1}{2}(\Phi - \Psi)$. -/
theorem coordPosPartial_diagLagrangian_zero (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordPosPartial 0 diagLagrangian w = -(1 / 2 : ℝ) * (w.1 0 - w.1 1) := by
  rw [coordPosPartial_apply]
  have heq : (fun s : ℝ ↦ diagLagrangian (Function.update w.1 0 s, w.2)) =
      fun s ↦ -(1 / 4 : ℝ) * (s - w.1 1) ^ 2 +
        ((1 / 2 : ℝ) * (w.2 0) ^ 2 - (1 / 2 : ℝ) * (w.2 1) ^ 2) :=
    funext fun s ↦ by rw [diagLagrangian_def]; simp; ring
  rw [heq, deriv_add_const, deriv_quarter_sub_sq]

/-- Position partial derivative $\partial_\Psi \widetilde{L} = \frac{1}{2}(\Phi - \Psi)$. -/
theorem coordPosPartial_diagLagrangian_one (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordPosPartial 1 diagLagrangian w = (1 / 2 : ℝ) * (w.1 0 - w.1 1) := by
  rw [coordPosPartial_apply]
  have heq : (fun s : ℝ ↦ diagLagrangian (Function.update w.1 1 s, w.2)) =
      fun s ↦ -(1 / 4 : ℝ) * (s - w.1 0) ^ 2 +
        ((1 / 2 : ℝ) * (w.2 0) ^ 2 - (1 / 2 : ℝ) * (w.2 1) ^ 2) :=
    funext fun s ↦ by rw [diagLagrangian_def]; simp; ring
  rw [heq, deriv_add_const, deriv_quarter_sub_sq]
  ring

/-- Velocity partial derivative $\partial_{\dot{\Phi}} \widetilde{L} = \dot{\Phi}$. -/
theorem coordVelPartial_diagLagrangian_zero (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 0 diagLagrangian w = w.2 0 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ diagLagrangian (w.1, Function.update w.2 0 s)) =
      fun s ↦ (1 / 2 : ℝ) * s ^ 2 +
        (-(1 / 2 : ℝ) * (w.2 1) ^ 2 - (1 / 4 : ℝ) * (w.1 0 - w.1 1) ^ 2) :=
    funext fun s ↦ by rw [diagLagrangian_def]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_add_const, deriv_half_sq]

/-- Velocity partial derivative $\partial_{\dot{\Psi}} \widetilde{L} = -\dot{\Psi}$. -/
theorem coordVelPartial_diagLagrangian_one (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 1 diagLagrangian w = -w.2 1 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ diagLagrangian (w.1, Function.update w.2 1 s)) =
      fun s ↦ -((1 / 2 : ℝ) * s ^ 2) +
        ((1 / 2 : ℝ) * (w.2 0) ^ 2 - (1 / 4 : ℝ) * (w.1 0 - w.1 1) ^ 2) :=
    funext fun s ↦ by rw [diagLagrangian_def]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_add_const, deriv.fun_neg, deriv_half_sq]

/-- Canonical momentum $P_\Phi = \dot{\Phi}$ of `diagLagrangian`. -/
theorem diagCanonicalMomenta_zero (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalMomenta diagLagrangian w 0 = w.2 0 := by
  rw [canonicalMomenta_apply, coordVelPartial_diagLagrangian_zero]

/-- Canonical momentum $P_\Psi = -\dot{\Psi}$ of `diagLagrangian`. -/
theorem diagCanonicalMomenta_one (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalMomenta diagLagrangian w 1 = -w.2 1 := by
  rw [canonicalMomenta_apply, coordVelPartial_diagLagrangian_one]

/-- Combined canonical momenta $P_\Phi = \dot{\Phi}$ and $P_\Psi = -\dot{\Psi}$ for
`diagLagrangian`. -/
theorem diagCanonicalMomenta (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalMomenta diagLagrangian w 0 = w.2 0 ∧
      canonicalMomenta diagLagrangian w 1 = -w.2 1 :=
  ⟨diagCanonicalMomenta_zero w, diagCanonicalMomenta_one w⟩

/-- The diagonalized Ostrogradsky Hamiltonian
$H(\Phi, \Psi, P_\Phi, P_\Psi) =
\frac{1}{2}P_\Phi^2 - \frac{1}{2}P_\Psi^2 + \frac{1}{4}(\Phi - \Psi)^2$,
where `z.1 = (Φ, Ψ)` and `z.2 = (P_Φ, P_Ψ)`. -/
noncomputable def diagHamiltonian (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0) ^ 2 - (1 / 2 : ℝ) * (z.2 1) ^ 2 + (1 / 4 : ℝ) * (z.1 0 - z.1 1) ^ 2

/-- Unfolding `diagHamiltonian`. -/
theorem diagHamiltonian_def (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    diagHamiltonian z =
      (1 / 2 : ℝ) * (z.2 0) ^ 2 - (1 / 2 : ℝ) * (z.2 1) ^ 2 + (1 / 4 : ℝ) * (z.1 0 - z.1 1) ^ 2 :=
  (rfl)

/-- Legendre transformation identity $P_\Phi \dot{\Phi} + P_\Psi \dot{\Psi} - \widetilde{L} = H$
evaluated at `canonicalMomenta diagLagrangian w`. -/
theorem diagHamiltonian_legendre_eq (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalMomenta diagLagrangian w 0 * w.2 0 +
      canonicalMomenta diagLagrangian w 1 * w.2 1 - diagLagrangian w =
      diagHamiltonian (w.1, canonicalMomenta diagLagrangian w) := by
  rw [diagLagrangian_def, diagHamiltonian_def]
  dsimp only
  rw [diagCanonicalMomenta_zero, diagCanonicalMomenta_one]
  ring

/-- Inverse Legendre transformation identity expressing `diagHamiltonian z` from velocity
$v = (P_\Phi, -P_\Psi)$. -/
theorem diagHamiltonian_eq_legendre (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then z.2 0 else -z.2 1
    canonicalMomenta diagLagrangian (z.1, v) = z.2 ∧
      z.2 0 * v 0 + z.2 1 * v 1 - diagLagrangian (z.1, v) = diagHamiltonian z := by
  intro v
  have hp : canonicalMomenta diagLagrangian (z.1, v) = z.2 := by
    ext i; fin_cases i
    · change canonicalMomenta diagLagrangian (z.1, v) 0 = z.2 0
      rw [diagCanonicalMomenta_zero]; rfl
    · change canonicalMomenta diagLagrangian (z.1, v) 1 = z.2 1
      rw [diagCanonicalMomenta_one]; dsimp only [v]; simp
  refine ⟨hp, ?_⟩
  rw [diagLagrangian_def, diagHamiltonian_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hv0 : v 0 = z.2 0 := rfl
  have hv1 : v 1 = -z.2 1 := ite_eq_right h10
  dsimp only
  rw [hv0, hv1]
  ring

/-- Explicit first-order Euler--Lagrange equations for `diagLagrangian` along a $C^2$ curve
$w = (\Phi, \Psi)$. -/
theorem diagLagrangian_eulerLagrange_eq {w : ℝ → Fin 2 → ℝ} (hw : ContDiff ℝ 2 w) (t : ℝ) :
    (deriv (fun s ↦ coordVelPartial 0 diagLagrangian (w s, deriv w s)) t =
      coordPosPartial 0 diagLagrangian (w t, deriv w t) ↔
      deriv (deriv (fun s ↦ w s 0)) t = -(1 / 2 : ℝ) * (w t 0 - w t 1)) ∧
    (deriv (fun s ↦ coordVelPartial 1 diagLagrangian (w s, deriv w s)) t =
      coordPosPartial 1 diagLagrangian (w t, deriv w t) ↔
      -deriv (deriv (fun s ↦ w s 1)) t = (1 / 2 : ℝ) * (w t 0 - w t 1)) := by
  have hdiff : ∀ s : ℝ, DifferentiableAt ℝ w s := fun s ↦ hw.differentiable (by norm_num) s
  have hvel0 : (fun s ↦ coordVelPartial 0 diagLagrangian (w s, deriv w s)) =
      deriv (fun r ↦ w r 0) := funext fun s ↦ by
    rw [coordVelPartial_diagLagrangian_zero]; dsimp only; rw [← deriv_coord_eq (hdiff s) 0]
  have hvel1 : (fun s ↦ coordVelPartial 1 diagLagrangian (w s, deriv w s)) =
      fun s ↦ -deriv (fun r ↦ w r 1) s := funext fun s ↦ by
    rw [coordVelPartial_diagLagrangian_one]; dsimp only; rw [← deriv_coord_eq (hdiff s) 1]
  rw [hvel0, hvel1, deriv.fun_neg, coordPosPartial_diagLagrangian_zero,
    coordPosPartial_diagLagrangian_one]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Time-derivative vanishing of `diagHamiltonian` along any $C^2$ Euler--Lagrange solution of
`diagLagrangian`. -/
theorem hasDerivAt_diagHamiltonian_along_el {w : ℝ → Fin 2 → ℝ} (hw : ContDiff ℝ 2 w)
    (hEL : ∀ t : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ coordVelPartial i diagLagrangian (w s, deriv w s)) t =
        coordPosPartial i diagLagrangian (w t, deriv w t)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ diagHamiltonian (w s, canonicalMomenta diagLagrangian (w s, deriv w s))) 0 t := by
  have hdiff : ∀ s : ℝ, DifferentiableAt ℝ w s := fun s ↦ hw.differentiable (by norm_num) s
  have hw0_cd := contDiff_coord hw 0
  have hw1_cd := contDiff_coord hw 1
  have hham_eq :
      (fun s ↦ diagHamiltonian (w s, canonicalMomenta diagLagrangian (w s, deriv w s))) =
      fun s ↦ (1 / 2 : ℝ) * (deriv (fun r ↦ w r 0) s * deriv (fun r ↦ w r 0) s) -
        (1 / 2 : ℝ) * (deriv (fun r ↦ w r 1) s * deriv (fun r ↦ w r 1) s) +
        (1 / 4 : ℝ) * ((w s 0 - w s 1) * (w s 0 - w s 1)) := by
    ext s; rw [diagHamiltonian_def]; dsimp only
    rw [diagCanonicalMomenta_zero, diagCanonicalMomenta_one]; dsimp only
    rw [← deriv_coord_eq (hdiff s) 0, ← deriv_coord_eq (hdiff s) 1]; ring
  rw [hham_eq]
  have hd_dw0 := (hw0_cd.differentiable_deriv_two t).hasDerivAt
  have hd_dw1 := (hw1_cd.differentiable_deriv_two t).hasDerivAt
  have hsub : HasDerivAt (fun s ↦ w s 0 - w s 1)
      (deriv (fun r ↦ w r 0) t - deriv (fun r ↦ w r 1) t) t :=
    (hw0_cd.differentiable (by norm_num) t).hasDerivAt.sub
      (hw1_cd.differentiable (by norm_num) t).hasDerivAt
  have hel0 := (diagLagrangian_eulerLagrange_eq hw t).1.mp (hEL t 0)
  have hel1 := (diagLagrangian_eulerLagrange_eq hw t).2.mp (hEL t 1)
  have hel1' : deriv (deriv (fun s ↦ w s 1)) t = -(1 / 2 : ℝ) * (w t 0 - w t 1) := by linarith
  convert (((hd_dw0.mul hd_dw0).const_mul (1 / 2 : ℝ)).sub
    ((hd_dw1.mul hd_dw1).const_mul (1 / 2 : ℝ))).add ((hsub.mul hsub).const_mul (1 / 4 : ℝ))
    using 1
  rw [hel0, hel1']
  ring

/-- Conservation of total energy `diagHamiltonian` along any $C^2$ Euler--Lagrange trajectory of
`diagLagrangian`. -/
theorem diagHamiltonian_const_along_el {w : ℝ → Fin 2 → ℝ} (hw : ContDiff ℝ 2 w)
    (hEL : ∀ t : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ coordVelPartial i diagLagrangian (w s, deriv w s)) t =
        coordPosPartial i diagLagrangian (w t, deriv w t)) (t₁ t₂ : ℝ) :
    diagHamiltonian (w t₁, canonicalMomenta diagLagrangian (w t₁, deriv w t₁)) =
      diagHamiltonian (w t₂, canonicalMomenta diagLagrangian (w t₂, deriv w t₂)) :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_diagHamiltonian_along_el hw hEL t).differentiableAt)
    (fun t ↦ (hasDerivAt_diagHamiltonian_along_el hw hEL t).deriv) t₁ t₂

/-- The diagonalized Ostrogradsky Hamiltonian `diagHamiltonian` is unbounded from below. -/
theorem diagHamiltonian_not_bddBelow (B : ℝ) :
    ∃ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), diagHamiltonian z < B := by
  let c : ℝ := Real.sqrt (2 * |B| + 2)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨(0, fun i ↦ if i = 0 then 0 else c), ?_⟩
  rw [diagHamiltonian_def]
  dsimp only
  simp only [Pi.zero_apply, sub_self, ↓reduceIte, h10]
  rw [Real.sq_sqrt (by positivity)]
  linarith [neg_abs_le B]

end NegativeKineticEnergy

/-! ### Linear Physical Momenta and Lagrange-Multiplier Reduction -/

section LinearPhysicalMomenta

/-- Explicit formula $P_0(t) = \partial_{\dot{\phi}} L(j^2\phi(t)) -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}} L(j^2\phi(t))$ for the physical Ostrogradsky
momentum of a second-order scalar Lagrangian $L \colon \mathbb{R}^3 \to \mathbb{R}$. -/
theorem secondOrderPhysicalMomentum_eq (L : (Fin 3 → ℝ) → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    scalarOstrogradskyMomentum L φ 0 t =
      scalarJetPartial L (jetProlongation 2 φ t) 1 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 2) t := by
  rw [scalarOstrogradskyMomentum_def]
  have hsub : 2 - (0 : Fin 2).1 = 2 := rfl
  rw [← (finCongr hsub.symm).sum_comp, Fin.sum_univ_two]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero,
    Fin.val_one, pow_one, neg_one_mul, iteratedDeriv_one]
  have hi0 : (⟨0 + 0 + 1, by omega⟩ : Fin 3) = 1 := rfl
  have hi1 : (⟨0 + 1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [hi0, hi1]
  ring

/-- Time derivative of the second-order physical momentum:
$\frac{\mathrm{d}}{\mathrm{d}t} P_0(t) =
\partial_\phi L(j^2\phi(t)) - \mathcal{E}_2(L)(\phi)(t)$. -/
theorem hasDerivAt_secondOrderPhysicalMomentum {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t) :
    HasDerivAt (fun s ↦ scalarOstrogradskyMomentum L φ 0 s)
      (scalarJetPartial L (jetProlongation 2 φ t) 0 - scalarHigherEulerLagrange L φ t) t :=
  hasDerivAt_scalarOstrogradskyMomentum_zero (n := 2) hL hφ

/-- Along a solution of $\mathcal{E}_2(L)(\phi)(t) = 0$, the partial derivative $\partial_\phi L$
equals the time derivative of the physical Ostrogradsky momentum
$\frac{\mathrm{d}}{\mathrm{d}t}\left(\partial_{\dot{\phi}} L -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}} L\right)$. -/
theorem deriv_secondOrderPhysicalMomentum {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t)
    (hEL : scalarHigherEulerLagrange L φ t = 0) :
    scalarJetPartial L (jetProlongation 2 φ t) 0 =
      deriv (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) t := by
  have hd := (hasDerivAt_secondOrderPhysicalMomentum hL hφ).deriv
  rw [hEL, sub_zero] at hd
  exact hd.symm

/-- Conservation of the second-order physical Ostrogradsky momentum when $\partial_\phi L = 0$ and
$\mathcal{E}_2(L)(\phi)(t) = 0$. -/
theorem hasDerivAt_secondOrderPhysicalMomentum_eq_zero {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t)
    (hshift : scalarJetPartial L (jetProlongation 2 φ t) 0 = 0)
    (hEL : scalarHigherEulerLagrange L φ t = 0) :
    HasDerivAt (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) 0 t := by
  have hd := hasDerivAt_secondOrderPhysicalMomentum hL hφ
  rw [hshift, hEL, sub_zero] at hd
  exact hd

/-- Packs a $3$-tuple $(\phi, q, \lambda) \in \mathbb{R}^3$ into the augmented configuration
space $\mathbb{R}^2 \times \mathbb{R}^1$ of `Dynamics.scalarLagrangeMultiplierLagrangian` for
$m = 1$. -/
def packSecondOrderMultiplier (u : Fin 3 → ℝ) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  (fun i ↦ if i = 0 then u 0 else u 1, fun _ ↦ u 2)

/-- Unpacks $(x, \lambda) \in \mathbb{R}^2 \times \mathbb{R}^1$ into $(\phi, q, \lambda) \in
\mathbb{R}^3$. -/
def unpackSecondOrderMultiplier (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then p.1 0 else if i = 1 then p.1 1 else p.2 0

@[simp]
theorem unpackSecondOrderMultiplier_packSecondOrderMultiplier (u : Fin 3 → ℝ) :
    unpackSecondOrderMultiplier (packSecondOrderMultiplier u) = u := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem packSecondOrderMultiplier_unpackSecondOrderMultiplier
    (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    packSecondOrderMultiplier (unpackSecondOrderMultiplier p) = p := by
  ext i <;> fin_cases i <;> rfl

private noncomputable def jet3 (a b c : ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then a else if i = 1 then b else c

private lemma jet3_update_zero (a b c a' : ℝ) :
    Function.update (jet3 a b c) 0 a' = jet3 a' b c := by
  ext i; fin_cases i <;> rfl

private lemma jet3_update_one (a b c b' : ℝ) :
    Function.update (jet3 a b c) 1 b' = jet3 a b' c := by
  ext i; fin_cases i <;> rfl

private lemma jet3_update_two (a b c c' : ℝ) :
    Function.update (jet3 a b c) 2 c' = jet3 a b c' := by
  ext i; fin_cases i <;> rfl

private lemma jet3_jetProlongation (φ : ℝ → ℝ) (t : ℝ) :
    jet3 (φ t) (deriv φ t) (deriv (deriv φ) t) = jetProlongation 2 φ t := by
  ext i; fin_cases i <;> simp [jet3, jetProlongation_apply, iteratedDeriv_one, iteratedDeriv_two_eq]

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma contDiff_triple {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    ContDiff ℝ 1
      (fun s : ℝ ↦ fun i : Fin 3 ↦ if i = 0 then φ s else if i = 1 then q s else lam s) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hφ.of_le one_le_two
  · exact hq.of_le one_le_two
  · exact hlam

/-- Reindexes `Dynamics.scalarLagrangeMultiplierLagrangian` (for $m = 1$) onto
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`, where `z.1 = (φ, q, λ)` and `z.2 = (φ̇, q̇, λ̇)`. -/
noncomputable def lagrangeMultiplier3 (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  scalarLagrangeMultiplierLagrangian L
    (packSecondOrderMultiplier z.1, packSecondOrderMultiplier z.2)

/-- Unfolding `lagrangeMultiplier3`. -/
theorem lagrangeMultiplier3_def (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    lagrangeMultiplier3 L z =
      scalarLagrangeMultiplierLagrangian L
        (packSecondOrderMultiplier z.1, packSecondOrderMultiplier z.2) :=
  (rfl)

/-- Explicit formula $L_{\mathrm{tot}}(\dot{q}, q, \dot{\phi}, \phi, \lambda) =
L(\phi, q, \dot{q}) + \lambda(\dot{\phi} - q)$ for `lagrangeMultiplier3 L`. -/
@[simp]
theorem lagrangeMultiplier3_apply (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    lagrangeMultiplier3 L z =
      L (fun i ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1) +
        z.1 2 * (z.2 0 - z.1 1) := by
  rw [lagrangeMultiplier3_def, scalarLagrangeMultiplierLagrangian_def, Fin.sum_univ_one]
  have hsnoc : Fin.snoc (packSecondOrderMultiplier z.1).1
      ((packSecondOrderMultiplier z.2).1 (Fin.last 1)) =
      fun i : Fin 3 ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1 := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc]; rfl

private lemma coordPosPartial_lagrangeMultiplier3_zero (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    coordPosPartial 0 (lagrangeMultiplier3 L) z =
      scalarJetPartial L (jet3 (z.1 0) (z.1 1) (z.2 1)) 0 := by
  rw [coordPosPartial_apply, scalarJetPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (Function.update z.1 0 s, z.2)) =
      fun s ↦ L (Function.update (jet3 (z.1 0) (z.1 1) (z.2 1)) 0 s) +
        z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply, jet3_update_zero]
    exact congrArg₂ (· + ·) (congrArg L (by ext i; fin_cases i <;> rfl))
      (by simp [Function.update_of_ne])
  rw [heq, show jet3 (z.1 0) (z.1 1) (z.2 1) 0 = z.1 0 from rfl, deriv_add_const]

private lemma coordPosPartial_lagrangeMultiplier3_one {L : (Fin 3 → ℝ) → ℝ}
    {z : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hL : DifferentiableAt ℝ L (jet3 (z.1 0) (z.1 1) (z.2 1))) :
    coordPosPartial 1 (lagrangeMultiplier3 L) z =
      scalarJetPartial L (jet3 (z.1 0) (z.1 1) (z.2 1)) 1 - z.1 2 := by
  rw [coordPosPartial_apply, scalarJetPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (Function.update z.1 1 s, z.2)) =
      fun s ↦ L (jet3 (z.1 0) s (z.2 1)) + z.1 2 * (z.2 0 - s) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply]
    exact congrArg₂ (· + ·) (congrArg L (by ext i; fin_cases i <;> rfl))
      (by simp [Function.update_of_ne])
  have hupd_eq : (fun s : ℝ ↦ L (Function.update (jet3 (z.1 0) (z.1 1) (z.2 1)) 1 s)) =
      fun s ↦ L (jet3 (z.1 0) s (z.2 1)) :=
    funext fun s ↦ congrArg L (jet3_update_one (z.1 0) (z.1 1) (z.2 1) s)
  have hdiff_upd : HasDerivAt (fun s : ℝ ↦ jet3 (z.1 0) s (z.2 1))
      (fun i : Fin 3 ↦ if i = 1 then 1 else 0) (z.1 1) := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [jet3] using hasDerivAt_const (z.1 1) (z.1 0)
    · simpa [jet3] using hasDerivAt_id' (z.1 1)
    · simpa [jet3] using hasDerivAt_const (z.1 1) (z.2 1)
  have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ L (jet3 (z.1 0) s (z.2 1))) (z.1 1) :=
    (hL.hasFDerivAt.comp_hasDerivAt (z.1 1) hdiff_upd).differentiableAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ z.1 2 * (z.2 0 - s)) (z.1 2 * (0 - 1)) (z.1 1) :=
    ((hasDerivAt_const (z.1 1) (z.2 0)).sub (hasDerivAt_id' (z.1 1))).const_mul (z.1 2)
  rw [heq, show jet3 (z.1 0) (z.1 1) (z.2 1) 1 = z.1 1 from rfl, hupd_eq,
    deriv_fun_add hd1 hd2.differentiableAt, hd2.deriv]
  ring

private lemma coordPosPartial_lagrangeMultiplier3_two (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    coordPosPartial 2 (lagrangeMultiplier3 L) z = z.2 0 - z.1 1 := by
  rw [coordPosPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (Function.update z.1 2 s, z.2)) =
      fun s ↦ (z.2 0 - z.1 1) * s +
        L (fun i ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_linear]

private lemma coordVelPartial_lagrangeMultiplier3_zero (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    coordVelPartial 0 (lagrangeMultiplier3 L) z = z.1 2 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (z.1, Function.update z.2 0 s)) =
      fun s ↦ z.1 2 * s +
        (L (fun i ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1) -
          z.1 2 * z.1 1) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply]; simp [Function.update_of_ne]; ring
  rw [heq, deriv_linear]

private lemma coordVelPartial_lagrangeMultiplier3_one (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    coordVelPartial 1 (lagrangeMultiplier3 L) z =
      scalarJetPartial L (jet3 (z.1 0) (z.1 1) (z.2 1)) 2 := by
  rw [coordVelPartial_apply, scalarJetPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (z.1, Function.update z.2 1 s)) =
      fun s ↦ L (Function.update (jet3 (z.1 0) (z.1 1) (z.2 1)) 2 s) +
        z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply, jet3_update_two]
    exact congrArg₂ (· + ·) (congrArg L (by ext i; fin_cases i <;> rfl))
      (by simp [Function.update_of_ne])
  rw [heq, show jet3 (z.1 0) (z.1 1) (z.2 1) 2 = z.2 1 from rfl, deriv_add_const]

private lemma coordVelPartial_lagrangeMultiplier3_two (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    coordVelPartial 2 (lagrangeMultiplier3 L) z = 0 := by
  rw [coordVelPartial_apply]
  have heq : (fun s : ℝ ↦ lagrangeMultiplier3 L (z.1, Function.update z.2 2 s)) =
      fun _ ↦ L (fun i ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1) +
        z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
    rw [lagrangeMultiplier3_apply]; simp [Function.update_of_ne]
  rw [heq, deriv_const]

/-- Canonical momenta of the general second-order Lagrange-multiplier Lagrangian
$L_{\mathrm{tot}}(\dot{q}, q, \dot{\phi}, \phi, \lambda) =
L(\phi, q, \dot{q}) + \lambda(\dot{\phi} - q)$:
$P_\phi = \lambda$, $p = \partial_{\dot{q}} L(\phi, q, \dot{q})$, and $P_\lambda = 0$. -/
theorem canonicalMomenta_lagrangeMultiplier3 (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    canonicalMomenta (lagrangeMultiplier3 L) z 0 = z.1 2 ∧
      canonicalMomenta (lagrangeMultiplier3 L) z 1 =
        scalarJetPartial L
          (fun i ↦ if i = 0 then z.1 0 else if i = 1 then z.1 1 else z.2 1) 2 ∧
      canonicalMomenta (lagrangeMultiplier3 L) z 2 = 0 :=
  ⟨coordVelPartial_lagrangeMultiplier3_zero L z,
    coordVelPartial_lagrangeMultiplier3_one L z,
    coordVelPartial_lagrangeMultiplier3_two L z⟩

/-- The $\phi$-component Euler--Lagrange expression of `lagrangeMultiplier3 L` along
$(\phi, q, \lambda)$ equals $\partial_\phi L(\phi, q, \dot{q}) - \dot{\lambda}$. -/
theorem lagrangeMultiplier3_eulerLagrange_zero_eq {L : (Fin 3 → ℝ) → ℝ}
    {φ q lam : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam)
    (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 0 (lagrangeMultiplier3 L) (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 0 (lagrangeMultiplier3 L) (γ s, deriv γ s)) t =
      scalarJetPartial L
          (fun i ↦ if i = 0 then φ t else if i = 1 then q t else deriv q t) 0 -
        deriv lam t := by
  intro γ
  have hdq : deriv γ t 1 = deriv q t := by
    rw [← deriv_coord_eq ((contDiff_triple hφ hq hlam).differentiable one_ne_zero t) 1]; rfl
  have hvel : (fun s ↦ coordVelPartial 0 (lagrangeMultiplier3 L) (γ s, deriv γ s)) = lam :=
    funext fun s ↦ by rw [coordVelPartial_lagrangeMultiplier3_zero]; rfl
  rw [coordPosPartial_lagrangeMultiplier3_zero, hvel]; dsimp only
  rw [show γ t 0 = φ t from rfl, show γ t 1 = q t from rfl, hdq]; rfl

/-- The $q$-component Euler--Lagrange expression (`\label{eq:star1}`) of `lagrangeMultiplier3 L`
along $(\phi, q, \lambda)$ equals
$\partial_q L(\phi, q, \dot{q}) - \lambda -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\dot{q}} L(\phi, q, \dot{q})$. -/
theorem lagrangeMultiplier3_eulerLagrange_one_eq {L : (Fin 3 → ℝ) → ℝ}
    (hL : ContDiff ℝ 1 L) {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 1 (lagrangeMultiplier3 L) (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 1 (lagrangeMultiplier3 L) (γ s, deriv γ s)) t =
      scalarJetPartial L
          (fun i ↦ if i = 0 then φ t else if i = 1 then q t else deriv q t) 1 -
        lam t -
        deriv (fun s ↦ scalarJetPartial L
          (fun i ↦ if i = 0 then φ s else if i = 1 then q s else deriv q s) 2) t := by
  intro γ
  have hγ_diff : ∀ s, DifferentiableAt ℝ γ s :=
    fun s ↦ (contDiff_triple hφ hq hlam).differentiable one_ne_zero s
  have hjet : ∀ s, jet3 (γ s 0) (γ s 1) (deriv γ s 1) =
      fun i ↦ if i = 0 then φ s else if i = 1 then q s else deriv q s := fun s ↦ by
    have hdq : deriv γ s 1 = deriv q s := by rw [← deriv_coord_eq (hγ_diff s) 1]; rfl
    ext i; fin_cases i <;> simp [jet3, γ, hdq]
  have hL_diff := hL.differentiable one_ne_zero
    (jet3 ((γ t, deriv γ t).1 0) ((γ t, deriv γ t).1 1) ((γ t, deriv γ t).2 1))
  have hvel : (fun s ↦ coordVelPartial 1 (lagrangeMultiplier3 L) (γ s, deriv γ s)) =
      fun s ↦ scalarJetPartial L
        (fun i ↦ if i = 0 then φ s else if i = 1 then q s else deriv q s) 2 :=
    funext fun s ↦ by rw [coordVelPartial_lagrangeMultiplier3_one]; dsimp only; rw [hjet s]
  rw [coordPosPartial_lagrangeMultiplier3_one hL_diff]; dsimp only; rw [hjet t, hvel]; rfl

/-- The $\lambda$-component Euler--Lagrange expression (`\label{eq:star2}`) of
`lagrangeMultiplier3 L` along $(\phi, q, \lambda)$ equals $\dot{\phi} - q$. -/
theorem lagrangeMultiplier3_eulerLagrange_two_eq {L : (Fin 3 → ℝ) → ℝ}
    {φ q lam : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam)
    (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 2 (lagrangeMultiplier3 L) (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 2 (lagrangeMultiplier3 L) (γ s, deriv γ s)) t =
      deriv φ t - q t := by
  intro γ
  have hdφ : deriv γ t 0 = deriv φ t := by
    rw [← deriv_coord_eq ((contDiff_triple hφ hq hlam).differentiable one_ne_zero t) 0]; rfl
  have hvel : (fun s ↦ coordVelPartial 2 (lagrangeMultiplier3 L) (γ s, deriv γ s)) =
      fun _ ↦ 0 := funext fun _ ↦ coordVelPartial_lagrangeMultiplier3_two L _
  rw [coordPosPartial_lagrangeMultiplier3_two, hvel, deriv_const, sub_zero]; dsimp only
  rw [hdφ]; rfl

/-- Equivalence of the $3$-variable $(\phi, q, \lambda)$ first-order Euler--Lagrange system for
`lagrangeMultiplier3 L` with the second-order Euler--Lagrange equation
$\mathcal{E}_2(L)(\phi) = 0$ together with $q = \dot{\phi}$ and $\lambda = P_0$. -/
theorem lagrangeMultiplier3_eulerLagrange_iff {L : (Fin 3 → ℝ) → ℝ}
    (hL : ContDiff ℝ 3 L) {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    (∀ t : ℝ, ∀ i : Fin 3,
      let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
      coordPosPartial i (lagrangeMultiplier3 L) (γ t, deriv γ t) -
        deriv (fun s ↦ coordVelPartial i (lagrangeMultiplier3 L) (γ s, deriv γ s)) t = 0) ↔
    (∀ t : ℝ, scalarHigherEulerLagrange L φ t = 0) ∧
      (∀ t : ℝ, q t = deriv φ t) ∧
      (∀ t : ℝ, lam t = scalarOstrogradskyMomentum L φ 0 t) := by
  simp_rw [forall_fin_three,
    lagrangeMultiplier3_eulerLagrange_zero_eq (hφ.of_le (by norm_num)) hq hlam,
    lagrangeMultiplier3_eulerLagrange_one_eq (hL.of_le (by norm_num))
      (hφ.of_le (by norm_num)) hq hlam,
    lagrangeMultiplier3_eulerLagrange_two_eq (hφ.of_le (by norm_num)) hq hlam]
  constructor
  · intro h
    have hq_eq : ∀ t : ℝ, q t = deriv φ t := fun t ↦ by linarith [(h t).2.2]
    have hjet : ∀ s : ℝ,
        (fun i : Fin 3 ↦ if i = 0 then φ s else if i = 1 then q s else deriv q s) =
          jetProlongation 2 φ s := fun s ↦ by
      rw [← jet3_jetProlongation φ s, show q = deriv φ from funext hq_eq]
      ext i; fin_cases i <;> rfl
    have hlam_eq : ∀ t : ℝ, lam t = scalarOstrogradskyMomentum L φ 0 t := fun t ↦ by
      have h1 := (h t).2.1; simp_rw [hjet] at h1
      rw [secondOrderPhysicalMomentum_eq]; linarith
    refine ⟨fun t ↦ ?_, hq_eq, hlam_eq⟩
    have h0 := (h t).1; rw [hjet t] at h0
    have hd_lam : deriv lam t = deriv (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) t := by
      rw [show lam = fun s ↦ scalarOstrogradskyMomentum L φ 0 s from funext hlam_eq]
    rw [hd_lam, (hasDerivAt_secondOrderPhysicalMomentum hL.contDiffAt hφ.contDiffAt).deriv] at h0
    linarith
  · rintro ⟨hEL, hq_eq, hlam_eq⟩ t
    have hjet : ∀ s : ℝ,
        (fun i : Fin 3 ↦ if i = 0 then φ s else if i = 1 then q s else deriv q s) =
          jetProlongation 2 φ s := fun s ↦ by
      rw [← jet3_jetProlongation φ s, show q = deriv φ from funext hq_eq]
      ext i; fin_cases i <;> rfl
    refine ⟨?_, ?_, by linarith [hq_eq t]⟩
    · rw [hjet t]
      have hd_lam : deriv lam t = deriv (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) t := by
        rw [show lam = fun s ↦ scalarOstrogradskyMomentum L φ 0 s from funext hlam_eq]
      rw [hd_lam, (hasDerivAt_secondOrderPhysicalMomentum hL.contDiffAt hφ.contDiffAt).deriv, hEL t]
      ring
    · simp_rw [hjet]; rw [hlam_eq t, secondOrderPhysicalMomentum_eq]; ring

/-- Direct equivalence for `Dynamics.scalarLagrangeMultiplierLagrangian` ($m = 1$) along a
$3$-variable curve $(\phi, q, \lambda)$: the first-order Fr\'echet Euler--Lagrange equations of
`scalarLagrangeMultiplierLagrangian L` hold if and only if $\mathcal{E}_2(L)(\phi) = 0$,
$q = \dot{\phi}$, and $\lambda = P_0$. -/
theorem secondOrder_lagrangeMultiplier_el_iff {L : (Fin 3 → ℝ) → ℝ}
    (hL : ContDiff ℝ 3 L) {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then φ t else q t
    let μ : ℝ → Fin 1 → ℝ := fun t _ ↦ lam t
    (∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
          (deriv (fun r ↦ (x r, μ r)) s))
        (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
          (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t) ↔
    (∀ t : ℝ, scalarHigherEulerLagrange L φ t = 0) ∧
      (∀ t : ℝ, q t = deriv φ t) ∧
      (∀ t : ℝ, lam t = scalarOstrogradskyMomentum L φ 0 t) := by
  intro x μ
  have hx_cd : ContDiff ℝ 2 x := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa [x] using hφ.of_le (by norm_num)
    · simpa [x] using hq
  have hμ_cd : ContDiff ℝ 1 μ := by rw [contDiff_pi]; intro _; exact hlam
  have hx0 : ∀ t : ℝ, x t 0 = φ t := fun _ ↦ rfl
  constructor
  · intro hEL_aug
    have hprops :=
      lagrangeMultiplier_solution_eq_jetProlongation_momentum hL hφ hx_cd hμ_cd hx0 hEL_aug
    refine ⟨(scalarHigherEulerLagrange_eq_zero_iff_lagrangeMultiplier hL hφ).mpr
      ⟨x, μ, hx_cd, hμ_cd, hx0, hEL_aug⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa [x, jetProlongation_apply, iteratedDeriv_one] using congrFun (hprops.1 t) 1
    · simpa [μ] using hprops.2 t 0
  · rintro ⟨hEL_φ, hq_eq, hlam_eq⟩
    obtain ⟨x', μ', hx', hμ', hx'0, hEL'⟩ :=
      (scalarHigherEulerLagrange_eq_zero_iff_lagrangeMultiplier hL hφ).mp hEL_φ
    have hprops' :=
      lagrangeMultiplier_solution_eq_jetProlongation_momentum hL hφ hx' hμ' hx'0 hEL'
    have hx'_eq : x' = x := by
      ext t i; rw [hprops'.1 t]; fin_cases i
      · simp [x, jetProlongation_apply]
      · simp [x, jetProlongation_apply, iteratedDeriv_one, hq_eq t]
    have hμ'_eq : μ' = μ := by
      ext t k; fin_cases k; change μ' t 0 = μ t 0
      rw [hprops'.2 t 0, Fin.castSucc_zero]; dsimp only [μ]; exact (hlam_eq t).symm
    subst hx'_eq; subst hμ'_eq; exact hEL'

/-- The first-order Lagrange-multiplier Lagrangian
$L_\lambda(\dot{q}, q, \dot{\phi}, \phi, \lambda) =
\frac{1}{2}\dot{q}^2 + \lambda(\dot{\phi} - q)$
associated to `exampleLagrangian` via `Dynamics.scalarLagrangeMultiplierLagrangian`. -/
noncomputable def exampleLagrangeMultiplierLagrangian :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ :=
  scalarLagrangeMultiplierLagrangian exampleLagrangian

/-- Unfolding `exampleLagrangeMultiplierLagrangian`. -/
theorem exampleLagrangeMultiplierLagrangian_def :
    exampleLagrangeMultiplierLagrangian =
      scalarLagrangeMultiplierLagrangian exampleLagrangian :=
  (rfl)

/-- Explicit formula $L_\lambda = \frac{1}{2}\dot{q}^2 + \lambda(\dot{\phi} - q)$ for
`exampleLagrangeMultiplierLagrangian`. -/
@[simp]
theorem exampleLagrangeMultiplierLagrangian_apply
    (z : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) × ((Fin 2 → ℝ) × (Fin 1 → ℝ))) :
    exampleLagrangeMultiplierLagrangian z =
      (1 / 2 : ℝ) * (z.2.1 1) ^ 2 + z.1.2 0 * (z.2.1 0 - z.1.1 1) := by
  rw [exampleLagrangeMultiplierLagrangian_def, scalarLagrangeMultiplierLagrangian_def,
    exampleLagrangian_def, Fin.sum_univ_one]
  rfl

private lemma contDiff_exampleLagrangian : ContDiff ℝ 3 exampleLagrangian := by
  unfold exampleLagrangian
  exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).pow 2)

/-- Specialization of `secondOrder_lagrangeMultiplier_el_iff` to
`exampleLagrangeMultiplierLagrangian`: its Fr\'echet Euler--Lagrange equations hold if and only
if $\phi^{(4)} = 0$, $q = \dot{\phi}$, and $\lambda = -\phi^{(3)}$. -/
theorem exampleLagrangeMultiplierLagrangian_el_iff {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then φ t else q t
    let μ : ℝ → Fin 1 → ℝ := fun t _ ↦ lam t
    (∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ exampleLagrangeMultiplierLagrangian ((x s, μ s), v))
          (deriv (fun r ↦ (x r, μ r)) s))
        (fderiv ℝ (fun y ↦ exampleLagrangeMultiplierLagrangian
          (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t) ↔
    (∀ t : ℝ, iteratedDeriv 4 φ t = 0) ∧
      (∀ t : ℝ, q t = deriv φ t) ∧
      (∀ t : ℝ, lam t = -iteratedDeriv 3 φ t) := by
  have hmom : ∀ t : ℝ, scalarOstrogradskyMomentum exampleLagrangian φ 0 t =
      -iteratedDeriv 3 φ t := fun t ↦ by
    rw [secondOrderPhysicalMomentum_eq]
    simp only [scalarJetPartial_exampleLagrangian_one, scalarJetPartial_exampleLagrangian_two,
      jetProlongation_apply]
    rw [show (fun s : ℝ ↦ iteratedDeriv (2 : Fin 3).1 φ s) = iteratedDeriv 2 φ from rfl,
      ← iteratedDeriv_succ]
    ring
  refine (secondOrder_lagrangeMultiplier_el_iff contDiff_exampleLagrangian hφ hq hlam).trans ?_
  simp_rw [exampleLagrangian_eulerLagrange_eq_zero_iff hφ, hmom]

/-- Reindexed $3$-coordinate form of `exampleLagrangeMultiplierLagrangian` on
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def exampleLagrangeMultiplier3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
  lagrangeMultiplier3 exampleLagrangian

/-- Unfolding `exampleLagrangeMultiplier3`. -/
theorem exampleLagrangeMultiplier3_def :
    exampleLagrangeMultiplier3 = lagrangeMultiplier3 exampleLagrangian :=
  (rfl)

/-- Explicit formula $\frac{1}{2}\dot{q}^2 + \lambda(\dot{\phi} - q)$ for
`exampleLagrangeMultiplier3`. -/
@[simp]
theorem exampleLagrangeMultiplier3_apply (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    exampleLagrangeMultiplier3 z =
      (1 / 2 : ℝ) * (z.2 1) ^ 2 + z.1 2 * (z.2 0 - z.1 1) := by
  rw [exampleLagrangeMultiplier3_def, lagrangeMultiplier3_apply, exampleLagrangian_def]
  simp

/-- The $\phi$-component Euler--Lagrange expression of `exampleLagrangeMultiplier3` equals
$-\dot{\lambda}(t)$. -/
theorem exampleLagrangeMultiplier3_eulerLagrange_zero_eq {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 0 exampleLagrangeMultiplier3 (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 0 exampleLagrangeMultiplier3 (γ s, deriv γ s)) t =
      -deriv lam t := by
  intro γ
  rw [exampleLagrangeMultiplier3_def, lagrangeMultiplier3_eulerLagrange_zero_eq hφ hq hlam t,
    scalarJetPartial_exampleLagrangian_zero, zero_sub]

/-- The $q$-component Euler--Lagrange expression of `exampleLagrangeMultiplier3` equals
$-(\lambda(t) + \ddot{q}(t))$. -/
theorem exampleLagrangeMultiplier3_eulerLagrange_one_eq {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 1 exampleLagrangeMultiplier3 (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 1 exampleLagrangeMultiplier3 (γ s, deriv γ s)) t =
      -(lam t + deriv (deriv q) t) := by
  intro γ
  rw [exampleLagrangeMultiplier3_def, lagrangeMultiplier3_eulerLagrange_one_eq
    (contDiff_exampleLagrangian.of_le (by norm_num)) hφ hq hlam t]
  simp only [scalarJetPartial_exampleLagrangian_one, scalarJetPartial_exampleLagrangian_two]
  rw [show (fun s : ℝ ↦
      (if (2 : Fin 3) = 0 then φ s else if (2 : Fin 3) = 1 then q s else deriv q s)) =
      deriv q from funext fun _ ↦ rfl]
  ring

/-- The $\lambda$-component Euler--Lagrange expression of `exampleLagrangeMultiplier3` equals
$\dot{\phi}(t) - q(t)$. -/
theorem exampleLagrangeMultiplier3_eulerLagrange_two_eq {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) (t : ℝ) :
    let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
    coordPosPartial 2 exampleLagrangeMultiplier3 (γ t, deriv γ t) -
      deriv (fun s ↦ coordVelPartial 2 exampleLagrangeMultiplier3 (γ s, deriv γ s)) t =
      deriv φ t - q t := by
  intro γ
  rw [exampleLagrangeMultiplier3_def, lagrangeMultiplier3_eulerLagrange_two_eq hφ hq hlam t]

/-- Equivalence of the Euler--Lagrange system of `exampleLagrangeMultiplier3` with
$\phi^{(4)} = 0$, $q = \dot{\phi}$, and $\lambda = -\phi^{(3)}$. -/
theorem exampleLagrangeMultiplier3_eulerLagrange_iff {φ q lam : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    (∀ t : ℝ, ∀ i : Fin 3,
      let γ : ℝ → Fin 3 → ℝ := fun s i ↦ if i = 0 then φ s else if i = 1 then q s else lam s
      coordPosPartial i exampleLagrangeMultiplier3 (γ t, deriv γ t) -
        deriv (fun s ↦ coordVelPartial i exampleLagrangeMultiplier3 (γ s, deriv γ s)) t = 0) ↔
    (∀ t : ℝ, iteratedDeriv 4 φ t = 0) ∧
      (∀ t : ℝ, q t = deriv φ t) ∧
      (∀ t : ℝ, lam t = -iteratedDeriv 3 φ t) := by
  rw [exampleLagrangeMultiplier3_def,
    lagrangeMultiplier3_eulerLagrange_iff contDiff_exampleLagrangian hφ hq hlam]
  have hmom : ∀ t : ℝ, scalarOstrogradskyMomentum exampleLagrangian φ 0 t =
      -iteratedDeriv 3 φ t := fun t ↦ by
    rw [secondOrderPhysicalMomentum_eq]
    simp only [scalarJetPartial_exampleLagrangian_one, scalarJetPartial_exampleLagrangian_two,
      jetProlongation_apply]
    rw [show (fun s : ℝ ↦ iteratedDeriv (2 : Fin 3).1 φ s) = iteratedDeriv 2 φ from rfl,
      ← iteratedDeriv_succ]
    ring
  simp_rw [exampleLagrangian_eulerLagrange_eq_zero_iff hφ, hmom]

/-- Canonical momenta of `exampleLagrangeMultiplier3`:
$P_\phi = \lambda$, $p = \dot{q}$, and $P_\lambda = 0$. -/
theorem exampleLagrangeMultiplier3_canonicalMomenta (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    canonicalMomenta exampleLagrangeMultiplier3 z 0 = z.1 2 ∧
      canonicalMomenta exampleLagrangeMultiplier3 z 1 = z.2 1 ∧
      canonicalMomenta exampleLagrangeMultiplier3 z 2 = 0 := by
  rw [exampleLagrangeMultiplier3_def]
  obtain ⟨h0, h1, h2⟩ := canonicalMomenta_lagrangeMultiplier3 exampleLagrangian z
  rw [scalarJetPartial_exampleLagrangian_two] at h1
  exact ⟨h0, h1, h2⟩

/-- The Ostrogradsky linear-in-momentum Hamiltonian
$H(P_\phi, p, q) = P_\phi q + \frac{1}{2} p^2$. -/
noncomputable def exampleLinearHamiltonian (P_phi p q : ℝ) : ℝ :=
  P_phi * q + (1 / 2 : ℝ) * p ^ 2

/-- Unfolding `exampleLinearHamiltonian`. -/
theorem exampleLinearHamiltonian_def (P_phi p q : ℝ) :
    exampleLinearHamiltonian P_phi p q = P_phi * q + (1 / 2 : ℝ) * p ^ 2 :=
  (rfl)

/-- Legendre transformation identity
$P_\phi \dot{\phi} + p \dot{q} + P_\lambda \dot{\lambda} - L_\lambda =
P_\phi q + \frac{1}{2}p^2$. -/
theorem exampleLinearHamiltonian_legendre_eq (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    canonicalMomenta exampleLagrangeMultiplier3 z 0 * z.2 0 +
      canonicalMomenta exampleLagrangeMultiplier3 z 1 * z.2 1 +
      canonicalMomenta exampleLagrangeMultiplier3 z 2 * z.2 2 -
      exampleLagrangeMultiplier3 z =
      exampleLinearHamiltonian
        (canonicalMomenta exampleLagrangeMultiplier3 z 0)
        (canonicalMomenta exampleLagrangeMultiplier3 z 1)
        (z.1 1) := by
  obtain ⟨h0, h1, h2⟩ := exampleLagrangeMultiplier3_canonicalMomenta z
  rw [h0, h1, h2, exampleLagrangeMultiplier3_apply, exampleLinearHamiltonian_def]
  ring

/-- The linear-in-momentum Hamiltonian `exampleLinearHamiltonian` is unbounded from below
whenever $q \neq 0$. -/
theorem exampleLinearHamiltonian_not_bddBelow (B : ℝ) :
    ∃ P_phi p q : ℝ, q ≠ 0 ∧ exampleLinearHamiltonian P_phi p q < B := by
  refine ⟨-|B| - 1, 0, 1, one_ne_zero, ?_⟩
  rw [exampleLinearHamiltonian_def]
  linarith [neg_abs_le B]

end LinearPhysicalMomenta

end Papers.arxiv_2211_14319
