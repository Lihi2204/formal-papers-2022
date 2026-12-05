module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya, "Koopman-based Policy Iteration for Robust
Optimal Control", arXiv:2204.10987 (v1), https://arxiv.org/abs/2204.10987v1. Original paper
copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Autonomous Flows, Koopman Generators, and Integral-Resolvent Identities

This module develops the continuous-time autonomous flow and Koopman generator foundation for
Section II.A and the Barbalat / integral-Koopman proof step of Section III of Krolicki, Sutavani,
and Vaidya, *Koopman-based Policy Iteration for Robust Optimal Control* (`arXiv:2204.10987v1`).

## Main declarations

* `Papers.arxiv_2204_10987.IsAutonomousFlow`: a one-parameter semiflow whose forward orbits
  solve the autonomous ODE $\dot{x} = f(x)$ on $[0, \infty)$.
* `Papers.arxiv_2204_10987.koopmanGen`: the directional-derivative Koopman generator
  $(\mathcal{K}_f \varphi)(x) = \langle f(x), \nabla \varphi(x) \rangle$.
* `Papers.arxiv_2204_10987.IsAutonomousFlow.hasKoopmanGenerator`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_div_sub_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.koopmanGen_koopmanOp_eq`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_koopmanOp_eq_gen`: infinitesimal
  generator limit and Kolmogorov / Koopman evolution equations along autonomous flows.
* `Papers.arxiv_2204_10987.koopmanOp_abs_le_of_bounded`: uniform bound preservation of the Koopman
  operator on bounded observables.
* `Papers.arxiv_2204_10987.IsAutonomousFlow.integral_koopmanOp_shift`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_integral_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.koopmanGen_integral_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_koopmanOp_zero_of_integrableOn`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_koopmanOp_zero_of_tendsto_intervalIntegral`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.integral_hasDerivWithinAt_koopmanOp_eq`:
  integral-resolvent identity, Barbalat vanishing criteria, and improper-integral Koopman identity.
* `Papers.arxiv_2204_10987.isAutonomousFlow_exp_scalar`,
  `Papers.arxiv_2204_10987.not_uniformContinuousOn_exp_flow`,
  `Papers.arxiv_2204_10987.isAutonomousFlow_matrixExp`: concrete scalar and matrix exponential
  flow witnesses, plus a counterexample showing that $C^1$ dynamics with $f(0) = 0$ do not by
  themselves force uniform continuity of forward trajectories on $[0, \infty)$.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2204.10987v1`):
* Section II.A, Eq. `\eqref{dyn_sys}` (lines 150--158): `Papers.arxiv_2204_10987.IsAutonomousFlow`
  and `Papers.arxiv_2204_10987.koopmanOp_abs_le_of_bounded`.
* Section II.A, Eq. `\eqref{K_generator}` (lines 162--165): `Papers.arxiv_2204_10987.koopmanGen`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasKoopmanGenerator`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_div_sub_koopmanOp`.
* Section II.A, Eq. `\eqref{gen}` (lines 166--169):
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.koopmanGen_koopmanOp_eq`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_koopmanOp_eq_gen`.
* Section III proof step, Eqs. `\eqref{integral}`--`\eqref{ee}` (lines 259--270):
  `Papers.arxiv_2204_10987.IsAutonomousFlow.integral_koopmanOp_shift`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.hasDerivWithinAt_integral_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.koopmanGen_integral_koopmanOp`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_koopmanOp_zero_of_integrableOn`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_koopmanOp_zero_of_tendsto_intervalIntegral`,
  `Papers.arxiv_2204_10987.IsAutonomousFlow.integral_hasDerivWithinAt_koopmanOp_eq`, and
  `Papers.arxiv_2204_10987.not_uniformContinuousOn_exp_flow`.

## Formalization Notes

In Section III (`arXiv:2204.10987v1`, line 269), the proof step invoking Barbalat's lemma states
that the solution of the closed-loop system is uniformly continuous with respect to time without
an additional boundedness or Lipschitz-in-time condition on the trajectory;
`Papers.arxiv_2204_10987.not_uniformContinuousOn_exp_flow` exhibits a $C^1$ equilibrium flow
$\dot{x} = x$ whose orbit $t \mapsto e^t$ is not uniformly continuous on $[0, \infty)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2204_10987

/-! ### 1. Autonomous flows -/

section AutonomousFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `s : ℝ → E → E` is an autonomous flow for the vector field `f : E → E` if `s` is a
one-parameter semiflow and every forward orbit `τ ↦ s τ x` has derivative `f (s t x)` within
`[0, ∞)` at every `t ≥ 0`. -/
def IsAutonomousFlow (f : E → E) (s : ℝ → E → E) : Prop :=
  Dynamics.Semigroup.IsSemiflow s ∧
    ∀ x : E, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsAutonomousFlow`. -/
lemma isAutonomousFlow_def (f : E → E) (s : ℝ → E → E) :
    IsAutonomousFlow f s =
      (Dynamics.Semigroup.IsSemiflow s ∧
        ∀ x : E, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t) := by rfl

@[simp, grind =]
lemma isAutonomousFlow_iff {f : E → E} {s : ℝ → E → E} :
    IsAutonomousFlow f s ↔
      Dynamics.Semigroup.IsSemiflow s ∧
        ∀ x : E, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t := by
  rfl

variable {f : E → E} {s : ℝ → E → E}

/-- Every autonomous flow is a one-parameter semiflow. -/
lemma IsAutonomousFlow.isSemiflow (hs : IsAutonomousFlow f s) :
    Dynamics.Semigroup.IsSemiflow s := hs.1

/-- Forward orbits of an autonomous flow satisfy the ODE `d/dt s_t(x) = f(s_t(x))` within
`[0, ∞)` at every `t ≥ 0`. -/
lemma IsAutonomousFlow.hasDerivWithinAt (hs : IsAutonomousFlow f s) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t := hs.2 x t ht

/-- At `t = 0`, the forward orbit `τ ↦ s τ x` of an autonomous flow has derivative `f x` within
`[0, ∞)`. -/
lemma IsAutonomousFlow.hasDerivWithinAt_zero (hs : IsAutonomousFlow f s) (x : E) :
    HasDerivWithinAt (fun τ ↦ s τ x) (f x) (Ici 0) 0 := by
  simpa only [hs.isSemiflow.map_zero] using hs.hasDerivWithinAt x le_rfl

/-- Forward orbits `τ ↦ s τ x` of an autonomous flow are continuous on `[0, ∞)`. -/
theorem IsAutonomousFlow.continuousOn_orbit (hs : IsAutonomousFlow f s) (x : E) :
    ContinuousOn (fun τ ↦ s τ x) (Ici (0 : ℝ)) :=
  fun _ ht ↦ (hs.hasDerivWithinAt x ht).continuousWithinAt

end AutonomousFlow

/-! ### 2. Koopman generator and calculus rules -/

section KoopmanGen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Koopman infinitesimal generator of a vector field `f : E → E` acting on a real-valued
observable `φ : E → ℝ`, defined by `(koopmanGen f φ) x = ⟪f x, gradient φ x⟫_ℝ`. -/
noncomputable def koopmanGen (f : E → E) (φ : E → ℝ) (x : E) : ℝ :=
  ⟪f x, gradient φ x⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2204_10987.koopmanGen`. -/
lemma koopmanGen_def (f : E → E) (φ : E → ℝ) :
    koopmanGen f φ = fun x ↦ ⟪f x, gradient φ x⟫_ℝ := by rfl

@[simp, grind =]
lemma koopmanGen_apply (f : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen f φ x = ⟪f x, gradient φ x⟫_ℝ := by rfl

/-- The Koopman generator `koopmanGen f φ x` agrees with the Fréchet derivative
`fderiv ℝ φ x (f x)`. -/
theorem koopmanGen_eq_fderiv (f : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen f φ x = fderiv ℝ φ x (f x) := by
  rw [koopmanGen_apply, inner_gradient_right, RCLike.conj_to_real]

/-- Symmetric inner-product form `koopmanGen f φ x = ⟪gradient φ x, f x⟫_ℝ`. -/
theorem koopmanGen_eq_inner_gradient_left (f : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen f φ x = ⟪gradient φ x, f x⟫_ℝ :=
  real_inner_comm (gradient φ x) (f x)

/-- The Koopman generator of the zero vector field vanishes identically. -/
theorem koopmanGen_zero_field (φ : E → ℝ) (x : E) :
    koopmanGen (0 : E → E) φ x = 0 := by
  simp [koopmanGen_apply]

/-- Additivity of `koopmanGen` in the vector field. -/
theorem koopmanGen_add_field (f g : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen (fun y ↦ f y + g y) φ x = koopmanGen f φ x + koopmanGen g φ x := by
  simp [koopmanGen_apply]

/-- Scalar homogeneity of `koopmanGen` in the vector field. -/
theorem koopmanGen_smul_field (c : E → ℝ) (f : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen (fun y ↦ c y • f y) φ x = c x * koopmanGen f φ x := by
  simp [koopmanGen_apply]

/-- Subtraction linearity of `koopmanGen` in the vector field. -/
theorem koopmanGen_sub_field (f g : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen (fun y ↦ f y - g y) φ x = koopmanGen f φ x - koopmanGen g φ x := by
  simp [koopmanGen_apply]

/-- Constant observables have zero Koopman generator. -/
theorem koopmanGen_const (f : E → E) (c : ℝ) (x : E) :
    koopmanGen f (fun _ ↦ c) x = 0 := by
  simp [koopmanGen_apply, gradient_fun_const]

/-- Additivity of `koopmanGen` in the observable at a point where both observables are
differentiable. -/
theorem koopmanGen_add (f : E → E) {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    koopmanGen f (fun y ↦ φ y + ψ y) x = koopmanGen f φ x + koopmanGen f ψ x := by
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, fderiv_fun_add hφ hψ]
  rfl

/-- Negation rule for `koopmanGen` in the observable. -/
theorem koopmanGen_neg (f : E → E) (φ : E → ℝ) (x : E) :
    koopmanGen f (fun y ↦ -φ y) x = -koopmanGen f φ x := by
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, fderiv_fun_neg]
  rfl

/-- Subtraction rule for `koopmanGen` in the observable at a point where both observables are
differentiable. -/
theorem koopmanGen_sub (f : E → E) {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    koopmanGen f (fun y ↦ φ y - ψ y) x = koopmanGen f φ x - koopmanGen f ψ x := by
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, fderiv_fun_sub hφ hψ]
  rfl

/-- Scalar homogeneity of `koopmanGen` in the observable at a point of differentiability. -/
theorem koopmanGen_smul (f : E → E) (c : ℝ) {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    koopmanGen f (fun y ↦ c * φ y) x = c * koopmanGen f φ x := by
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, fderiv_const_mul hφ]
  rfl

/-- Leibniz product rule for `koopmanGen` at a point where both observables are differentiable. -/
theorem koopmanGen_mul (f : E → E) {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    koopmanGen f (fun y ↦ φ y * ψ y) x =
      koopmanGen f φ x * ψ x + φ x * koopmanGen f ψ x := by
  have hmul : HasFDerivAt (fun y ↦ φ y * ψ y)
      (φ x • fderiv ℝ ψ x + ψ x • fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.mul hψ.hasFDerivAt
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, hmul.fderiv]
  change φ x * fderiv ℝ ψ x (f x) + ψ x * fderiv ℝ φ x (f x) =
    fderiv ℝ φ x (f x) * ψ x + φ x * fderiv ℝ ψ x (f x)
  ring

/-- Chain rule along a curve with a derivative within a subset `S ⊆ ℝ`: if `γ` has derivative
`f (γ t)` within `S` at `t` and `φ` is differentiable at `γ t`, then `φ ∘ γ` has derivative
`koopmanGen f φ (γ t)` within `S` at `t`. -/
theorem hasDerivWithinAt_comp_of_hasDerivWithinAt {f : E → E} {φ : E → ℝ} {γ : ℝ → E}
    {S : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (f (γ t)) S t)
    (hφ : DifferentiableAt ℝ φ (γ t)) :
    HasDerivWithinAt (fun τ ↦ φ (γ τ)) (koopmanGen f φ (γ t)) S t := by
  rw [koopmanGen_eq_fderiv]
  exact hφ.hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- Two-sided chain rule along a curve: if `γ` has derivative `f (γ t)` at `t` and `φ` is
differentiable at `γ t`, then `φ ∘ γ` has derivative `koopmanGen f φ (γ t)` at `t`. -/
theorem hasDerivAt_comp_of_hasDerivAt {f : E → E} {φ : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (f (γ t)) t) (hφ : DifferentiableAt ℝ φ (γ t)) :
    HasDerivAt (fun τ ↦ φ (γ τ)) (koopmanGen f φ (γ t)) t := by
  rw [koopmanGen_eq_fderiv]
  exact hφ.hasFDerivAt.comp_hasDerivAt t hγ

end KoopmanGen

/-! ### 3. Infinitesimal generator limit and Koopman evolution equations -/

section GeneratorEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → E} {s : ℝ → E → E}

/-- For a globally differentiable observable `φ` and an autonomous flow `s` of `f`, the
infinitesimal Koopman generator of `φ` along `s` is `koopmanGen f φ`. -/
theorem IsAutonomousFlow.hasKoopmanGenerator (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    (hφ : Differentiable ℝ φ) :
    Dynamics.Semigroup.HasKoopmanGenerator s φ (koopmanGen f φ) := by
  intro x
  have h := hasDerivWithinAt_comp_of_hasDerivWithinAt (f := f) (φ := φ)
    (hs.hasDerivWithinAt x le_rfl) (hφ (s 0 x))
  simpa only [hs.isSemiflow.map_zero] using h

/-- Pointwise right-hand difference-quotient limit for the Koopman infinitesimal generator:
`((U_t φ)(x) - φ(x)) / t → koopmanGen f φ x` as `t → 0⁺`. -/
theorem IsAutonomousFlow.tendsto_div_sub_koopmanOp (hs : IsAutonomousFlow f s) {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    Tendsto (fun t : ℝ ↦ (Dynamics.Semigroup.koopmanOp s t φ x - φ x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (koopmanGen f φ x)) := by
  have h0 : HasDerivWithinAt (fun τ ↦ φ (s τ x)) (koopmanGen f φ x) (Ici (0 : ℝ)) 0 := by
    have h := hasDerivWithinAt_comp_of_hasDerivWithinAt (f := f) (φ := φ)
      (hs.hasDerivWithinAt x le_rfl) (by rwa [hs.isSemiflow.map_zero])
    simpa only [hs.isSemiflow.map_zero] using h
  have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) \ {0} := fun _ ht ↦ ⟨le_of_lt ht, ne_of_gt ht⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp h0).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  refine hslope.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, hs.isSemiflow.map_zero]

/-- Along an autonomous flow `s`, the time derivative of `τ ↦ (U_τ φ)(x)` within `[0, ∞)` at
`t ≥ 0` equals `(U_t (koopmanGen f φ))(x)` whenever `φ` is differentiable at `s t x`. -/
theorem IsAutonomousFlow.hasDerivWithinAt_koopmanOp (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    {x : E} {t : ℝ} (ht : 0 ≤ t) (hφ : DifferentiableAt ℝ φ (s t x)) :
    HasDerivWithinAt (fun τ ↦ Dynamics.Semigroup.koopmanOp s τ φ x)
      (Dynamics.Semigroup.koopmanOp s t (koopmanGen f φ) x) (Ici 0) t := by
  simpa only [Dynamics.Semigroup.koopmanOp_apply] using
    hasDerivWithinAt_comp_of_hasDerivWithinAt (hs.hasDerivWithinAt x ht) hφ

/-- Commutation of the Koopman generator with the time-`t` Koopman operator:
`koopmanGen f (U_t φ) x = (U_t (koopmanGen f φ)) x` for `t ≥ 0`, whenever `s t` is differentiable
at `x` and `φ` is differentiable at `s t x`. -/
theorem IsAutonomousFlow.koopmanGen_koopmanOp_eq (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    {x : E} {t : ℝ} (ht : 0 ≤ t) (hst : DifferentiableAt ℝ (s t) x)
    (hφ : DifferentiableAt ℝ φ (s t x)) :
    koopmanGen f (Dynamics.Semigroup.koopmanOp s t φ) x =
      Dynamics.Semigroup.koopmanOp s t (koopmanGen f φ) x := by
  have hγ : HasDerivWithinAt (fun τ ↦ s τ (s t x)) (f (s t x)) (Ici 0) 0 :=
    hs.hasDerivWithinAt_zero (s t x)
  have hγ' : HasDerivWithinAt (fun τ ↦ s t (s τ x)) (f (s t x)) (Ici 0) 0 :=
    hγ.congr (fun τ hτ ↦ hs.isSemiflow.map_comm ht hτ x) (hs.isSemiflow.map_comm ht le_rfl x)
  have hst0 : HasFDerivAt (s t) (fderiv ℝ (s t) x) (s 0 x) := by
    simpa only [hs.isSemiflow.map_zero] using hst.hasFDerivAt
  have hcomp_s : HasDerivWithinAt (fun τ ↦ s t (s τ x)) (fderiv ℝ (s t) x (f x)) (Ici 0) 0 :=
    hst0.comp_hasDerivWithinAt (0 : ℝ) (hs.hasDerivWithinAt_zero x)
  have hds : fderiv ℝ (s t) x (f x) = f (s t x) :=
    (hcomp_s.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hγ'.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  have hfderiv : fderiv ℝ (fun y ↦ φ (s t y)) x =
      (fderiv ℝ φ (s t x)).comp (fderiv ℝ (s t) x) :=
    (hφ.hasFDerivAt.comp x hst.hasFDerivAt).fderiv
  change koopmanGen f (fun y ↦ φ (s t y)) x = koopmanGen f φ (s t x)
  rw [koopmanGen_eq_fderiv, koopmanGen_eq_fderiv, hfderiv, ContinuousLinearMap.comp_apply, hds]

/-- Koopman evolution equation `(d/dt)(U_t φ)(x) = (K_f (U_t φ))(x)` within `[0, ∞)` at `t ≥ 0`. -/
theorem IsAutonomousFlow.hasDerivWithinAt_koopmanOp_eq_gen (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    {x : E} {t : ℝ} (ht : 0 ≤ t) (hst : DifferentiableAt ℝ (s t) x)
    (hφ : DifferentiableAt ℝ φ (s t x)) :
    HasDerivWithinAt (fun τ ↦ Dynamics.Semigroup.koopmanOp s τ φ x)
      (koopmanGen f (Dynamics.Semigroup.koopmanOp s t φ) x) (Ici 0) t := by
  rw [hs.koopmanGen_koopmanOp_eq ht hst hφ]
  exact hs.hasDerivWithinAt_koopmanOp ht hφ

end GeneratorEvolution

section BoundedObservable

/-- If an observable `φ : X → ℝ` is uniformly bounded by `C`, then every Koopman pullback
`koopmanOp s t φ` is uniformly bounded by `C`. -/
theorem koopmanOp_abs_le_of_bounded {X : Type*} {s : ℝ → X → X} {φ : X → ℝ} {C : ℝ}
    (hφ : ∀ y : X, |φ y| ≤ C) (t : ℝ) (x : X) :
    |Dynamics.Semigroup.koopmanOp s t φ x| ≤ C :=
  hφ (s t x)

end BoundedObservable

/-! ### 4. Integral-resolvent identity and Barbalat vanishing -/

section IntegralResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {s : ℝ → E → E}

/-- Time-shift identity for the infinite-horizon Koopman integral: for `h ≥ 0` and an observable
integrable along the forward orbit of `x`, shifting the starting state to `s h x` subtracts the
finite-horizon integral over `[0, h]`. -/
theorem IsAutonomousFlow.integral_koopmanOp_shift (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    {x : E} {h : ℝ} (hh : 0 ≤ h)
    (hint : IntegrableOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ioi (0 : ℝ)) volume) :
    (∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ (s h x)) -
      (∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ x) =
      -(∫ t in (0 : ℝ)..h, Dynamics.Semigroup.koopmanOp s t φ x) := by
  let g : ℝ → ℝ := fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x
  have hshift_eq : EqOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ (s h x))
      (fun t ↦ g (t + h)) (Ioi (0 : ℝ)) := fun t ht ↦ by
    change φ (s t (s h x)) = φ (s (t + h) x)
    rw [hs.isSemiflow.map_add (le_of_lt ht) hh x]
  have hshift : ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ (s h x) =
      ∫ u in Ioi h, g u := by
    have hme : MeasurableEmbedding (fun t : ℝ ↦ t + h) :=
      (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding
    have hpre : (fun t : ℝ ↦ t + h) ⁻¹' Ioi h = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_preimage, mem_Ioi]
      exact ⟨fun ht ↦ by linarith, fun ht ↦ by linarith⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hshift_eq, ← hpre, ← hme.setIntegral_map,
      map_add_right_eq_self]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) h ∪ Ioi h := (Ioc_union_Ioi_eq_Ioi hh).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Ioc_disjoint_Ioi_same
  have hint_Ioc : IntegrableOn g (Ioc (0 : ℝ) h) volume :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint_Ioi : IntegrableOn g (Ioi h) volume :=
    hint.mono_set (Ioi_subset_Ioi hh)
  have hadd : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc (0 : ℝ) h, g t) + ∫ t in Ioi h, g t := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi]
  rw [hshift, hadd, intervalIntegral.integral_of_le hh]
  ring

/-- Right derivative at `h = 0` of the infinite-horizon Koopman value integral along the forward
orbit of `x`: `(d/dh)|_{h=0^+} V(s_h(x)) = -φ(x)`. -/
theorem IsAutonomousFlow.hasDerivWithinAt_integral_koopmanOp (hs : IsAutonomousFlow f s)
    {φ : E → ℝ} {x : E}
    (hcont : ContinuousOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ici (0 : ℝ)))
    (hint : IntegrableOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ioi (0 : ℝ)) volume) :
    HasDerivWithinAt
      (fun h ↦ ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ (s h x))
      (-φ x) (Ici (0 : ℝ)) 0 := by
  let g : ℝ → ℝ := fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x
  let V0 : ℝ := ∫ t in Ioi (0 : ℝ), g t
  have hftc : HasDerivWithinAt (fun h ↦ ∫ t in (0 : ℝ)..h, g t) (g 0) (Ici (0 : ℝ)) 0 := by
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] (0 : ℝ)) volume :=
      (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
    have hcont0 : ContinuousWithinAt g (Ioi (0 : ℝ)) 0 :=
      (hcont 0 le_rfl).mono Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (a := (0 : ℝ)) (b := (0 : ℝ)) (f := g) (s := Ici (0 : ℝ)) (t := Ioi (0 : ℝ))
      IntervalIntegrable.refl hmeas hcont0
  have hneg : HasDerivWithinAt (fun h ↦ V0 - ∫ t in (0 : ℝ)..h, g t) (-g 0) (Ici (0 : ℝ)) 0 := by
    simpa only [zero_sub] using
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) V0).fun_sub hftc
  have hg0 : g 0 = φ x := by
    simp only [g, Dynamics.Semigroup.koopmanOp_apply, hs.isSemiflow.map_zero]
  rw [hg0] at hneg
  refine hneg.congr (fun h hh ↦ ?_) ?_
  · have hshift := hs.integral_koopmanOp_shift hh hint
    dsimp only [V0, g] at hshift ⊢
    linarith
  · simp [V0, g, hs.isSemiflow.map_zero]

end IntegralResolvent

section KoopmanBarbalat

variable {X : Type*} {s : ℝ → X → X}

/-- Barbalat vanishing for a Koopman orbit ($L^1$ + uniform continuity form): if
`t ↦ (U_t φ)(x)` is integrable on `(0, ∞)` and uniformly continuous on `[0, ∞)`, then
`(U_t φ)(x) → 0` as `t → +∞`. -/
theorem IsAutonomousFlow.tendsto_koopmanOp_zero_of_integrableOn {φ : X → ℝ} {x : X}
    (hint : IntegrableOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ioi (0 : ℝ)) volume)
    (huc : UniformContinuousOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ici (0 : ℝ))) :
    Tendsto (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) atTop (𝓝 0) :=
  ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hint) huc

/-- Barbalat vanishing for a Koopman orbit (improper-integral convergence form): if
`t ↦ (U_t φ)(x)` is uniformly continuous on `[0, ∞)` and its finite-horizon integral
`T ↦ ∫₀ᵀ (U_t φ)(x) dt` converges to a finite limit `L` as `T → +∞`, then `(U_t φ)(x) → 0` as
`t → +∞`. -/
theorem IsAutonomousFlow.tendsto_koopmanOp_zero_of_tendsto_intervalIntegral
    {φ : X → ℝ} {x : X} {L : ℝ}
    (hlim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Dynamics.Semigroup.koopmanOp s t φ x)
      atTop (𝓝 L))
    (huc : UniformContinuousOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ici (0 : ℝ))) :
    Tendsto (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x
  let G : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, g t
  have hcont_g : ContinuousOn g (Ici (0 : ℝ)) := huc.continuousOn
  have hG_deriv : ∀ T ≥ (0 : ℝ), HasDerivWithinAt G (g T) (Ici T) T := fun T hT ↦ by
    have hint_0T : IntervalIntegrable g volume 0 T :=
      (hcont_g.mono (fun t ht ↦ by
        rw [Set.uIcc_of_le hT] at ht; exact ht.1)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] T) volume := by
      have hsub : Ioi T ⊆ Ici (0 : ℝ) := fun _ ht ↦ hT.trans (le_of_lt ht)
      exact (hcont_g.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi T
    have hcontT : ContinuousWithinAt g (Ioi T) T :=
      (hcont_g T hT).mono (fun _ ht ↦ hT.trans (le_of_lt ht))
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (a := (0 : ℝ)) (b := T) (f := g) (s := Ici T) (t := Ioi T) hint_0T hmeas hcontT
  have hG_cont : ContinuousOn G (Ici (0 : ℝ)) := fun T hT ↦ by
    have hT0 : (0 : ℝ) ≤ T := hT
    have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
    have hint_cc : IntegrableOn g (uIcc (0 : ℝ) (T + 1)) volume := by
      rw [Set.uIcc_of_le hT1]
      exact (hcont_g.mono Icc_subset_Ici_self).integrableOn_Icc
    have hcont_Icc : ContinuousOn G (Icc (0 : ℝ) (T + 1)) := by
      simpa only [Set.uIcc_of_le hT1] using
        intervalIntegral.continuousOn_primitive_interval hint_cc
    have hmem : Icc (0 : ℝ) (T + 1) ∈ 𝓝[Ici (0 : ℝ)] T :=
      mem_nhdsWithin.mpr ⟨Iio (T + 1), isOpen_Iio, lt_add_one T,
        fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
    exact (hcont_Icc T ⟨hT0, by linarith⟩).mono_of_mem_nhdsWithin hmem
  exact ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hG_cont hlim hG_deriv huc

end KoopmanBarbalat

section IntegralResolventHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → E} {s : ℝ → E → E}

/-- Generator equation for the infinite-horizon Koopman value integral: if
`V(y) = ∫₀^∞ (U_t φ)(y) dt` is differentiable at `x`, `t ↦ (U_t φ)(x)` is continuous on `[0, ∞)`,
and `t ↦ (U_t φ)(x)` is integrable on `(0, ∞)`, then `(koopmanGen f V) x = -φ x`. -/
theorem IsAutonomousFlow.koopmanGen_integral_koopmanOp (hs : IsAutonomousFlow f s) {φ : E → ℝ}
    {x : E}
    (hcont : ContinuousOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ici (0 : ℝ)))
    (hint : IntegrableOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ioi (0 : ℝ)) volume)
    (hV : DifferentiableAt ℝ
      (fun y ↦ ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ y) x) :
    koopmanGen f (fun y ↦ ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ y) x = -φ x := by
  let V : E → ℝ := fun y ↦ ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t φ y
  have h1 : HasDerivWithinAt (fun h ↦ V (s h x)) (koopmanGen f V x) (Ici (0 : ℝ)) 0 := by
    have h := hasDerivWithinAt_comp_of_hasDerivWithinAt (f := f) (φ := V)
      (hs.hasDerivWithinAt x le_rfl) (by rwa [hs.isSemiflow.map_zero])
    simpa only [hs.isSemiflow.map_zero] using h
  have h2 : HasDerivWithinAt (fun h ↦ V (s h x)) (-φ x) (Ici (0 : ℝ)) 0 :=
    hs.hasDerivWithinAt_integral_koopmanOp hcont hint
  exact (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

/-- Improper-integral Koopman identity: if `t ↦ (U_t φ)(x)` vanishes at `+∞`, `φ` is differentiable
along the entire forward orbit of `x`, and `t ↦ (U_t (koopmanGen f φ))(x)` is integrable on
`(0, ∞)`, then `∫₀^∞ (U_t (koopmanGen f φ))(x) dt = -φ(x)`. -/
theorem IsAutonomousFlow.integral_hasDerivWithinAt_koopmanOp_eq (hs : IsAutonomousFlow f s)
    {φ : E → ℝ} {x : E}
    (hφ : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ φ (s t x))
    (hint : IntegrableOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t (koopmanGen f φ) x)
      (Ioi (0 : ℝ)) volume)
    (hlim : Tendsto (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) atTop (𝓝 0)) :
    ∫ t in Ioi (0 : ℝ), Dynamics.Semigroup.koopmanOp s t (koopmanGen f φ) x = -φ x := by
  let u : ℝ → ℝ := fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x
  let u' : ℝ → ℝ := fun t ↦ Dynamics.Semigroup.koopmanOp s t (koopmanGen f φ) x
  have hu_cont : ContinuousOn u (Ici (0 : ℝ)) :=
    fun t ht ↦ (hs.hasDerivWithinAt_koopmanOp ht (hφ t ht)).continuousWithinAt
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t ht ↦
    (hs.hasDerivWithinAt_koopmanOp (le_of_lt ht) (hφ t (le_of_lt ht))).hasDerivAt
      (Ici_mem_nhds ht)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := (0 : ℝ))
    (hu_cont 0 le_rfl) hu_deriv hint hlim
  simpa only [u, u', zero_sub, Dynamics.Semigroup.koopmanOp_apply, hs.isSemiflow.map_zero] using
    hftc

end IntegralResolventHilbert

/-! ### 5. Concrete flow witnesses and uniform-continuity counterexample -/

section Witnesses

/-- Scalar linear ODE witness: for any `a : ℝ`, `s t x = Real.exp (a * t) * x` is an autonomous
flow for `f x = a * x`. -/
theorem isAutonomousFlow_exp_scalar (a : ℝ) :
    IsAutonomousFlow (fun x : ℝ ↦ a * x) (fun t x ↦ Real.exp (a * t) * x) := by
  refine ⟨⟨fun x ↦ by simp, fun s t _ _ x ↦ ?_⟩, fun x t _ ↦ ?_⟩
  · dsimp only
    rw [mul_add, Real.exp_add, mul_assoc]
  · have hderiv : HasDerivAt (fun τ : ℝ ↦ Real.exp (a * τ) * x)
        (a * (Real.exp (a * t) * x)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (a * τ)) (a * Real.exp (a * t)) t := by
        simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul a).exp
      simpa only [mul_assoc] using h1.mul_const x
    exact hderiv.hasDerivWithinAt

/-- Sharpness witness for the Barbalat uniform-continuity step: the linear vector field
`f = id : ℝ → ℝ` is `C^1` with equilibrium `f 0 = 0` and autonomous flow `s t x = exp t * x`, yet
its forward trajectory `t ↦ exp t * 1` is not uniformly continuous on `[0, ∞)`. -/
theorem not_uniformContinuousOn_exp_flow :
    ContDiff ℝ 1 (id : ℝ → ℝ) ∧ (id : ℝ → ℝ) 0 = 0 ∧
      IsAutonomousFlow (id : ℝ → ℝ) (fun t x ↦ Real.exp t * x) ∧
      ¬ UniformContinuousOn (fun t : ℝ ↦ Real.exp t * (1 : ℝ)) (Ici (0 : ℝ)) := by
  refine ⟨contDiff_id, rfl, ?_, ?_⟩
  · have h1 := isAutonomousFlow_exp_scalar (1 : ℝ)
    convert h1 using 1
    · ext x; simp
    · ext t x; simp
  · intro huc
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc 1 zero_lt_one
    set h : ℝ := δ / 2 with hh_def
    have hh_pos : 0 < h := half_pos hδ
    have heh : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh_pos)
    set t : ℝ := max 0 (Real.log (2 / (Real.exp h - 1)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hth0 : 0 ≤ t + h := add_nonneg ht0 hh_pos.le
    have hdist : dist (t + h) t < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos, hh_def]
      linarith
    have hlt := hclose (t + h) hth0 t ht0 hdist
    have hexp_ge : 2 / (Real.exp h - 1) ≤ Real.exp t := by
      have hlog : Real.log (2 / (Real.exp h - 1)) ≤ t := le_max_right _ _
      calc 2 / (Real.exp h - 1) = Real.exp (Real.log (2 / (Real.exp h - 1))) :=
            (Real.exp_log (div_pos two_pos heh)).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr hlog
    have hdiff : Real.exp (t + h) * 1 - Real.exp t * 1 = Real.exp t * (Real.exp h - 1) := by
      rw [mul_one, mul_one, Real.exp_add]; ring
    have hge2 : 2 ≤ Real.exp t * (Real.exp h - 1) := by
      calc (2 : ℝ) = (2 / (Real.exp h - 1)) * (Real.exp h - 1) := by field_simp [heh.ne']
        _ ≤ Real.exp t * (Real.exp h - 1) := mul_le_mul_of_nonneg_right hexp_ge heh.le
    rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity)] at hlt
    linarith

/-- Finite-dimensional linear ODE witness on Euclidean space: for any square matrix
`A : Matrix (Fin n) (Fin n) ℝ`, `s t x = (NormedSpace.exp (t • A)).toEuclideanLin x` is an
autonomous flow for `x ↦ A.toEuclideanLin x`, and each time-`t` flow map is globally
differentiable. -/
theorem isAutonomousFlow_matrixExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAutonomousFlow
        (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x)
        (fun t x ↦ (NormedSpace.exp (t • A)).toEuclideanLin x) ∧
      ∀ t : ℝ, Differentiable ℝ
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (NormedSpace.exp (t • A)).toEuclideanLin x) := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  have hclm_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      (NormedSpace.exp (t • A)).toEuclideanLin x = NormedSpace.exp (t • B) x := by
    intro t x
    have hmap : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp (t • A)) =
        NormedSpace.exp (t • B) := by
      let φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toAlgHom
      let ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
          Matrix (Fin n) (Fin n) ℝ :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
      have hψφ : ∀ M : Matrix (Fin n) (Fin n) ℝ, ψ (φ M) = M := fun M ↦
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_apply M
      have hφψ : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), φ (ψ L) = L :=
        fun L ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply L
      have hsumL : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (φ (t • A)) ^ k)
          (NormedSpace.exp (φ (t • A))) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (φ (t • A))
      have hsumM : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • A) ^ k)
          (ψ (NormedSpace.exp (φ (t • A)))) := by
        refine (hsumL.map ψ.toAddMonoidHom ψ.continuous_of_finiteDimensional).congr_fun fun k ↦ ?_
        symm
        change ψ (((k.factorial : ℝ)⁻¹) • (φ (t • A)) ^ k) =
          ((k.factorial : ℝ)⁻¹) • (t • A) ^ k
        rw [map_smul, ← map_pow φ, hψφ]
      have hexp_eq : φ (NormedSpace.exp (t • A)) = NormedSpace.exp (t • B) := by
        rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (t • A), hsumM.tsum_eq, hφψ, map_smul φ t A]
        rfl
      exact hexp_eq
    rw [← Matrix.toEuclideanCLM_apply, hmap]
  refine ⟨⟨⟨fun x ↦ ?_, fun s t _ _ x ↦ ?_⟩, fun x t _ ↦ ?_⟩, fun t ↦ ?_⟩
  · simp
  · simp only [hclm_eq]
    exact ContinuousLinearMap.exp_add_smul_apply B s t x
  · have hderiv : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B) x)
        (B (NormedSpace.exp (t • B) x)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B))
          (B * NormedSpace.exp (t • B)) t :=
        hasDerivAt_exp_smul_const' B t
      have h2 := h1.clm_apply (hasDerivAt_const t x)
      simpa only [ContinuousLinearMap.map_zero, add_zero, mul_apply_eq_comp] using h2
    refine hderiv.hasDerivWithinAt.congr (fun τ _ ↦ hclm_eq τ x) (hclm_eq t x) |>.congr_deriv ?_
    dsimp only
    rw [hclm_eq t x]
    exact (Matrix.toEuclideanCLM_apply A (NormedSpace.exp (t • B) x)).symm
  · have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (NormedSpace.exp (t • A)).toEuclideanLin x) =
        fun x ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp (t • A)) x := by
      ext x i
      exact (congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp)
        (Matrix.toEuclideanCLM_apply (NormedSpace.exp (t • A)) x)) i).symm
    rw [heq]
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp (t • A))).differentiable

end Witnesses

end Papers.arxiv_2204_10987
