module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Fast Initial Transient Boundary-Layer Justification

Formalization of the temporal boundary-layer analysis in Appendix B of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217`), justifying the quasi-steady chemoattractant equations
used in the microfluidic applications of Section 3.

## Main declarations

* `IsTransientChemoPDESol`, `IsOuterChemoODESol`: unified chemoattractant transport PDE
  $v_t = \Pi_3 v_{xx} - \mu \Pi_3 \lambda v^\zeta$ and quasi-steady outer ODE
  $v_{xx} = \mu \lambda v^\zeta$ on $[0, 1]$ with Dirichlet boundary data $\psi_1, \psi_2$.
* `outerLinearSol`, `outerQuadSol`, `outerHyperbolicSol`, `outerSinhSol`, `outerCoshSol`:
  closed-form outer solutions across the regimes $(\mu, \zeta) \in \{(0,0), (1,0), (1,1)\}$.
* `IsInnerChemoSol`, `IsResidualDirichletSol`, `isTransientChemoPDESol_rescaled_iff`,
  `isInnerChemoSol_add_iff_isResidualDirichletSol`: inner timescale rescaling $\tau = \Pi_3 t$ and
  exact residual reduction $v^{\mathrm{in}}(\tau, x) = v^{\mathrm{out}}(0, x) + q(\tau, x)$.
* `transientEigenvalue`, `transientModalCoeff`, `transientRemainder`,
  `hasDerivAt_transientModalCoeff`, `eq_transientModalCoeff_of_hasDerivWithinAt`,
  `integral_dirichletSineMode_mul_deriv_deriv`,
  `fourierSineMode_eq_transientModalCoeff_of_isResidualDirichletSol`,
  `isResidualDirichletSol_eq_transientRemainder`: Dirichlet Fourier sine modal ODE via double
  integration by parts and uniqueness via $L^2((0, 1))$ sine completeness.
* `abs_transientRemainder_le_of_summable_abs`, `abs_transientRemainder_le_of_summable_sq`,
  `isBigO_transientRemainder_of_summable_sq`, `compositeTransientSol`,
  `abs_compositeTransientSol_sub_vOut_le`, `abs_compositeTransientSol_sub_vOut_le_of_pde`:
  $\ell^1$ and $\ell^2$ exponential decay bounds and composite matched asymptotic approximation
  $v(t, x) - v^{\mathrm{out}}(t, x) = \mathcal{O}(\exp(-\pi^2 \Pi_3 t))$.

## Source correspondence

- `template_v1.2.tex`, Appendix B (lines 1226–1268) and Section 3
  outer formulas (`\eqref{vout1}`, `\eqref{vout2}`, `\eqref{vout3}`, `\eqref{vout4}`).

## Formalization Notes

None for Appendix B.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_14217

open Filter MeasureTheory Set Topology
open scoped Asymptotics Interval Real

/-! ### Unified chemoattractant PDE and quasi-steady outer ODE -/

section OuterAndUnifiedPDE

/-- Classical solution predicate for the unified chemoattractant PDE
$v_t = \Pi_3 v_{xx} - \mu \Pi_3 \lambda v^\zeta$ on `I × Ω` with Dirichlet boundary conditions
$v(t, 0) = \psi_1(t)$, $v(t, 1) = \psi_2(t)$ on `I`, and initial condition $v(0, x) = v_0(x)$ on
`Ω`. -/
def IsTransientChemoPDESol (pi3 lam μ ζ : ℝ) (ψ₁ ψ₂ v₀ : ℝ → ℝ) (I Ω : Set ℝ)
    (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧
    DifferentiableAt ℝ (fun y ↦ v t y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ v t y)) x ∧
    deriv (fun s ↦ v s x) t =
      pi3 * deriv (deriv (fun y ↦ v t y)) x - μ * pi3 * lam * (v t x) ^ ζ) ∧
  (∀ t ∈ I, v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t) ∧
  (∀ x ∈ Ω, v 0 x = v₀ x)

/-- Characterization of `IsTransientChemoPDESol`. -/
@[simp, grind =]
theorem isTransientChemoPDESol_iff (pi3 lam μ ζ : ℝ) (ψ₁ ψ₂ v₀ : ℝ → ℝ) (I Ω : Set ℝ)
    (v : ℝ → ℝ → ℝ) :
    IsTransientChemoPDESol pi3 lam μ ζ ψ₁ ψ₂ v₀ I Ω v ↔
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧
        DifferentiableAt ℝ (fun y ↦ v t y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ v t y)) x ∧
        deriv (fun s ↦ v s x) t =
          pi3 * deriv (deriv (fun y ↦ v t y)) x - μ * pi3 * lam * (v t x) ^ ζ) ∧
      (∀ t ∈ I, v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t) ∧
      (∀ x ∈ Ω, v 0 x = v₀ x) := Iff.rfl

/-- Negative witness: the constant function `1` does not satisfy `IsTransientChemoPDESol` when
`pi3 ≠ 0`, `lam ≠ 0`, and `μ = 1`. -/
theorem not_isTransientChemoPDESol_const_one {pi3 lam ζ : ℝ} (hpi : pi3 ≠ 0) (hlam : lam ≠ 0)
    (ψ₁ ψ₂ v₀ : ℝ → ℝ) :
    ¬ IsTransientChemoPDESol pi3 lam 1 ζ ψ₁ ψ₂ v₀ (Ici 0) (Ioo 0 1) (fun _ _ ↦ 1) := by
  intro h
  have hpde := ((isTransientChemoPDESol_iff _ _ _ _ _ _ _ _ _ _).1 h).1 0 le_rfl
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) = -pi3 * lam := by
    simpa [deriv_const, Real.one_rpow] using hpde.2.2.2
  have hmul : pi3 * lam = 0 := by linarith
  exact (mul_eq_zero.1 hmul).elim hpi hlam

/-- Leading-order outer quasi-steady boundary-value problem
$v_{xx} = \mu \lambda v^\zeta$ on $(0, 1)$ for $t \ge 0$, with $v(t, 0) = \psi_1(t)$ and
$v(t, 1) = \psi_2(t)$. -/
def IsOuterChemoODESol (lam μ ζ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (vOut : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    (∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ vOut t y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ vOut t y)) x ∧
      deriv (deriv (fun y ↦ vOut t y)) x = μ * lam * (vOut t x) ^ ζ) ∧
    vOut t 0 = ψ₁ t ∧ vOut t 1 = ψ₂ t

/-- Characterization of `IsOuterChemoODESol`. -/
@[simp, grind =]
theorem isOuterChemoODESol_iff (lam μ ζ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (vOut : ℝ → ℝ → ℝ) :
    IsOuterChemoODESol lam μ ζ ψ₁ ψ₂ vOut ↔
      ∀ t ∈ Ici (0 : ℝ),
        (∀ x ∈ Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (fun y ↦ vOut t y) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ vOut t y)) x ∧
          deriv (deriv (fun y ↦ vOut t y)) x = μ * lam * (vOut t x) ^ ζ) ∧
        vOut t 0 = ψ₁ t ∧ vOut t 1 = ψ₂ t := Iff.rfl

/-- Negative witness: the constant function `1` is not an outer solution in regime `(1, 0)` when
`lam ≠ 0`. -/
theorem not_isOuterChemoODESol_const_one_zero {lam : ℝ} (hlam : lam ≠ 0) (ψ₁ ψ₂ : ℝ → ℝ) :
    ¬ IsOuterChemoODESol lam 1 0 ψ₁ ψ₂ (fun _ _ ↦ 1) := by
  intro h
  have hode := ((isOuterChemoODESol_iff _ _ _ _ _ _).1 h 0 le_rfl).1
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) = lam := by simpa [deriv_const, Real.rpow_zero] using hode.2.2
  exact hlam h0.symm

/-- Closed-form outer solution in the no-consumption regime $(\mu, \zeta) = (0, 0)$:
$v^{\mathrm{out}}(t, x) = (\psi_2(t) - \psi_1(t)) x + \psi_1(t)$. -/
def outerLinearSol (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (ψ₂ t - ψ₁ t) * x + ψ₁ t

/-- Definitional expansion of `outerLinearSol`. -/
theorem outerLinearSol_def (ψ₁ ψ₂ : ℝ → ℝ) :
    outerLinearSol ψ₁ ψ₂ = fun t x ↦ (ψ₂ t - ψ₁ t) * x + ψ₁ t := rfl

/-- Pointwise evaluation of `outerLinearSol`. -/
@[simp, grind =]
theorem outerLinearSol_apply (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    outerLinearSol ψ₁ ψ₂ t x = (ψ₂ t - ψ₁ t) * x + ψ₁ t := rfl

/-- In regime `(0, 0)`, `outerLinearSol` solves the quasi-steady outer ODE. -/
theorem isOuterChemoODESol_zero_zero (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsOuterChemoODESol lam 0 0 ψ₁ ψ₂ (outerLinearSol ψ₁ ψ₂) := by
  intro t _
  refine ⟨fun x _ ↦ ?_, by simp, by simp⟩
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ outerLinearSol ψ₁ ψ₂ t z) (ψ₂ t - ψ₁ t) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).const_mul (ψ₂ t - ψ₁ t)).add_const (ψ₁ t)
  have hder : deriv (fun y ↦ outerLinearSol ψ₁ ψ₂ t y) = fun _ ↦ ψ₂ t - ψ₁ t :=
    funext fun y ↦ (hd1 y).deriv
  refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hder]; exact differentiableAt_const _
  · rw [hder, deriv_const]; ring

/-- Closed-form outer solution in the zeroth-order consumption regime $(\mu, \zeta) = (1, 0)$:
$v^{\mathrm{out}}(t, x) = \frac{1}{2}\lambda x^2 + (\psi_2(t) - \psi_1(t) - \frac{1}{2}\lambda)x +
\psi_1(t)$. -/
def outerQuadSol (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (lam / 2) * x ^ 2 + (ψ₂ t - ψ₁ t - lam / 2) * x + ψ₁ t

/-- Definitional expansion of `outerQuadSol`. -/
theorem outerQuadSol_def (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    outerQuadSol lam ψ₁ ψ₂ =
      fun t x ↦ (lam / 2) * x ^ 2 + (ψ₂ t - ψ₁ t - lam / 2) * x + ψ₁ t := rfl

/-- Pointwise evaluation of `outerQuadSol`. -/
@[simp, grind =]
theorem outerQuadSol_apply (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    outerQuadSol lam ψ₁ ψ₂ t x =
      (lam / 2) * x ^ 2 + (ψ₂ t - ψ₁ t - lam / 2) * x + ψ₁ t := rfl

/-- In regime `(1, 0)`, `outerQuadSol` solves the quasi-steady outer ODE. -/
theorem isOuterChemoODESol_one_zero (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsOuterChemoODESol lam 1 0 ψ₁ ψ₂ (outerQuadSol lam ψ₁ ψ₂) := by
  intro t _
  refine ⟨fun x _ ↦ ?_, by simp, by simp⟩
  let c := ψ₂ t - ψ₁ t - lam / 2
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ outerQuadSol lam ψ₁ ψ₂ t z) (lam * y + c) y := fun y ↦ by
    have hsq : HasDerivAt (fun z : ℝ ↦ (lam / 2) * z ^ 2) (lam * y) y := by
      convert ((hasDerivAt_pow 2 y).const_mul (lam / 2)) using 1; ring
    have hlin : HasDerivAt (fun z : ℝ ↦ c * z) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    simpa [outerQuadSol_apply, c] using (hsq.add hlin).add_const (ψ₁ t)
  have hder : deriv (fun y ↦ outerQuadSol lam ψ₁ ψ₂ t y) = fun y ↦ lam * y + c :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (fun y ↦ lam * y + c) lam x := by
    simpa using ((hasDerivAt_id x).const_mul lam).add_const c
  refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hder]; exact hd2.differentiableAt
  · rw [hder, hd2.deriv]; simp

private lemma hasDerivAt_sinh_affine (a b x : ℝ) :
    HasDerivAt (fun z ↦ Real.sinh (a * z + b)) (a * Real.cosh (a * x + b)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 := (Real.hasDerivAt_sinh (a * x + b)).comp x h1
  rwa [mul_comm] at h2

private lemma hasDerivAt_cosh_affine (a b x : ℝ) :
    HasDerivAt (fun z ↦ Real.cosh (a * z + b)) (a * Real.sinh (a * x + b)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 := (Real.hasDerivAt_cosh (a * x + b)).comp x h1
  rwa [mul_comm] at h2

/-- Closed-form outer solution in the linear consumption regime $(\mu, \zeta) = (1, 1)$ for
$\lambda > 0$ and general Dirichlet data $\psi_1, \psi_2$:
$(\psi_1(t)\sinh(\sqrt{\lambda}(1 - x)) + \psi_2(t)\sinh(\sqrt{\lambda} x)) /
\sinh(\sqrt{\lambda})$. -/
def outerHyperbolicSol (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (ψ₁ t * Real.sinh (Real.sqrt lam * (1 - x)) + ψ₂ t * Real.sinh (Real.sqrt lam * x)) /
    Real.sinh (Real.sqrt lam)

/-- Definitional expansion of `outerHyperbolicSol`. -/
theorem outerHyperbolicSol_def (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    outerHyperbolicSol lam ψ₁ ψ₂ = fun t x ↦
      (ψ₁ t * Real.sinh (Real.sqrt lam * (1 - x)) + ψ₂ t * Real.sinh (Real.sqrt lam * x)) /
        Real.sinh (Real.sqrt lam) := rfl

/-- Pointwise evaluation of `outerHyperbolicSol`. -/
@[simp, grind =]
theorem outerHyperbolicSol_apply (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    outerHyperbolicSol lam ψ₁ ψ₂ t x =
      (ψ₁ t * Real.sinh (Real.sqrt lam * (1 - x)) + ψ₂ t * Real.sinh (Real.sqrt lam * x)) /
        Real.sinh (Real.sqrt lam) := rfl

/-- In regime `(1, 1)` with `0 < lam`, `outerHyperbolicSol` solves the quasi-steady outer ODE. -/
theorem isOuterChemoODESol_one_one {lam : ℝ} (hlam : 0 < lam) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsOuterChemoODESol lam 1 1 ψ₁ ψ₂ (outerHyperbolicSol lam ψ₁ ψ₂) := by
  set κ : ℝ := Real.sqrt lam
  have hsh : Real.sinh κ ≠ 0 := (Real.sinh_pos_iff.2 (Real.sqrt_pos.2 hlam)).ne'
  have hκsq : κ ^ 2 = lam := Real.sq_sqrt hlam.le
  intro t _
  refine ⟨fun x _ ↦ ?_, by simp [κ, hsh], by simp [κ, hsh]⟩
  let g1 : ℝ → ℝ := fun y ↦ -κ * Real.cosh (-κ * y + κ)
  let g2 : ℝ → ℝ := fun y ↦ κ * Real.cosh (κ * y + 0)
  have hd_s1 : ∀ y, HasDerivAt (fun z ↦ Real.sinh (κ * (1 - z))) (g1 y) y := fun y ↦ by
    have heq : (fun z ↦ Real.sinh (κ * (1 - z))) = fun z ↦ Real.sinh (-κ * z + κ) := by
      ext z; ring_nf
    rw [heq]
    exact hasDerivAt_sinh_affine (-κ) κ y
  have hd_s2 : ∀ y, HasDerivAt (fun z ↦ Real.sinh (κ * z)) (g2 y) y := fun y ↦ by
    have heq : (fun z ↦ Real.sinh (κ * z)) = fun z ↦ Real.sinh (κ * z + 0) := by
      ext z; ring_nf
    rw [heq]
    exact hasDerivAt_sinh_affine κ 0 y
  let d1 : ℝ → ℝ := fun y ↦ (ψ₁ t * g1 y + ψ₂ t * g2 y) / Real.sinh κ
  have hd1 : ∀ y, HasDerivAt (fun z ↦ outerHyperbolicSol lam ψ₁ ψ₂ t z) (d1 y) y := fun y ↦ by
    simpa [outerHyperbolicSol_apply, κ, d1] using
      (((hd_s1 y).const_mul (ψ₁ t)).add ((hd_s2 y).const_mul (ψ₂ t))).div_const (Real.sinh κ)
  have hder : deriv (fun y ↦ outerHyperbolicSol lam ψ₁ ψ₂ t y) = d1 :=
    funext fun y ↦ (hd1 y).deriv
  have hd_c1 : HasDerivAt g1 (κ ^ 2 * Real.sinh (-κ * x + κ)) x :=
    ((hasDerivAt_cosh_affine (-κ) κ x).const_mul (-κ)).congr_deriv (by ring)
  have hd_c2 : HasDerivAt g2 (κ ^ 2 * Real.sinh (κ * x + 0)) x :=
    ((hasDerivAt_cosh_affine κ 0 x).const_mul κ).congr_deriv (by ring)
  have hd2 : HasDerivAt d1
      ((ψ₁ t * (κ ^ 2 * Real.sinh (-κ * x + κ)) + ψ₂ t * (κ ^ 2 * Real.sinh (κ * x + 0))) /
        Real.sinh κ) x :=
    ((hd_c1.const_mul (ψ₁ t)).add (hd_c2.const_mul (ψ₂ t))).div_const (Real.sinh κ)
  refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hder]; exact hd2.differentiableAt
  · rw [hder, hd2.deriv, outerHyperbolicSol_apply, Real.rpow_one, one_mul, hκsq]
    simp only [κ, add_zero, show -Real.sqrt lam * x + Real.sqrt lam = Real.sqrt lam * (1 - x) by
      ring]
    ring

/-- Hyperbolic sine outer profile $\psi(t)\sinh(\sqrt{\lambda}x)$ for the gradient configuration in
regime `(1, 1)`. -/
def outerSinhSol (lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ψ t * Real.sinh (Real.sqrt lam * x)

/-- Definitional expansion of `outerSinhSol`. -/
theorem outerSinhSol_def (lam : ℝ) (ψ : ℝ → ℝ) :
    outerSinhSol lam ψ = fun t x ↦ ψ t * Real.sinh (Real.sqrt lam * x) := rfl

/-- Pointwise evaluation of `outerSinhSol`. -/
@[simp, grind =]
theorem outerSinhSol_apply (lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    outerSinhSol lam ψ t x = ψ t * Real.sinh (Real.sqrt lam * x) := rfl

/-- For `0 ≤ lam`, `outerSinhSol` solves the `(1, 1)` outer ODE with left boundary `0` and right
boundary `fun t ↦ ψ t * Real.sinh (Real.sqrt lam)`. -/
theorem isOuterChemoODESol_one_one_sinh {lam : ℝ} (hlam : 0 ≤ lam) (ψ : ℝ → ℝ) :
    IsOuterChemoODESol lam 1 1 (fun _ ↦ 0) (fun t ↦ ψ t * Real.sinh (Real.sqrt lam))
      (outerSinhSol lam ψ) := by
  set κ : ℝ := Real.sqrt lam
  have hκsq : κ ^ 2 = lam := Real.sq_sqrt hlam
  intro t _
  refine ⟨fun x _ ↦ ?_, by simp, by simp [κ]⟩
  have hd1 : ∀ y, HasDerivAt (fun z ↦ outerSinhSol lam ψ t z)
      (ψ t * (κ * Real.cosh (κ * y + 0))) y := fun y ↦ by
    have heq : (fun z ↦ outerSinhSol lam ψ t z) = fun z ↦ ψ t * Real.sinh (κ * z + 0) := by
      ext z; simp [outerSinhSol_apply, κ]
    rw [heq]
    exact (hasDerivAt_sinh_affine κ 0 y).const_mul (ψ t)
  have hder : deriv (fun y ↦ outerSinhSol lam ψ t y) =
      fun y ↦ ψ t * (κ * Real.cosh (κ * y + 0)) := funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (fun y ↦ ψ t * (κ * Real.cosh (κ * y + 0)))
      (ψ t * κ ^ 2 * Real.sinh (κ * x + 0)) x := by
    have heq : (fun y ↦ ψ t * (κ * Real.cosh (κ * y + 0))) =
        fun y ↦ (ψ t * κ) * Real.cosh (κ * y + 0) := by
      ext y; ring
    rw [heq]
    exact ((hasDerivAt_cosh_affine κ 0 x).const_mul (ψ t * κ)).congr_deriv (by ring)
  refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hder]; exact hd2.differentiableAt
  · rw [hder, hd2.deriv, outerSinhSol_apply, Real.rpow_one, one_mul, hκsq]
    simp only [κ, add_zero]; ring

/-- Hyperbolic cosine outer profile $\psi(t)\cosh(\sqrt{\lambda}x)$ for the symmetric configuration
in regime `(1, 1)`. -/
def outerCoshSol (lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ψ t * Real.cosh (Real.sqrt lam * x)

/-- Definitional expansion of `outerCoshSol`. -/
theorem outerCoshSol_def (lam : ℝ) (ψ : ℝ → ℝ) :
    outerCoshSol lam ψ = fun t x ↦ ψ t * Real.cosh (Real.sqrt lam * x) := rfl

/-- Pointwise evaluation of `outerCoshSol`. -/
@[simp, grind =]
theorem outerCoshSol_apply (lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    outerCoshSol lam ψ t x = ψ t * Real.cosh (Real.sqrt lam * x) := rfl

/-- For `0 ≤ lam`, `outerCoshSol` solves the `(1, 1)` outer ODE with left boundary `ψ` and right
boundary `fun t ↦ ψ t * Real.cosh (Real.sqrt lam)`. -/
theorem isOuterChemoODESol_one_one_cosh {lam : ℝ} (hlam : 0 ≤ lam) (ψ : ℝ → ℝ) :
    IsOuterChemoODESol lam 1 1 ψ (fun t ↦ ψ t * Real.cosh (Real.sqrt lam))
      (outerCoshSol lam ψ) := by
  set κ : ℝ := Real.sqrt lam
  have hκsq : κ ^ 2 = lam := Real.sq_sqrt hlam
  intro t _
  refine ⟨fun x _ ↦ ?_, by simp, by simp [κ]⟩
  have hd1 : ∀ y, HasDerivAt (fun z ↦ outerCoshSol lam ψ t z)
      (ψ t * (κ * Real.sinh (κ * y + 0))) y := fun y ↦ by
    have heq : (fun z ↦ outerCoshSol lam ψ t z) = fun z ↦ ψ t * Real.cosh (κ * z + 0) := by
      ext z; simp [outerCoshSol_apply, κ]
    rw [heq]
    exact (hasDerivAt_cosh_affine κ 0 y).const_mul (ψ t)
  have hder : deriv (fun y ↦ outerCoshSol lam ψ t y) =
      fun y ↦ ψ t * (κ * Real.sinh (κ * y + 0)) := funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (fun y ↦ ψ t * (κ * Real.sinh (κ * y + 0)))
      (ψ t * κ ^ 2 * Real.cosh (κ * x + 0)) x := by
    have heq : (fun y ↦ ψ t * (κ * Real.sinh (κ * y + 0))) =
        fun y ↦ (ψ t * κ) * Real.sinh (κ * y + 0) := by
      ext y; ring
    rw [heq]
    exact ((hasDerivAt_sinh_affine κ 0 x).const_mul (ψ t * κ)).congr_deriv (by ring)
  refine ⟨(hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hder]; exact hd2.differentiableAt
  · rw [hder, hd2.deriv, outerCoshSol_apply, Real.rpow_one, one_mul, hκsq]
    simp only [κ, add_zero]; ring

end OuterAndUnifiedPDE

/-! ### Inner rescaling and residual Dirichlet decomposition -/

section InnerAndResidual

/-- Leading-order inner boundary-layer problem in the fast timescale $\tau = \Pi_3 t$:
$v^{\mathrm{in}}_\tau = v^{\mathrm{in}}_{xx} - \mu \lambda (v^{\mathrm{in}})^\zeta$ on
$\tau \ge 0$, $x \in (0, 1)$, with frozen boundary values $\psi_1(0), \psi_2(0)$ and initial data
$v_0$. -/
def IsInnerChemoSol (lam μ ζ : ℝ) (ψ₁ ψ₂ v₀ : ℝ → ℝ) (vIn : ℝ → ℝ → ℝ) : Prop :=
  IsTransientChemoPDESol 1 lam μ ζ (fun _ ↦ ψ₁ 0) (fun _ ↦ ψ₂ 0) v₀ (Ici 0) (Ioo 0 1) vIn

/-- Characterization of `IsInnerChemoSol`. -/
@[simp, grind =]
theorem isInnerChemoSol_iff (lam μ ζ : ℝ) (ψ₁ ψ₂ v₀ : ℝ → ℝ) (vIn : ℝ → ℝ → ℝ) :
    IsInnerChemoSol lam μ ζ ψ₁ ψ₂ v₀ vIn ↔
      (∀ τ ∈ Ici (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun s ↦ vIn s x) τ ∧
        DifferentiableAt ℝ (fun y ↦ vIn τ y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vIn τ y)) x ∧
        deriv (fun s ↦ vIn s x) τ =
          deriv (deriv (fun y ↦ vIn τ y)) x - μ * lam * (vIn τ x) ^ ζ) ∧
      (∀ τ ∈ Ici (0 : ℝ), vIn τ 0 = ψ₁ 0 ∧ vIn τ 1 = ψ₂ 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, vIn 0 x = v₀ x) := by
  simp [IsInnerChemoSol, isTransientChemoPDESol_iff]

/-- Inner-timescale rescaling equivalence: for $\Pi_3 > 0$, $t \mapsto v^{\mathrm{in}}(\Pi_3 t, x)$
solves the unified PDE with frozen boundary data $\psi_1(0), \psi_2(0)$ on
$[0, \infty) \times (0, 1)$ if and only if $v^{\mathrm{in}}$ solves `IsInnerChemoSol`. -/
theorem isTransientChemoPDESol_rescaled_iff {pi3 : ℝ} (hpi : 0 < pi3) (lam μ ζ : ℝ)
    (ψ₁ ψ₂ v₀ : ℝ → ℝ) (vIn : ℝ → ℝ → ℝ) :
    IsTransientChemoPDESol pi3 lam μ ζ (fun _ ↦ ψ₁ 0) (fun _ ↦ ψ₂ 0) v₀ (Ici 0) (Ioo 0 1)
        (fun t x ↦ vIn (pi3 * t) x) ↔
      IsInnerChemoSol lam μ ζ ψ₁ ψ₂ v₀ vIn := by
  constructor
  · intro h
    rw [isTransientChemoPDESol_iff] at h
    rw [isInnerChemoSol_iff]
    refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hdt, hdx, hdxx, hpde⟩ := h.1 (τ / pi3) (div_nonneg hτ hpi.le) x hx
      have hmul : pi3 * (τ / pi3) = τ := mul_div_cancel₀ τ hpi.ne'
      have hinv : (fun s ↦ vIn s x) = fun s ↦ vIn (pi3 * (s / pi3)) x := by
        ext s; rw [mul_div_cancel₀ s hpi.ne']
      have hcomp : HasDerivAt (fun s ↦ vIn (pi3 * (s / pi3)) x)
          (deriv (fun r ↦ vIn (pi3 * r) x) (τ / pi3) * pi3⁻¹) τ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / pi3) pi3⁻¹ τ := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const pi3⁻¹
        exact hdt.hasDerivAt.comp τ hlin
      rw [hmul] at hdx hdxx hpde
      refine ⟨by rw [hinv]; exact hcomp.differentiableAt, hdx, hdxx, ?_⟩
      rw [show deriv (fun s ↦ vIn s x) τ = deriv (fun r ↦ vIn (pi3 * r) x) (τ / pi3) * pi3⁻¹
        from by rw [hinv]; exact hcomp.deriv, hpde]
      field_simp [hpi.ne']
    · simpa [mul_div_cancel₀ τ hpi.ne'] using h.2.1 (τ / pi3) (div_nonneg hτ hpi.le)
    · simpa using h.2.2 x hx
  · intro h
    rw [isInnerChemoSol_iff] at h
    rw [isTransientChemoPDESol_iff]
    refine ⟨fun t ht x hx ↦ ?_, fun t ht ↦ h.2.1 (pi3 * t) (mul_nonneg hpi.le ht),
      fun x hx ↦ by simpa using h.2.2 x hx⟩
    obtain ⟨hdτ, hdx, hdxx, hpde⟩ := h.1 (pi3 * t) (mul_nonneg hpi.le ht) x hx
    have hcomp : HasDerivAt (fun s ↦ vIn (pi3 * s) x)
        (deriv (fun r ↦ vIn r x) (pi3 * t) * pi3) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ pi3 * s) pi3 t := by
        simpa using (hasDerivAt_id t).const_mul pi3
      exact hdτ.hasDerivAt.comp t hlin
    refine ⟨hcomp.differentiableAt, hdx, hdxx, ?_⟩
    rw [hcomp.deriv, hpde]; ring

/-- Homogeneous Dirichlet reaction-diffusion PDE for the initial transient residual
$q_\tau = q_{xx} - \mu \zeta \lambda q$ on $[0, \infty) \times (0, 1)$, with $q(\tau, 0) =
q(\tau, 1) = 0$ and $q(0, x) = q_0(x)$. -/
def IsResidualDirichletSol (lam μ ζ : ℝ) (q₀ : ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ Ici (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (fun s ↦ q s x) τ ∧
    DifferentiableAt ℝ (fun y ↦ q τ y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ q τ y)) x ∧
    deriv (fun s ↦ q s x) τ =
      deriv (deriv (fun y ↦ q τ y)) x - μ * ζ * lam * q τ x) ∧
  (∀ τ ∈ Ici (0 : ℝ), q τ 0 = 0 ∧ q τ 1 = 0) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, q 0 x = q₀ x)

/-- Characterization of `IsResidualDirichletSol`. -/
@[simp, grind =]
theorem isResidualDirichletSol_iff (lam μ ζ : ℝ) (q₀ : ℝ → ℝ) (q : ℝ → ℝ → ℝ) :
    IsResidualDirichletSol lam μ ζ q₀ q ↔
      (∀ τ ∈ Ici (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun s ↦ q s x) τ ∧
        DifferentiableAt ℝ (fun y ↦ q τ y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ q τ y)) x ∧
        deriv (fun s ↦ q s x) τ =
          deriv (deriv (fun y ↦ q τ y)) x - μ * ζ * lam * q τ x) ∧
      (∀ τ ∈ Ici (0 : ℝ), q τ 0 = 0 ∧ q τ 1 = 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, q 0 x = q₀ x) := Iff.rfl

private lemma differentiableAt_add_iff_right {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ f y + g y) x ↔ DifferentiableAt ℝ g x :=
  ⟨fun hfg ↦ (hfg.sub hf).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring),
    fun hg ↦ hf.add hg⟩

private lemma deriv_add_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g y) (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y :=
  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ deriv_add (hf y hy) (hg y hy)

/-- Exact residual PDE reduction: for $\mu, \zeta \in \{0, 1\}$ (covering $(0,0), (1,0), (1,1)$),
if $v^{\mathrm{out}}_0$ solves the outer ODE at $t = 0$, then $v^{\mathrm{in}}(\tau, x) =
v^{\mathrm{out}}_0(x) + q(\tau, x)$ solves the inner PDE if and only if $q$ solves the
homogeneous Dirichlet problem $q_\tau = q_{xx} - \mu \zeta \lambda q$ with initial data
$v_0 - v^{\mathrm{out}}_0$. -/
theorem isInnerChemoSol_add_iff_isResidualDirichletSol {lam μ ζ : ℝ}
    (hμ : μ = 0 ∨ μ = 1) (hζ : ζ = 0 ∨ ζ = 1) (ψ₁ ψ₂ v₀ vOut0 : ℝ → ℝ)
    (hOut0_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ vOut0 x ∧ DifferentiableAt ℝ (deriv vOut0) x ∧
      deriv (deriv vOut0) x = μ * lam * (vOut0 x) ^ ζ)
    (hOut0_bc : vOut0 0 = ψ₁ 0 ∧ vOut0 1 = ψ₂ 0) (q : ℝ → ℝ → ℝ) :
    IsInnerChemoSol lam μ ζ ψ₁ ψ₂ v₀ (fun τ x ↦ vOut0 x + q τ x) ↔
      IsResidualDirichletSol lam μ ζ (fun x ↦ v₀ x - vOut0 x) q := by
  have hnl : ∀ a b : ℝ,
      μ * lam * (a + b) ^ ζ - μ * lam * a ^ ζ = μ * ζ * lam * b := fun a b ↦ by
    rcases hμ with rfl | rfl
    · simp
    · rcases hζ with rfl | rfl
      · simp
      · simp [Real.rpow_one]; ring
  rw [isInnerChemoSol_iff, isResidualDirichletSol_iff]
  constructor
  · rintro ⟨hpde, hbc, hic⟩
    have hq_dx : ∀ τ ∈ Ici (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ q τ y) x :=
      fun τ hτ x hx ↦ (differentiableAt_add_iff_right (hOut0_ode x hx).1).1 (hpde τ hτ x hx).2.1
    refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hdt, -, hdxx, heq⟩ := hpde τ hτ x hx
      have hdt' : DifferentiableAt ℝ (fun s ↦ q s x) τ := by
        simpa using hdt.sub (differentiableAt_const (vOut0 x))
      have hfeq := deriv_add_eventuallyEq (fun y hy ↦ (hOut0_ode y hy).1) (hq_dx τ hτ) hx
      have hsum_d : DifferentiableAt ℝ (fun y ↦ deriv vOut0 y + deriv (fun y ↦ q τ y) y) x :=
        hdxx.congr_of_eventuallyEq hfeq.symm
      have hdxx' : DifferentiableAt ℝ (deriv (fun y ↦ q τ y)) x :=
        (differentiableAt_add_iff_right (hOut0_ode x hx).2.1).1 hsum_d
      refine ⟨hdt', hq_dx τ hτ x hx, hdxx', ?_⟩
      have hder_t : deriv (fun s ↦ vOut0 x + q s x) τ = deriv (fun s ↦ q s x) τ := by simp
      have hder_xx : deriv (deriv (fun y ↦ vOut0 y + q τ y)) x =
          deriv (deriv vOut0) x + deriv (deriv (fun y ↦ q τ y)) x := by
        rw [hfeq.deriv_eq]; exact deriv_add (hOut0_ode x hx).2.1 hdxx'
      rw [hder_t, hder_xx, (hOut0_ode x hx).2.2] at heq
      linarith [hnl (vOut0 x) (q τ x)]
    · obtain ⟨h0, h1⟩ := hbc τ hτ
      exact ⟨by linarith [hOut0_bc.1], by linarith [hOut0_bc.2]⟩
    · linarith [hic x hx]
  · rintro ⟨hpde, hbc, hic⟩
    refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hdt, hdx, hdxx, heq⟩ := hpde τ hτ x hx
      have hfeq := deriv_add_eventuallyEq (fun y hy ↦ (hOut0_ode y hy).1)
        (fun y hy ↦ (hpde τ hτ y hy).2.1) hx
      have hsum_d : DifferentiableAt ℝ (fun y ↦ deriv vOut0 y + deriv (fun y ↦ q τ y) y) x :=
        (hOut0_ode x hx).2.1.add hdxx
      have hdxx' : DifferentiableAt ℝ (deriv (fun y ↦ vOut0 y + q τ y)) x :=
        hsum_d.congr_of_eventuallyEq hfeq
      refine ⟨(differentiableAt_const (vOut0 x)).add hdt, (hOut0_ode x hx).1.add hdx, hdxx', ?_⟩
      have hder_t : deriv (fun s ↦ vOut0 x + q s x) τ = deriv (fun s ↦ q s x) τ := by simp
      have hder_xx : deriv (deriv (fun y ↦ vOut0 y + q τ y)) x =
          deriv (deriv vOut0) x + deriv (deriv (fun y ↦ q τ y)) x := by
        rw [hfeq.deriv_eq]; exact deriv_add (hOut0_ode x hx).2.1 hdxx
      rw [hder_t, hder_xx, (hOut0_ode x hx).2.2, heq]
      linarith [hnl (vOut0 x) (q τ x)]
    · obtain ⟨h0, h1⟩ := hbc τ hτ
      exact ⟨by linarith [hOut0_bc.1], by linarith [hOut0_bc.2]⟩
    · linarith [hic x hx]

end InnerAndResidual

/-! ### Fourier sine modal decomposition and modal ODE -/

section ModalODE

/-- Decay rate (eigenvalue) of the $n$-th Dirichlet sine mode `dirichletSineMode n` (with spatial
wavenumber $(n + 1)\pi$): $((n + 1)^2 \pi^2 + \mu \zeta \lambda)$. -/
def transientEigenvalue (n : ℕ) (μ ζ lam : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam

/-- Definitional expansion of `transientEigenvalue`. -/
theorem transientEigenvalue_def (n : ℕ) (μ ζ lam : ℝ) :
    transientEigenvalue n μ ζ lam = ((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam := rfl

/-- Evaluation formula for `transientEigenvalue`. -/
@[simp, grind =]
theorem transientEigenvalue_apply (n : ℕ) (μ ζ lam : ℝ) :
    transientEigenvalue n μ ζ lam = ((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam := rfl

/-- Every modal eigenvalue is bounded below by the fundamental eigenvalue $\pi^2 + \mu\zeta\lambda$.
-/
theorem transientEigenvalue_ge_fundamental (n : ℕ) (μ ζ lam : ℝ) :
    π ^ 2 + μ * ζ * lam ≤ transientEigenvalue n μ ζ lam := by
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [transientEigenvalue_apply]
  nlinarith [sq_nonneg π]

/-- Gap between the $n$-th and fundamental eigenvalues:
`transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam) ≥ 2 * n * π ^ 2`. -/
theorem transientEigenvalue_sub_fundamental_ge (n : ℕ) (μ ζ lam : ℝ) :
    2 * (n : ℝ) * π ^ 2 ≤ transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam) := by
  rw [transientEigenvalue_apply]
  have hsq : 0 ≤ (n : ℝ) ^ 2 * π ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Exponentially decaying $n$-th Fourier sine modal coefficient
$q_n(\tau) = q_n^0 \exp(-((n + 1)^2 \pi^2 + \mu\zeta\lambda)\tau)$. -/
def transientModalCoeff (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  q₀ n * Real.exp (-(transientEigenvalue n μ ζ lam) * τ)

/-- Definitional expansion of `transientModalCoeff`. -/
theorem transientModalCoeff_def (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) :
    transientModalCoeff q₀ μ ζ lam n =
      fun τ ↦ q₀ n * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := rfl

/-- Pointwise evaluation of `transientModalCoeff`. -/
@[simp, grind =]
theorem transientModalCoeff_apply (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) (τ : ℝ) :
    transientModalCoeff q₀ μ ζ lam n τ =
      q₀ n * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := rfl

/-- At $\tau = 0$, `transientModalCoeff` equals the initial Fourier sine coefficient `q₀ n`. -/
theorem transientModalCoeff_zero (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) :
    transientModalCoeff q₀ μ ζ lam n 0 = q₀ n := by
  simp [transientModalCoeff_apply]

/-- Fourier sine series representation of the transient residual:
$q(\tau, x) = \sum_{n=0}^\infty q_n(\tau) \sin((n + 1)\pi x)$. -/
def transientRemainder (q₀ : ℕ → ℝ) (μ ζ lam τ x : ℝ) : ℝ :=
  ∑' n : ℕ, transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x

/-- Definitional expansion of `transientRemainder`. -/
theorem transientRemainder_def (q₀ : ℕ → ℝ) (μ ζ lam τ : ℝ) :
    transientRemainder q₀ μ ζ lam τ =
      fun x ↦ ∑' n : ℕ, transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x :=
  rfl

/-- Pointwise evaluation of `transientRemainder`. -/
@[simp, grind =]
theorem transientRemainder_apply (q₀ : ℕ → ℝ) (μ ζ lam τ x : ℝ) :
    transientRemainder q₀ μ ζ lam τ x =
      ∑' n : ℕ, transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x := rfl

/-- Each modal coefficient satisfies the exact linear ODE
$q_n'(\tau) = -((n + 1)^2\pi^2 + \mu\zeta\lambda)\, q_n(\tau)$. -/
theorem hasDerivAt_transientModalCoeff (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (transientModalCoeff q₀ μ ζ lam n)
      (-(transientEigenvalue n μ ζ lam) * transientModalCoeff q₀ μ ζ lam n τ) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(transientEigenvalue n μ ζ lam) * s)
      (-(transientEigenvalue n μ ζ lam)) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-(transientEigenvalue n μ ζ lam))
  have hexp := (hlin.exp).const_mul (q₀ n)
  refine hexp.congr_deriv ?_
  simp only [transientModalCoeff_apply]; ring

/-- Derivative formula for `transientModalCoeff`. -/
theorem deriv_transientModalCoeff (q₀ : ℕ → ℝ) (μ ζ lam : ℝ) (n : ℕ) (τ : ℝ) :
    deriv (transientModalCoeff q₀ μ ζ lam n) τ =
      -(((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam) * transientModalCoeff q₀ μ ζ lam n τ := by
  rw [(hasDerivAt_transientModalCoeff q₀ μ ζ lam n τ).deriv, transientEigenvalue_apply]

/-- Conversely, any solution on $[0, \infty)$ of the modal ODE
$q_n'(\tau) = -((n + 1)^2\pi^2 + \mu\zeta\lambda)\, q_n(\tau)$ equals
$q_n(0) \exp(-((n + 1)^2\pi^2 + \mu\zeta\lambda)\tau)$. -/
theorem eq_transientModalCoeff_of_hasDerivWithinAt {qₙ : ℝ → ℝ} {μ ζ lam : ℝ} {n : ℕ}
    (hq : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt qₙ (-(((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam) * qₙ τ) (Ici 0) τ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    qₙ τ = qₙ 0 * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := by
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (ordConnected_Ici : (Ici (0 : ℝ)).OrdConnected)
    (g := fun _ ↦ -(transientEigenvalue n μ ζ lam)) continuousOn_const
    (fun u hu ↦ by rw [smul_eq_mul]; simpa [transientEigenvalue_apply] using hq u hu)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hτ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at hsol
  simpa [mul_comm, mul_assoc] using hsol

/-- Whole-line `HasDerivAt` version of `eq_transientModalCoeff_of_hasDerivWithinAt`. -/
theorem eq_transientModalCoeff_of_hasDerivAt {qₙ : ℝ → ℝ} {μ ζ lam : ℝ} {n : ℕ}
    (hq : ∀ τ : ℝ, HasDerivAt qₙ (-(((n : ℝ) + 1) ^ 2 * π ^ 2 + μ * ζ * lam) * qₙ τ) τ)
    (τ : ℝ) :
    qₙ τ = qₙ 0 * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := by
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (ordConnected_univ : (univ : Set ℝ).OrdConnected)
    (g := fun _ ↦ -(transientEigenvalue n μ ζ lam)) continuousOn_const
    (fun u _ ↦ by
      rw [smul_eq_mul]
      exact (hq u).hasDerivWithinAt.congr_deriv (by simp [transientEigenvalue_apply]))
    (mem_univ (0 : ℝ)) (mem_univ τ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at hsol
  simpa [mul_comm, mul_assoc] using hsol

/-- Integration by parts twice on $[0, 1]$ for a $C^2$ Dirichlet function $f$ vanishing at $0$ and
$1$: $\int_0^1 \sin((n+1)\pi x) f''(x)\,dx = -((n+1)\pi)^2 \int_0^1 \sin((n+1)\pi x) f(x)\,dx$. -/
theorem integral_dirichletSineMode_mul_deriv_deriv {f : ℝ → ℝ} (n : ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn (deriv f) (Icc (0 : ℝ) 1))
    (hf''_cont : ContinuousOn (deriv (deriv f)) (Icc (0 : ℝ) 1))
    (hf_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * deriv (deriv f) x =
      -(((n : ℝ) + 1) * π) ^ 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * f x := by
  have htest := TauCeti.PDE.isDirichletTestFun_dirichletSineMode n
  have hφ_c : Continuous (TauCeti.PDE.dirichletSineMode n) := htest.1.continuous
  have hφ'_c : Continuous (deriv (TauCeti.PDE.dirichletSineMode n)) := by
    rw [funext (TauCeti.PDE.deriv_dirichletSineMode n)]; fun_prop
  have hφ''_c : Continuous (deriv (deriv (TauCeti.PDE.dirichletSineMode n))) := by
    rw [funext (TauCeti.PDE.deriv_deriv_dirichletSineMode n)]; exact continuous_const.mul hφ_c
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1)
    (u := TauCeti.PDE.dirichletSineMode n) (v := deriv f)
    (u' := deriv (TauCeti.PDE.dirichletSineMode n)) (v' := deriv (deriv f))
    (by simpa [uIcc_of_le zero_le_one] using hφ_c.continuousOn)
    (by simpa [uIcc_of_le zero_le_one] using hf'_cont)
    (fun x _ ↦ (htest.1.differentiable (by norm_num) x).hasDerivAt)
    (fun x hx ↦ (hf_diff x (by simpa using hx)).2.hasDerivAt)
    (hφ'_c.intervalIntegrable 0 1) (hf''_cont.intervalIntegrable_of_Icc zero_le_one)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1)
    (u := deriv (TauCeti.PDE.dirichletSineMode n)) (v := f)
    (u' := deriv (deriv (TauCeti.PDE.dirichletSineMode n))) (v' := deriv f)
    (by simpa [uIcc_of_le zero_le_one] using hφ'_c.continuousOn)
    (by simpa [uIcc_of_le zero_le_one] using hf_cont)
    (fun x _ ↦ (htest.1.differentiable_deriv_two x).hasDerivAt)
    (fun x hx ↦ (hf_diff x (by simpa using hx)).1.hasDerivAt)
    (hφ''_c.intervalIntegrable 0 1) (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [hibp1, htest.2.1, htest.2.2, zero_mul, zero_mul, sub_self, zero_sub,
    hibp2, hf0, hf1, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
  simp_rw [TauCeti.PDE.deriv_deriv_dirichletSineMode, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

/-- Any regular solution of `IsResidualDirichletSol` has Fourier sine modes satisfying the modal
ODE $q_n'(\tau) = -((n + 1)^2\pi^2 + \mu\zeta\lambda) q_n(\tau)$ for $\tau > 0$. -/
theorem hasDerivAt_fourierSineMode_of_isResidualDirichletSol {lam μ ζ : ℝ} {q₀ : ℝ → ℝ}
    {q : ℝ → ℝ → ℝ} (hq : IsResidualDirichletSol lam μ ζ q₀ q)
    (hq_cont : ContinuousOn q.uncurry (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ q s p.2) p.1)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_x_cont : ∀ τ ∈ Ici (0 : ℝ), ContinuousOn (deriv (fun y ↦ q τ y)) (Icc (0 : ℝ) 1))
    (hq_xx_cont : ∀ τ ∈ Ici (0 : ℝ),
      ContinuousOn (deriv (deriv (fun y ↦ q τ y))) (Icc (0 : ℝ) 1))
    (n : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q τ x)
      (-(transientEigenvalue n μ ζ lam) *
        ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q τ₀ x) τ₀ := by
  let K : Set ℝ := Icc 0 (τ₀ + 1)
  have hK_c : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn
    (hq_t_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  let s : Set ℝ := Ioo 0 (τ₀ + 1)
  have hs_nhds : s ∈ 𝓝 τ₀ := Ioo_mem_nhds hτ₀ (lt_add_one τ₀)
  have hφ_c : Continuous (TauCeti.PDE.dirichletSineMode n) :=
    (TauCeti.PDE.isDirichletTestFun_dirichletSineMode n).1.continuous
  have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable
      (fun x ↦ TauCeti.PDE.dirichletSineMode n x * q τ x) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hs_nhds] with τ hτ
    have hqτ : ContinuousOn (q τ) (Icc 0 1) :=
      hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hτ.1.le, hx⟩
    exact ((hφ_c.continuousOn.mul hqτ).aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
  have hF_int : IntervalIntegrable
      (fun x ↦ TauCeti.PDE.dirichletSineMode n x * q τ₀ x) volume 0 1 :=
    (hφ_c.continuousOn.mul (hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨hτ₀.le, hx⟩)).intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ TauCeti.PDE.dirichletSineMode n x * deriv (fun r ↦ q r x) τ₀)
      (volume.restrict (Ι 0 1)) := by
    have hqtτ : ContinuousOn (fun x ↦ deriv (fun r ↦ q r x) τ₀) (Icc 0 1) :=
      hq_t_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hτ₀.le, hx⟩
    exact ((hφ_c.continuousOn.mul hqtτ).aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ τ ∈ s,
      ‖TauCeti.PDE.dirichletSineMode n x * deriv (fun r ↦ q r x) τ‖ ≤ max M 0 := by
    filter_upwards with x hx τ hτ
    rw [uIoc_of_le zero_le_one] at hx
    have hsin : |TauCeti.PDE.dirichletSineMode n x| ≤ 1 := by
      rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
    have hqt_le : |deriv (fun r ↦ q r x) τ| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (τ, x) ⟨⟨hτ.1.le, hτ.2.le⟩, hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hsin hqt_le (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact le_max_left M 0)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ τ ∈ s,
      HasDerivAt (fun r ↦ TauCeti.PDE.dirichletSineMode n x * q r x)
        (TauCeti.PDE.dirichletSineMode n x * deriv (fun r ↦ q r x) τ) τ := by
    filter_upwards [volume.ae_ne 1] with x hne hx τ hτ
    rw [uIoc_of_le zero_le_one] at hx
    exact ((hq.1 τ hτ.1.le x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩).1.hasDerivAt).const_mul _
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have h_eq : ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * deriv (fun r ↦ q r x) τ₀ =
      -(transientEigenvalue n μ ζ lam) *
        ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q τ₀ x := by
    have hqτ₀_cont : ContinuousOn (q τ₀) (Icc 0 1) :=
      hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hτ₀.le, hx⟩
    have hint_eq : ∫ x in (0 : ℝ)..1,
          TauCeti.PDE.dirichletSineMode n x * deriv (fun r ↦ q r x) τ₀ =
        ∫ x in (0 : ℝ)..1,
          (TauCeti.PDE.dirichletSineMode n x * deriv (deriv (fun y ↦ q τ₀ y)) x -
            (μ * ζ * lam) * (TauCeti.PDE.dirichletSineMode n x * q τ₀ x)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [(hq.1 τ₀ hτ₀.le x hx).2.2.2]; ring
    have hibp := integral_dirichletSineMode_mul_deriv_deriv n (hq.2.1 τ₀ hτ₀.le).1
      (hq.2.1 τ₀ hτ₀.le).2 hqτ₀_cont (hq_x_cont τ₀ hτ₀.le) (hq_xx_cont τ₀ hτ₀.le)
      (fun x hx ↦ ⟨(hq.1 τ₀ hτ₀.le x hx).2.1, (hq.1 τ₀ hτ₀.le x hx).2.2.1⟩)
    rw [hint_eq, intervalIntegral.integral_sub
      (f := fun x ↦ TauCeti.PDE.dirichletSineMode n x * deriv (deriv (fun y ↦ q τ₀ y)) x)
      (g := fun x ↦ (μ * ζ * lam) * (TauCeti.PDE.dirichletSineMode n x * q τ₀ x))
      ((hφ_c.continuousOn.mul (hq_xx_cont τ₀ hτ₀.le)).intervalIntegrable_of_Icc zero_le_one)
      (((hφ_c.continuousOn.mul hqτ₀_cont).intervalIntegrable_of_Icc zero_le_one).const_mul _),
      intervalIntegral.integral_const_mul, hibp, transientEigenvalue_apply]
    ring
  rwa [h_eq] at hderiv

/-- Explicit modal formula for any regular solution of `IsResidualDirichletSol`:
$\int_0^1 \sin((n+1)\pi x)\, q(\tau, x)\,dx =
  (\int_0^1 \sin((n+1)\pi x)\, q_0(x)\,dx)\,\exp(-((n+1)^2\pi^2 + \mu\zeta\lambda)\tau)$
for all $\tau \ge 0$. -/
theorem fourierSineMode_eq_transientModalCoeff_of_isResidualDirichletSol {lam μ ζ : ℝ}
    {q₀ : ℝ → ℝ} {q : ℝ → ℝ → ℝ} (hq : IsResidualDirichletSol lam μ ζ q₀ q)
    (hq_cont : ContinuousOn q.uncurry (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ q s p.2) p.1)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_x_cont : ∀ τ ∈ Ici (0 : ℝ), ContinuousOn (deriv (fun y ↦ q τ y)) (Icc (0 : ℝ) 1))
    (hq_xx_cont : ∀ τ ∈ Ici (0 : ℝ),
      ContinuousOn (deriv (deriv (fun y ↦ q τ y))) (Icc (0 : ℝ) 1))
    (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q τ x =
      transientModalCoeff (fun k ↦ ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * q₀ x)
        μ ζ lam n τ := by
  let qₙ : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q s x
  have hq0_eq : qₙ 0 = ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q₀ x := by
    simp only [qₙ]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hq.2.2 x hx]
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simpa [qₙ, transientModalCoeff_apply] using hq0_eq
  have hφ_c : Continuous (TauCeti.PDE.dirichletSineMode n) :=
    (TauCeti.PDE.isDirichletTestFun_dirichletSineMode n).1.continuous
  have hqₙ_cont : ContinuousOn qₙ (Icc 0 τ) := fun s hs ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) τ ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      (hq_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ max B 0) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hqr : ContinuousOn (q r) (Icc 0 1) :=
        hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hr.1, hx⟩
      exact ((hφ_c.continuousOn.mul hqr).aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      have hsin : |TauCeti.PDE.dirichletSineMode n x| ≤ 1 := by
        rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
      have hqr_le : |q r x| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (r, x) ⟨hr, hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hsin hqr_le (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_left B 0)
    · filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      have hq_c_x : ContinuousOn (fun r ↦ q r x) (Icc 0 τ) :=
        hq_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr ↦ ⟨hr.1, hx.1.le, hx.2⟩
      exact (hq_c_x s hs).const_mul (TauCeti.PDE.dirichletSineMode n x)
  have h_eps : ∀ ε ∈ Ioc 0 τ,
      qₙ τ = qₙ ε * Real.exp (-(transientEigenvalue n μ ζ lam) * (τ - ε)) := fun ε hε ↦ by
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      (ordConnected_Ioi : (Ioi (0 : ℝ)).OrdConnected)
      (g := fun _ ↦ -(transientEigenvalue n μ ζ lam)) continuousOn_const
      (fun u hu ↦ by
        rw [smul_eq_mul]
        exact (hasDerivAt_fourierSineMode_of_isResidualDirichletSol hq hq_cont hq_t_cont hq_x_cont
          hq_xx_cont n hu).hasDerivWithinAt)
      hε.1 hτ_pos
    rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hsol
    simpa [qₙ, mul_comm, mul_assoc] using hsol
  have hlim_rhs : Tendsto (fun ε ↦ qₙ ε * Real.exp (-(transientEigenvalue n μ ζ lam) * (τ - ε)))
      (𝓝[>] 0) (𝓝 (qₙ 0 * Real.exp (-(transientEigenvalue n μ ζ lam) * τ))) := by
    have hq_nhds : Tendsto qₙ (𝓝[>] 0) (𝓝 (qₙ 0)) :=
      (hqₙ_cont 0 ⟨le_rfl, hτ_pos.le⟩).mono_left
        (nhdsWithin_le_iff.2 (Filter.mem_of_superset (Ioo_mem_nhdsGT hτ_pos) Ioo_subset_Icc_self))
    have hexp : Continuous (fun ε : ℝ ↦ Real.exp (-(transientEigenvalue n μ ζ lam) * (τ - ε))) := by
      fun_prop
    have hexp_nhds : Tendsto (fun ε : ℝ ↦ Real.exp (-(transientEigenvalue n μ ζ lam) * (τ - ε)))
        (𝓝[>] 0) (𝓝 (Real.exp (-(transientEigenvalue n μ ζ lam) * τ))) := by
      simpa using (hexp.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
    exact hq_nhds.mul hexp_nhds
  have hlim_eq : Tendsto (fun ε ↦ qₙ ε * Real.exp (-(transientEigenvalue n μ ζ lam) * (τ - ε)))
      (𝓝[>] 0) (𝓝 (qₙ τ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτ_pos] with ε hε
    exact h_eps ε ⟨hε.1, hε.2.le⟩
  have hres : qₙ τ = qₙ 0 * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) :=
    tendsto_nhds_unique hlim_eq hlim_rhs
  rw [hq0_eq] at hres
  simpa [qₙ, transientModalCoeff_apply] using hres

/-- Orthogonality of Dirichlet sine modes on $[0, 1]$:
$\int_0^1 \sin((m+1)\pi x)\sin((n+1)\pi x)\,dx = \frac{1}{2}\delta_{m,n}$. -/
theorem integral_dirichletSineMode_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode m x * TauCeti.PDE.dirichletSineMode n x =
      if m = n then 1 / 2 else 0 := by
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
  have hsub : (fun x : ℝ ↦ TauCeti.PDE.dirichletSineMode m x * TauCeti.PDE.dirichletSineMode n x) =
      fun x ↦ g (π * x) := by
    ext x; simp only [g, TauCeti.PDE.dirichletSineMode_apply]; congr 2 <;> ring
  rw [hsub, intervalIntegral.integral_comp_mul_left g Real.pi_ne_zero, mul_zero, mul_one,
    smul_eq_mul, show ∫ θ in (0 : ℝ)..π, g θ = if m = n then π / 2 else 0 by
      simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
  · simp [hmn]

end ModalODE

/-! ### Convergence, quantitative exponential decay, and composite justification -/

section ConvergenceAndDecay

/-- $p$-series comparison: if $|q_0(n)| \le C / (n + 1)^2$ for all $n$, then `q₀` is in $\ell^1$. -/
theorem summable_abs_of_le_div_sq {q₀ : ℕ → ℝ} {C : ℝ}
    (hq : ∀ n : ℕ, |q₀ n| ≤ C / ((n : ℝ) + 1) ^ 2) :
    Summable (fun n : ℕ ↦ |q₀ n|) := by
  have hpow : Summable (fun m : ℕ ↦ C * ((m : ℝ) ^ (-(2 : ℝ)))) :=
    (Real.summable_nat_rpow.2 (by norm_num : -(2 : ℝ) < -1)).mul_left C
  have hshift : Summable (fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))) :=
    (summable_nat_add_iff 1).2 hpow
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hshift
  refine (hq n).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]

/-- Integration-by-parts bound on Fourier sine coefficients of $C^2$ Dirichlet initial data: if
$q_0$ is $C^2$ on $[0, 1]$ with $q_0(0) = q_0(1) = 0$ and $|q_0''(x)| \le M$ on $[0, 1]$, then
$|2 \int_0^1 \sin((n+1)\pi x) q_0(x)\,dx| \le \frac{2M}{\pi^2 (n+1)^2}$. -/
theorem abs_fourierSineCoeff_le_div_sq {q₀ : ℝ → ℝ} {M : ℝ}
    (hq0 : q₀ 0 = 0) (hq1 : q₀ 1 = 0)
    (hc0 : ContinuousOn q₀ (Icc (0 : ℝ) 1)) (hc1 : ContinuousOn (deriv q₀) (Icc (0 : ℝ) 1))
    (hc2 : ContinuousOn (deriv (deriv q₀)) (Icc (0 : ℝ) 1))
    (hdiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ q₀ x ∧ DifferentiableAt ℝ (deriv q₀) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv q₀) x| ≤ M) (n : ℕ) :
    |2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q₀ x| ≤
      (2 * M / π ^ 2) / ((n : ℝ) + 1) ^ 2 := by
  have hibp := integral_dirichletSineMode_mul_deriv_deriv n hq0 hq1 hc0 hc1 hc2 hdiff
  have hfreq : (((n : ℝ) + 1) * π) ^ 2 ≠ 0 := by positivity
  have hid : ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * q₀ x =
      -(∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * deriv (deriv q₀) x) /
        (((n : ℝ) + 1) * π) ^ 2 := by
    rw [hibp]; field_simp [hfreq]
  have hint_le : |∫ x in (0 : ℝ)..1,
      TauCeti.PDE.dirichletSineMode n x * deriv (deriv q₀) x| ≤ M := by
    have hnorm : ‖∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode n x * deriv (deriv q₀) x‖ ≤ M * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hsin : |TauCeti.PDE.dirichletSineMode n x| ≤ 1 := by
        rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hsin (hbound x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    simpa [Real.norm_eq_abs] using hnorm
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < (((n : ℝ) + 1) * π) ^ 2)]
  calc 2 * (|∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x * deriv (deriv q₀) x| /
          (((n : ℝ) + 1) * π) ^ 2)
      ≤ 2 * (M / (((n : ℝ) + 1) * π) ^ 2) := by gcongr
    _ = (2 * M / π ^ 2) / ((n : ℝ) + 1) ^ 2 := by field_simp [Real.pi_ne_zero]

/-- Absolute summability of `transientRemainder` when `q₀ ∈ ℓ¹`, `0 ≤ μ * ζ * lam`, and `0 ≤ τ`. -/
theorem summable_transientRemainder_of_summable_abs {q₀ : ℕ → ℝ}
    (hsum : Summable (fun n ↦ |q₀ n|)) {μ ζ lam τ : ℝ} (_hcoeff : 0 ≤ μ * ζ * lam)
    (hτ : 0 ≤ τ) (x : ℝ) :
    Summable (fun n ↦ transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x) := by
  have hexp_le : ∀ n : ℕ,
      Real.exp (-(transientEigenvalue n μ ζ lam) * τ) ≤ Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) :=
    fun n ↦ Real.exp_le_exp.2 (by
      have hge := transientEigenvalue_ge_fundamental n μ ζ lam
      nlinarith)
  refine Summable.of_norm_bounded (hsum.mul_right (Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)))
    fun n ↦ ?_
  rw [Real.norm_eq_abs, transientModalCoeff_apply, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), TauCeti.PDE.dirichletSineMode_apply]
  have hsin := Real.abs_sin_le_one (((n : ℝ) + 1) * π * x)
  calc |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) *
        |Real.sin (((n : ℝ) + 1) * π * x)|
      ≤ |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) * 1 := by gcongr
    _ = |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := mul_one _
    _ ≤ |q₀ n| * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) :=
        mul_le_mul_of_nonneg_left (hexp_le n) (abs_nonneg _)

/-- Quantitative exponential decay bound for `ℓ¹` Fourier sine coefficients:
$|q(\tau, x)| \le (\sum_{n=0}^\infty |q_n^0|)\,\exp(-(\pi^2 + \mu\zeta\lambda)\tau)$ for all
$x \in \mathbb{R}$ and $\tau \ge 0$ when $\mu\zeta\lambda \ge 0$. -/
theorem abs_transientRemainder_le_of_summable_abs {q₀ : ℕ → ℝ}
    (hsum : Summable (fun n ↦ |q₀ n|)) {μ ζ lam τ : ℝ} (hcoeff : 0 ≤ μ * ζ * lam)
    (hτ : 0 ≤ τ) (x : ℝ) :
    |transientRemainder q₀ μ ζ lam τ x| ≤
      (∑' n : ℕ, |q₀ n|) * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
  have hs := summable_transientRemainder_of_summable_abs hsum hcoeff hτ x
  have hle_term : ∀ n : ℕ,
      |transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x| ≤
        |q₀ n| * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := fun n ↦ by
    rw [transientModalCoeff_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      TauCeti.PDE.dirichletSineMode_apply]
    have hsin := Real.abs_sin_le_one (((n : ℝ) + 1) * π * x)
    have hexp : Real.exp (-(transientEigenvalue n μ ζ lam) * τ) ≤
        Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) :=
      Real.exp_le_exp.2 (by have hge := transientEigenvalue_ge_fundamental n μ ζ lam; nlinarith)
    calc |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) *
          |Real.sin (((n : ℝ) + 1) * π * x)|
        ≤ |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) * 1 := by gcongr
      _ = |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) := mul_one _
      _ ≤ |q₀ n| * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  calc |transientRemainder q₀ μ ζ lam τ x|
      = ‖∑' n : ℕ, transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x‖ := by
        rw [transientRemainder_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, |q₀ n| * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
        refine hs.norm.tsum_le_tsum (fun n ↦ ?_) (hsum.mul_right _)
        simpa [Real.norm_eq_abs] using hle_term n
    _ = (∑' n : ℕ, |q₀ n|) * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := tsum_mul_right

private lemma summable_l2_mul_geom {q₀ : ℕ → ℝ} (hsq : Summable (fun n ↦ (q₀ n) ^ 2))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n ↦ |q₀ n| * r ^ n) := by
  have hr2 : Summable (fun n : ℕ ↦ (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
    (fun n ↦ ?_) ((hsq.add hr2).mul_left (1 / 2))
  have h2ab : 2 * (|q₀ n| * r ^ n) ≤ (q₀ n) ^ 2 + (r ^ 2) ^ n := by
    have hnonneg : 0 ≤ (|q₀ n| - r ^ n) ^ 2 := sq_nonneg _
    have hrsq : (r ^ n) ^ 2 = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [sq_abs (q₀ n)]
  linarith

private lemma abs_modal_term_le_geom {q₀ : ℕ → ℝ} (μ ζ lam : ℝ) {τ τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (n : ℕ) (x : ℝ) :
    |transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x| ≤
      |q₀ n| * (Real.exp (-(2 * π ^ 2 * τ₀))) ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
  rw [transientModalCoeff_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    TauCeti.PDE.dirichletSineMode_apply]
  have hsin := Real.abs_sin_le_one (((n : ℝ) + 1) * π * x)
  have hgap : (2 * (n : ℝ) * π ^ 2) * τ₀ ≤
      (transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam)) * τ := by
    have h1 := transientEigenvalue_sub_fundamental_ge n μ ζ lam
    have h2 : 0 ≤ 2 * (n : ℝ) * π ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hτ h2).trans
      (mul_le_mul_of_nonneg_right h1 (hτ₀.le.trans hτ))
  have hexp_split : Real.exp (-(transientEigenvalue n μ ζ lam) * τ) =
      Real.exp (-((transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam)) * τ)) *
        Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_geom : Real.exp (-((transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam)) * τ)) ≤
      (Real.exp (-(2 * π ^ 2 * τ₀))) ^ n := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
  calc |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) *
        |Real.sin (((n : ℝ) + 1) * π * x)|
      ≤ |q₀ n| * Real.exp (-(transientEigenvalue n μ ζ lam) * τ) * 1 := by gcongr
    _ = |q₀ n| * (Real.exp (-((transientEigenvalue n μ ζ lam - (π ^ 2 + μ * ζ * lam)) * τ)) *
          Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)) := by rw [mul_one, hexp_split]
    _ ≤ |q₀ n| * ((Real.exp (-(2 * π ^ 2 * τ₀))) ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_geom (Real.exp_pos _).le) (abs_nonneg _)
    _ = |q₀ n| * (Real.exp (-(2 * π ^ 2 * τ₀))) ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
        ring

/-- For $\ell^2$ Fourier sine coefficients, `transientRemainder` converges absolutely for every
$\tau > 0$ (even without $\ell^1$ regularity). -/
theorem summable_transientRemainder_of_summable_sq {q₀ : ℕ → ℝ}
    (hsq : Summable (fun n ↦ (q₀ n) ^ 2)) (μ ζ lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    Summable (fun n ↦ transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x) := by
  let r : ℝ := Real.exp (-(2 * π ^ 2 * τ))
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hτ))
  have hr_sum := summable_l2_mul_geom hsq (Real.exp_pos _).le hr1
  refine Summable.of_norm_bounded (hr_sum.mul_right (Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)))
    fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_modal_term_le_geom μ ζ lam hτ le_rfl n x

/-- Quantitative exponential decay from any $\tau_0 > 0$ onward when $q_0 \in \ell^2$. -/
theorem abs_transientRemainder_le_of_summable_sq {q₀ : ℕ → ℝ}
    (hsq : Summable (fun n ↦ (q₀ n) ^ 2)) (μ ζ lam : ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C ≥ 0, ∀ τ ≥ τ₀, ∀ x : ℝ,
      |transientRemainder q₀ μ ζ lam τ x| ≤ C * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
  let r : ℝ := Real.exp (-(2 * π ^ 2 * τ₀))
  have hr1 : r < 1 := Real.exp_lt_one_iff.2
    (neg_lt_zero.2 (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hτ₀))
  have hr_sum := summable_l2_mul_geom hsq (Real.exp_pos _).le hr1
  refine ⟨∑' n : ℕ, |q₀ n| * r ^ n,
    tsum_nonneg (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (Real.exp_pos _).le n)),
    fun τ hτ x ↦ ?_⟩
  have hs := summable_transientRemainder_of_summable_sq hsq μ ζ lam (hτ₀.trans_le hτ) x
  calc |transientRemainder q₀ μ ζ lam τ x|
      = ‖∑' n : ℕ, transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x‖ := by
        rw [transientRemainder_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, |q₀ n| * r ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
        refine hs.norm.tsum_le_tsum (fun n ↦ ?_) (hr_sum.mul_right _)
        simpa [Real.norm_eq_abs] using abs_modal_term_le_geom μ ζ lam hτ₀ hτ n x
    _ = (∑' n : ℕ, |q₀ n| * r ^ n) * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := tsum_mul_right

/-- Big-$O$ exponential decay as $\tau \to +\infty$ for $\ell^2$ Fourier sine coefficients:
`transientRemainder q₀ μ ζ lam τ x = O(exp (-(π^2 + μ ζ lam) τ))`. -/
theorem isBigO_transientRemainder_of_summable_sq {q₀ : ℕ → ℝ}
    (hsq : Summable (fun n ↦ (q₀ n) ^ 2)) (μ ζ lam x : ℝ) :
    (fun τ ↦ transientRemainder q₀ μ ζ lam τ x) =O[atTop]
      fun τ ↦ Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
  obtain ⟨C, _, hC⟩ := abs_transientRemainder_le_of_summable_sq hsq μ ζ lam one_pos
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hC τ hτ x

private lemma integral_dirichletSineMode_mul_transientRemainder {q₀ : ℕ → ℝ} {μ ζ lam τ : ℝ}
    {bound : ℕ → ℝ} (hb_sum : Summable bound)
    (hb : ∀ n y, ‖transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n y‖ ≤
      bound n) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * transientRemainder q₀ μ ζ lam τ x =
      transientModalCoeff q₀ μ ζ lam k τ / 2 := by
  have hhas : HasSum
      (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x *
        (transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x))
      (∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x *
        transientRemainder q₀ μ ζ lam τ x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ bound n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact ((TauCeti.PDE.isDirichletTestFun_dirichletSineMode k).1.continuous.mul
        (continuous_const.mul
          (TauCeti.PDE.isDirichletTestFun_dirichletSineMode n).1.continuous)).aestronglyMeasurable
    · intro n; filter_upwards with x _
      rw [Real.norm_eq_abs, abs_mul]
      have hsin : |TauCeti.PDE.dirichletSineMode k x| ≤ 1 := by
        rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
      calc |TauCeti.PDE.dirichletSineMode k x| *
            |transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x|
          ≤ 1 * bound n :=
            mul_le_mul hsin (by simpa [Real.norm_eq_abs] using hb n x) (abs_nonneg _) zero_le_one
        _ = bound n := one_mul _
    · exact Eventually.of_forall fun _ _ ↦ hb_sum
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun x _ ↦ ?_
      rw [transientRemainder_apply, ← tsum_mul_left]
      have hs : Summable (fun n ↦ transientModalCoeff q₀ μ ζ lam n τ *
          TauCeti.PDE.dirichletSineMode n x) := Summable.of_norm_bounded hb_sum (hb · x)
      exact (hs.mul_left (TauCeti.PDE.dirichletSineMode k x)).hasSum
  have h_eval : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x *
        (transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x) =
      if n = k then transientModalCoeff q₀ μ ζ lam k τ / 2 else 0 := fun n ↦ by
    have hmul : (fun x ↦ TauCeti.PDE.dirichletSineMode k x *
          (transientModalCoeff q₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n x)) =
        fun x ↦ transientModalCoeff q₀ μ ζ lam n τ *
          (TauCeti.PDE.dirichletSineMode k x * TauCeti.PDE.dirichletSineMode n x) := by
      ext x; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul k n]
    by_cases hnk : n = k
    · subst hnk; simp; ring
    · simp [Ne.symm hnk, hnk]
  have hhas' : HasSum (fun n : ℕ ↦ if n = k then transientModalCoeff q₀ μ ζ lam k τ / 2 else 0)
      (∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode k x * transientRemainder q₀ μ ζ lam τ x) := by
    convert hhas using 1; ext n; exact (h_eval n).symm
  exact hhas'.unique (hasSum_ite_eq k (transientModalCoeff q₀ μ ζ lam k τ / 2))

/-- Connection to `TauCeti.PDE.unitIntervalSineHilbertBasis`: for $\tau > 0$ and $\ell^2$ initial
coefficients $q_0$, the $n$-th Hilbert-basis coordinate of `transientRemainder q₀ μ ζ lam τ` equals
$\frac{\sqrt{2}}{2} q_n(\tau)$. -/
theorem unitIntervalSineHilbertBasis_repr_transientRemainder {q₀ : ℕ → ℝ}
    (hsq : Summable (fun n ↦ (q₀ n) ^ 2)) (μ ζ lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hf : MemLp (transientRemainder q₀ μ ζ lam τ) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (n : ℕ) :
    TauCeti.PDE.unitIntervalSineHilbertBasis.repr
        (hf.toLp (transientRemainder q₀ μ ζ lam τ)) n =
      (Real.sqrt 2 / 2) * transientModalCoeff q₀ μ ζ lam n τ := by
  rw [TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]
  have hae : ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n x *
        hf.toLp (transientRemainder q₀ μ ζ lam τ) x =
      ∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode n x * transientRemainder q₀ μ ζ lam τ x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  rw [hae]
  let r : ℝ := Real.exp (-(2 * π ^ 2 * τ))
  have hr1 : r < 1 := Real.exp_lt_one_iff.2
    (neg_lt_zero.2 (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hτ))
  have hb_sum : Summable (fun k : ℕ ↦
      |q₀ k| * r ^ k * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)) :=
    (summable_l2_mul_geom hsq (Real.exp_pos _).le hr1).mul_right _
  rw [integral_dirichletSineMode_mul_transientRemainder hb_sum
    (fun k y ↦ by simpa [Real.norm_eq_abs] using abs_modal_term_le_geom μ ζ lam hτ le_rfl k y) n]
  ring

private lemma eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 0 := fun x hx ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2)) |f x| (abs_pos.2 hne)
    have hpos : 0 < volume (Ioo (0 : ℝ) 1 ∩ Metric.ball x δ) :=
      (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume ⟨x, hx, Metric.mem_ball_self hδ⟩
    have hex : ∃ y ∈ Ioo (0 : ℝ) 1 ∩ Metric.ball x δ, f y = 0 := by
      by_contra hall; push Not at hall
      have hae' : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), f y = 0 := hae
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae'
      exact hpos.ne' (measure_mono_null (fun y hy ↦ by
        simp only [mem_ofPred_eq, not_imp]; exact ⟨hy.1, hall y hy⟩) hae')
    obtain ⟨y, ⟨_, hyb⟩, hy0⟩ := hex
    have hlt := hδf hyb; rw [Real.dist_eq, hy0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact tendsto_nhds_unique
      ((hf 0 hx).mono_left (nhdsWithin_le_iff.2 (Filter.mem_of_superset
        (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun y hy ↦ (hIoo y hy).symm))
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact tendsto_nhds_unique
        ((hf 1 hx).mono_left (nhdsWithin_le_iff.2 (Filter.mem_of_superset
          (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)))
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          fun y hy ↦ (hIoo y hy).symm))
    · exact hIoo x ⟨hx0, hx1⟩

/-- Full PDE-to-Fourier-series identification: any regular solution $q$ of
`IsResidualDirichletSol` equals its Dirichlet sine series `transientRemainder c₀ μ ζ lam τ x` for
all $\tau > 0$ and $x \in [0, 1]$, where
$c_0(n) = 2 \int_0^1 \sin((n+1)\pi x)\, q_0(x)\,dx$. -/
theorem isResidualDirichletSol_eq_transientRemainder {lam μ ζ : ℝ} {q₀ : ℝ → ℝ}
    {q : ℝ → ℝ → ℝ} (hq : IsResidualDirichletSol lam μ ζ q₀ q)
    (hq_cont : ContinuousOn q.uncurry (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ q s p.2) p.1)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_x_cont : ∀ τ ∈ Ici (0 : ℝ), ContinuousOn (deriv (fun y ↦ q τ y)) (Icc (0 : ℝ) 1))
    (hq_xx_cont : ∀ τ ∈ Ici (0 : ℝ),
      ContinuousOn (deriv (deriv (fun y ↦ q τ y))) (Icc (0 : ℝ) 1))
    {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    q τ x = transientRemainder
      (fun n ↦ 2 * ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * q₀ y)
      μ ζ lam τ x := by
  let c₀ : ℕ → ℝ := fun n ↦ 2 * ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * q₀ y
  have hq0_cont : ContinuousOn (q 0) (Icc 0 1) :=
    hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨le_rfl, hy⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq0_cont
  have hc₀_bdd : ∀ n : ℕ, |c₀ n| ≤ 2 * max M₀ 0 := fun n ↦ by
    have heq : ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * q₀ y =
        ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * q 0 y := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [hq.2.2 y hy]
    have hnorm : ‖∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * q 0 y‖ ≤
        max M₀ 0 * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le zero_le_one] at hy
      have hsin : |TauCeti.PDE.dirichletSineMode n y| ≤ 1 := by
        rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
      have hqy : |q 0 y| ≤ max M₀ 0 := by
        simpa [Real.norm_eq_abs] using (hM₀ y ⟨hy.1.le, hy.2⟩).trans (le_max_left M₀ 0)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hsin hqy (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    simp only [c₀, heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.norm_eq_abs]
    linarith [show max M₀ 0 * |1 - (0 : ℝ)| = max M₀ 0 by norm_num]
  let r : ℝ := Real.exp (-(2 * π ^ 2 * τ))
  have hr1 : r < 1 := Real.exp_lt_one_iff.2
    (neg_lt_zero.2 (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hτ))
  have hgeom : Summable (fun n : ℕ ↦ (2 * max M₀ 0) * r ^ n *
      Real.exp (-(π ^ 2 + μ * ζ * lam) * τ)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left (2 * max M₀ 0)).mul_right _
  have hterm_bound : ∀ n : ℕ, ∀ y : ℝ,
      ‖transientModalCoeff c₀ μ ζ lam n τ * TauCeti.PDE.dirichletSineMode n y‖ ≤
        (2 * max M₀ 0) * r ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := fun n y ↦ by
    rw [Real.norm_eq_abs]
    have h1 := abs_modal_term_le_geom (q₀ := c₀) μ ζ lam hτ le_rfl n y
    have h2 : |c₀ n| * r ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) ≤
        (2 * max M₀ 0) * r ^ n * Real.exp (-(π ^ 2 + μ * ζ * lam) * τ) := by
      gcongr; exact hc₀_bdd n
    exact h1.trans h2
  have hrem_cont : Continuous (transientRemainder c₀ μ ζ lam τ) := by
    rw [transientRemainder_def]
    refine continuous_tsum (fun n ↦ continuous_const.mul
      (TauCeti.PDE.isDirichletTestFun_dirichletSineMode n).1.continuous) hgeom hterm_bound
  have hqτ_cont : ContinuousOn (q τ) (Icc 0 1) :=
    hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hτ.le, hy⟩
  have hdiff_cont : ContinuousOn (fun y ↦ q τ y - transientRemainder c₀ μ ζ lam τ y) (Icc 0 1) :=
    hqτ_cont.sub hrem_cont.continuousOn
  have hdiff_lp : MemLp (fun y ↦ q τ y - transientRemainder c₀ μ ζ lam τ y) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
    exact MemLp.of_bound ((hdiff_cont.aestronglyMeasurable measurableSet_Icc).mono_set
      Ioo_subset_Icc_self) B (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hB y (Ioo_subset_Icc_self hy))
  have horth : ∀ k : ℕ, ∫ y in (0 : ℝ)..1,
      TauCeti.PDE.dirichletSineMode k y * (q τ y - transientRemainder c₀ μ ζ lam τ y) = 0 :=
    fun k ↦ by
      have h1 := fourierSineMode_eq_transientModalCoeff_of_isResidualDirichletSol hq hq_cont
        hq_t_cont hq_x_cont hq_xx_cont k hτ.le
      have h2 := integral_dirichletSineMode_mul_transientRemainder hgeom hterm_bound k
      have hφ_c := (TauCeti.PDE.isDirichletTestFun_dirichletSineMode k).1.continuous
      have hsplit : (fun y ↦ TauCeti.PDE.dirichletSineMode k y *
            (q τ y - transientRemainder c₀ μ ζ lam τ y)) =
          fun y ↦ TauCeti.PDE.dirichletSineMode k y * q τ y -
            TauCeti.PDE.dirichletSineMode k y * transientRemainder c₀ μ ζ lam τ y := by
        ext y; ring
      rw [hsplit, intervalIntegral.integral_sub
        (f := fun y ↦ TauCeti.PDE.dirichletSineMode k y * q τ y)
        (g := fun y ↦ TauCeti.PDE.dirichletSineMode k y * transientRemainder c₀ μ ζ lam τ y)
        ((hφ_c.continuousOn.mul hqτ_cont).intervalIntegrable_of_Icc zero_le_one)
        ((hφ_c.continuousOn.mul hrem_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one),
        h1, h2]
      simp [transientModalCoeff_apply, c₀]; ring
  have hae := TauCeti.PDE.ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero hdiff_lp horth
  exact sub_eq_zero.1 (eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero hdiff_cont hae x hx)

/-- Leading-order composite solution combining the outer and inner expansions:
$v_{\mathrm{comp}}(t, x) = v^{\mathrm{out}}(t, x) + v^{\mathrm{in}}(\Pi_3 t, x) -
v^{\mathrm{out}}(0, x)$. -/
def compositeTransientSol (vOut vIn : ℝ → ℝ → ℝ) (pi3 t x : ℝ) : ℝ :=
  vOut t x + vIn (pi3 * t) x - vOut 0 x

/-- Definitional expansion of `compositeTransientSol`. -/
theorem compositeTransientSol_def (vOut vIn : ℝ → ℝ → ℝ) (pi3 : ℝ) :
    compositeTransientSol vOut vIn pi3 = fun t x ↦ vOut t x + vIn (pi3 * t) x - vOut 0 x := rfl

/-- Pointwise evaluation of `compositeTransientSol`. -/
@[simp, grind =]
theorem compositeTransientSol_apply (vOut vIn : ℝ → ℝ → ℝ) (pi3 t x : ℝ) :
    compositeTransientSol vOut vIn pi3 t x = vOut t x + vIn (pi3 * t) x - vOut 0 x := rfl

/-- When $v^{\mathrm{in}}(\tau, x) = v^{\mathrm{out}}(0, x) + q(\tau, x)$, the composite solution
reduces to $v^{\mathrm{out}}(t, x) + q(\Pi_3 t, x)$. -/
theorem compositeTransientSol_eq_add (vOut q : ℝ → ℝ → ℝ) (pi3 t x : ℝ) :
    compositeTransientSol vOut (fun τ y ↦ vOut 0 y + q τ y) pi3 t x =
      vOut t x + q (pi3 * t) x := by
  simp only [compositeTransientSol_apply]; ring

/-- Quantitative composite-solution approximation bound for $\ell^1$ initial modes:
$|v_{\mathrm{comp}}(t, x) - v^{\mathrm{out}}(t, x)| \le
  (\sum_{n=0}^\infty |q_n^0|)\,\exp(-\pi^2 \Pi_3 t)$ for $\Pi_3, t \ge 0$ and
$\mu\zeta\lambda \ge 0$. -/
theorem abs_compositeTransientSol_sub_vOut_le (vOut : ℝ → ℝ → ℝ) {q₀ : ℕ → ℝ}
    (hsum : Summable (fun n ↦ |q₀ n|)) {μ ζ lam pi3 t : ℝ} (hcoeff : 0 ≤ μ * ζ * lam)
    (hpi : 0 ≤ pi3) (ht : 0 ≤ t) (x : ℝ) :
    |compositeTransientSol vOut
        (fun τ y ↦ vOut 0 y + transientRemainder q₀ μ ζ lam τ y) pi3 t x - vOut t x| ≤
      (∑' n : ℕ, |q₀ n|) * Real.exp (-π ^ 2 * pi3 * t) := by
  rw [compositeTransientSol_eq_add, add_sub_cancel_left]
  have h1 := abs_transientRemainder_le_of_summable_abs hsum hcoeff (mul_nonneg hpi ht) x
  refine h1.trans ?_
  have hexp : Real.exp (-(π ^ 2 + μ * ζ * lam) * (pi3 * t)) ≤ Real.exp (-π ^ 2 * pi3 * t) := by
    apply Real.exp_le_exp.2
    have hnn : 0 ≤ μ * ζ * lam * (pi3 * t) := mul_nonneg hcoeff (mul_nonneg hpi ht)
    linarith
  exact mul_le_mul_of_nonneg_left hexp (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- In the regime $\Pi_3 > 0$, the composite transient error $v_{\mathrm{comp}}(t, x) -
v^{\mathrm{out}}(t, x)$ vanishes as $t \to +\infty$. -/
theorem tendsto_compositeTransientSol_sub_vOut (vOut : ℝ → ℝ → ℝ) {q₀ : ℕ → ℝ}
    (hsum : Summable (fun n ↦ |q₀ n|)) {μ ζ lam pi3 : ℝ} (hcoeff : 0 ≤ μ * ζ * lam)
    (hpi : 0 < pi3) (x : ℝ) :
    Tendsto (fun t ↦ compositeTransientSol vOut
        (fun τ y ↦ vOut 0 y + transientRemainder q₀ μ ζ lam τ y) pi3 t x - vOut t x)
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine squeeze_zero' (g := fun t ↦ (∑' n : ℕ, |q₀ n|) * Real.exp (-π ^ 2 * pi3 * t))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs] using
      abs_compositeTransientSol_sub_vOut_le vOut hsum hcoeff hpi.le ht x
  · have hlin : Tendsto (fun t : ℝ ↦ -(π ^ 2 * pi3) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.2 (mul_pos (sq_pos_of_pos Real.pi_pos) hpi)) tendsto_id
    simpa [mul_assoc, neg_mul] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (∑' n : ℕ, |q₀ n|)

/-- Uniform boundary-layer decay in the scaled time $\Pi_3 \pi^2 t$: for any $\varepsilon > 0$,
there exists $M > 0$ such that whenever $\Pi_3, t \ge 0$ satisfy $\Pi_3 \pi^2 t > M$, the composite
error is bounded by $\varepsilon$ uniformly in $x \in \mathbb{R}$. -/
theorem abs_compositeTransientSol_sub_vOut_lt_of_large_scaled_time (vOut : ℝ → ℝ → ℝ)
    {q₀ : ℕ → ℝ} (hsum : Summable (fun n ↦ |q₀ n|)) {μ ζ lam : ℝ}
    (hcoeff : 0 ≤ μ * ζ * lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ {pi3 t : ℝ}, 0 ≤ pi3 → 0 ≤ t → M < pi3 * π ^ 2 * t → ∀ x : ℝ,
      |compositeTransientSol vOut
          (fun τ y ↦ vOut 0 y + transientRemainder q₀ μ ζ lam τ y) pi3 t x - vOut t x| < ε := by
  set S : ℝ := ∑' n : ℕ, |q₀ n|
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨max 1 (Real.log ((S + 1) / ε)), by positivity, fun {pi3 t} hpi ht hM x ↦ ?_⟩
  have hle := abs_compositeTransientSol_sub_vOut_le vOut hsum hcoeff hpi ht x
  have hlog : Real.log ((S + 1) / ε) < pi3 * π ^ 2 * t :=
    lt_of_le_of_lt (le_max_right _ _) hM
  have hexp : Real.exp (-π ^ 2 * pi3 * t) < ε / (S + 1) := by
    rw [show -π ^ 2 * pi3 * t = -(pi3 * π ^ 2 * t) by ring, Real.exp_neg]
    have hpos : (S + 1) / ε < Real.exp (pi3 * π ^ 2 * t) := by
      rwa [← Real.log_lt_iff_lt_exp (div_pos (by linarith) hε)]
    rw [inv_lt_comm₀ (Real.exp_pos _) (div_pos hε (by linarith)), inv_div]
    exact hpos
  calc |compositeTransientSol vOut
          (fun τ y ↦ vOut 0 y + transientRemainder q₀ μ ζ lam τ y) pi3 t x - vOut t x|
      ≤ S * Real.exp (-π ^ 2 * pi3 * t) := hle
    _ < (S + 1) * (ε / (S + 1)) := by
        rcases eq_or_lt_of_le hS with hS0 | hS_pos
        · rw [← hS0, zero_mul]; positivity
        · exact mul_lt_mul' (by linarith) hexp (Real.exp_pos _).le (by linarith)
    _ = ε := by field_simp [show S + 1 ≠ 0 by linarith]

/-- End-to-end PDE composite justification: if $v^{\mathrm{out}}(0, \cdot)$ solves the outer ODE
at $t = 0$, $v^{\mathrm{in}}(\tau, x) = v^{\mathrm{out}}(0, x) + q(\tau, x)$ solves the inner PDE
regularly on $[0, \infty) \times [0, 1]$, and the initial residual
$v_0 - v^{\mathrm{out}}(0, \cdot)$ is $C^2$ and consistent at $x = 0, 1$, then for all
$\Pi_3, t > 0$ and $x \in [0, 1]$,
$|v_{\mathrm{comp}}(t, x) - v^{\mathrm{out}}(t, x)| \le C \exp(-\pi^2 \Pi_3 t)$. -/
theorem abs_compositeTransientSol_sub_vOut_le_of_pde {lam μ ζ : ℝ}
    (hμ : μ = 0 ∨ μ = 1) (hζ : ζ = 0 ∨ ζ = 1) (hcoeff : 0 ≤ μ * ζ * lam)
    {ψ₁ ψ₂ v₀ : ℝ → ℝ} {vOut : ℝ → ℝ → ℝ} (hOut : IsOuterChemoODESol lam μ ζ ψ₁ ψ₂ vOut)
    {q : ℝ → ℝ → ℝ}
    (hIn : IsInnerChemoSol lam μ ζ ψ₁ ψ₂ v₀ (fun τ x ↦ vOut 0 x + q τ x))
    (hq_cont : ContinuousOn q.uncurry (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ q s p.2) p.1)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hq_x_cont : ∀ τ ∈ Ici (0 : ℝ), ContinuousOn (deriv (fun y ↦ q τ y)) (Icc (0 : ℝ) 1))
    (hq_xx_cont : ∀ τ ∈ Ici (0 : ℝ),
      ContinuousOn (deriv (deriv (fun y ↦ q τ y))) (Icc (0 : ℝ) 1))
    (hcons0 : v₀ 0 = ψ₁ 0) (hcons1 : v₀ 1 = ψ₂ 0)
    (hv0_c : ContinuousOn (fun x ↦ v₀ x - vOut 0 x) (Icc (0 : ℝ) 1))
    (hv0'_c : ContinuousOn (deriv (fun x ↦ v₀ x - vOut 0 x)) (Icc (0 : ℝ) 1))
    (hv0''_c : ContinuousOn (deriv (deriv (fun x ↦ v₀ x - vOut 0 x))) (Icc (0 : ℝ) 1))
    (hv0_diff : ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ v₀ y - vOut 0 y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ v₀ y - vOut 0 y)) x) :
    ∃ C ≥ 0, ∀ {pi3 t : ℝ}, 0 < pi3 → 0 < t → ∀ x ∈ Icc (0 : ℝ) 1,
      |compositeTransientSol vOut (fun τ y ↦ vOut 0 y + q τ y) pi3 t x - vOut t x| ≤
        C * Real.exp (-π ^ 2 * pi3 * t) := by
  have hOut0 := hOut 0 le_rfl
  have hq : IsResidualDirichletSol lam μ ζ (fun x ↦ v₀ x - vOut 0 x) q :=
    (isInnerChemoSol_add_iff_isResidualDirichletSol hμ hζ ψ₁ ψ₂ v₀ (vOut 0)
      hOut0.1 hOut0.2 q).1 hIn
  let r₀ : ℝ → ℝ := fun x ↦ v₀ x - vOut 0 x
  let c₀ : ℕ → ℝ := fun n ↦ 2 * ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode n y * r₀ y
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv0''_c
  have hsum_c₀ : Summable (fun n : ℕ ↦ |c₀ n|) :=
    summable_abs_of_le_div_sq fun n ↦
      abs_fourierSineCoeff_le_div_sq (M := M)
        (by simp [hcons0, hOut0.2.1]) (by simp [hcons1, hOut0.2.2])
        hv0_c hv0'_c hv0''_c hv0_diff
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx) n
  refine ⟨∑' n : ℕ, |c₀ n|, tsum_nonneg fun _ ↦ abs_nonneg _, fun {pi3 t} hpi ht x hx ↦ ?_⟩
  have hq_eq := isResidualDirichletSol_eq_transientRemainder hq hq_cont hq_t_cont hq_x_cont
    hq_xx_cont (mul_pos hpi ht) hx
  rw [compositeTransientSol_eq_add, add_sub_cancel_left, hq_eq]
  have h1 := abs_transientRemainder_le_of_summable_abs hsum_c₀ hcoeff (mul_pos hpi ht).le x
  refine h1.trans ?_
  have hexp : Real.exp (-(π ^ 2 + μ * ζ * lam) * (pi3 * t)) ≤ Real.exp (-π ^ 2 * pi3 * t) := by
    apply Real.exp_le_exp.2
    have hnn : 0 ≤ μ * ζ * lam * (pi3 * t) := mul_nonneg hcoeff (mul_pos hpi ht).le
    linarith
  exact mul_le_mul_of_nonneg_left hexp (tsum_nonneg fun _ ↦ abs_nonneg _)

end ConvergenceAndDecay

end Papers.arxiv_2210_14217
