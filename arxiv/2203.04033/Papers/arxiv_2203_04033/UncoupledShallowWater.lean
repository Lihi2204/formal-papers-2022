module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ShallowWater
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Limiting Cases: Uncoupled Mean Flow and Wave Shallow-Water Equations

Formalization of Section 3 ( and , lines 324–583) of
Bridges and Ratliff, *"Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in
shallow water"*, `arXiv:2203.04033v1` (`r_W67_b_goode.tex`),
verified under standard Lean axioms.

## Main declarations

* **Section 3.1 — Mean flow without the wave**:
  * `meanFlowLagrangian`: uniform-flow Lagrangian
    $\mathscr{L}(b, \gamma, u, g, h_0) =
    (\frac{1}{2} u^2 - \gamma)(h_0 + b) + \frac{1}{2} g(h_0 + b)^2$.
  * `meanFlowLagrangian_deriv_b`, `meanFlowLagrangian_deriv_gamma`,
    `meanFlowLagrangian_deriv_u`: exact partial derivatives of $\mathscr{L}$.
  * `meanFlow_wme_to_shallowWater`: derivation of the classical 1D shallow-water equations
    $h_t + (u h)_x = 0$ and $u_t + u u_x + g h_x = 0$ (together with primitive and conservative
    forms via `PDE.ShallowWater`) from the mean-flow Whitham modulation equations.
* **Section 3.2 — Wave without the mean flow**:
  * `weaklyNonlinearWaveLagrangian`: weakly nonlinear wave Lagrangian
    $\mathscr{L}(G, \Gamma, a, \omega, k) = G(\omega, k) a^2 + \frac{1}{2} \Gamma a^4$.
  * `stokesWaveG`, `stokesWaveGamma`, `stokesWaveGamma_tex_erratum`: Stokes-wave specialization
    matching the reduced Lagrangian at zero mean flow, and formal counterexample documenting the
    missing square on $k$ in the unnumbered formula for $\Gamma$ at line 408 of
    `r_W67_b_goode.tex`.
  * `nonlinearDispersionRel`, `stokesFrequencyCorrection`, `stokesFrequencyCorrection_spec`:
    nonlinear dispersion relation $G(\omega, k) + \Gamma a^2 = 0$ and second-order frequency
    shift $\omega_2(k) = -\Gamma / G_\omega(\omega_0(k), k)$.
  * `borderedDispersionHessian`, `borderedDispersionHessian_det`, `groupVelocity_deriv_eq_det`,
    `dispersion_second_deriv_eq_det`, `groupVelocity_deriv_eq_omega0_second_deriv`: bordered
    Hessian determinant identities proving $dV/dk = \omega_0''(k)$.
  * `waveVelocity`, `waveDepth`, `waveModifiedGravity`, `sign_waveModifiedGravity`,
    `whitham_instability_sign`, `wave_wme_to_shallowWater`: transformation of the wave Whitham
    modulation equations into shallow-water equations $H_t + (H V)_x = 0$ and
    $V_t + V V_x + g' H_x = 0$ with modified gravity $g' = |G_\omega|^{-1} \omega_0'' \omega_2$.

## Formalization Notes

At line 408 of `r_W67_b_goode.tex`, the specialization of the
quartic coefficient is printed as $\Gamma = \frac{g k D_0}{4 T_1}$ rather than
$\Gamma = \frac{g k^2 D_0}{4 T_1}$ (missing a factor of $k$ from the $k^2 D_0$ term in the
reduced Lagrangian). Formalized in `stokesWaveGamma_tex_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2203_04033

noncomputable section

/-! ### Section 3.1: Mean flow without the wave -/

section MeanFlow

/-- Averaged Lagrangian $\mathscr{L}(b, \gamma, u, g, h_0) = (\frac{1}{2} u^2 - \gamma)(h_0 + b)
+ \frac{1}{2} g (h_0 + b)^2$ for pure uniform mean flow without waves. -/
def meanFlowLagrangian (b γ u g h₀ : ℝ) : ℝ :=
  (u ^ 2 / 2 - γ) * (h₀ + b) + g / 2 * (h₀ + b) ^ 2

theorem meanFlowLagrangian_def (b γ u g h₀ : ℝ) :
    meanFlowLagrangian b γ u g h₀ =
      (u ^ 2 / 2 - γ) * (h₀ + b) + g / 2 * (h₀ + b) ^ 2 := rfl

@[simp] theorem meanFlowLagrangian_apply (b γ u g h₀ : ℝ) :
    meanFlowLagrangian b γ u g h₀ =
      (u ^ 2 / 2 - γ) * (h₀ + b) + g / 2 * (h₀ + b) ^ 2 := rfl

/-- Fréchet/scalar derivative of `meanFlowLagrangian` with respect to surface elevation $b$:
$\partial_b \mathscr{L} = \frac{1}{2} u^2 + g(h_0 + b) - \gamma$. -/
theorem hasDerivAt_meanFlowLagrangian_b (b γ u g h₀ : ℝ) :
    HasDerivAt (fun b' ↦ meanFlowLagrangian b' γ u g h₀)
      (u ^ 2 / 2 + g * (h₀ + b) - γ) b := by
  have hb : HasDerivAt (fun b' : ℝ ↦ h₀ + b') 1 b := (hasDerivAt_id b).const_add h₀
  have h1 : HasDerivAt (fun b' : ℝ ↦ (u ^ 2 / 2 - γ) * (h₀ + b'))
      ((u ^ 2 / 2 - γ) * 1) b := hb.const_mul (u ^ 2 / 2 - γ)
  have h2 : HasDerivAt (fun b' : ℝ ↦ g / 2 * (h₀ + b') ^ 2)
      (g / 2 * ((2 : ℕ) * (h₀ + b) ^ (2 - 1) * 1)) b :=
    (hb.fun_pow 2).const_mul (g / 2)
  simp only [meanFlowLagrangian_apply]
  convert h1.fun_add h2 using 1
  simp only [Nat.cast_ofNat, mul_one]
  ring

/-- Partial derivative $\partial_b \mathscr{L} = \frac{1}{2} u^2 + g(h_0 + b) - \gamma$ of the
mean-flow Lagrangian. -/
theorem meanFlowLagrangian_deriv_b (b γ u g h₀ : ℝ) :
    deriv (fun b' ↦ meanFlowLagrangian b' γ u g h₀) b =
      u ^ 2 / 2 + g * (h₀ + b) - γ :=
  (hasDerivAt_meanFlowLagrangian_b b γ u g h₀).deriv

/-- Derivative of `meanFlowLagrangian` with respect to pseudo-frequency $\gamma$:
$\partial_\gamma \mathscr{L} = -(h_0 + b)$. -/
theorem hasDerivAt_meanFlowLagrangian_gamma (b γ u g h₀ : ℝ) :
    HasDerivAt (fun γ' ↦ meanFlowLagrangian b γ' u g h₀) (-(h₀ + b)) γ := by
  have h1 : HasDerivAt (fun γ' : ℝ ↦ (u ^ 2 / 2 - γ') * (h₀ + b))
      ((0 - 1) * (h₀ + b)) γ :=
    ((hasDerivAt_const γ (u ^ 2 / 2)).fun_sub (hasDerivAt_id γ)).mul_const (h₀ + b)
  have h2 : HasDerivAt (fun _ : ℝ ↦ g / 2 * (h₀ + b) ^ 2) 0 γ :=
    hasDerivAt_const γ _
  simp only [meanFlowLagrangian_apply]
  convert h1.fun_add h2 using 1
  ring

/-- Partial derivative $\partial_\gamma \mathscr{L} = -(h_0 + b)$ of the mean-flow
Lagrangian. -/
theorem meanFlowLagrangian_deriv_gamma (b γ u g h₀ : ℝ) :
    deriv (fun γ' ↦ meanFlowLagrangian b γ' u g h₀) γ = -(h₀ + b) :=
  (hasDerivAt_meanFlowLagrangian_gamma b γ u g h₀).deriv

/-- Derivative of `meanFlowLagrangian` with respect to mean velocity $u$:
$\partial_u \mathscr{L} = u(h_0 + b)$. -/
theorem hasDerivAt_meanFlowLagrangian_u (b γ u g h₀ : ℝ) :
    HasDerivAt (fun u' ↦ meanFlowLagrangian b γ u' g h₀) (u * (h₀ + b)) u := by
  have hu : HasDerivAt (fun u' : ℝ ↦ u' ^ 2 / 2 - γ)
      (((2 : ℕ) * u ^ (2 - 1) * 1) / 2 - 0) u :=
    (((hasDerivAt_id u).fun_pow 2).div_const 2).fun_sub (hasDerivAt_const u γ)
  have h1 : HasDerivAt (fun u' : ℝ ↦ (u' ^ 2 / 2 - γ) * (h₀ + b))
      ((((2 : ℕ) * u ^ (2 - 1) * 1) / 2 - 0) * (h₀ + b)) u :=
    hu.mul_const (h₀ + b)
  have h2 : HasDerivAt (fun _ : ℝ ↦ g / 2 * (h₀ + b) ^ 2) 0 u :=
    hasDerivAt_const u _
  simp only [meanFlowLagrangian_apply]
  convert h1.fun_add h2 using 1
  simp only [Nat.cast_ofNat, mul_one]
  ring

/-- Partial derivative $\partial_u \mathscr{L} = u(h_0 + b)$ of the mean-flow Lagrangian. -/
theorem meanFlowLagrangian_deriv_u (b γ u g h₀ : ℝ) :
    deriv (fun u' ↦ meanFlowLagrangian b γ u' g h₀) u = u * (h₀ + b) :=
  (hasDerivAt_meanFlowLagrangian_u b γ u g h₀).deriv

private lemma hasDerivAt_const_add_field {f : ℝ → ℝ} {c x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s ↦ c + f s) (deriv f x) x :=
  hf.hasDerivAt.const_add c

private lemma hasDerivAt_neg_const_add_field {f : ℝ → ℝ} {c x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s ↦ -(c + f s)) (-deriv f x) x :=
  (hasDerivAt_const_add_field hf).fun_neg

/-- Equivalence between the mean-flow Whitham modulation system and the classical 1D
shallow-water equations: for differentiable fields $b(t, x), u(t, x), \gamma(t, x)$ and constant
still-water depth $h_0$, if $\mathscr{L}_b = 0$ ($\gamma = \frac{1}{2} u^2 + g(h_0 + b)$),
$\partial_x \mathscr{L}_u - \partial_t \mathscr{L}_\gamma = 0$, and
$\partial_t u + \partial_x \gamma = 0$, then the total depth $h(t, x) := h_0 + b(t, x)$ and
velocity $u(t, x)$ satisfy the classical 1D shallow-water system
$\partial_t h + \partial_x(u h) = 0$ and $\partial_t u + u\,\partial_x u + g\,\partial_x h = 0$,
as well as the conservative mass and momentum balance laws in `PDE.ShallowWater`. -/
theorem meanFlow_wme_to_shallowWater {b u γ : ℝ → ℝ → ℝ} {g h₀ t x : ℝ}
    (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t)
    (hb_x : DifferentiableAt ℝ (b t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_x : DifferentiableAt ℝ (u t) x)
    (hLb : ∀ y, deriv (fun b' ↦ meanFlowLagrangian b' (γ t y) (u t y) g h₀) (b t y) = 0)
    (haction : deriv (fun y ↦ deriv (fun u' ↦ meanFlowLagrangian (b t y) (γ t y) u' g h₀)
        (u t y)) x -
      deriv (fun s ↦ deriv (fun γ' ↦ meanFlowLagrangian (b s x) γ' (u s x) g h₀)
        (γ s x)) t = 0)
    (hwaves : deriv (fun s ↦ u s x) t + deriv (γ t) x = 0) :
    let h : ℝ → ℝ → ℝ := fun s y ↦ h₀ + b s y
    deriv (fun s ↦ h s x) t + deriv (fun y ↦ u t y * h t y) x = 0 ∧
      deriv (fun s ↦ h s x) t + h t x * deriv (u t) x + u t x * deriv (h t) x = 0 ∧
      deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h t) x = 0 ∧
      deriv (fun s ↦ h s x * u s x) t +
        deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x = 0 ∧
      PDE.ShallowWater.primToCons ![h t x, u t x] = ![h t x, h t x * u t x] := by
  intro h
  have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t :=
    (hasDerivAt_const_add_field hb_t).differentiableAt
  have hh_x : DifferentiableAt ℝ (h t) x :=
    (hasDerivAt_const_add_field hb_x).differentiableAt
  have hht_eq : deriv (fun s ↦ h s x) t = deriv (fun s ↦ b s x) t :=
    (hasDerivAt_const_add_field hb_t).deriv
  have hhx_eq : deriv (h t) x = deriv (b t) x :=
    (hasDerivAt_const_add_field hb_x).deriv
  have hact_rew : deriv (fun y ↦ u t y * h t y) x - deriv (fun s ↦ -(h s x)) t = 0 := by
    simpa only [meanFlowLagrangian_deriv_u, meanFlowLagrangian_deriv_gamma, h] using haction
  have hneg_t : deriv (fun s ↦ -(h s x)) t = -deriv (fun s ↦ h s x) t :=
    (hasDerivAt_neg_const_add_field hb_t).deriv.trans (by rw [hht_eq])
  have hmass_uh : deriv (fun s ↦ h s x) t + deriv (fun y ↦ u t y * h t y) x = 0 := by
    rw [hneg_t] at hact_rew
    linarith
  have hmass_hu : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x = 0 := by
    have hcomm : (fun y ↦ h t y * u t y) = (fun y ↦ u t y * h t y) := funext fun y ↦ mul_comm _ _
    rwa [hcomm]
  have hmass_prim :
      deriv (fun s ↦ h s x) t + h t x * deriv (u t) x + u t x * deriv (h t) x = 0 := by
    rw [← PDE.ShallowWater.mass_continuity_eq_prim hh_x hu_x]
    exact hmass_hu
  have hγ_fn : γ t = fun y ↦ u t y ^ 2 / 2 + g * h t y := by
    ext y
    have hy := hLb y
    rw [meanFlowLagrangian_deriv_b] at hy
    dsimp [h]
    linarith
  have hdγ : HasDerivAt (γ t) (u t x * deriv (u t) x + g * deriv (h t) x) x := by
    rw [hγ_fn]
    have hd1 : HasDerivAt (fun y ↦ u t y ^ 2 / 2)
        (((2 : ℕ) * u t x ^ (2 - 1) * deriv (u t) x) / 2) x :=
      (hu_x.hasDerivAt.fun_pow 2).div_const 2
    have hd2 : HasDerivAt (fun y ↦ g * h t y) (g * deriv (h t) x) x :=
      hh_x.hasDerivAt.const_mul g
    convert hd1.fun_add hd2 using 1
    simp only [Nat.cast_ofNat]
    ring
  have hmom_prim : deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h t) x = 0 := by
    rw [add_assoc, ← hdγ.deriv]
    linarith
  have hmom_cons :
      deriv (fun s ↦ h s x * u s x) t +
        deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x = 0 := by
    rw [PDE.ShallowWater.momentum_flux_div_decomp g hh_t hu_t hh_x hu_x, hmass_hu, hmom_prim]
    ring
  exact ⟨hmass_uh, hmass_prim, hmom_prim, hmom_cons, rfl⟩

end MeanFlow

/-! ### Section 3.2: Wave without the mean flow -/

section WaveComponent

/-- Weakly nonlinear wave averaged Lagrangian
$\mathscr{L}(G, \Gamma, a, \omega, k) = G(\omega, k) a^2 + \frac{1}{2} \Gamma a^4$. -/
def weaklyNonlinearWaveLagrangian (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) : ℝ :=
  G ω k * a ^ 2 + Γ * a ^ 4 / 2

theorem weaklyNonlinearWaveLagrangian_def (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    weaklyNonlinearWaveLagrangian G Γ a ω k = G ω k * a ^ 2 + Γ * a ^ 4 / 2 := rfl

@[simp] theorem weaklyNonlinearWaveLagrangian_apply (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    weaklyNonlinearWaveLagrangian G Γ a ω k = G ω k * a ^ 2 + Γ * a ^ 4 / 2 := rfl

theorem hasDerivAt_weaklyNonlinearWaveLagrangian_a (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    HasDerivAt (fun a' ↦ weaklyNonlinearWaveLagrangian G Γ a' ω k)
      (2 * a * (G ω k + Γ * a ^ 2)) a := by
  have h1 : HasDerivAt (fun a' : ℝ ↦ G ω k * a' ^ 2)
      (G ω k * ((2 : ℕ) * a ^ (2 - 1) * 1)) a :=
    ((hasDerivAt_id a).fun_pow 2).const_mul (G ω k)
  have h2 : HasDerivAt (fun a' : ℝ ↦ Γ * a' ^ 4 / 2)
      ((Γ * ((4 : ℕ) * a ^ (4 - 1) * 1)) / 2) a :=
    (((hasDerivAt_id a).fun_pow 4).const_mul Γ).div_const 2
  simp only [weaklyNonlinearWaveLagrangian_apply]
  convert h1.fun_add h2 using 1
  simp only [Nat.cast_ofNat, mul_one]
  ring

/-- Partial derivative $\partial_a \mathscr{L} = 2 a (G(\omega, k) + \Gamma a^2)$ of the weakly
nonlinear wave Lagrangian. -/
theorem weaklyNonlinearWaveLagrangian_deriv_a (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    deriv (fun a' ↦ weaklyNonlinearWaveLagrangian G Γ a' ω k) a =
      2 * a * (G ω k + Γ * a ^ 2) :=
  (hasDerivAt_weaklyNonlinearWaveLagrangian_a G Γ a ω k).deriv

/-- Stokes-wave specialization $G(\omega, k) = \frac{1}{4} g (1 - \frac{\omega^2}{g k T_1})$
of the quadratic dispersion coefficient. -/
def stokesWaveG (g T₁ ω k : ℝ) : ℝ :=
  g / 4 * (1 - ω ^ 2 / (g * k * T₁))

theorem stokesWaveG_def (g T₁ ω k : ℝ) :
    stokesWaveG g T₁ ω k = g / 4 * (1 - ω ^ 2 / (g * k * T₁)) := rfl

@[simp] theorem stokesWaveG_apply (g T₁ ω k : ℝ) :
    stokesWaveG g T₁ ω k = g / 4 * (1 - ω ^ 2 / (g * k * T₁)) := rfl

/-- Exact Stokes-wave specialization $\Gamma = \frac{g k^2 D_0}{4 T_1}$ of the quartic
nonlinearity coefficient in $\mathscr{L} = G(\omega, k) a^2 + \frac{1}{2} \Gamma a^4$. -/
def stokesWaveGamma (g T₁ D₀ k : ℝ) : ℝ :=
  g * k ^ 2 * D₀ / (4 * T₁)

theorem stokesWaveGamma_def (g T₁ D₀ k : ℝ) :
    stokesWaveGamma g T₁ D₀ k = g * k ^ 2 * D₀ / (4 * T₁) := rfl

@[simp] theorem stokesWaveGamma_apply (g T₁ D₀ k : ℝ) :
    stokesWaveGamma g T₁ D₀ k = g * k ^ 2 * D₀ / (4 * T₁) := rfl

/-- Exact algebraic match between `weaklyNonlinearWaveLagrangian` specialized to `stokesWaveG`
and `stokesWaveGamma` and the zero-mean-flow wave Lagrangian
$\frac{1}{2} E (1 - \frac{\omega^2}{g k T_1}) + \frac{1}{2} E^2 \frac{k^2 D_0}{g T_1}$ with
wave energy density $E = \frac{1}{2} g a^2$. -/
theorem stokesWaveLagrangian_eq_energy_form {g T₁ D₀ a ω k : ℝ} (hg : g ≠ 0) :
    let E : ℝ := g * a ^ 2 / 2
    weaklyNonlinearWaveLagrangian (stokesWaveG g T₁) (stokesWaveGamma g T₁ D₀ k) a ω k =
      E / 2 * (1 - ω ^ 2 / (g * k * T₁)) + E ^ 2 / 2 * (k ^ 2 * D₀ / (g * T₁)) := by
  intro E
  simp only [weaklyNonlinearWaveLagrangian_apply, stokesWaveG_apply, stokesWaveGamma_apply, E]
  field_simp [hg]
  ring

/-- Counterexample documenting the erratum at line 408 of
`r_W67_b_goode.tex`: at $g = 1$, $T_1 = 1/2$, $D_0 = 1$, and
$k = 2$, the printed formula $\frac{g k D_0}{4 T_1}$ evaluates to $1$, whereas the exact
coefficient `stokesWaveGamma` $\frac{g k^2 D_0}{4 T_1}$ required to match the reduced Lagrangian
evaluates to $2$. -/
theorem stokesWaveGamma_tex_erratum :
    let g : ℝ := 1
    let T₁ : ℝ := 1 / 2
    let D₀ : ℝ := 1
    let k : ℝ := 2
    g * k * D₀ / (4 * T₁) = 1 ∧
      stokesWaveGamma g T₁ D₀ k = 2 ∧
      g * k * D₀ / (4 * T₁) ≠ stokesWaveGamma g T₁ D₀ k := by
  simp only [stokesWaveGamma_apply]
  norm_num

/-- Nonlinear dispersion relation $G(\omega, k) + \Gamma a^2 = 0$ arising from
$\mathscr{L}_a = 0$ at nonzero amplitude $a \neq 0$. -/
def nonlinearDispersionRel (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) : Prop :=
  G ω k + Γ * a ^ 2 = 0

theorem nonlinearDispersionRel_def (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    nonlinearDispersionRel G Γ a ω k ↔ G ω k + Γ * a ^ 2 = 0 := Iff.rfl

@[simp] theorem nonlinearDispersionRel_iff (G : ℝ → ℝ → ℝ) (Γ a ω k : ℝ) :
    nonlinearDispersionRel G Γ a ω k ↔ G ω k + Γ * a ^ 2 = 0 := Iff.rfl

/-- At nonzero amplitude $a \neq 0$, the Euler-Lagrange stationarity condition
$\partial_a \mathscr{L} = 0$ is equivalent to the nonlinear dispersion relation
$G(\omega, k) + \Gamma a^2 = 0$. -/
theorem weaklyNonlinearWaveLagrangian_deriv_a_eq_zero_iff {G : ℝ → ℝ → ℝ} {Γ a ω k : ℝ}
    (ha : a ≠ 0) :
    deriv (fun a' ↦ weaklyNonlinearWaveLagrangian G Γ a' ω k) a = 0 ↔
      nonlinearDispersionRel G Γ a ω k := by
  rw [weaklyNonlinearWaveLagrangian_deriv_a, nonlinearDispersionRel_iff]
  constructor
  · intro h
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    exact (mul_eq_zero.mp h).resolve_left h2a
  · intro h
    rw [h, mul_zero]

/-- Second-order Stokes frequency correction $\omega_2(k) = -\Gamma / G_\omega(\omega_0(k), k)$
along the linear dispersion branch $G(\omega_0(k), k) = 0$. -/
def stokesFrequencyCorrection (Gω : ℝ → ℝ → ℝ) (Γ : ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) : ℝ :=
  -Γ / Gω (ω₀ k) k

theorem stokesFrequencyCorrection_def (Gω : ℝ → ℝ → ℝ) (Γ : ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) :
    stokesFrequencyCorrection Gω Γ ω₀ k = -Γ / Gω (ω₀ k) k := rfl

@[simp] theorem stokesFrequencyCorrection_apply (Gω : ℝ → ℝ → ℝ) (Γ : ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) :
    stokesFrequencyCorrection Gω Γ ω₀ k = -Γ / Gω (ω₀ k) k := rfl

/-- Perturbation expansion of the nonlinear dispersion relation
$G(\omega_0(k) + \omega_2(k) a^2, k) + \Gamma a^2 = 0$ in $\varepsilon = a^2$: when
$G(\omega_0(k), k) = 0$, $G_\omega(\omega_0(k), k) \neq 0$, and
$\omega_2(k) = -\Gamma / G_\omega(\omega_0(k), k)$, both the $O(1)$ value and the $O(a^2)$
derivative at $\varepsilon = 0$ vanish identically. -/
theorem stokesFrequencyCorrection_spec {G Gω : ℝ → ℝ → ℝ} {Γ : ℝ} {ω₀ : ℝ → ℝ} {k : ℝ}
    (hG₀ : G (ω₀ k) k = 0) (hGω_ne : Gω (ω₀ k) k ≠ 0)
    (hG_deriv : HasDerivAt (fun ω ↦ G ω k) (Gω (ω₀ k) k) (ω₀ k)) :
    let ω₂ : ℝ := stokesFrequencyCorrection Gω Γ ω₀ k
    G (ω₀ k) k = 0 ∧
      Gω (ω₀ k) k * ω₂ + Γ = 0 ∧
      HasDerivAt (fun ε ↦ G (ω₀ k + ω₂ * ε) k + Γ * ε) 0 0 := by
  intro ω₂
  have hlin : Gω (ω₀ k) k * ω₂ + Γ = 0 := by
    simp only [ω₂, stokesFrequencyCorrection_apply]
    field_simp [hGω_ne]
    ring
  have harg : HasDerivAt (fun ε : ℝ ↦ ω₀ k + ω₂ * ε) (0 + ω₂ * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (ω₀ k)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul ω₂)
  have hcomp : HasDerivAt (fun ε : ℝ ↦ G (ω₀ k + ω₂ * ε) k)
      (Gω (ω₀ k) k * (0 + ω₂ * 1)) 0 := by
    change HasDerivAt ((fun ω ↦ G ω k) ∘ fun ε ↦ ω₀ k + ω₂ * ε) _ 0
    exact HasDerivAt.comp (0 : ℝ) (by simpa using hG_deriv) harg
  refine ⟨hG₀, hlin, ?_⟩
  have hsum : HasDerivAt (fun ε ↦ G (ω₀ k + ω₂ * ε) k + Γ * ε)
      (Gω (ω₀ k) k * (0 + ω₂ * 1) + Γ * 1) 0 :=
    hcomp.fun_add ((hasDerivAt_id (0 : ℝ)).const_mul Γ)
  have hzero : Gω (ω₀ k) k * (0 + ω₂ * 1) + Γ * 1 = 0 := by linarith
  rw [hzero] at hsum
  exact hsum

/-- Symmetric $3 \times 3$ bordered Hessian matrix
$\begin{pmatrix} G_{\omega\omega} & G_{\omega k} & G_\omega \\
G_{\omega k} & G_{kk} & G_k \\ G_\omega & G_k & 0 \end{pmatrix}$
associated with the implicit dispersion relation $G(\omega_0(k), k) = 0$. -/
def borderedDispersionHessian (Gω G_k Gωω Gωk Gkk : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Gωω, Gωk, Gω], ![Gωk, Gkk, G_k], ![Gω, G_k, 0]]

theorem borderedDispersionHessian_def (Gω G_k Gωω Gωk Gkk : ℝ) :
    borderedDispersionHessian Gω G_k Gωω Gωk Gkk =
      Matrix.of ![![Gωω, Gωk, Gω], ![Gωk, Gkk, G_k], ![Gω, G_k, 0]] := rfl

@[simp] theorem borderedDispersionHessian_apply (Gω G_k Gωω Gωk Gkk : ℝ) (i j : Fin 3) :
    borderedDispersionHessian Gω G_k Gωω Gωk Gkk i j =
      (![![Gωω, Gωk, Gω], ![Gωk, Gkk, G_k], ![Gω, G_k, 0]] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- Explicit expansion of the $3 \times 3$ bordered dispersion Hessian determinant:
$\det \begin{pmatrix} G_{\omega\omega} & G_{\omega k} & G_\omega \\
G_{\omega k} & G_{kk} & G_k \\ G_\omega & G_k & 0 \end{pmatrix} =
2 G_\omega G_k G_{\omega k} - G_\omega^2 G_{kk} - G_k^2 G_{\omega\omega}$. -/
theorem borderedDispersionHessian_det (Gω G_k Gωω Gωk Gkk : ℝ) :
    (borderedDispersionHessian Gω G_k Gωω Gωk Gkk).det =
      2 * Gω * G_k * Gωk - Gω ^ 2 * Gkk - G_k ^ 2 * Gωω := by
  simp [borderedDispersionHessian_def, Matrix.det_fin_three]
  ring

/-- Linear group velocity $V(k) = c_g(k) = -G_k(\omega_0(k), k) / G_\omega(\omega_0(k), k)$
along the linear dispersion branch $G(\omega_0(k), k) = 0$. -/
def waveVelocity (Gω G_k : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) : ℝ :=
  -G_k (ω₀ k) k / Gω (ω₀ k) k

theorem waveVelocity_def (Gω G_k : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) :
    waveVelocity Gω G_k ω₀ k = -G_k (ω₀ k) k / Gω (ω₀ k) k := rfl

@[simp] theorem waveVelocity_apply (Gω G_k : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k : ℝ) :
    waveVelocity Gω G_k ω₀ k = -G_k (ω₀ k) k / Gω (ω₀ k) k := rfl

/-- Effective shallow-water wave depth $H = |G_\omega(\omega_0(k), k)| a^2$. -/
def waveDepth (Gω : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k a : ℝ) : ℝ :=
  |Gω (ω₀ k) k| * a ^ 2

theorem waveDepth_def (Gω : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k a : ℝ) :
    waveDepth Gω ω₀ k a = |Gω (ω₀ k) k| * a ^ 2 := rfl

@[simp] theorem waveDepth_apply (Gω : ℝ → ℝ → ℝ) (ω₀ : ℝ → ℝ) (k a : ℝ) :
    waveDepth Gω ω₀ k a = |Gω (ω₀ k) k| * a ^ 2 := rfl

/-- Effective modified gravity $g' = |G_\omega(\omega_0(k), k)|^{-1} \omega_0''(k) \omega_2(k)$
governing the wave-envelope shallow-water equations. -/
def waveModifiedGravity (Gω : ℝ → ℝ → ℝ) (ω₀ ω₀'' ω₂ : ℝ → ℝ) (k : ℝ) : ℝ :=
  1 / |Gω (ω₀ k) k| * ω₀'' k * ω₂ k

theorem waveModifiedGravity_def (Gω : ℝ → ℝ → ℝ) (ω₀ ω₀'' ω₂ : ℝ → ℝ) (k : ℝ) :
    waveModifiedGravity Gω ω₀ ω₀'' ω₂ k = 1 / |Gω (ω₀ k) k| * ω₀'' k * ω₂ k := rfl

@[simp] theorem waveModifiedGravity_apply (Gω : ℝ → ℝ → ℝ) (ω₀ ω₀'' ω₂ : ℝ → ℝ) (k : ℝ) :
    waveModifiedGravity Gω ω₀ ω₀'' ω₂ k = 1 / |Gω (ω₀ k) k| * ω₀'' k * ω₂ k := rfl

/-- Sign characterization of the modified gravity $g'$: whenever $G_\omega(\omega_0(k), k) \neq 0$,
$\mathrm{sign}(g') = \mathrm{sign}(\omega_0''(k)\, \omega_2(k))$. -/
theorem sign_waveModifiedGravity {Gω : ℝ → ℝ → ℝ} {ω₀ ω₀'' ω₂ : ℝ → ℝ} {k : ℝ}
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    Real.sign (waveModifiedGravity Gω ω₀ ω₀'' ω₂ k) = Real.sign (ω₀'' k * ω₂ k) ∧
      (0 < waveModifiedGravity Gω ω₀ ω₀'' ω₂ k ↔ 0 < ω₀'' k * ω₂ k) ∧
      (waveModifiedGravity Gω ω₀ ω₀'' ω₂ k < 0 ↔ ω₀'' k * ω₂ k < 0) := by
  have hpos : 0 < 1 / |Gω (ω₀ k) k| := one_div_pos.mpr (abs_pos.mpr hGω_ne)
  have hrew : waveModifiedGravity Gω ω₀ ω₀'' ω₂ k =
      (1 / |Gω (ω₀ k) k|) * (ω₀'' k * ω₂ k) := by
    simp only [waveModifiedGravity_apply]
    ring
  rw [hrew]
  refine ⟨?_, mul_pos_iff_of_pos_left hpos,
    ⟨fun h ↦ neg_of_mul_neg_right h (le_of_lt hpos), fun h ↦ mul_neg_of_pos_of_neg hpos h⟩⟩
  rcases lt_trichotomy (ω₀'' k * ω₂ k) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hpos hlt), Real.sign_of_neg hlt]
  · rw [heq, mul_zero]
  · rw [Real.sign_of_pos (mul_pos hpos hgt), Real.sign_of_pos hgt]

/-- Whitham modulational instability criterion: for $G_\omega(\omega_0(k), k) \neq 0$, the
wave-envelope shallow-water system is elliptic / ill-posed ($g' < 0$) when
$\omega_0''(k)\, \omega_2(k) < 0$ (e.g., deep-water gravity waves with $\omega_0'' < 0 < \omega_2$)
and hyperbolic ($g' > 0$) when $\omega_0''(k)\, \omega_2(k) > 0$. -/
theorem whitham_instability_sign {Gω : ℝ → ℝ → ℝ} {ω₀ ω₀'' ω₂ : ℝ → ℝ} {k : ℝ}
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    (ω₀'' k < 0 → 0 < ω₂ k → waveModifiedGravity Gω ω₀ ω₀'' ω₂ k < 0) ∧
      (ω₀'' k < 0 → ω₂ k < 0 → 0 < waveModifiedGravity Gω ω₀ ω₀'' ω₂ k) := by
  rcases sign_waveModifiedGravity (Gω := Gω) (ω₀ := ω₀) (ω₀'' := ω₀'') (ω₂ := ω₂) hGω_ne with
    ⟨_, hpos, hneg⟩
  exact ⟨fun h1 h2 ↦ hneg.mpr (mul_neg_of_neg_of_pos h1 h2),
    fun h1 h2 ↦ hpos.mpr (mul_pos_of_neg_of_neg h1 h2)⟩

private lemma omega0_deriv_eq_velocity {G Gω G_k : ℝ → ℝ → ℝ} {ω₀ ω₀' : ℝ → ℝ} {k : ℝ}
    (hG_zero : ∀ k', G (ω₀ k') k' = 0)
    (hG_chain : HasDerivAt (fun k' ↦ G (ω₀ k') k') (Gω (ω₀ k) k * ω₀' k + G_k (ω₀ k) k) k)
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    ω₀' k = waveVelocity Gω G_k ω₀ k := by
  have hconst : HasDerivAt (fun k' ↦ G (ω₀ k') k') 0 k := by
    have h0 : (fun k' ↦ G (ω₀ k') k') = fun _ ↦ (0 : ℝ) := funext hG_zero
    rw [h0]
    exact hasDerivAt_const k (0 : ℝ)
  have hsum : Gω (ω₀ k) k * ω₀' k + G_k (ω₀ k) k = 0 :=
    hG_chain.unique hconst
  simp only [waveVelocity_apply]
  field_simp [hGω_ne]
  linarith

/-- First bordered-Hessian determinant identity: along the dispersion curve
$G(\omega_0(k), k) = 0$ with $G_\omega(\omega_0(k), k) \neq 0$, the wavenumber derivative of the
group velocity $V(k) = -G_k(\omega_0(k), k) / G_\omega(\omega_0(k), k)$ satisfies
$\frac{dV}{dk} = G_\omega^{-3} \det \begin{pmatrix} G_{\omega\omega} & G_{\omega k} & G_\omega \\
G_{\omega k} & G_{kk} & G_k \\ G_\omega & G_k & 0 \end{pmatrix}$. -/
theorem groupVelocity_deriv_eq_det {G Gω G_k Gωω Gωk Gkk : ℝ → ℝ → ℝ} {ω₀ ω₀' : ℝ → ℝ} {k : ℝ}
    (hG_zero : ∀ k', G (ω₀ k') k' = 0)
    (hG_chain : HasDerivAt (fun k' ↦ G (ω₀ k') k') (Gω (ω₀ k) k * ω₀' k + G_k (ω₀ k) k) k)
    (hGω_chain : HasDerivAt (fun k' ↦ Gω (ω₀ k') k')
      (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) k)
    (hGk_chain : HasDerivAt (fun k' ↦ G_k (ω₀ k') k')
      (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) k)
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    HasDerivAt (waveVelocity Gω G_k ω₀)
      ((borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
        (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det / (Gω (ω₀ k) k) ^ 3) k ∧
      deriv (waveVelocity Gω G_k ω₀) k =
        (borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
          (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det / (Gω (ω₀ k) k) ^ 3 := by
  have hω₀' : ω₀' k = -G_k (ω₀ k) k / Gω (ω₀ k) k := by
    simpa [waveVelocity_apply] using omega0_deriv_eq_velocity hG_zero hG_chain hGω_ne
  have hnegGk : HasDerivAt (fun k' ↦ -G_k (ω₀ k') k')
      (-(Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k)) k :=
    hGk_chain.fun_neg
  have hquot : HasDerivAt (fun k' ↦ -G_k (ω₀ k') k' / Gω (ω₀ k') k')
      ((-(Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) * Gω (ω₀ k) k -
        (-G_k (ω₀ k) k) * (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k)) / (Gω (ω₀ k) k) ^ 2) k :=
    hnegGk.fun_div hGω_chain hGω_ne
  have hvel : (fun k' ↦ -G_k (ω₀ k') k' / Gω (ω₀ k') k') = waveVelocity Gω G_k ω₀ := rfl
  rw [hvel] at hquot
  have halg : (-(Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) * Gω (ω₀ k) k -
      (-G_k (ω₀ k) k) * (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k)) / (Gω (ω₀ k) k) ^ 2 =
      (borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
        (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det / (Gω (ω₀ k) k) ^ 3 := by
    rw [borderedDispersionHessian_det, hω₀']
    field_simp [hGω_ne]
    ring
  have hd : HasDerivAt (waveVelocity Gω G_k ω₀)
      ((borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
        (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det / (Gω (ω₀ k) k) ^ 3) k := by
    rwa [halg] at hquot
  exact ⟨hd, hd.deriv⟩

/-- Second bordered-Hessian determinant identity: differentiating $G(\omega_0(k), k) = 0$
twice with respect to $k$ yields
$G_\omega^3 \omega_0''(k) = \det \begin{pmatrix} G_{\omega\omega} & G_{\omega k} & G_\omega \\
G_{\omega k} & G_{kk} & G_k \\ G_\omega & G_k & 0 \end{pmatrix}$. -/
theorem dispersion_second_deriv_eq_det {G Gω G_k Gωω Gωk Gkk : ℝ → ℝ → ℝ}
    {ω₀ ω₀' ω₀'' : ℝ → ℝ} {k : ℝ}
    (hG_zero : ∀ k', G (ω₀ k') k' = 0)
    (hG_chain_all : ∀ k', HasDerivAt (fun k'' ↦ G (ω₀ k'') k'')
      (Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k') k')
    (hω₀' : HasDerivAt ω₀' (ω₀'' k) k)
    (hGω_chain : HasDerivAt (fun k' ↦ Gω (ω₀ k') k')
      (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) k)
    (hGk_chain : HasDerivAt (fun k' ↦ G_k (ω₀ k') k')
      (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) k)
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    (Gω (ω₀ k) k) ^ 3 * ω₀'' k =
      (borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
        (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det := by
  have hfirst_all : ∀ k', Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k' = 0 := by
    intro k'
    have h0 : (fun k'' ↦ G (ω₀ k'') k'') = fun _ ↦ (0 : ℝ) := funext hG_zero
    exact (hG_chain_all k').unique (h0 ▸ hasDerivAt_const k' (0 : ℝ))
  have hω₀'_k : ω₀' k = -G_k (ω₀ k) k / Gω (ω₀ k) k := by
    have hk := hfirst_all k
    field_simp [hGω_ne]
    linarith
  have hprod : HasDerivAt (fun k' ↦ Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k')
      ((Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) * ω₀' k + Gω (ω₀ k) k * ω₀'' k +
        (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k)) k :=
    (hGω_chain.fun_mul hω₀').fun_add hGk_chain
  have hconst0 : HasDerivAt (fun k' ↦ Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k') 0 k := by
    have h0 : (fun k' ↦ Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k') = fun _ ↦ (0 : ℝ) :=
      funext hfirst_all
    rw [h0]
    exact hasDerivAt_const k (0 : ℝ)
  have hsecond : (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) * ω₀' k + Gω (ω₀ k) k * ω₀'' k +
      (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) = 0 :=
    hprod.unique hconst0
  rw [borderedDispersionHessian_det]
  have hsolve : Gω (ω₀ k) k * ω₀'' k =
      -(Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) * ω₀' k -
        (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) := by
    linarith
  calc (Gω (ω₀ k) k) ^ 3 * ω₀'' k
      = (Gω (ω₀ k) k) ^ 2 * (Gω (ω₀ k) k * ω₀'' k) := by ring
    _ = (Gω (ω₀ k) k) ^ 2 *
          (-(Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) * ω₀' k -
            (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k)) := by rw [hsolve]
    _ = 2 * Gω (ω₀ k) k * G_k (ω₀ k) k * Gωk (ω₀ k) k -
          (Gω (ω₀ k) k) ^ 2 * Gkk (ω₀ k) k -
          (G_k (ω₀ k) k) ^ 2 * Gωω (ω₀ k) k := by
        rw [hω₀'_k]
        field_simp [hGω_ne]
        ring

/-- Equality $\frac{dV}{dk}(k) = \omega_0''(k)$ between the wavenumber derivative of the group
velocity and the second derivative of the linear dispersion frequency. -/
theorem groupVelocity_deriv_eq_omega0_second_deriv {G Gω G_k Gωω Gωk Gkk : ℝ → ℝ → ℝ}
    {ω₀ ω₀' ω₀'' : ℝ → ℝ} {k : ℝ}
    (hG_zero : ∀ k', G (ω₀ k') k' = 0)
    (hG_chain_all : ∀ k', HasDerivAt (fun k'' ↦ G (ω₀ k'') k'')
      (Gω (ω₀ k') k' * ω₀' k' + G_k (ω₀ k') k') k')
    (hω₀' : HasDerivAt ω₀' (ω₀'' k) k)
    (hGω_chain : HasDerivAt (fun k' ↦ Gω (ω₀ k') k')
      (Gωω (ω₀ k) k * ω₀' k + Gωk (ω₀ k) k) k)
    (hGk_chain : HasDerivAt (fun k' ↦ G_k (ω₀ k') k')
      (Gωk (ω₀ k) k * ω₀' k + Gkk (ω₀ k) k) k)
    (hGω_ne : Gω (ω₀ k) k ≠ 0) :
    HasDerivAt (waveVelocity Gω G_k ω₀) (ω₀'' k) k ∧
      deriv (waveVelocity Gω G_k ω₀) k = ω₀'' k := by
  rcases groupVelocity_deriv_eq_det hG_zero (hG_chain_all k) hGω_chain hGk_chain hGω_ne with
    ⟨hdV, hderivV⟩
  have hdet := dispersion_second_deriv_eq_det hG_zero hG_chain_all hω₀' hGω_chain hGk_chain hGω_ne
  have hpow_ne : (Gω (ω₀ k) k) ^ 3 ≠ 0 := pow_ne_zero 3 hGω_ne
  have hratio : (borderedDispersionHessian (Gω (ω₀ k) k) (G_k (ω₀ k) k) (Gωω (ω₀ k) k)
      (Gωk (ω₀ k) k) (Gkk (ω₀ k) k)).det / (Gω (ω₀ k) k) ^ 3 = ω₀'' k := by
    rw [← hdet, mul_div_cancel_left₀ _ hpow_ne]
  rw [hratio] at hdV hderivV
  exact ⟨hdV, hderivV⟩

/-- Equivalence between the weakly nonlinear wave Whitham modulation equations and the
shallow-water equations with modified gravity $g'$: given spacetime fields $k(t, x)$ and
$a(t, x)$, linear dispersion $\omega_0(k)$ with
$G_\omega(\omega_0(k), k) = s |G_\omega(\omega_0(k), k)|$ ($s \in \{-1, +1\}$),
and second-order shift $\omega_2 = -\Gamma / G_\omega$, the remapped
wave depth $H(t, x) := |G_\omega(\omega_0(k(t, x)), k(t, x))| a(t, x)^2$ and group velocity
$V(t, x) := -G_k(\omega_0(k(t, x)), k(t, x)) / G_\omega(\omega_0(k(t, x)), k(t, x))$ satisfy
$\partial_t H + \partial_x (H V) = 0$ and $\partial_t V + V\,\partial_x V + g'\,\partial_x H = 0$,
as well as the primitive and conservative shallow-water forms with gravity $g'$. -/
theorem wave_wme_to_shallowWater {Gω G_k : ℝ → ℝ → ℝ} {ω₀ Γ : ℝ → ℝ}
    {k a ω : ℝ → ℝ → ℝ} {ω₀'' ω₂ s t x : ℝ}
    (hs_sq : s ^ 2 = 1)
    (hs_sign : ∀ s' y, Gω (ω₀ (k s' y)) (k s' y) = s * |Gω (ω₀ (k s' y)) (k s' y)|)
    (hGω_ne : ∀ y, Gω (ω₀ (k t y)) (k t y) ≠ 0)
    (hΓ : ∀ y, Γ (k t y) = -Gω (ω₀ (k t y)) (k t y) * ω₂)
    (hdV : HasDerivAt (waveVelocity Gω G_k ω₀) ω₀'' (k t x))
    (hk_t : DifferentiableAt ℝ (fun s' ↦ k s' x) t)
    (hk_x : DifferentiableAt ℝ (k t) x)
    (hH_t : DifferentiableAt ℝ (fun s' ↦ waveDepth Gω ω₀ (k s' x) (a s' x)) t)
    (hH_x : DifferentiableAt ℝ (fun y ↦ waveDepth Gω ω₀ (k t y) (a t y)) x)
    (hHV_x : DifferentiableAt ℝ (fun y ↦
      waveDepth Gω ω₀ (k t y) (a t y) * waveVelocity Gω G_k ω₀ (k t y)) x)
    (haction : deriv (fun y ↦ G_k (ω₀ (k t y)) (k t y) * a t y ^ 2) x -
      deriv (fun s' ↦ Gω (ω₀ (k s' x)) (k s' x) * a s' x ^ 2) t = 0)
    (hwaves : deriv (fun s' ↦ k s' x) t + deriv (ω t) x = 0)
    (hdisp_x : Gω (ω₀ (k t x)) (k t x) * deriv (ω t) x +
      G_k (ω₀ (k t x)) (k t x) * deriv (k t) x +
      deriv (fun y ↦ Γ (k t y) * a t y ^ 2) x = 0) :
    let H : ℝ → ℝ → ℝ := fun s' y ↦ waveDepth Gω ω₀ (k s' y) (a s' y)
    let V : ℝ → ℝ → ℝ := fun s' y ↦ waveVelocity Gω G_k ω₀ (k s' y)
    let g' : ℝ := 1 / |Gω (ω₀ (k t x)) (k t x)| * ω₀'' * ω₂
    deriv (fun s' ↦ H s' x) t + deriv (fun y ↦ H t y * V t y) x = 0 ∧
      deriv (fun s' ↦ H s' x) t + H t x * deriv (V t) x + V t x * deriv (H t) x = 0 ∧
      deriv (fun s' ↦ V s' x) t + V t x * deriv (V t) x + g' * deriv (H t) x = 0 ∧
      deriv (fun s' ↦ H s' x * V s' x) t +
        deriv (fun y ↦ H t y * V t y ^ 2 + g' / 2 * H t y ^ 2) x = 0 := by
  intro H V g'
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0] at hs_sq
    norm_num at hs_sq
  have hGω_fn : (fun s' ↦ Gω (ω₀ (k s' x)) (k s' x) * a s' x ^ 2) =
      fun s' ↦ s * H s' x := by
    ext s'
    dsimp [H, waveDepth]
    calc Gω (ω₀ (k s' x)) (k s' x) * a s' x ^ 2
        = (s * |Gω (ω₀ (k s' x)) (k s' x)|) * a s' x ^ 2 := by
            conv_lhs => rw [hs_sign s' x]
      _ = s * (|Gω (ω₀ (k s' x)) (k s' x)| * a s' x ^ 2) := by ring
  have hGk_fn : (fun y ↦ G_k (ω₀ (k t y)) (k t y) * a t y ^ 2) =
      fun y ↦ (-s) * (H t y * V t y) := by
    ext y
    have hy : Gω (ω₀ (k t y)) (k t y) ≠ 0 := hGω_ne y
    have habs_ne : |Gω (ω₀ (k t y)) (k t y)| ≠ 0 := abs_ne_zero.mpr hy
    dsimp [H, V, waveDepth, waveVelocity]
    calc G_k (ω₀ (k t y)) (k t y) * a t y ^ 2
        = (-s) * (|Gω (ω₀ (k t y)) (k t y)| * a t y ^ 2 *
            (-G_k (ω₀ (k t y)) (k t y) / (s * |Gω (ω₀ (k t y)) (k t y)|))) := by
            field_simp [hs_ne, habs_ne]
      _ = (-s) * (|Gω (ω₀ (k t y)) (k t y)| * a t y ^ 2 *
            (-G_k (ω₀ (k t y)) (k t y) / Gω (ω₀ (k t y)) (k t y))) := by
            conv_lhs => rw [← hs_sign t y]
  have hdt_Gω : deriv (fun s' ↦ Gω (ω₀ (k s' x)) (k s' x) * a s' x ^ 2) t =
      s * deriv (fun s' ↦ H s' x) t := by
    rw [hGω_fn]
    exact (hH_t.hasDerivAt.const_mul s).deriv
  have hdx_Gk : deriv (fun y ↦ G_k (ω₀ (k t y)) (k t y) * a t y ^ 2) x =
      (-s) * deriv (fun y ↦ H t y * V t y) x := by
    rw [hGk_fn]
    exact (hHV_x.hasDerivAt.const_mul (-s)).deriv
  have hmass_HV : deriv (fun s' ↦ H s' x) t + deriv (fun y ↦ H t y * V t y) x = 0 := by
    rw [hdx_Gk, hdt_Gω] at haction
    have hmul : (-s) * (deriv (fun s' ↦ H s' x) t + deriv (fun y ↦ H t y * V t y) x) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hs_ne)
  have hΓ_fn : (fun y ↦ Γ (k t y) * a t y ^ 2) = fun y ↦ (-s * ω₂) * H t y := by
    ext y
    dsimp [H, waveDepth]
    calc Γ (k t y) * a t y ^ 2
        = (-Gω (ω₀ (k t y)) (k t y) * ω₂) * a t y ^ 2 := by rw [hΓ y]
      _ = (-(s * |Gω (ω₀ (k t y)) (k t y)|) * ω₂) * a t y ^ 2 := by
            conv_lhs => rw [hs_sign t y]
      _ = (-s * ω₂) * (|Gω (ω₀ (k t y)) (k t y)| * a t y ^ 2) := by ring
  have hdx_Γ : deriv (fun y ↦ Γ (k t y) * a t y ^ 2) x = (-s * ω₂) * deriv (H t) x := by
    rw [hΓ_fn]
    exact (hH_x.hasDerivAt.const_mul (-s * ω₂)).deriv
  have hkt_eq : deriv (fun s' ↦ k s' x) t = -deriv (ω t) x := by linarith
  have hk_pde : deriv (fun s' ↦ k s' x) t + V t x * deriv (k t) x +
      (1 / Gω (ω₀ (k t x)) (k t x)) * (s * ω₂ * deriv (H t) x) = 0 := by
    rw [hdx_Γ] at hdisp_x
    have hGw_kt : Gω (ω₀ (k t x)) (k t x) * deriv (fun s' ↦ k s' x) t =
        G_k (ω₀ (k t x)) (k t x) * deriv (k t) x + (-s * ω₂) * deriv (H t) x := by
      rw [hkt_eq]
      linarith
    dsimp [V, waveVelocity]
    field_simp [hGω_ne x]
    linarith
  have hdVt : HasDerivAt (fun s' ↦ V s' x) (ω₀'' * deriv (fun s' ↦ k s' x) t) t := by
    change HasDerivAt (waveVelocity Gω G_k ω₀ ∘ fun s' ↦ k s' x)
      (ω₀'' * deriv (fun s' ↦ k s' x) t) t
    exact hdV.comp t hk_t.hasDerivAt
  have hdVx : HasDerivAt (V t) (ω₀'' * deriv (k t) x) x := by
    change HasDerivAt (waveVelocity Gω G_k ω₀ ∘ k t) (ω₀'' * deriv (k t) x) x
    exact hdV.comp x hk_x.hasDerivAt
  have hVt_ne : DifferentiableAt ℝ (fun s' ↦ V s' x) t := hdVt.differentiableAt
  have hVx_ne : DifferentiableAt ℝ (V t) x := hdVx.differentiableAt
  have hmass_prim :
      deriv (fun s' ↦ H s' x) t + H t x * deriv (V t) x + V t x * deriv (H t) x = 0 := by
    rw [← PDE.ShallowWater.mass_continuity_eq_prim hH_x hVx_ne]
    exact hmass_HV
  have hgrav_term :
      ω₀'' * ((1 / Gω (ω₀ (k t x)) (k t x)) * (s * ω₂ * deriv (H t) x)) =
        g' * deriv (H t) x := by
    have habs_ne : |Gω (ω₀ (k t x)) (k t x)| ≠ 0 := abs_ne_zero.mpr (hGω_ne x)
    dsimp [g']
    calc ω₀'' * ((1 / Gω (ω₀ (k t x)) (k t x)) * (s * ω₂ * deriv (H t) x))
        = ω₀'' * ((1 / (s * |Gω (ω₀ (k t x)) (k t x)|)) * (s * ω₂ * deriv (H t) x)) := by
            conv_lhs => rw [hs_sign t x]
      _ = 1 / |Gω (ω₀ (k t x)) (k t x)| * ω₀'' * ω₂ * deriv (H t) x := by
            field_simp [hs_ne, habs_ne]
  have hmom_prim :
      deriv (fun s' ↦ V s' x) t + V t x * deriv (V t) x + g' * deriv (H t) x = 0 := by
    have hmul := congrArg (fun z ↦ ω₀'' * z) hk_pde
    have hmul_assoc : ω₀'' * (V t x * deriv (k t) x) = V t x * (ω₀'' * deriv (k t) x) := by ring
    rw [mul_zero, mul_add, mul_add, hgrav_term, hmul_assoc, ← hdVt.deriv, ← hdVx.deriv] at hmul
    exact hmul
  have hmom_cons :
      deriv (fun s' ↦ H s' x * V s' x) t +
        deriv (fun y ↦ H t y * V t y ^ 2 + g' / 2 * H t y ^ 2) x = 0 := by
    rw [PDE.ShallowWater.momentum_flux_div_decomp g' hH_t hVt_ne hH_x hVx_ne,
      hmass_HV, hmom_prim]
    ring
  exact ⟨hmass_HV, hmass_prim, hmom_prim, hmom_cons⟩

end WaveComponent

end

end Papers.arxiv_2203_04033
