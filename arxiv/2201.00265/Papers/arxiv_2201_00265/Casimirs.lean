module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2201_00265.Introduction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 1 (Part IV): Hamiltonian Operator and Casimir Invariants

This module formalizes the Hamiltonian operator $B$ and Casimir functionals $C_1, C_2$ in
Section 1.4 (lines 291–312) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v1`), building
on `Papers.arxiv_2201_00265.Introduction` and `PaperLib.Analysis.Variational.NullLagrangian`.

## Main declarations

* `Papers.arxiv_2201_00265.hamiltonianForwardOp`,
  `Papers.arxiv_2201_00265.hamiltonianAdjointOp`,
  `Papers.arxiv_2201_00265.helmholtzDerivOp`,
  `Papers.arxiv_2201_00265.hamiltonianOperator_recovery`,
  `Papers.arxiv_2201_00265.hamiltonian_eq_iff_momentumEquationResidual`:
  the bi-factorized Hamiltonian operator
  $B = (b m D_x + m_x)(D_x - D_x^3)^{-1}(-b D_x m + m_x)$ and recovery of.
* `Papers.arxiv_2201_00265.firstCasimirDensity`,
  `Papers.arxiv_2201_00265.secondCasimirDensity`,
  `Papers.arxiv_2201_00265.secondCasimirVariationalDeriv`,
  `Papers.arxiv_2201_00265.hamiltonianAdjointOp_firstCasimir`,
  `Papers.arxiv_2201_00265.hamiltonianAdjointOp_secondCasimir`,
  `Papers.arxiv_2201_00265.hamiltonianForwardOp_rpow_neg_inv`,
  `Papers.arxiv_2201_00265.secondCasimirVariationalDeriv_eq_neg_eulerLagrange1D`:
  Casimirs $C_1, C_2$, annihilation $B(\delta C_i / \delta m) = 0$, and bridge to
  `TauCeti.eulerLagrange1D`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2201_00265

/-- The forward differential factor $b m D_x + m_x$ of the Hamiltonian operator
$B = (b m D_x + m_x)(D_x - D_x^3)^{-1}(-b D_x m + m_x)$. -/
def hamiltonianForwardOp (b : ℝ) (m f : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * m x * deriv f x + deriv m x * f x

/-- Definitional formula for `hamiltonianForwardOp`. -/
theorem hamiltonianForwardOp_def (b : ℝ) (m f : ℝ → ℝ) (x : ℝ) :
    hamiltonianForwardOp b m f x = b * m x * deriv f x + deriv m x * f x := by rfl

@[simp, grind =]
theorem hamiltonianForwardOp_apply (b : ℝ) (m f : ℝ → ℝ) (x : ℝ) :
    hamiltonianForwardOp b m f x = b * m x * deriv f x + deriv m x * f x := by rfl

/-- The adjoint differential factor $-b D_x(m \cdot) + m_x$ of the Hamiltonian operator
$B = (b m D_x + m_x)(D_x - D_x^3)^{-1}(-b D_x m + m_x)$. -/
def hamiltonianAdjointOp (b : ℝ) (m g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -b * deriv (fun y ↦ m y * g y) x + deriv m x * g x

/-- Definitional formula for `hamiltonianAdjointOp`. -/
theorem hamiltonianAdjointOp_def (b : ℝ) (m g : ℝ → ℝ) (x : ℝ) :
    hamiltonianAdjointOp b m g x = -b * deriv (fun y ↦ m y * g y) x + deriv m x * g x := by rfl

@[simp, grind =]
theorem hamiltonianAdjointOp_apply (b : ℝ) (m g : ℝ → ℝ) (x : ℝ) :
    hamiltonianAdjointOp b m g x = -b * deriv (fun y ↦ m y * g y) x + deriv m x * g x := by rfl

/-- Applied to the variational derivative $\frac{\delta H}{\delta m} = 1$ of
$H = \int m\,\mathrm{d}x$, the right factor $-b D_x m + m_x$ yields $-(b - 1) m_x$. -/
theorem hamiltonianAdjointOp_one (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    hamiltonianAdjointOp b m (fun _ ↦ 1) x = -(b - 1) * deriv m x := by
  simp only [hamiltonianAdjointOp_def, mul_one]
  ring

/-- The third-order Helmholtz derivative operator $(D_x - D_x^3) f(x) = f'(x) - f'''(x)$
appearing as the central factor $(D_x - D_x^3)^{-1}$ in the Hamiltonian operator $B$. -/
def helmholtzDerivOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - deriv (deriv (deriv f)) x

/-- Definitional formula for `helmholtzDerivOp`. -/
theorem helmholtzDerivOp_def (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivOp f x = deriv f x - deriv (deriv (deriv f)) x := by rfl

@[simp, grind =]
theorem helmholtzDerivOp_apply (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivOp f x = deriv f x - deriv (deriv (deriv f)) x := by rfl

/-- The operator $D_x - D_x^3$ is the spatial derivative of the Helmholtz momentum density
$m = (1 - D_x^2) u$: $(D_x - D_x^3) u(x) = \partial_x (u - u_{xx})(x)$. -/
theorem helmholtzDerivOp_eq_deriv_momentumDensity (u : ℝ → ℝ) (x : ℝ)
    (hu : DifferentiableAt ℝ u x) (hu'' : DifferentiableAt ℝ (deriv (deriv u)) x) :
    helmholtzDerivOp u x = deriv (momentumDensity u) x := by
  have hfun : momentumDensity u = fun y ↦ u y - deriv (deriv u) y :=
    funext fun y ↦ momentumDensity_apply u y
  rw [helmholtzDerivOp_def, hfun]
  exact (hu.hasDerivAt.fun_sub hu''.hasDerivAt).deriv.symm

/-- **Hamiltonian operator recovery of the $b$-family**: when $m = (1 - D_x^2) u$, we have
$(D_x - D_x^3) u = m_x$, so $(D_x - D_x^3)^{-1}(-b D_x m + m_x)(1) = -(b - 1) u$; applying
$\frac{1}{b - 1}(b m D_x + m_x)$ for $b \ne 1$ recovers $-(u m_x + b u_x m)$. -/
theorem hamiltonianOperator_recovery {b : ℝ} (hb : b ≠ 1) (u m : ℝ → ℝ) (x : ℝ) :
    (1 / (b - 1)) * hamiltonianForwardOp b m (fun y ↦ -(b - 1) * u y) x =
      -(u x * deriv m x + b * deriv u x * m x) := by
  have hsub : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [hamiltonianForwardOp_def, deriv_const_mul_field]
  field_simp [hsub]
  ring

/-- For $b = 1$, replacing $(b - 1)^{-1} H$ by $\int m \log m\,\mathrm{d}x$ with variational
derivative $\log m + 1$ in the right factor $(-D_x m + m_x)$ produces $-m_x$. -/
theorem hamiltonianOperator_b_eq_one_recovery (m : ℝ → ℝ) (x : ℝ)
    (hm_pos : 0 < m x) (hm_diff : DifferentiableAt ℝ m x) :
    hamiltonianAdjointOp 1 m (fun y ↦ Real.log (m y) + 1) x = -deriv m x := by
  rw [hamiltonianAdjointOp_def]
  have hd_log : HasDerivAt (fun y ↦ Real.log (m y) + 1) (deriv m x / m x) x := by
    simpa using (hm_diff.hasDerivAt.log hm_pos.ne').add_const 1
  have hmul : deriv (fun y ↦ m y * (Real.log (m y) + 1)) x =
      deriv m x * (Real.log (m x) + 1) + m x * (deriv m x / m x) :=
    (hm_diff.hasDerivAt.fun_mul hd_log).deriv
  rw [hmul, mul_div_cancel₀ _ hm_pos.ne']
  ring

/-- Density $m^{1/b}$ of the first Casimir functional $C_1 = \int m^{1/b}\,\mathrm{d}x$. -/
def firstCasimirDensity (b : ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  (m x) ^ (1 / b)

/-- Definitional formula for `firstCasimirDensity`. -/
theorem firstCasimirDensity_def (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    firstCasimirDensity b m x = (m x) ^ (1 / b) := by rfl

@[simp, grind =]
theorem firstCasimirDensity_apply (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    firstCasimirDensity b m x = (m x) ^ (1 / b) := by rfl

/-- Density $m^{-1/b}\bigl(\frac{m_x^2}{b^2 m^2} + 1\bigr)$ of the second Casimir functional
$C_2 = \int m^{-1/b}\bigl(\frac{m_x^2}{b^2 m^2} + 1\bigr)\,\mathrm{d}x$. -/
def secondCasimirDensity (b : ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  (m x) ^ (-1 / b) * ((deriv m x) ^ 2 / (b ^ 2 * (m x) ^ 2) + 1)

/-- Definitional formula for `secondCasimirDensity`. -/
theorem secondCasimirDensity_def (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    secondCasimirDensity b m x =
      (m x) ^ (-1 / b) * ((deriv m x) ^ 2 / (b ^ 2 * (m x) ^ 2) + 1) := by rfl

@[simp, grind =]
theorem secondCasimirDensity_apply (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    secondCasimirDensity b m x =
      (m x) ^ (-1 / b) * ((deriv m x) ^ 2 / (b ^ 2 * (m x) ^ 2) + 1) := by rfl

/-- Expressed in terms of $p = m^{1/b} > 0$, the second Casimir density simplifies to
$p^{-1}\bigl(\frac{p_x^2}{p^2} + 1\bigr) = \frac{p_x^2}{p^3} + \frac{1}{p}$. -/
theorem secondCasimirDensity_rpow_eq {b : ℝ} (hb : b ≠ 0) (p : ℝ → ℝ) (x : ℝ)
    (hp : 0 < p x) (hpx : DifferentiableAt ℝ p x) :
    secondCasimirDensity b (fun y ↦ (p y) ^ b) x =
      (p x)⁻¹ * ((deriv p x) ^ 2 / (p x) ^ 2 + 1) := by
  rw [secondCasimirDensity_def]
  have hpow : ((p x) ^ b) ^ (-1 / b) = (p x)⁻¹ := by
    rw [← Real.rpow_mul hp.le, mul_div_cancel₀ (-1) hb, Real.rpow_neg_one]
  have hderiv : deriv (fun y ↦ (p y) ^ b) x = b * (p x) ^ (b - 1) * deriv p x := by
    rw [(hpx.hasDerivAt.rpow_const (p := b) (Or.inl hp.ne')).deriv]
    ring
  have hrpow : (p x) ^ b = (p x) ^ (b - 1) * p x := by
    rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  have hpb1 : (p x) ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hp (b - 1)).ne'
  rw [hpow, hderiv, hrpow]
  congr 1
  field_simp [hb, hp.ne', hpb1]

/-- **First Casimir annihilation**: for $b \ne 0$ and $m(x) > 0$, the right Hamiltonian factor
$-b D_x m + m_x$ annihilates the variational derivative
$\frac{\delta C_1}{\delta m} = \frac{1}{b} m^{1/b - 1}$. -/
theorem hamiltonianAdjointOp_firstCasimir {b : ℝ} (hb : b ≠ 0) (m : ℝ → ℝ) (x : ℝ)
    (hm_pos : 0 < m x) (hm_diff : DifferentiableAt ℝ m x) :
    hamiltonianAdjointOp b m (fun y ↦ (1 / b) * (m y) ^ (1 / b - 1)) x = 0 := by
  rw [hamiltonianAdjointOp_def]
  have hev : (fun y ↦ m y * ((1 / b) * (m y) ^ (1 / b - 1))) =ᶠ[𝓝 x]
      fun y ↦ (1 / b) * (m y) ^ (1 / b) := by
    filter_upwards [hm_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hm_pos)] with y hy
    have hne : m y ≠ 0 := hy.ne'
    have hmul : m y * (m y) ^ (1 / b - 1) = (m y) ^ (1 / b) := by
      rw [mul_comm, ← Real.rpow_add_one hne, sub_add_cancel]
    calc
      m y * ((1 / b) * (m y) ^ (1 / b - 1)) = (1 / b) * (m y * (m y) ^ (1 / b - 1)) := by ring
      _ = (1 / b) * (m y) ^ (1 / b) := by rw [hmul]
  have hd : HasDerivAt (fun y ↦ (1 / b) * (m y) ^ (1 / b))
      ((1 / b) * ((1 / b) * (m x) ^ (1 / b - 1) * deriv m x)) x :=
    ((hm_diff.hasDerivAt.rpow_const (p := 1 / b) (Or.inl hm_pos.ne')).const_mul (1 / b)).congr_deriv
      (by ring)
  rw [hev.deriv_eq, hd.deriv]
  field_simp [hb]
  ring

/-- Variational derivative $\frac{\delta C_2}{\delta m} =
\frac{2 b + 1}{b^3} m^{-3 - 1/b} m_x^2 - \frac{2}{b^2} m^{-2 - 1/b} m_{xx} -
\frac{1}{b} m^{-1 - 1/b}$ of the second Casimir functional $C_2$. -/
def secondCasimirVariationalDeriv (b : ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((2 * b + 1) / b ^ 3) * (m x) ^ (-3 - 1 / b) * (deriv m x) ^ 2 -
    (2 / b ^ 2) * (m x) ^ (-2 - 1 / b) * deriv (deriv m) x -
    (1 / b) * (m x) ^ (-1 - 1 / b)

/-- Definitional formula for `secondCasimirVariationalDeriv`. -/
theorem secondCasimirVariationalDeriv_def (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    secondCasimirVariationalDeriv b m x =
      ((2 * b + 1) / b ^ 3) * (m x) ^ (-3 - 1 / b) * (deriv m x) ^ 2 -
        (2 / b ^ 2) * (m x) ^ (-2 - 1 / b) * deriv (deriv m) x -
        (1 / b) * (m x) ^ (-1 - 1 / b) := by rfl

@[simp, grind =]
theorem secondCasimirVariationalDeriv_apply (b : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    secondCasimirVariationalDeriv b m x =
      ((2 * b + 1) / b ^ 3) * (m x) ^ (-3 - 1 / b) * (deriv m x) ^ 2 -
        (2 / b ^ 2) * (m x) ^ (-2 - 1 / b) * deriv (deriv m) x -
        (1 / b) * (m x) ^ (-1 - 1 / b) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}_2}{\partial m} =
-\frac{2 b + 1}{b^3} m^{-3 - 1/b} m_x^2 - \frac{1}{b} m^{-1 - 1/b}$ of the second Casimir
Lagrangian density $\mathcal{L}_2(m, m_x) = m^{-1/b}\bigl(\frac{m_x^2}{b^2 m^2} + 1\bigr)$. -/
def secondCasimirDensityDm (b m₀ mx : ℝ) : ℝ :=
  -((2 * b + 1) / b ^ 3) * m₀ ^ (-3 - 1 / b) * mx ^ 2 - (1 / b) * m₀ ^ (-1 - 1 / b)

/-- Definitional formula for `secondCasimirDensityDm`. -/
theorem secondCasimirDensityDm_def (b m₀ mx : ℝ) :
    secondCasimirDensityDm b m₀ mx =
      -((2 * b + 1) / b ^ 3) * m₀ ^ (-3 - 1 / b) * mx ^ 2 - (1 / b) * m₀ ^ (-1 - 1 / b) := by rfl

@[simp, grind =]
theorem secondCasimirDensityDm_apply (b m₀ mx : ℝ) :
    secondCasimirDensityDm b m₀ mx =
      -((2 * b + 1) / b ^ 3) * m₀ ^ (-3 - 1 / b) * mx ^ 2 - (1 / b) * m₀ ^ (-1 - 1 / b) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}_2}{\partial m_x} =
\frac{2}{b^2} m^{-2 - 1/b} m_x$ of the second Casimir Lagrangian density
$\mathcal{L}_2(m, m_x) = m^{-1/b}\bigl(\frac{m_x^2}{b^2 m^2} + 1\bigr)$. -/
def secondCasimirDensityDmx (b m₀ mx : ℝ) : ℝ :=
  (2 / b ^ 2) * m₀ ^ (-2 - 1 / b) * mx

/-- Definitional formula for `secondCasimirDensityDmx`. -/
theorem secondCasimirDensityDmx_def (b m₀ mx : ℝ) :
    secondCasimirDensityDmx b m₀ mx = (2 / b ^ 2) * m₀ ^ (-2 - 1 / b) * mx := by rfl

@[simp, grind =]
theorem secondCasimirDensityDmx_apply (b m₀ mx : ℝ) :
    secondCasimirDensityDmx b m₀ mx = (2 / b ^ 2) * m₀ ^ (-2 - 1 / b) * mx := by rfl

private lemma rpow_sub_nat {a r : ℝ} (ha : 0 < a) (n : ℕ) :
    a ^ (-(n : ℝ) + r) = a ^ r / a ^ n := by
  rw [add_comm, ← sub_eq_add_neg, Real.rpow_sub ha, Real.rpow_natCast]

/-- Euler–Lagrange formula for the second Casimir variational derivative:
$\frac{\delta C_2}{\delta m} = \frac{\partial \mathcal{L}_2}{\partial m} -
\frac{\mathrm{d}}{\mathrm{d}x}\bigl(\frac{\partial \mathcal{L}_2}{\partial m_x}\bigr)$. -/
theorem secondCasimirVariationalDeriv_eq_eulerLagrange {b : ℝ} (hb : b ≠ 0)
    (m : ℝ → ℝ) (x : ℝ) (hm_pos : 0 < m x)
    (hm_diff : DifferentiableAt ℝ m x) (hm'_diff : DifferentiableAt ℝ (deriv m) x) :
    secondCasimirVariationalDeriv b m x =
      secondCasimirDensityDm b (m x) (deriv m x) -
        deriv (fun y ↦ secondCasimirDensityDmx b (m y) (deriv m y)) x := by
  have hd_pow : HasDerivAt (fun y ↦ (m y) ^ (-2 - 1 / b))
      ((-2 - 1 / b) * (m x) ^ (-2 - 1 / b - 1) * deriv m x) x :=
    (hm_diff.hasDerivAt.rpow_const (p := -2 - 1 / b) (Or.inl hm_pos.ne')).congr_deriv (by ring)
  have hd_dmx :
      HasDerivAt (fun y ↦ secondCasimirDensityDmx b (m y) (deriv m y))
        ((2 / b ^ 2) * ((-2 - 1 / b) * (m x) ^ (-2 - 1 / b - 1) * deriv m x * deriv m x +
          (m x) ^ (-2 - 1 / b) * deriv (deriv m) x)) x := by
    have hfun : (fun y ↦ secondCasimirDensityDmx b (m y) (deriv m y)) =
        fun y ↦ (2 / b ^ 2) * ((m y) ^ (-2 - 1 / b) * deriv m y) := by
      ext y; rw [secondCasimirDensityDmx_apply]; ring
    rw [hfun]
    exact (hd_pow.fun_mul hm'_diff.hasDerivAt).const_mul (2 / b ^ 2)
  have heq_exp : -2 - 1 / b - 1 = -3 - 1 / b := by ring
  rw [secondCasimirVariationalDeriv_apply, secondCasimirDensityDm_apply, hd_dmx.deriv, heq_exp]
  field_simp [hb]
  ring

/-- **Second Casimir adjoint factor identity**: for $b \ne 0$ and $m > 0$ sufficiently smooth near
$x$, applying $-b D_x m + m_x$ to $\frac{\delta C_2}{\delta m}$ yields
$(D_x - D_x^3)(2 m^{-1/b})$. -/
theorem hamiltonianAdjointOp_secondCasimir {b : ℝ} (hb : b ≠ 0) (m : ℝ → ℝ) (x : ℝ)
    (hm_pos : 0 < m x)
    (hm_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ m y)
    (hm'_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv m) y)
    (hm''_diff : DifferentiableAt ℝ (deriv (deriv m)) x) :
    hamiltonianAdjointOp b m (secondCasimirVariationalDeriv b m) x =
      helmholtzDerivOp (fun y ↦ 2 * (m y) ^ (-1 / b)) x := by
  have hm_diff : DifferentiableAt ℝ m x := hm_nhds.self_of_nhds
  have hm'_diff : DifferentiableAt ℝ (deriv m) x := hm'_nhds.self_of_nhds
  have hpos_nhds : ∀ᶠ y in 𝓝 x, 0 < m y :=
    hm_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hm_pos)
  have hd_pow : ∀ (r : ℝ), HasDerivAt (fun y ↦ (m y) ^ r)
      (r * (m x) ^ (r - 1) * deriv m x) x := fun r ↦
    (hm_diff.hasDerivAt.rpow_const (p := r) (Or.inl hm_pos.ne')).congr_deriv (by ring)
  have hm_rpow_split : ∀ (k : ℕ), (m x) ^ (-(k : ℝ) - 1 / b) = (m x) ^ (-1 / b) / (m x) ^ k :=
    fun k ↦ by
      rw [show -(k : ℝ) - 1 / b = -(k : ℝ) + (-1 / b) by ring]
      exact rpow_sub_nat hm_pos k
  have h1 := hm_rpow_split 1
  have h2 := hm_rpow_split 2
  have h3 := hm_rpow_split 3
  have h4 : (m x) ^ (-4 - 1 / b) = (m x) ^ (-1 / b) / (m x) ^ 4 := by
    simpa only [Nat.cast_ofNat] using hm_rpow_split 4
  have hlhs_hev : (fun y ↦ m y * secondCasimirVariationalDeriv b m y) =ᶠ[𝓝 x]
      fun y ↦ ((2 * b + 1) / b ^ 3) * (m y) ^ (-2 - 1 / b) * (deriv m y) ^ 2 -
        (2 / b ^ 2) * (m y) ^ (-1 - 1 / b) * deriv (deriv m) y -
        (1 / b) * (m y) ^ (-1 / b) := by
    filter_upwards [hpos_nhds] with y hy
    have hm1 : m y * (m y) ^ (-3 - 1 / b) = (m y) ^ (-2 - 1 / b) := by
      have := Real.rpow_add hy 1 (-3 - 1 / b)
      rw [Real.rpow_one] at this
      rw [← this]
      congr 1; ring
    have hm2 : m y * (m y) ^ (-2 - 1 / b) = (m y) ^ (-1 - 1 / b) := by
      have := Real.rpow_add hy 1 (-2 - 1 / b)
      rw [Real.rpow_one] at this
      rw [← this]
      congr 1; ring
    have hm3 : m y * (m y) ^ (-1 - 1 / b) = (m y) ^ (-1 / b) := by
      have := Real.rpow_add hy 1 (-1 - 1 / b)
      rw [Real.rpow_one] at this
      rw [← this]
      congr 1; ring
    rw [secondCasimirVariationalDeriv_apply]
    calc
      m y * (((2 * b + 1) / b ^ 3) * (m y) ^ (-3 - 1 / b) * (deriv m y) ^ 2 -
          (2 / b ^ 2) * (m y) ^ (-2 - 1 / b) * deriv (deriv m) y -
          (1 / b) * (m y) ^ (-1 - 1 / b))
        = ((2 * b + 1) / b ^ 3) * (m y * (m y) ^ (-3 - 1 / b)) * (deriv m y) ^ 2 -
          (2 / b ^ 2) * (m y * (m y) ^ (-2 - 1 / b)) * deriv (deriv m) y -
          (1 / b) * (m y * (m y) ^ (-1 - 1 / b)) := by ring
      _ = _ := by rw [hm1, hm2, hm3]
  have hm'2 : HasDerivAt (fun y ↦ (deriv m y) ^ 2) (2 * deriv m x * deriv (deriv m) x) x :=
    (hm'_diff.hasDerivAt.fun_pow 2).congr_deriv (by simp)
  have hd_lhs :
      HasDerivAt
        (fun y ↦ ((2 * b + 1) / b ^ 3) * (m y) ^ (-2 - 1 / b) * (deriv m y) ^ 2 -
          (2 / b ^ 2) * (m y) ^ (-1 - 1 / b) * deriv (deriv m) y -
          (1 / b) * (m y) ^ (-1 / b))
        (((2 * b + 1) / b ^ 3) * ((-2 - 1 / b) * (m x) ^ (-3 - 1 / b) * deriv m x *
            (deriv m x) ^ 2 +
            (m x) ^ (-2 - 1 / b) * (2 * deriv m x * deriv (deriv m) x)) -
          (2 / b ^ 2) * ((-1 - 1 / b) * (m x) ^ (-2 - 1 / b) * deriv m x *
            deriv (deriv m) x +
            (m x) ^ (-1 - 1 / b) * deriv (deriv (deriv m)) x) -
          (1 / b) * ((-1 / b) * (m x) ^ (-1 - 1 / b) * deriv m x)) x := by
    have ha := ((hd_pow (-2 - 1 / b)).congr_deriv
      (by rw [show -2 - 1 / b - 1 = -3 - 1 / b by ring])).const_mul
      ((2 * b + 1) / b ^ 3) |>.fun_mul hm'2
    have hb1 := ((hd_pow (-1 - 1 / b)).congr_deriv
      (by rw [show -1 - 1 / b - 1 = -2 - 1 / b by ring])).const_mul
      (2 / b ^ 2) |>.fun_mul hm''_diff.hasDerivAt
    have hc := ((hd_pow (-1 / b)).congr_deriv
      (by rw [show -1 / b - 1 = -1 - 1 / b by ring])).const_mul (1 / b)
    exact ((ha.fun_sub hb1).fun_sub hc).congr_deriv (by ring)
  have hrhs1 :
      deriv (fun z ↦ 2 * (m z) ^ (-1 / b)) =ᶠ[𝓝 x] fun y ↦
        (-2 / b) * (m y) ^ (-1 - 1 / b) * deriv m y := by
    filter_upwards [hpos_nhds, hm_nhds] with y hy hdy
    have hd := (hdy.hasDerivAt.rpow_const (p := -1 / b) (Or.inl hy.ne')).const_mul 2
    rw [hd.deriv, show -1 / b - 1 = -1 - 1 / b by ring]
    ring
  have hrhs2 :
      deriv (deriv (fun z ↦ 2 * (m z) ^ (-1 / b))) =ᶠ[𝓝 x] fun y ↦
        (-2 / b) * ((-1 - 1 / b) * (m y) ^ (-2 - 1 / b) * (deriv m y) ^ 2 +
          (m y) ^ (-1 - 1 / b) * deriv (deriv m) y) := by
    filter_upwards [hpos_nhds, hm_nhds, hm'_nhds, hrhs1.eventually_nhds] with y hy hdy hdy' hev
    have hpow := hdy.hasDerivAt.rpow_const (p := -1 - 1 / b) (Or.inl hy.ne')
    have hd := (hpow.const_mul (-2 / b)).fun_mul hdy'.hasDerivAt
    rw [Filter.EventuallyEq.deriv_eq hev, hd.deriv, show -1 - 1 / b - 1 = -2 - 1 / b by ring]
    ring
  have hd_rhs3 :
      HasDerivAt (fun y ↦ (-2 / b) * ((-1 - 1 / b) * (m y) ^ (-2 - 1 / b) * (deriv m y) ^ 2 +
          (m y) ^ (-1 - 1 / b) * deriv (deriv m) y))
        ((-2 / b) * ((-1 - 1 / b) * ((-2 - 1 / b) * (m x) ^ (-3 - 1 / b) * deriv m x *
            (deriv m x) ^ 2 + (m x) ^ (-2 - 1 / b) * (2 * deriv m x * deriv (deriv m) x)) +
          ((-1 - 1 / b) * (m x) ^ (-2 - 1 / b) * deriv m x * deriv (deriv m) x +
            (m x) ^ (-1 - 1 / b) * deriv (deriv (deriv m)) x))) x := by
    have ha := ((hd_pow (-2 - 1 / b)).congr_deriv
      (by rw [show -2 - 1 / b - 1 = -3 - 1 / b by ring])).const_mul
      (-1 - 1 / b) |>.fun_mul hm'2
    have hb1 := ((hd_pow (-1 - 1 / b)).congr_deriv
      (by rw [show -1 - 1 / b - 1 = -2 - 1 / b by ring])).fun_mul
      hm''_diff.hasDerivAt
    exact ((ha.add hb1).const_mul (-2 / b)).congr_deriv (by ring)
  rw [hamiltonianAdjointOp_def, hlhs_hev.deriv_eq, hd_lhs.deriv,
    secondCasimirVariationalDeriv_apply,
    helmholtzDerivOp_apply, hrhs1.eq_of_nhds, hrhs2.deriv_eq, hd_rhs3.deriv]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one] at h1 h2 h3
  rw [h1, h2, h3]
  field_simp [hb, hm_pos.ne']
  ring

/-- **Second Casimir forward factor identity**: for $b \ne 0$ and $m(x) > 0$, the left Hamiltonian
factor $b m D_x + m_x$ annihilates $2 m^{-1/b}$. Together with
`hamiltonianAdjointOp_secondCasimir` and $D_x - D_x^3 = (D_x - D_x^3)$, this proves
$B(\frac{\delta C_2}{\delta m}) = 0$. -/
theorem hamiltonianForwardOp_rpow_neg_inv {b : ℝ} (hb : b ≠ 0) (m : ℝ → ℝ) (x : ℝ)
    (hm_pos : 0 < m x) (hm_diff : DifferentiableAt ℝ m x) :
    hamiltonianForwardOp b m (fun y ↦ 2 * (m y) ^ (-1 / b)) x = 0 := by
  rw [hamiltonianForwardOp_def]
  have hd : HasDerivAt (fun y ↦ 2 * (m y) ^ (-1 / b))
      (2 * ((-1 / b) * (m x) ^ (-1 / b - 1) * deriv m x)) x :=
    ((hm_diff.hasDerivAt.rpow_const (p := -1 / b) (Or.inl hm_pos.ne')).const_mul 2).congr_deriv
      (by ring)
  have hmul : m x * (m x) ^ (-1 / b - 1) = (m x) ^ (-1 / b) := by
    rw [mul_comm, ← Real.rpow_add_one hm_pos.ne', sub_add_cancel]
  rw [hd.deriv]
  calc
    b * m x * (2 * ((-1 / b) * (m x) ^ (-1 / b - 1) * deriv m x)) +
        deriv m x * (2 * (m x) ^ (-1 / b))
      = 2 * (b * (-1 / b)) * (m x * (m x) ^ (-1 / b - 1)) * deriv m x +
          deriv m x * (2 * (m x) ^ (-1 / b)) := by ring
    _ = 2 * (-1) * (m x) ^ (-1 / b) * deriv m x + deriv m x * (2 * (m x) ^ (-1 / b)) := by
          rw [mul_div_cancel₀ (-1) hb, hmul]
      _ = 0 := by ring

/-- **Hamiltonian equation recovery for the $b$-family**:
for $b \ne 1$, if $m = (1 - D_x^2) u$ is spatially differentiable with $u$ thrice spatially
differentiable at $(x, t)$, then $w(y) = -(b - 1) u(y, t)$ realizes
$(D_x - D_x^3)^{-1}(-b D_x m + m_x)(1)$, and the Hamiltonian flow
$m_t = \frac{1}{b - 1} B \frac{\delta H}{\delta m}$ holds at $(x, t)$ if and only if
`momentumEquationResidual b u m x t = 0`. -/
theorem hamiltonian_eq_iff_momentumEquationResidual {b : ℝ} (hb : b ≠ 1)
    (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    let m : ℝ → ℝ → ℝ := fun y s ↦ spacetimeMomentum u y s
    let w : ℝ → ℝ := fun y ↦ -(b - 1) * u y t
    helmholtzDerivOp w x = hamiltonianAdjointOp b (fun y ↦ m y t) (fun _ ↦ 1) x ∧
      (deriv (m x) t = (1 / (b - 1)) * hamiltonianForwardOp b (fun y ↦ m y t) w x ↔
        momentumEquationResidual b u m x t = 0) := by
  intro m w
  have hw : helmholtzDerivOp w x = hamiltonianAdjointOp b (fun y ↦ m y t) (fun _ ↦ 1) x := by
    have hhelm : helmholtzDerivOp (fun y ↦ u y t) x = deriv (fun y ↦ m y t) x :=
      helmholtzDerivOp_eq_deriv_momentumDensity (fun y ↦ u y t) x hux huxxx
    have hscale : helmholtzDerivOp w x = -(b - 1) * helmholtzDerivOp (fun y ↦ u y t) x := by
      have h1 : deriv w = fun y ↦ -(b - 1) * deriv (fun z ↦ u z t) y :=
        funext fun _ ↦ deriv_const_mul_field _
      have h2 : deriv (deriv w) = fun y ↦ -(b - 1) * deriv (deriv (fun z ↦ u z t)) y :=
        funext fun _ ↦ by rw [h1, deriv_const_mul_field]
      rw [helmholtzDerivOp_apply, helmholtzDerivOp_apply, h2, deriv_const_mul_field,
        deriv_const_mul_field]
      ring
    rw [hscale, hhelm, hamiltonianAdjointOp_one]
  refine ⟨hw, ?_⟩
  rw [hamiltonianOperator_recovery hb (fun y ↦ u y t) (fun y ↦ m y t) x,
    momentumEquationResidual_def]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    linarith

/-- One-dimensional Lagrangian density $\mathcal{L}_2(m_x, m, x) =
m^{-1/b}\bigl(\frac{m_x^2}{b^2 m^2} + 1\bigr)$ of the second Casimir invariant, formatted for
`TauCeti.eulerLagrange1D`. -/
def secondCasimirLagrangian1D (b : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (mx, m₀, _) ↦ m₀ ^ (-1 / b) * (mx ^ 2 / (b ^ 2 * m₀ ^ 2) + 1)

/-- Definitional formula for `secondCasimirLagrangian1D`. -/
theorem secondCasimirLagrangian1D_def (b mx m₀ x : ℝ) :
    secondCasimirLagrangian1D b (mx, m₀, x) =
      m₀ ^ (-1 / b) * (mx ^ 2 / (b ^ 2 * m₀ ^ 2) + 1) := by rfl

@[simp, grind =]
theorem secondCasimirLagrangian1D_apply (b mx m₀ x : ℝ) :
    secondCasimirLagrangian1D b (mx, m₀, x) =
      m₀ ^ (-1 / b) * (mx ^ 2 / (b ^ 2 * m₀ ^ 2) + 1) := by rfl

/-- Bridge to `PaperLib.Analysis.Variational.NullLagrangian`: for $b \ne 0$ and $m(x) > 0$,
`secondCasimirVariationalDeriv b m x` equals
`-TauCeti.eulerLagrange1D (secondCasimirLagrangian1D b) m x`. -/
theorem secondCasimirVariationalDeriv_eq_neg_eulerLagrange1D {b : ℝ} (hb : b ≠ 0)
    (m : ℝ → ℝ) (x : ℝ) (hm_pos : 0 < m x)
    (hm_diff : DifferentiableAt ℝ m x) (hm'_diff : DifferentiableAt ℝ (deriv m) x) :
    secondCasimirVariationalDeriv b m x =
      -TauCeti.eulerLagrange1D (secondCasimirLagrangian1D b) m x := by
  have hvel : ∀ (mx m₀ t : ℝ), m₀ ≠ 0 →
      TauCeti.lagrangianVelDeriv (secondCasimirLagrangian1D b) mx m₀ t =
        secondCasimirDensityDmx b m₀ mx := by
    intro mx m₀ t hm₀
    rw [TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ m₀ ^ (-1 / b) * (w ^ 2 / (b ^ 2 * m₀ ^ 2) + 1))
        (m₀ ^ (-1 / b) * ((2 * mx) / (b ^ 2 * m₀ ^ 2))) mx := by
      have hp := (((hasDerivAt_pow 2 mx).div_const (b ^ 2 * m₀ ^ 2)).add_const 1)
      refine (hp.const_mul (m₀ ^ (-1 / b))).congr_deriv ?_
      ring
    rw [secondCasimirDensityDmx_apply]
    have hd_eq := hd.deriv
    change deriv (fun w ↦ secondCasimirLagrangian1D b (w, m₀, t)) mx = _
    simp only [secondCasimirLagrangian1D_apply]
    rw [hd_eq]
    have hpow : m₀ ^ (-2 - 1 / b) = m₀ ^ (-1 / b) / m₀ ^ 2 := by
      rw [show (-2 - 1 / b : ℝ) = -1 / b - (2 : ℕ) by norm_num; ring,
        Real.rpow_sub_natCast hm₀ (-1 / b) 2]
    rw [hpow]
    field_simp [hb, hm₀]
  have hpos : TauCeti.lagrangianPosDeriv (secondCasimirLagrangian1D b) (deriv m x) (m x) x =
      secondCasimirDensityDm b (m x) (deriv m x) := by
    rw [TauCeti.lagrangianPosDeriv_def]
    have hd1 : HasDerivAt (fun q : ℝ ↦ q ^ (-1 / b))
        ((-1 / b) * (m x) ^ (-1 / b - 1)) (m x) := by
      simpa using (hasDerivAt_id' (m x)).rpow_const (p := -1 / b) (Or.inl hm_pos.ne')
    have hd2 : HasDerivAt (fun q : ℝ ↦ (deriv m x) ^ 2 / (b ^ 2 * q ^ 2) + 1)
        (-((deriv m x) ^ 2 * (b ^ 2 * (2 * m x))) / (b ^ 2 * (m x) ^ 2) ^ 2) (m x) := by
      have hdq := ((hasDerivAt_const (m x) ((deriv m x) ^ 2)).div
        ((hasDerivAt_pow 2 (m x)).const_mul (b ^ 2))
        (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hm_pos.ne'))).add_const 1
      refine hdq.congr_deriv ?_
      ring
    have hmul := hd1.fun_mul hd2
    have hpow1 : (m x) ^ (-1 / b - 1) = (m x) ^ (-1 / b) / m x := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one]
    have hpow1' : (m x) ^ (-1 - 1 / b) = (m x) ^ (-1 / b) / m x := by
      rw [show (-1 - 1 / b : ℝ) = -1 / b - 1 by ring, hpow1]
    have hpow3 : (m x) ^ (-3 - 1 / b) = (m x) ^ (-1 / b) / (m x) ^ 3 := by
      rw [show (-3 - 1 / b : ℝ) = -1 / b - (3 : ℕ) by norm_num; ring,
        Real.rpow_sub_natCast hm_pos.ne' (-1 / b) 3]
    change deriv (fun q : ℝ ↦ secondCasimirLagrangian1D b (deriv m x, q, x)) (m x) = _
    simp only [secondCasimirLagrangian1D_apply]
    rw [hmul.deriv, secondCasimirDensityDm_apply, hpow1, hpow1', hpow3]
    field_simp [hb, hm_pos.ne']
    ring
  have hpos_nhds : ∀ᶠ y in 𝓝 x, 0 < m y :=
    hm_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hm_pos)
  have hmom : TauCeti.lagrangianMomentum (secondCasimirLagrangian1D b) m =ᶠ[𝓝 x]
      fun y ↦ secondCasimirDensityDmx b (m y) (deriv m y) := by
    filter_upwards [hpos_nhds] with y hy
    rw [TauCeti.lagrangianMomentum_def, hvel _ _ _ hy.ne']
  rw [TauCeti.eulerLagrange1D_def, hmom.deriv_eq, hpos,
    secondCasimirVariationalDeriv_eq_eulerLagrange hb m x hm_pos hm_diff hm'_diff]
  ring

end Papers.arxiv_2201_00265

end
