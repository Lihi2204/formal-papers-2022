module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Governing Nonlocal PDEs, Symmetry Reductions, and Derivative Calculus

This module defines the coupled and uncoupled Ablowitz–Musslimani nonlocal nonlinear Schrödinger
(NLS) equations and nonlocal modified Korteweg–de Vries (mKdV) equations studied in
Khare–Saxena (`arXiv:2209.06976v1`), together with their stationary/traveling-wave ODE reductions,
proportionality reductions (`v = α u`), and calculus lemmas for hyperbolic and Jacobi elliptic
wave profiles.

## Main declarations

* `Papers.arxiv_2209_06976.IsCoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.IsUncoupledNonlocalNLS`,
  `Papers.arxiv_2209_06976.IsStationaryNonlocalNLS`:
  the coupled and uncoupled Ablowitz–Musslimani nonlocal NLS PDEs and stationary profile system.
* `Papers.arxiv_2209_06976.isCoupledNonlocalNLS_of_stationary`,
  `Papers.arxiv_2209_06976.isCoupledNonlocalNLS_of_real_parity`,
  `Papers.arxiv_2209_06976.isCoupledNonlocalNLS_proportional`:
  standing-wave ansatz, real parity reduction, and proportionality reduction `v = α u`.
* `Papers.arxiv_2209_06976.IsCoupledNonlocalMKdV`,
  `Papers.arxiv_2209_06976.IsUncoupledNonlocalMKdV`:
  the coupled and uncoupled nonlocal mKdV PDEs.
* `Papers.arxiv_2209_06976.isCoupledNonlocalMKdV_of_traveling_wave`,
  `Papers.arxiv_2209_06976.isCoupledNonlocalMKdV_proportional`:
  traveling-wave parity reduction and proportionality reduction `v = α u`.
* `Papers.arxiv_2209_06976.deriv_cosh_comp`, `Papers.arxiv_2209_06976.deriv_sinh_comp`,
  `Papers.arxiv_2209_06976.deriv_jacobiSn_comp`, `Papers.arxiv_2209_06976.deriv_jacobiCn_comp`,
  `Papers.arxiv_2209_06976.deriv_jacobiDn_comp`:
  first-derivative rules for scaled hyperbolic and Jacobi elliptic profiles.

## Source correspondence

* `main.tex` (v1):
  - Eqs. `(1)`–`(2)`: `IsCoupledNonlocalNLS`.
  - Eqs. `(1.1)`–`(1.3)`: `IsStationaryNonlocalNLS`,
    `isCoupledNonlocalNLS_of_stationary`, `isCoupledNonlocalNLS_of_real_parity`.
  - Eqs. `(3.1)`–`(3.2)`: `IsUncoupledNonlocalNLS`,
    `isCoupledNonlocalNLS_proportional`.
  - Eqs. `(4.1)`–`(4.2)`: `IsCoupledNonlocalMKdV`,
    `isCoupledNonlocalMKdV_of_traveling_wave`.
  - Eqs. `(4.3)`–`(4.4)`: `IsUncoupledNonlocalMKdV`,
    `isCoupledNonlocalMKdV_proportional`.

## Formalization Notes

* In Eqs. `(1)`, `(2)`, and `(3.2)` of `main.tex`, the time derivative is
  printed as `i u_{x,t}` / `i v_{x,t}`; as shown by substituting the standing-wave ansatz
  `(1.1)` into `(1)`–`(2)` to obtain `(1.2)`–`(1.3)`, the PDEs
  are the standard Ablowitz–Musslimani nonlocal NLS equations `i u_t + u_{xx} + ... = 0`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real

/-! ### Coupled and uncoupled Ablowitz–Musslimani nonlocal NLS -/

/-- The coupled Ablowitz–Musslimani nonlocal nonlinear Schrödinger system (Eqs. `(1)`–`(2)`):
`i u_t + u_{xx} + (g₁₁ u(x,t) u*(-x,t) + g₁₂ v(x,t) v*(-x,t)) u(x,t) = 0`,
`i v_t + v_{xx} + (g₂₁ u(x,t) u*(-x,t) + g₂₂ v(x,t) v*(-x,t)) v(x,t) = 0`,
together with global time differentiability and twice spatial differentiability of `u` and `v`. -/
structure IsCoupledNonlocalNLS (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (u v : ℝ → ℝ → ℂ) : Prop where
  u_diff_t : ∀ x : ℝ, Differentiable ℝ (u x)
  u_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)
  u_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))
  v_diff_t : ∀ x : ℝ, Differentiable ℝ (v x)
  v_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ v ξ t)
  v_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ v ξ t))
  pde : ∀ x t : ℝ,
    Complex.I * deriv (fun τ ↦ u x τ) t + deriv (deriv (fun ξ ↦ u ξ t)) x +
      ((g₁₁ : ℂ) * u x t * star (u (-x) t) +
        (g₁₂ : ℂ) * v x t * star (v (-x) t)) * u x t = 0 ∧
    Complex.I * deriv (fun τ ↦ v x τ) t + deriv (deriv (fun ξ ↦ v ξ t)) x +
      ((g₂₁ : ℂ) * u x t * star (u (-x) t) +
        (g₂₂ : ℂ) * v x t * star (v (-x) t)) * v x t = 0

/-- Evaluation lemma for `IsCoupledNonlocalNLS`. -/
theorem isCoupledNonlocalNLS_apply (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (u v : ℝ → ℝ → ℂ) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂ u v ↔
      (∀ x : ℝ, Differentiable ℝ (u x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) ∧
      (∀ x : ℝ, Differentiable ℝ (v x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ v ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ v ξ t))) ∧
      ∀ x t : ℝ,
        Complex.I * deriv (fun τ ↦ u x τ) t + deriv (deriv (fun ξ ↦ u ξ t)) x +
          ((g₁₁ : ℂ) * u x t * star (u (-x) t) +
            (g₁₂ : ℂ) * v x t * star (v (-x) t)) * u x t = 0 ∧
        Complex.I * deriv (fun τ ↦ v x τ) t + deriv (deriv (fun ξ ↦ v ξ t)) x +
          ((g₂₁ : ℂ) * u x t * star (u (-x) t) +
            (g₂₂ : ℂ) * v x t * star (v (-x) t)) * v x t = 0 :=
  ⟨fun h ↦ ⟨h.u_diff_t, h.u_diff_x, h.u_diff_xx, h.v_diff_t, h.v_diff_x, h.v_diff_xx, h.pde⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, hp⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, hp⟩⟩

/-- The uncoupled Ablowitz–Musslimani nonlocal NLS equation (Eq. `(3.2)`):
`i u_t + u_{xx} + g u(x,t)² u*(-x,t) = 0`, together with global time differentiability and twice
spatial differentiability of `u`. -/
structure IsUncoupledNonlocalNLS (g : ℝ) (u : ℝ → ℝ → ℂ) : Prop where
  u_diff_t : ∀ x : ℝ, Differentiable ℝ (u x)
  u_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)
  u_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))
  pde : ∀ x t : ℝ,
    Complex.I * deriv (fun τ ↦ u x τ) t + deriv (deriv (fun ξ ↦ u ξ t)) x +
      (g : ℂ) * u x t ^ 2 * star (u (-x) t) = 0

/-- Evaluation lemma for `IsUncoupledNonlocalNLS`. -/
theorem isUncoupledNonlocalNLS_apply (g : ℝ) (u : ℝ → ℝ → ℂ) :
    IsUncoupledNonlocalNLS g u ↔
      (∀ x : ℝ, Differentiable ℝ (u x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) ∧
      ∀ x t : ℝ,
        Complex.I * deriv (fun τ ↦ u x τ) t + deriv (deriv (fun ξ ↦ u ξ t)) x +
          (g : ℂ) * u x t ^ 2 * star (u (-x) t) = 0 :=
  ⟨fun h ↦ ⟨h.u_diff_t, h.u_diff_x, h.u_diff_xx, h.pde⟩,
   fun ⟨h1, h2, h3, hp⟩ ↦ ⟨h1, h2, h3, hp⟩⟩

/-- The stationary spatial profile system (Eqs. `(1.2)`–`(1.3)`) obtained from the standing-wave
ansatz `u(x,t) = exp(i ω₁ (t + t₀)) U(x)`, `v(x,t) = exp(i ω₂ (t + t₀)) V(x)`, together with
twice differentiability of `U` and `V`. -/
structure IsStationaryNonlocalNLS (ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (U V : ℝ → ℂ) : Prop where
  U_diff : Differentiable ℝ U
  U_diff_deriv : Differentiable ℝ (deriv U)
  V_diff : Differentiable ℝ V
  V_diff_deriv : Differentiable ℝ (deriv V)
  pde : ∀ x : ℝ,
    deriv (deriv U) x =
      (ω₁ : ℂ) * U x -
        ((g₁₁ : ℂ) * U x * star (U (-x)) + (g₁₂ : ℂ) * V x * star (V (-x))) * U x ∧
    deriv (deriv V) x =
      (ω₂ : ℂ) * V x -
        ((g₂₁ : ℂ) * U x * star (U (-x)) + (g₂₂ : ℂ) * V x * star (V (-x))) * V x

/-- Evaluation lemma for `IsStationaryNonlocalNLS`. -/
theorem isStationaryNonlocalNLS_apply (ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (U V : ℝ → ℂ) :
    IsStationaryNonlocalNLS ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ U V ↔
      Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
      Differentiable ℝ V ∧ Differentiable ℝ (deriv V) ∧
      ∀ x : ℝ,
        deriv (deriv U) x =
          (ω₁ : ℂ) * U x -
            ((g₁₁ : ℂ) * U x * star (U (-x)) + (g₁₂ : ℂ) * V x * star (V (-x))) * U x ∧
        deriv (deriv V) x =
          (ω₂ : ℂ) * V x -
            ((g₂₁ : ℂ) * U x * star (U (-x)) + (g₂₂ : ℂ) * V x * star (V (-x))) * V x :=
  ⟨fun h ↦ ⟨h.U_diff, h.U_diff_deriv, h.V_diff, h.V_diff_deriv, h.pde⟩,
   fun ⟨h1, h2, h3, h4, hp⟩ ↦ ⟨h1, h2, h3, h4, hp⟩⟩

private lemma hasDerivAt_cexp_i_mul_add (ω t₀ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * ((τ : ℂ) + (t₀ : ℂ))))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) + (t₀ : ℂ)))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) + (t₀ : ℂ)) 1 t :=
    (Complex.ofRealCLM.hasDerivAt).add_const (t₀ : ℂ)
  have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ω : ℂ) * ((τ : ℂ) + (t₀ : ℂ)))
      (Complex.I * (ω : ℂ) * 1) t := h1.const_mul (Complex.I * (ω : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.cexp

private lemma cexp_i_mul_star_self (ω s : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) *
      star (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  have hzero : Complex.I * (ω : ℂ) * (s : ℂ) + -Complex.I * (ω : ℂ) * (s : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma deriv_const_mul_complex {f : ℝ → ℂ} (hf : Differentiable ℝ f) (c : ℂ) (x : ℝ) :
    deriv (fun ξ ↦ c * f ξ) x = c * deriv f x :=
  deriv_const_mul c (hf x)

private lemma deriv2_const_mul_complex {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf1 : Differentiable ℝ (deriv f)) (c : ℂ) (x : ℝ) :
    deriv (deriv (fun ξ ↦ c * f ξ)) x = c * deriv (deriv f) x := by
  have h1 : deriv (fun ξ ↦ c * f ξ) = fun ξ ↦ c * deriv f ξ :=
    funext (deriv_const_mul_complex hf c)
  rw [h1]
  exact deriv_const_mul c (hf1 x)

/-- Standing-wave reduction (Eqs. `(1.1)`–`(1.3)`): any stationary solution `(U, V)` with
twice-differentiable profiles generates a solution `u(x,t) = exp(i ω₁ (t + t₀)) U(x)`,
`v(x,t) = exp(i ω₂ (t + t₀)) V(x)` of `IsCoupledNonlocalNLS`. -/
theorem isCoupledNonlocalNLS_of_stationary {ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ t₀ : ℝ} {U V : ℝ → ℂ}
    (hU : Differentiable ℝ U) (hU1 : Differentiable ℝ (deriv U))
    (hV : Differentiable ℝ V) (hV1 : Differentiable ℝ (deriv V))
    (hstat : IsStationaryNonlocalNLS ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ U V) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * ((t : ℂ) + (t₀ : ℂ))) * U x)
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * ((t : ℂ) + (t₀ : ℂ))) * V x) where
  u_diff_t := fun x t ↦ ((hasDerivAt_cexp_i_mul_add ω₁ t₀ t).mul_const (U x)).differentiableAt
  u_diff_x := fun t x ↦ (hU x).const_mul _
  u_diff_xx := fun t ↦ by
    rw [funext (deriv_const_mul_complex hU _)]
    exact fun x ↦ (hU1 x).const_mul _
  v_diff_t := fun x t ↦ ((hasDerivAt_cexp_i_mul_add ω₂ t₀ t).mul_const (V x)).differentiableAt
  v_diff_x := fun t x ↦ (hV x).const_mul _
  v_diff_xx := fun t ↦ by
    rw [funext (deriv_const_mul_complex hV _)]
    exact fun x ↦ (hV1 x).const_mul _
  pde := by
    intro x t
    set e₁ : ℂ := Complex.exp (Complex.I * (ω₁ : ℂ) * ((t : ℂ) + (t₀ : ℂ)))
    set e₂ : ℂ := Complex.exp (Complex.I * (ω₂ : ℂ) * ((t : ℂ) + (t₀ : ℂ)))
    have ht₁ :
        deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * ((τ : ℂ) + (t₀ : ℂ))) * U x) t =
        Complex.I * (ω₁ : ℂ) * e₁ * U x :=
      ((hasDerivAt_cexp_i_mul_add ω₁ t₀ t).mul_const (U x)).deriv
    have ht₂ :
        deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * ((τ : ℂ) + (t₀ : ℂ))) * V x) t =
        Complex.I * (ω₂ : ℂ) * e₂ * V x :=
      ((hasDerivAt_cexp_i_mul_add ω₂ t₀ t).mul_const (V x)).deriv
    have hxx₁ : deriv (deriv (fun ξ ↦ e₁ * U ξ)) x = e₁ * deriv (deriv U) x :=
      deriv2_const_mul_complex hU hU1 e₁ x
    have hxx₂ : deriv (deriv (fun ξ ↦ e₂ * V ξ)) x = e₂ * deriv (deriv V) x :=
      deriv2_const_mul_complex hV hV1 e₂ x
    have he₁ : e₁ * star e₁ = 1 := by
      simpa [e₁, Complex.ofReal_add] using cexp_i_mul_star_self ω₁ (t + t₀)
    have he₂ : e₂ * star e₂ = 1 := by
      simpa [e₂, Complex.ofReal_add] using cexp_i_mul_star_self ω₂ (t + t₀)
    obtain ⟨hs₁, hs₂⟩ := hstat.pde x
    refine ⟨?_, ?_⟩
    · rw [ht₁, hxx₁, hs₁]
      simp only [star_mul]
      have hI : Complex.I * (Complex.I * (ω₁ : ℂ) * e₁ * U x) = -(ω₁ : ℂ) * e₁ * U x := by
        calc
          Complex.I * (Complex.I * (ω₁ : ℂ) * e₁ * U x)
              = (Complex.I * Complex.I) * (ω₁ : ℂ) * e₁ * U x := by ring
          _ = -(ω₁ : ℂ) * e₁ * U x := by rw [Complex.I_mul_I]; ring
      rw [hI]
      linear_combination
        ((g₁₁ : ℂ) * U x * star (U (-x)) * e₁ * U x) * he₁ +
        ((g₁₂ : ℂ) * V x * star (V (-x)) * e₁ * U x) * he₂
    · rw [ht₂, hxx₂, hs₂]
      simp only [star_mul]
      have hI : Complex.I * (Complex.I * (ω₂ : ℂ) * e₂ * V x) = -(ω₂ : ℂ) * e₂ * V x := by
        calc
          Complex.I * (Complex.I * (ω₂ : ℂ) * e₂ * V x)
              = (Complex.I * Complex.I) * (ω₂ : ℂ) * e₂ * V x := by ring
          _ = -(ω₂ : ℂ) * e₂ * V x := by rw [Complex.I_mul_I]; ring
      rw [hI]
      linear_combination
        ((g₂₁ : ℂ) * U x * star (U (-x)) * e₂ * V x) * he₁ +
        ((g₂₂ : ℂ) * V x * star (V (-x)) * e₂ * V x) * he₂

private lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun ξ : ℝ ↦ (f ξ : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  ((hf x).hasDerivAt.ofReal_comp).deriv

private lemma deriv2_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf1 : Differentiable ℝ (deriv f)) (x : ℝ) :
    deriv (deriv (fun ξ : ℝ ↦ (f ξ : ℂ))) x = ((deriv (deriv f) x : ℝ) : ℂ) := by
  have h1 : deriv (fun ξ : ℝ ↦ (f ξ : ℂ)) = fun ξ ↦ ((deriv f ξ : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp hf)
  rw [h1]
  exact ((hf1 x).hasDerivAt.ofReal_comp).deriv

/-- Real parity reduction for `IsCoupledNonlocalNLS`: if real twice-differentiable profiles
`f, h : ℝ → ℝ` have spatial parities `f (-x) = ε₁ * f x`, `h (-x) = ε₂ * h x` and solve the real
coupled second-order ODEs, then `u(x,t) = exp(i ω₁ t) f(x)`, `v(x,t) = exp(i ω₂ t) h(x)` solve
`IsCoupledNonlocalNLS`. -/
theorem isCoupledNonlocalNLS_of_real_parity {ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂ ε₁ ε₂ : ℝ}
    {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hh : Differentiable ℝ h) (hh1 : Differentiable ℝ (deriv h))
    (hf_par : ∀ x : ℝ, f (-x) = ε₁ * f x) (hh_par : ∀ x : ℝ, h (-x) = ε₂ * h x)
    (hode : ∀ x : ℝ,
      deriv (deriv f) x = ω₁ * f x - (g₁₁ * ε₁ * f x ^ 2 + g₁₂ * ε₂ * h x ^ 2) * f x ∧
      deriv (deriv h) x = ω₂ * h x - (g₂₁ * ε₁ * f x ^ 2 + g₂₂ * ε₂ * h x ^ 2) * h x) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (h x : ℂ)) := by
  have hU : Differentiable ℝ (fun x : ℝ ↦ (f x : ℂ)) :=
    fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hf x)
  have hU1 : Differentiable ℝ (deriv (fun x : ℝ ↦ (f x : ℂ))) := by
    rw [funext (deriv_ofReal_comp hf)]
    exact fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hf1 x)
  have hV : Differentiable ℝ (fun x : ℝ ↦ (h x : ℂ)) :=
    fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hh x)
  have hV1 : Differentiable ℝ (deriv (fun x : ℝ ↦ (h x : ℂ))) := by
    rw [funext (deriv_ofReal_comp hh)]
    exact fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hh1 x)
  have hstat : IsStationaryNonlocalNLS ω₁ ω₂ g₁₁ g₁₂ g₂₁ g₂₂
      (fun x ↦ (f x : ℂ)) (fun x ↦ (h x : ℂ)) :=
    { U_diff := hU
      U_diff_deriv := hU1
      V_diff := hV
      V_diff_deriv := hV1
      pde := by
        intro x
        obtain ⟨h₁, h₂⟩ := hode x
        have h1c : ((deriv (deriv f) x : ℝ) : ℂ) =
            ((ω₁ * f x - (g₁₁ * ε₁ * f x ^ 2 + g₁₂ * ε₂ * h x ^ 2) * f x : ℝ) : ℂ) :=
          congrArg (fun r : ℝ ↦ (r : ℂ)) h₁
        have h2c : ((deriv (deriv h) x : ℝ) : ℂ) =
            ((ω₂ * h x - (g₂₁ * ε₁ * f x ^ 2 + g₂₂ * ε₂ * h x ^ 2) * h x : ℝ) : ℂ) :=
          congrArg (fun r : ℝ ↦ (r : ℂ)) h₂
        rw [deriv2_ofReal_comp hf hf1 x, deriv2_ofReal_comp hh hh1 x, h1c, h2c]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
          hf_par x, hh_par x, Complex.star_def, map_mul, Complex.conj_ofReal]
        exact ⟨by ring, by ring⟩ }
  simpa using isCoupledNonlocalNLS_of_stationary (t₀ := 0) hU hU1 hV hV1 hstat

/-- Proportionality reduction for the coupled nonlocal NLS (Appendix A, Eqs. `(3.1)`–`(3.2)`):
when `v(x,t) = α u(x,t)` (`α : ℝ`) and `g₁₁ + α² g₁₂ = g₂₁ + α² g₂₂`, `IsCoupledNonlocalNLS`
reduces to the uncoupled equation `IsUncoupledNonlocalNLS (g₁₁ + α² g₁₂) u`. -/
theorem isCoupledNonlocalNLS_proportional {g₁₁ g₁₂ g₂₁ g₂₂ α : ℝ} {u : ℝ → ℝ → ℂ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hu_t : ∀ x : ℝ, Differentiable ℝ (u x))
    (hu_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t)))
    (hunc : IsUncoupledNonlocalNLS (g₁₁ + α ^ 2 * g₁₂) u) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂ u (fun x t ↦ (α : ℂ) * u x t) where
  u_diff_t := hu_t
  u_diff_x := hu_x
  u_diff_xx := hu_xx
  v_diff_t := fun x ↦ (hu_t x).const_mul (α : ℂ)
  v_diff_x := fun t ↦ (hu_x t).const_mul (α : ℂ)
  v_diff_xx := fun t ↦ by
    rw [funext (deriv_const_mul_complex (hu_x t) (α : ℂ))]
    exact (hu_xx t).const_mul (α : ℂ)
  pde := by
    intro x t
    have h1 := hunc.pde x t
    have hvt : deriv (fun τ ↦ (α : ℂ) * u x τ) t = (α : ℂ) * deriv (fun τ ↦ u x τ) t :=
      deriv_const_mul_complex (hu_t x) (α : ℂ) t
    have hvxx : deriv (deriv (fun ξ ↦ (α : ℂ) * u ξ t)) x =
        (α : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x :=
      deriv2_const_mul_complex (hu_x t) (hu_xx t) (α : ℂ) x
    have hc : ((g₁₁ + α ^ 2 * g₁₂ : ℝ) : ℂ) = ((g₂₁ + α ^ 2 * g₂₂ : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hcompat
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.star_def] at h1 hc ⊢
    refine ⟨?_, ?_⟩
    · simp only [map_mul, Complex.conj_ofReal]
      linear_combination h1
    · rw [hvt, hvxx]
      simp only [map_mul, Complex.conj_ofReal]
      linear_combination (α : ℂ) * h1 -
        ((α : ℂ) * u x t ^ 2 * starRingEnd ℂ (u (-x) t)) * hc

/-! ### Coupled and uncoupled nonlocal mKdV -/

/-- The coupled nonlocal modified Korteweg–de Vries (mKdV) system (Eqs. `(4.1)`–`(4.2)`):
`u_t + u_{xxx} + 6 (g₁₁ u(x,t) u(-x,-t) + g₁₂ v(x,t) v(-x,-t)) u_x = 0`,
`v_t + v_{xxx} + 6 (g₂₁ u(x,t) u(-x,-t) + g₂₂ v(x,t) v(-x,-t)) v_x = 0`,
together with global time differentiability and three-times spatial differentiability of `u` and
`v`. -/
structure IsCoupledNonlocalMKdV (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  u_diff_t : ∀ x : ℝ, Differentiable ℝ (u x)
  u_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)
  u_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))
  u_diff_xxx : ∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t)))
  v_diff_t : ∀ x : ℝ, Differentiable ℝ (v x)
  v_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ v ξ t)
  v_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ v ξ t))
  v_diff_xxx : ∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ v ξ t)))
  pde : ∀ x t : ℝ,
    deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun ξ ↦ u ξ t))) x +
      6 * (g₁₁ * u x t * u (-x) (-t) + g₁₂ * v x t * v (-x) (-t)) *
        deriv (fun ξ ↦ u ξ t) x = 0 ∧
    deriv (fun τ ↦ v x τ) t + deriv (deriv (deriv (fun ξ ↦ v ξ t))) x +
      6 * (g₂₁ * u x t * u (-x) (-t) + g₂₂ * v x t * v (-x) (-t)) *
        deriv (fun ξ ↦ v ξ t) x = 0

/-- Evaluation lemma for `IsCoupledNonlocalMKdV`. -/
theorem isCoupledNonlocalMKdV_apply (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂ u v ↔
      (∀ x : ℝ, Differentiable ℝ (u x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t)))) ∧
      (∀ x : ℝ, Differentiable ℝ (v x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ v ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ v ξ t))) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ v ξ t)))) ∧
      ∀ x t : ℝ,
        deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun ξ ↦ u ξ t))) x +
          6 * (g₁₁ * u x t * u (-x) (-t) + g₁₂ * v x t * v (-x) (-t)) *
            deriv (fun ξ ↦ u ξ t) x = 0 ∧
        deriv (fun τ ↦ v x τ) t + deriv (deriv (deriv (fun ξ ↦ v ξ t))) x +
          6 * (g₂₁ * u x t * u (-x) (-t) + g₂₂ * v x t * v (-x) (-t)) *
            deriv (fun ξ ↦ v ξ t) x = 0 :=
  ⟨fun h ↦ ⟨h.u_diff_t, h.u_diff_x, h.u_diff_xx, h.u_diff_xxx,
      h.v_diff_t, h.v_diff_x, h.v_diff_xx, h.v_diff_xxx, h.pde⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, hp⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, hp⟩⟩

/-- The uncoupled nonlocal mKdV equation (Eq. `(4.4)`):
`u_t + u_{xxx} + 6 g u(x,t) u(-x,-t) u_x(x,t) = 0`, together with global time differentiability and
three-times spatial differentiability of `u`. -/
structure IsUncoupledNonlocalMKdV (g : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  u_diff_t : ∀ x : ℝ, Differentiable ℝ (u x)
  u_diff_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)
  u_diff_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))
  u_diff_xxx : ∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t)))
  pde : ∀ x t : ℝ,
    deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun ξ ↦ u ξ t))) x +
      6 * g * u x t * u (-x) (-t) * deriv (fun ξ ↦ u ξ t) x = 0

/-- Evaluation lemma for `IsUncoupledNonlocalMKdV`. -/
theorem isUncoupledNonlocalMKdV_apply (g : ℝ) (u : ℝ → ℝ → ℝ) :
    IsUncoupledNonlocalMKdV g u ↔
      (∀ x : ℝ, Differentiable ℝ (u x)) ∧
      (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t)))) ∧
      ∀ x t : ℝ,
        deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun ξ ↦ u ξ t))) x +
          6 * g * u x t * u (-x) (-t) * deriv (fun ξ ↦ u ξ t) x = 0 :=
  ⟨fun h ↦ ⟨h.u_diff_t, h.u_diff_x, h.u_diff_xx, h.u_diff_xxx, h.pde⟩,
   fun ⟨h1, h2, h3, h4, hp⟩ ↦ ⟨h1, h2, h3, h4, hp⟩⟩

private lemma deriv_traveling_x {F : ℝ → ℝ} (hF : Differentiable ℝ F) (β c x t : ℝ) :
    deriv (fun ξ ↦ F (β * (ξ - c * t))) x = β * deriv F (β * (x - c * t)) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * (ξ - c * t)) (β * 1) x :=
    ((hasDerivAt_id x).sub_const (c * t)).const_mul β
  have hd := ((hF (β * (x - c * t))).hasDerivAt.comp x h1).deriv
  simpa [Function.comp_def, mul_comm] using hd

private lemma deriv_traveling_t {F : ℝ → ℝ} (hF : Differentiable ℝ F) (β c x t : ℝ) :
    deriv (fun τ ↦ F (β * (x - c * τ))) t = -(β * c) * deriv F (β * (x - c * t)) := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ β * (x - c * τ)) (β * (0 - c * 1)) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).const_mul β
  have hd := ((hF (β * (x - c * t))).hasDerivAt.comp t h1).deriv
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hd

private lemma deriv2_traveling_x_fn {F : ℝ → ℝ} (hF0 : Differentiable ℝ F)
    (hF1 : Differentiable ℝ (deriv F)) (β c t : ℝ) :
    deriv (deriv (fun ξ ↦ F (β * (ξ - c * t)))) =
      fun ξ ↦ β ^ 2 * deriv (deriv F) (β * (ξ - c * t)) := by
  have hd1 : deriv (fun ξ ↦ F (β * (ξ - c * t))) =
      fun ξ ↦ β * deriv F (β * (ξ - c * t)) :=
    funext fun ξ ↦ deriv_traveling_x hF0 β c ξ t
  have hcomp1 : Differentiable ℝ (fun y ↦ deriv F (β * (y - c * t))) :=
    fun y ↦ (hF1 _).comp y (((differentiableAt_id).sub (differentiableAt_const _)).const_mul β)
  rw [hd1]
  ext ξ
  rw [deriv_const_mul β (hcomp1 ξ), deriv_traveling_x hF1 β c ξ t]
  ring

private lemma deriv3_traveling_x {F : ℝ → ℝ} (hF0 : Differentiable ℝ F)
    (hF1 : Differentiable ℝ (deriv F)) (hF2 : Differentiable ℝ (deriv (deriv F)))
    (β c x t : ℝ) :
    deriv (deriv (deriv (fun ξ ↦ F (β * (ξ - c * t))))) x =
      β ^ 3 * deriv (deriv (deriv F)) (β * (x - c * t)) := by
  have hcomp2 : Differentiable ℝ (fun y ↦ deriv (deriv F) (β * (y - c * t))) :=
    fun y ↦ (hF2 _).comp y (((differentiableAt_id).sub (differentiableAt_const _)).const_mul β)
  rw [deriv2_traveling_x_fn hF0 hF1 β c t, deriv_const_mul (β ^ 2) (hcomp2 x),
    deriv_traveling_x hF2 β c x t]
  ring

/-- Traveling-wave parity reduction for `IsCoupledNonlocalMKdV`: if three-times differentiable
profiles `F, H : ℝ → ℝ` satisfy `F (-ξ) = ε₁ * F ξ`, `H (-ξ) = ε₂ * H ξ` and solve the coupled
traveling-wave ODEs with phase `ξ = β (x - c t)`, then `u(x,t) = F (β (x - c t))` and
`v(x,t) = H (β (x - c t))` solve `IsCoupledNonlocalMKdV`. -/
theorem isCoupledNonlocalMKdV_of_traveling_wave {β c g₁₁ g₁₂ g₂₁ g₂₂ ε₁ ε₂ : ℝ}
    {F H : ℝ → ℝ}
    (hF0 : Differentiable ℝ F) (hF1 : Differentiable ℝ (deriv F))
    (hF2 : Differentiable ℝ (deriv (deriv F)))
    (hH0 : Differentiable ℝ H) (hH1 : Differentiable ℝ (deriv H))
    (hH2 : Differentiable ℝ (deriv (deriv H)))
    (hF_par : ∀ ξ : ℝ, F (-ξ) = ε₁ * F ξ) (hH_par : ∀ ξ : ℝ, H (-ξ) = ε₂ * H ξ)
    (hode : ∀ ξ : ℝ,
      -c * deriv F ξ + β ^ 2 * deriv (deriv (deriv F)) ξ +
        6 * (g₁₁ * ε₁ * F ξ ^ 2 + g₁₂ * ε₂ * H ξ ^ 2) * deriv F ξ = 0 ∧
      -c * deriv H ξ + β ^ 2 * deriv (deriv (deriv H)) ξ +
        6 * (g₂₁ * ε₁ * F ξ ^ 2 + g₂₂ * ε₂ * H ξ ^ 2) * deriv H ξ = 0) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ F (β * (x - c * t)))
      (fun x t ↦ H (β * (x - c * t))) where
  u_diff_t := fun x τ ↦
    (hF0 _).comp τ (((differentiableAt_const x).sub (differentiableAt_id.const_mul c)).const_mul β)
  u_diff_x := fun t ξ ↦
    (hF0 _).comp ξ ((differentiableAt_id.sub_const (c * t)).const_mul β)
  u_diff_xx := fun t ↦ by
    rw [funext fun ξ ↦ deriv_traveling_x hF0 β c ξ t]
    exact fun ξ ↦ ((hF1 _).comp ξ
      ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul β
  u_diff_xxx := fun t ↦ by
    rw [deriv2_traveling_x_fn hF0 hF1 β c t]
    exact fun ξ ↦ ((hF2 _).comp ξ
      ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul (β ^ 2)
  v_diff_t := fun x τ ↦
    (hH0 _).comp τ (((differentiableAt_const x).sub (differentiableAt_id.const_mul c)).const_mul β)
  v_diff_x := fun t ξ ↦
    (hH0 _).comp ξ ((differentiableAt_id.sub_const (c * t)).const_mul β)
  v_diff_xx := fun t ↦ by
    rw [funext fun ξ ↦ deriv_traveling_x hH0 β c ξ t]
    exact fun ξ ↦ ((hH1 _).comp ξ
      ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul β
  v_diff_xxx := fun t ↦ by
    rw [deriv2_traveling_x_fn hH0 hH1 β c t]
    exact fun ξ ↦ ((hH2 _).comp ξ
      ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul (β ^ 2)
  pde := by
    intro x t
    set ξ : ℝ := β * (x - c * t)
    have hneg : β * (-x - c * (-t)) = -ξ := by simp only [ξ]; ring
    obtain ⟨h₁, h₂⟩ := hode ξ
    refine ⟨?_, ?_⟩
    · rw [deriv_traveling_t hF0 β c x t, deriv3_traveling_x hF0 hF1 hF2 β c x t,
        deriv_traveling_x hF0 β c x t, hneg, hF_par ξ, hH_par ξ]
      linear_combination β * h₁
    · rw [deriv_traveling_t hH0 β c x t, deriv3_traveling_x hH0 hH1 hH2 β c x t,
        deriv_traveling_x hH0 β c x t, hneg, hF_par ξ, hH_par ξ]
      linear_combination β * h₂

/-- Proportionality reduction for the coupled nonlocal mKdV (Appendix B, Eqs. `(4.3)`–`(4.4)`):
when `v(x,t) = α u(x,t)` and `g₁₁ + α² g₁₂ = g₂₁ + α² g₂₂`, `IsCoupledNonlocalMKdV` reduces to
the uncoupled equation `IsUncoupledNonlocalMKdV (g₁₁ + α² g₁₂) u`. -/
theorem isCoupledNonlocalMKdV_proportional {g₁₁ g₁₂ g₂₁ g₂₂ α : ℝ} {u : ℝ → ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hu_t : ∀ x : ℝ, Differentiable ℝ (u x))
    (hu_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t)))
    (hu_xxx : ∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t))))
    (hunc : IsUncoupledNonlocalMKdV (g₁₁ + α ^ 2 * g₁₂) u) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂ u (fun x t ↦ α * u x t) where
  u_diff_t := hu_t
  u_diff_x := hu_x
  u_diff_xx := hu_xx
  u_diff_xxx := hu_xxx
  v_diff_t := fun x ↦ (hu_t x).const_mul α
  v_diff_x := fun t ↦ (hu_x t).const_mul α
  v_diff_xx := fun t ↦ by
    rw [show deriv (fun ξ ↦ α * u ξ t) = fun ξ ↦ α * deriv (fun y ↦ u y t) ξ from
      funext fun ξ ↦ deriv_const_mul α (hu_x t ξ)]
    exact (hu_xx t).const_mul α
  v_diff_xxx := fun t ↦ by
    have hvx_fn : deriv (fun ξ ↦ α * u ξ t) = fun ξ ↦ α * deriv (fun y ↦ u y t) ξ :=
      funext fun ξ ↦ deriv_const_mul α (hu_x t ξ)
    have hvxx_fn : deriv (deriv (fun ξ ↦ α * u ξ t)) =
        fun ξ ↦ α * deriv (deriv (fun y ↦ u y t)) ξ := by
      rw [hvx_fn]
      ext ξ
      exact deriv_const_mul α (hu_xx t ξ)
    rw [hvxx_fn]
    exact (hu_xxx t).const_mul α
  pde := by
    intro x t
    have h1 := hunc.pde x t
    have hvt : deriv (fun τ ↦ α * u x τ) t = α * deriv (fun τ ↦ u x τ) t :=
      deriv_const_mul α (hu_t x t)
    have hvx : deriv (fun ξ ↦ α * u ξ t) x = α * deriv (fun ξ ↦ u ξ t) x :=
      deriv_const_mul α (hu_x t x)
    have hvx_fn : deriv (fun ξ ↦ α * u ξ t) = fun ξ ↦ α * deriv (fun y ↦ u y t) ξ :=
      funext fun ξ ↦ deriv_const_mul α (hu_x t ξ)
    have hvxx_fn : deriv (deriv (fun ξ ↦ α * u ξ t)) =
        fun ξ ↦ α * deriv (deriv (fun y ↦ u y t)) ξ := by
      rw [hvx_fn]
      ext ξ
      exact deriv_const_mul α (hu_xx t ξ)
    have hvxxx : deriv (deriv (deriv (fun ξ ↦ α * u ξ t))) x =
        α * deriv (deriv (deriv (fun ξ ↦ u ξ t))) x := by
      rw [hvxx_fn]
      exact deriv_const_mul α (hu_xxx t x)
    refine ⟨?_, ?_⟩
    · linear_combination h1
    · rw [hvt, hvxxx, hvx]
      linear_combination α * h1 -
        (6 * α * u x t * u (-x) (-t) * deriv (fun ξ ↦ u ξ t) x) * hcompat

/-! ### First-derivative rules for scaled hyperbolic and Jacobi elliptic functions -/

/-- Derivative of `x ↦ cosh (β * x)`. -/
theorem deriv_cosh_comp (β x : ℝ) :
    deriv (fun ξ ↦ cosh (β * ξ)) x = β * sinh (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hd := ((hasDerivAt_cosh (β * x)).comp x h1).deriv
  simpa [Function.comp_def, mul_comm] using hd

/-- Derivative of `x ↦ sinh (β * x)`. -/
theorem deriv_sinh_comp (β x : ℝ) :
    deriv (fun ξ ↦ sinh (β * ξ)) x = β * cosh (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hd := ((hasDerivAt_sinh (β * x)).comp x h1).deriv
  simpa [Function.comp_def, mul_comm] using hd

/-- Derivative of `x ↦ jacobiSn k (β * x)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiSn_comp {k : ℝ} (hk : k ^ 2 < 1) (β x : ℝ) :
    deriv (fun ξ ↦ jacobiSn k (β * ξ)) x =
      β * jacobiCn k (β * x) * jacobiDn k (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hd := ((hasDerivAt_jacobiSn hk (β * x)).comp x h1).deriv
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hd

/-- Derivative of `x ↦ jacobiCn k (β * x)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiCn_comp {k : ℝ} (hk : k ^ 2 < 1) (β x : ℝ) :
    deriv (fun ξ ↦ jacobiCn k (β * ξ)) x =
      -β * jacobiSn k (β * x) * jacobiDn k (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hd := ((hasDerivAt_jacobiCn hk (β * x)).comp x h1).deriv
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hd

/-- Derivative of `x ↦ jacobiDn k (β * x)` for `k ^ 2 < 1`. -/
theorem deriv_jacobiDn_comp {k : ℝ} (hk : k ^ 2 < 1) (β x : ℝ) :
    deriv (fun ξ ↦ jacobiDn k (β * ξ)) x =
      -k ^ 2 * β * jacobiSn k (β * x) * jacobiCn k (β * x) := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ β * ξ) (β * 1) x := (hasDerivAt_id x).const_mul β
  have hd := ((hasDerivAt_jacobiDn hk (β * x)).comp x h1).deriv
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hd

end Papers.arxiv_2209_06976
