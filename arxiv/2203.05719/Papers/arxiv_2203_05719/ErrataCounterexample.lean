module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05719.TwoFactorPDE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counterexample to the Unadjusted Cross-Variation Sign in Equation `(2.13)`

This module provides a concrete, self-contained counterexample verifying the sign discrepancy in
equation `(2.13)` (`main.tex`, line 183) of Hyong-Chol O,
Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing of 2 Factor Structural PDE model for a
Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

In equation `(2.13)`, the preprint writes
`σ_x^2(t; T) = s_r^2 B̄(t, T)^2 + s_V^2 - 2 ρ s_r B̄(t, T) s_V`.
However, under `Z_r / Z = -B̄(t, T)` and the cross-derivative term `+ 2 ρ s_r s_V V C_{rV}` in
equation `(2.8)`, the numeraire transformation `C(r, V, t) = Z(r, t; T) * u(V / Z(r, t; T), t)`
produces `C_{rV} = +x B̄(t, T) u_{xx}`, requiring `+ 2 ρ s_r B̄(t, T) s_V` (`numeraireVolSq`).

Evaluating at the non-degenerate parameter choice `θ = 1, μ = 0, s_r = 1, s_V = 1, ρ = 1 / 2,
B = 1, T = 1` and point `(r, V, t) = (0, 2, 0)` with a classical solution `u` to the 1D PDE
using `paperUnadjustedNumeraireVolSq`, we prove that `twoFactorBondPDE` is strictly nonzero,
whereas replacing `paperUnadjustedNumeraireVolSq` with `numeraireVolSq` makes `twoFactorBondPDE`
vanish identically.

## Main declarations

* `Papers.«arxiv-2203.05719».errata_eq213_unadjusted_pde_nonzero`: concrete counterexample
  showing that the unadjusted variance formula in equation `(2.13)` yields a nonzero two-factor
  PDE residual in equation `(2.8)`.
* `Papers.«arxiv-2203.05719».errata_eq213_corrected_pde_zero`: verification that the corrected
  variance `numeraireVolSq` yields zero two-factor PDE residual at the same parameters.

## Source correspondence

* Equation `(2.8)` (`main.tex`, line 148) and equation `(2.13)`
  (`main.tex`, line 183).

## Formalization notes

* Documents and disproves the minus sign `- 2 ρ s_r B̄(t, T) s_V` in equation `(2.13)`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open Real Filter Topology

private theorem quad_deriv_x (σ₀Sq x t : ℝ) :
    deriv (fun y ↦ y ^ 2 - σ₀Sq * y ^ 2 * t) x = 2 * x * (1 - σ₀Sq * t) := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ 1) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 - σ₀Sq * y ^ 2 * t)
      (2 * x ^ 1 - σ₀Sq * (2 * x ^ 1) * t) x :=
    hsq.fun_sub ((hsq.const_mul σ₀Sq).mul_const t)
  rw [hd.deriv]
  ring

private theorem quad_deriv_xx (σ₀Sq x t : ℝ) :
    deriv (deriv (fun y ↦ y ^ 2 - σ₀Sq * y ^ 2 * t)) x = 2 * (1 - σ₀Sq * t) := by
  have hfn : (deriv (fun y : ℝ ↦ y ^ 2 - σ₀Sq * y ^ 2 * t)) =
      fun y ↦ 2 * y * (1 - σ₀Sq * t) := by
    ext y
    exact quad_deriv_x σ₀Sq y t
  rw [hfn]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y * (1 - σ₀Sq * t)) (2 * 1 * (1 - σ₀Sq * t)) x :=
    ((hasDerivAt_id' x).const_mul 2).mul_const (1 - σ₀Sq * t)
  rw [hd.deriv]
  ring

private theorem quad_deriv_t (σ₀Sq x t : ℝ) :
    deriv (fun s : ℝ ↦ x ^ 2 - σ₀Sq * x ^ 2 * s) t = -σ₀Sq * x ^ 2 := by
  have hd : HasDerivAt (fun s : ℝ ↦ x ^ 2 - σ₀Sq * x ^ 2 * s) (0 - σ₀Sq * x ^ 2 * 1) t :=
    (hasDerivAt_const t (x ^ 2)).fun_sub ((hasDerivAt_id' t).const_mul (σ₀Sq * x ^ 2))
  rw [hd.deriv]
  ring

private theorem quad_differentiableAt (σ₀Sq x t : ℝ) :
    DifferentiableAt ℝ (Function.uncurry fun y s : ℝ ↦ y ^ 2 - σ₀Sq * y ^ 2 * s) (x, t) := by
  unfold Function.uncurry
  fun_prop

/-- **Counterexample to the unadjusted cross-variation sign in equation `(2.13)`**:
at `θ = 1, μ = 0, s_r = 1, s_V = 1, ρ = 1 / 2, T = 1` and `(r, V, t) = (0, 2, 0)`, a smooth
solution `u(x, t) = x ^ 2 - σ₀^2 x ^ 2 t` to the 1D PDE
`u_t + (1 / 2) paperUnadjustedNumeraireVolSq * x^2 * u_xx = 0` produces a strictly positive
residual under the two-factor PDE `(2.8)` of `arXiv:2203.05719v1`. -/
theorem errata_eq213_unadjusted_pde_nonzero :
    let σ₀Sq := paperUnadjustedNumeraireVolSq 1 1 1 (1 / 2) 0 1
    let u := fun x t : ℝ ↦ x ^ 2 - σ₀Sq * x ^ 2 * t
    let C := fun r V t ↦ vasicekBondPrice 1 0 1 r t 1 *
      u (V / vasicekBondPrice 1 0 1 r t 1) t
    0 < twoFactorBondPDE 1 0 1 1 (1 / 2) C 0 2 0 := by
  dsimp only
  set σ₀Sq := paperUnadjustedNumeraireVolSq 1 1 1 (1 / 2) 0 1
  have hu_pde : deriv (fun s ↦ (2 / vasicekBondPrice 1 0 1 0 0 1) ^ 2 -
      σ₀Sq * (2 / vasicekBondPrice 1 0 1 0 0 1) ^ 2 * s) 0 +
      1 / 2 * σ₀Sq * (2 / vasicekBondPrice 1 0 1 0 0 1) ^ 2 *
        deriv (deriv (fun x ↦ x ^ 2 - σ₀Sq * x ^ 2 * 0))
          (2 / vasicekBondPrice 1 0 1 0 0 1) = 0 := by
    rw [quad_deriv_t, quad_deriv_xx]
    ring
  rw [twoFactorBondPDE_paperUnadjusted_residual one_ne_zero
    (quad_differentiableAt σ₀Sq _ 0)
    (Filter.Eventually.of_forall fun y ↦ by fun_prop)
    (by
      have hfn : (deriv (fun y ↦ y ^ 2 - σ₀Sq * y ^ 2 * 0)) =
          fun y ↦ 2 * y * (1 - σ₀Sq * 0) := by
        ext y
        exact quad_deriv_x σ₀Sq y 0
      rw [hfn]
      fun_prop)
    hu_pde]
  rw [quad_deriv_xx]
  have hB : 0 < vasicekB 1 0 1 := vasicekB_pos one_pos zero_lt_one
  have hZ : 0 < vasicekBondPrice 1 0 1 0 0 1 := vasicekBondPrice_pos 1 0 1 0 0 1
  have hx : 0 < 2 / vasicekBondPrice 1 0 1 0 0 1 := div_pos two_pos hZ
  have h1 : 2 * (1 - σ₀Sq * 0) = 2 := by ring
  rw [h1]
  positivity

/-- At the same parameters `θ = 1, μ = 0, s_r = 1, s_V = 1, ρ = 1 / 2, T = 1` and
`(r, V, t) = (0, 2, 0)`, using the corrected variance `numeraireVolSq` gives exact satisfaction
of the two-factor PDE `(2.8)`. -/
theorem errata_eq213_corrected_pde_zero :
    let σ₁Sq := numeraireVolSq 1 1 1 (1 / 2) 0 1
    let u := fun x t : ℝ ↦ x ^ 2 - σ₁Sq * x ^ 2 * t
    let C := fun r V t ↦ vasicekBondPrice 1 0 1 r t 1 *
      u (V / vasicekBondPrice 1 0 1 r t 1) t
    twoFactorBondPDE 1 0 1 1 (1 / 2) C 0 2 0 = 0 := by
  dsimp only
  set σ₁Sq := numeraireVolSq 1 1 1 (1 / 2) 0 1
  rw [twoFactorBondPDE_numeraire_transform one_ne_zero
    (quad_differentiableAt σ₁Sq _ 0)
    (Filter.Eventually.of_forall fun y ↦ by fun_prop)
    (by
      have hfn : (deriv (fun y ↦ y ^ 2 - σ₁Sq * y ^ 2 * 0)) =
          fun y ↦ 2 * y * (1 - σ₁Sq * 0) := by
        ext y
        exact quad_deriv_x σ₁Sq y 0
      rw [hfn]
      fun_prop)]
  rw [quad_deriv_t, quad_deriv_xx]
  ring

end Papers.arxiv_2203_05719
