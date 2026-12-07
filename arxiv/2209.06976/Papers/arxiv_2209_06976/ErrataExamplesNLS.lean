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

public import Papers.arxiv_2209_06976.Defs
public import Papers.arxiv_2209_06976.HyperbolicCalculus
public import Papers.arxiv_2209_06976.CoupledNLSPeriodicA
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.CoupledNLSHyperbolic
import Papers.arxiv_2209_06976.CoupledNLSPeriodicB
import Papers.arxiv_2209_06976.AppendixNLSBreathers
import Papers.arxiv_2209_06976.AppendixNLSPeriodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Nonlocal NLS Source Discrepancies (`arXiv:2209.06976v1`)

This module provides explicit, compiling counterexamples on the genuine PDE and special-function
carriers demonstrating every nonlocal NLS mathematical erratum documented in
`README.md#formalization-notes` for `arXiv:2209.06976v1`.

## Main declarations

* `Papers.arxiv_2209_06976.erratum_coupled_nls_mixed_deriv_counterexample` and
  `Papers.arxiv_2209_06976.erratum_uncoupled_nls_mixed_deriv_counterexample`:
  refutations of the printed mixed derivative `i u_{x,t}` in Eqs. `(1)`–`(2)` and `(3.2)`.
* `Papers.arxiv_2209_06976.erratum_hyp_sol_I_counterexample` through
  `Papers.arxiv_2209_06976.erratum_hyp_sol_VII_superposition_counterexample`:
  refutations of Section 2.1 Eqs. `(1.5)`, `(1.12)`, `(1.15)`, `(1.23)`, `(1.24)`, and `(1.26)`.
* `Papers.arxiv_2209_06976.erratum_per_sol_VIII_superposition_counterexample` through
  `Papers.arxiv_2209_06976.erratum_per_sol_XXII_superposition_counterexample`:
  refutations of Section 2.2 Eqs. `(2.24)`, `(2.55)`, `(2.30)`, `(2.33a)`, `(2.37)`, `(2.34)`,
  `(2.61)`, `(2.41)`, `(2.42)`, `(2.47)`, `(2.44)`, `(2.20)`, `(2.26)`, and `(2.27a)`.
* `Papers.arxiv_2209_06976.erratum_appA_sol_I_counterexample` through
  `Papers.arxiv_2209_06976.erratum_appA_sol_XIV_counterexample`:
  refutations of Appendix A Eqs. `(3.4)`–`(3.7)`, `(3.9)`, `(3.11)`, `(3.13)`, `(3.18)`–`(3.19)`,
  `(3.22)`–`(3.23)`, `(3.25)`–`(3.26)`, and `(3.28)`–`(3.29)`.

## Source correspondence

* `main.tex` (v1), Section 2 (Eqs. `(1)`–`(2.27a)`) and
  Appendix A (Eqs. `(3.1)`–`(3.29)`), 1-to-1 with `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real

/-! ### Shared standing-wave PDE comparison helpers -/

private lemma hasDerivAt_cexp_i_mul' (ω t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ω : ℂ) * (τ : ℂ))
      (Complex.I * (ω : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

private lemma cnls_eq1_standing_diff {ω₁ ω₁' ω₂ g₁₁ g₁₂ g₂₁ g₂₂ g₁₁' g₁₂' g₂₁' g₂₂' : ℝ}
    {f h : ℝ → ℝ}
    (h_bad : IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (h x : ℂ)))
    (h_good : IsCoupledNonlocalNLS g₁₁' g₁₂' g₂₁' g₂₂'
      (fun x t ↦ Complex.exp (Complex.I * (ω₁' : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (h x : ℂ))) (x : ℝ) :
    (-(ω₁ - ω₁') + (g₁₁ - g₁₁') * f x * f (-x) + (g₁₂ - g₁₂') * h x * h (-x)) * f x = 0 := by
  have h1 := (h_bad.pde x 0).1
  have h2 := (h_good.pde x 0).1
  have ht1 : deriv (fun τ : ℝ ↦
      Complex.exp (Complex.I * (ω₁ : ℂ) * (τ : ℂ)) * (f x : ℂ)) 0 =
      Complex.I * (ω₁ : ℂ) * (f x : ℂ) := by
    simpa using ((hasDerivAt_cexp_i_mul' ω₁ 0).mul_const (f x : ℂ)).deriv
  have ht2 : deriv (fun τ : ℝ ↦
      Complex.exp (Complex.I * (ω₁' : ℂ) * (τ : ℂ)) * (f x : ℂ)) 0 =
      Complex.I * (ω₁' : ℂ) * (f x : ℂ) := by
    simpa using ((hasDerivAt_cexp_i_mul' ω₁' 0).mul_const (f x : ℂ)).deriv
  have hxx : (fun ξ ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (0 : ℝ)) * (f ξ : ℂ)) =
      fun ξ ↦ Complex.exp (Complex.I * (ω₁' : ℂ) * (0 : ℝ)) * (f ξ : ℂ) := by
    ext ξ; simp
  rw [ht1] at h1; rw [ht2] at h2; rw [hxx] at h1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.star_def,
    Complex.conj_ofReal] at h1 h2
  have hI : ∀ ω a : ℝ,
      Complex.I * (Complex.I * (ω : ℂ) * (a : ℂ)) = ((-(ω * a) : ℝ) : ℂ) := fun ω a ↦ by
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  rw [hI] at h1 h2
  have hdiff := congrArg Complex.re (sub_eq_zero.mpr (h1.trans h2.symm))
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, mul_zero, sub_zero] at hdiff
  linarith [hdiff]

private lemma cnls_eq2_standing_diff {ω₁ ω₂ ω₂' g₁₁ g₁₂ g₂₁ g₂₂ g₁₁' g₁₂' g₂₁' g₂₂' : ℝ}
    {f h : ℝ → ℝ}
    (h_bad : IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) * (h x : ℂ)))
    (h_good : IsCoupledNonlocalNLS g₁₁' g₁₂' g₂₁' g₂₂'
      (fun x t ↦ Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ Complex.exp (Complex.I * (ω₂' : ℂ) * (t : ℂ)) * (h x : ℂ))) (x : ℝ) :
    (-(ω₂ - ω₂') + (g₂₁ - g₂₁') * f x * f (-x) + (g₂₂ - g₂₂') * h x * h (-x)) * h x = 0 := by
  have h1 := (h_bad.pde x 0).2
  have h2 := (h_good.pde x 0).2
  have ht1 : deriv (fun τ : ℝ ↦
      Complex.exp (Complex.I * (ω₂ : ℂ) * (τ : ℂ)) * (h x : ℂ)) 0 =
      Complex.I * (ω₂ : ℂ) * (h x : ℂ) := by
    simpa using ((hasDerivAt_cexp_i_mul' ω₂ 0).mul_const (h x : ℂ)).deriv
  have ht2 : deriv (fun τ : ℝ ↦
      Complex.exp (Complex.I * (ω₂' : ℂ) * (τ : ℂ)) * (h x : ℂ)) 0 =
      Complex.I * (ω₂' : ℂ) * (h x : ℂ) := by
    simpa using ((hasDerivAt_cexp_i_mul' ω₂' 0).mul_const (h x : ℂ)).deriv
  have hxx : (fun ξ ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (0 : ℝ)) * (h ξ : ℂ)) =
      fun ξ ↦ Complex.exp (Complex.I * (ω₂' : ℂ) * (0 : ℝ)) * (h ξ : ℂ) := by
    ext ξ; simp
  rw [ht1] at h1; rw [ht2] at h2; rw [hxx] at h1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.star_def,
    Complex.conj_ofReal] at h1 h2
  have hI : ∀ ω a : ℝ,
      Complex.I * (Complex.I * (ω : ℂ) * (a : ℂ)) = ((-(ω * a) : ℝ) : ℂ) := fun ω a ↦ by
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  rw [hI] at h1 h2
  have hdiff := congrArg Complex.re (sub_eq_zero.mpr (h1.trans h2.symm))
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, mul_zero, sub_zero] at hdiff
  linarith [hdiff]

private lemma unls_g_diff {g g' : ℝ} {u : ℝ → ℝ → ℂ}
    (h_bad : IsUncoupledNonlocalNLS g u) (h_good : IsUncoupledNonlocalNLS g' u) (x t : ℝ) :
    ((g - g' : ℝ) : ℂ) * u x t ^ 2 * star (u (-x) t) = 0 := by
  have h1 := h_bad.pde x t
  have h2 := h_good.pde x t
  have hs := sub_eq_zero.mpr (h1.trans h2.symm)
  push_cast
  linear_combination hs

private lemma unls_g_diff_real {g g' : ℝ} {u : ℝ → ℝ → ℂ} {f : ℝ → ℝ}
    (h_bad : IsUncoupledNonlocalNLS g u) (h_good : IsUncoupledNonlocalNLS g' u)
    (x : ℝ) (hu0 : u x 0 = (f x : ℂ)) (hu_neg : u (-x) 0 = (f (-x) : ℂ)) :
    (g - g') * f x ^ 2 * f (-x) = 0 := by
  have hd := unls_g_diff h_bad h_good x 0
  rw [hu0, hu_neg] at hd
  simp only [Complex.star_def, Complex.conj_ofReal] at hd
  exact_mod_cast hd

/-! ### Eqs. `(1)`–`(2)` and `(3.2)`: Printed Mixed Derivative `i u_{x,t}` -/

/-- Counterexample to the printed mixed derivative `i u_{x,t}` in Eqs. `(1)`–`(2)`: on the exact
Hyperbolic Solution III `(u, v)` at `B = 1, β = 1, A = 1, D = 1`, `∂_x ∂_t u (0, 0) = 0` so
`i u_{x,t} + u_{xx} + (g₁₁ u u* + g₁₂ v v*) u ≠ 0` at `(0, 0)`. -/
theorem erratum_coupled_nls_mixed_deriv_counterexample :
    let u : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (Complex.I * (4 : ℂ) * (t : ℂ)) * ((hypInvProfile 1 1 x : ℝ) : ℂ)
    let v : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) * ((hypCoshProfile 1 1 x : ℝ) : ℂ)
    Complex.I * deriv (fun ξ ↦ deriv (fun τ ↦ u ξ τ) 0) 0 +
      deriv (deriv (fun ξ ↦ u ξ 0)) 0 +
      ((2 : ℂ) * u 0 0 * star (u (-0) 0) + (18 : ℂ) * v 0 0 * star (v (-0) 0)) * u 0 0 ≠ 0 := by
  intro u v
  have hpde := hyperbolicSolutionIII_isCoupledNonlocalNLS (B := 1) (β := 1) (ω₁ := 4)
    (ω₂ := 1) (g₁₁ := 2) (g₁₂ := 18) (g₂₁ := -6) (g₂₂ := 10) (A := 1) (D := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu_eq : (fun x t : ℝ ↦ Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * (t : ℂ)) *
      ((1 * hypInvProfile 1 1 x : ℝ) : ℂ)) = u := by ext x t; simp [u]
  have hv_eq : (fun x t : ℝ ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ)) *
      ((1 * hypCoshProfile 1 1 x : ℝ) : ℂ)) = v := by ext x t; simp [v]
  rw [hu_eq, hv_eq] at hpde
  replace hpde := (hpde.pde 0 0).1
  have hu_t : deriv (fun τ ↦ u 0 τ) 0 = Complex.I * 4 * (1 / 2 : ℂ) := by
    have hfn : (fun τ : ℝ ↦ u 0 τ) = fun (τ : ℝ) ↦
        Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * (τ : ℂ)) * ((hypInvProfile 1 1 0 : ℝ) : ℂ) := by
      ext τ; simp [u]
    rw [hfn, ((hasDerivAt_cexp_i_mul' 4 0).mul_const ((hypInvProfile 1 1 0 : ℝ) : ℂ)).deriv,
      hypInvProfile_apply]
    norm_num
  have hxt : deriv (fun ξ ↦ deriv (fun τ ↦ u ξ τ) 0) 0 = 0 := by
    have hfn : (fun ξ ↦ deriv (fun τ ↦ u ξ τ) 0) =
        fun ξ ↦ Complex.I * 4 * ((hypInvProfile 1 1 ξ : ℝ) : ℂ) := by
      ext ξ
      have hξ : (fun τ : ℝ ↦ u ξ τ) = fun (τ : ℝ) ↦
          Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * (τ : ℂ)) * ((hypInvProfile 1 1 ξ : ℝ) : ℂ) := by
        ext τ; simp [u]
      rw [hξ]
      simpa using ((hasDerivAt_cexp_i_mul' 4 0).mul_const ((hypInvProfile 1 1 ξ : ℝ) : ℂ)).deriv
    rw [hfn]
    have hinv : HasDerivAt (fun ξ : ℝ ↦ ((hypInvProfile 1 1 ξ : ℝ) : ℂ))
        ((deriv (hypInvProfile 1 1) 0 : ℝ) : ℂ) 0 :=
      (differentiable_hypInvProfile one_pos 1 0).hasDerivAt.ofReal_comp
    have hinv0 : deriv (hypInvProfile 1 1) 0 = 0 := by
      rw [deriv_hypInvProfile one_pos 1 0]; norm_num
    rw [hinv0, Complex.ofReal_zero] at hinv
    simpa using (hinv.const_mul (Complex.I * 4)).deriv
  intro hbad
  have hdiff := sub_eq_zero.mpr (hbad.trans hpde.symm)
  rw [hxt, hu_t, mul_zero] at hdiff
  push_cast at hdiff
  have h_eq : Complex.I * Complex.I * 2 = 0 := by linear_combination -hdiff
  rw [Complex.I_mul_I] at h_eq
  norm_num at h_eq

/-- Counterexample to the printed mixed derivative `i u_{x,t}` in Eq. `(3.2)`: on the exact
Peregrine soliton (`solutionII_isUncoupledNonlocalNLS` at `g = 1`), `∂_x ∂_t u (0, 0) = 0` whereas
`i u_t(0, 0) = 11`, so `i u_{x,t} + u_{xx} + g u² u*(-x,t) ≠ 0` at `(0, 0)`. -/
theorem erratum_uncoupled_nls_mixed_deriv_counterexample :
    let u : ℝ → ℝ → ℂ := fun x t ↦
      (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) /
        (1 + 2 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (t : ℂ))
    Complex.I * deriv (fun ξ ↦ deriv (fun τ ↦ u ξ τ) 0) 0 +
      deriv (deriv (fun ξ ↦ u ξ 0)) 0 + (1 : ℂ) * u 0 0 ^ 2 * star (u (-0) 0) ≠ 0 := by
  intro u
  have hpde := solutionII_isUncoupledNonlocalNLS (g := 1) zero_lt_one
  have hu_eq : (fun x t : ℝ ↦ ((1 / √1 : ℝ) : ℂ) *
      (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ))) = u := by
    ext x t; push_cast; simp [u]
  rw [hu_eq] at hpde
  replace hpde := hpde.pde 0 0
  have hut_fn : ∀ ξ : ℝ, deriv (fun τ ↦ u ξ τ) 0 =
      Complex.I * (1 - 12 / ((1 + 2 * ξ ^ 2 : ℝ) : ℂ)) := by
    intro ξ
    have hd_pos : (1 + 2 * (ξ : ℂ) ^ 2 + 4 * (0 : ℂ) ^ 2) ≠ 0 := by
      intro h0
      have heq : (1 + 2 * (ξ : ℂ) ^ 2 + 4 * (0 : ℂ) ^ 2) = ((1 + 2 * ξ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.ofReal_eq_zero] at h0
      linarith [sq_nonneg ξ]
    have hnum : HasDerivAt (fun τ : ℝ ↦ 4 * (1 + 2 * Complex.I * (τ : ℂ)))
        (4 * (2 * Complex.I * 1)) 0 :=
      ((((Complex.ofRealCLM.hasDerivAt).const_mul (2 * Complex.I)).const_add 1).const_mul
        4).congr_deriv (by simp)
    have hden : HasDerivAt (fun τ : ℝ ↦ 1 + 2 * (ξ : ℂ) ^ 2 + 4 * (τ : ℂ) ^ 2)
        (4 * (2 * (0 : ℂ) ^ 1 * 1)) 0 := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) ^ 2) (2 * (0 : ℂ) ^ 1 * 1) 0 :=
        (Complex.ofRealCLM.hasDerivAt).pow 2
      simpa using (hsq.const_mul 4).const_add (1 + 2 * (ξ : ℂ) ^ 2)
    have he : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
        (Complex.exp (Complex.I * (0 : ℂ)) * (Complex.I * 1)) 0 :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).cexp
    have hprod := ((hnum.div hden hd_pos).const_sub (1 : ℂ)).mul he
    convert hprod.deriv using 1
    simp only [Pi.div_apply, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      add_zero, mul_one, Complex.exp_zero, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    have h12 : (1 + 2 * (ξ : ℂ) ^ 2) ≠ 0 := by
      rw [show (1 + 2 * (ξ : ℂ) ^ 2) = ((1 + 2 * ξ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [h12]; ring
  have hxt : deriv (fun ξ ↦ deriv (fun τ ↦ u ξ τ) 0) 0 = 0 := by
    have hfn : (fun ξ : ℝ ↦ deriv (fun τ ↦ u ξ τ) 0) =
        fun ξ : ℝ ↦ Complex.I * ((1 - 12 / (1 + 2 * ξ ^ 2) : ℝ) : ℂ) := by
      ext ξ; rw [hut_fn ξ]; push_cast; rfl
    rw [hfn]
    have hd : HasDerivAt (fun ξ : ℝ ↦ (1 + 2 * ξ ^ 2 : ℝ)) (2 * (2 * 0 ^ 1 * 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2 |>.const_mul 2).const_add 1
    have h0 : (1 + 2 * (0 : ℝ) ^ 2) ≠ 0 := by norm_num
    have hinv := ((hasDerivAt_const (0 : ℝ) (12 : ℝ)).div hd h0).const_sub 1
    have hinv' : HasDerivAt (fun ξ : ℝ ↦ 1 - 12 / (1 + 2 * ξ ^ 2)) 0 0 := by
      convert hinv using 1
      · simp
    exact ((hinv'.ofReal_comp).const_mul Complex.I).deriv.trans (by simp)
  have hut0 : deriv (fun τ ↦ u 0 τ) 0 = -11 * Complex.I := by
    rw [hut_fn 0]; norm_num; ring
  intro hbad
  have hdiff := sub_eq_zero.mpr (hbad.trans hpde.symm)
  rw [hxt, hut0, mul_zero] at hdiff
  push_cast at hdiff
  have h_eq : Complex.I * (-11 * Complex.I) = 0 := by linear_combination -hdiff
  have hre : Complex.re (Complex.I * (-11 * Complex.I)) = 11 := by
    rw [show Complex.I * (-11 * Complex.I) = -11 * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]
    norm_num
  rw [h_eq, Complex.zero_re] at hre
  norm_num at hre

/-! ### Section 2.1 Counterexamples (`(1.5)`, `(1.12)`, `(1.15)`, `(1.23)`, `(1.24)`, `(1.26)`) -/

/-- Counterexample to Eq. `(1.5)` (Hyperbolic Solution I): at `B = 1, β = 1, A = 1, D = 1`,
printed `g₁₁ A² = -2 B (2B + 1) β²` (`g₁₁ = -6`) fails `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_hyp_sol_I_counterexample :
    ¬ IsCoupledNonlocalNLS (-6) 6 (-12) 2
        (fun x t ↦ Complex.exp (Complex.I * (-2 : ℂ) * (t : ℂ)) *
          ((1 * hypInvProfile 1 1 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-2 : ℂ) * (t : ℂ)) *
          ((1 * hypCoshSinhProfile 1 1 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := hyperbolicSolutionI_isCoupledNonlocalNLS (B := 1) (β := 1) (ω₁ := -2)
    (ω₂ := -2) (g₁₁ := -4) (g₁₂ := 6) (g₂₁ := -12) (g₂₂ := 2) (A := 1) (D := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp only [neg_zero, hypInvProfile_apply, hypCoshSinhProfile_apply, mul_zero, cosh_zero,
    sinh_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(1.12)` (Hyperbolic Solution III superposition): for `B = 1, β = 1,
A = 1, D = 2, g₁₂ = 9/2, g₂₁ = -6, Δ = arsinh 1`, printed `√3 tanh(Δ) β / √(2 |g₂₁|)` fails. -/
theorem erratum_hyp_sol_III_superposition_counterexample :
    ∃ (B β A D g₁₂ g₂₁ Δ : ℝ),
      0 < B ∧ 0 < β ∧ 0 < A ∧ 0 < D ∧ 0 < g₁₂ ∧ g₂₁ < 0 ∧ 0 < Δ ∧
      sinh Δ ^ 2 = B ∧
      g₁₂ * D ^ 2 = 6 * (1 + 2 * B) * β ^ 2 ∧
      g₂₁ * A ^ 2 = -6 * B * β ^ 2 ∧
      D * cosh (β * 0) / (B + cosh (β * 0) ^ 2) ≠
        (√3 * tanh Δ * β / √(2 * |g₂₁|)) *
          ((cosh (β * 0 + Δ))⁻¹ + (cosh (β * 0 - Δ))⁻¹) := by
  have hΔ : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  refine ⟨1, 1, 1, 2, 9 / 2, -6, Real.arsinh 1, one_pos, one_pos, one_pos, by norm_num,
    by norm_num, by norm_num, hΔ, ?_, ?_, ?_, ?_⟩
  · rw [Real.sinh_arsinh, one_pow]
  · norm_num
  · norm_num
  · have hsh : sinh (Real.arsinh 1) = 1 := Real.sinh_arsinh 1
    have hch : cosh (Real.arsinh 1) = √2 := by
      rw [← sqrt_sq (cosh_pos _).le]
      congr 1; linarith [cosh_sq_sub_sinh_sq (Real.arsinh 1), show sinh (Real.arsinh 1) ^ 2 = 1
        by rw [hsh, one_pow]]
    have hth : tanh (Real.arsinh 1) = 1 / √2 := by rw [tanh_eq_sinh_div_cosh, hsh, hch]
    have h12 : √(2 * |(-6 : ℝ)|) = 2 * √3 := by
      rw [show 2 * |(-6 : ℝ)| = 2 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num),
        sqrt_sq (by norm_num)]
    simp only [mul_zero, zero_add, zero_sub, cosh_zero, cosh_neg, hch, hth, h12]
    have hsq2 : √2 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
    have hsq3 : √3 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq2, hsq3]; norm_num

/-- Counterexample to Eq. `(1.15)` (Hyperbolic Solution IV superposition): at `B = 1, β = 1, A = 1,
g₁₁ = -5, Δ = arsinh 1, x = 1`, printed `β / √(2 |g₁₁|)` disagrees with exact `1/2`. -/
theorem erratum_hyp_sol_IV_superposition_counterexample :
    ∃ (B β A g₁₁ Δ : ℝ), 0 < B ∧ 0 < β ∧ 0 < A ∧ g₁₁ < 0 ∧ 0 < Δ ∧ sinh Δ ^ 2 = B ∧
      (1 + B) * g₁₁ * A ^ 2 = -2 * B * (1 + 4 * B) * β ^ 2 ∧
      A * hypSinhProfile B β 1 ≠
        (β / √(2 * |g₁₁|)) * ((cosh (β * 1 - Δ))⁻¹ - (cosh (β * 1 + Δ))⁻¹) := by
  have hΔ : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  have hsh : sinh (Real.arsinh 1) = 1 := Real.sinh_arsinh 1
  refine ⟨1, 1, 1, -5, Real.arsinh 1, one_pos, one_pos, one_pos, by norm_num, hΔ,
    by rw [hsh, one_pow], by norm_num, ?_⟩
  obtain ⟨hu, _⟩ := hyperbolicSolutionIV_superposition (B := 1) (β := 1) (g₁₁ := -5) (g₁₂ := 3)
    (A := 1) (D := 1) (Δ := Real.arsinh 1) (x := 1) hΔ one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by rw [hsh, one_pow]) (by norm_num) (by norm_num)
  rw [hu]
  have hdiff : (cosh (1 * 1 - Real.arsinh 1))⁻¹ - (cosh (1 * 1 + Real.arsinh 1))⁻¹ ≠ 0 := by
    rw [one_mul, inv_cosh_sub_sub_inv_cosh_add 1 (Real.arsinh 1), hsh]
    have hsh1 : 0 < sinh 1 := sinh_pos_iff.mpr one_pos
    have hc := cosh_pos 1
    positivity
  intro heq
  have hamp := mul_right_cancel₀ hdiff heq
  have hlhs : √(1 + 4 * (1 : ℝ)) * 1 / √(2 * (1 + 1) * |(-5 : ℝ)|) = 1 / 2 := by
    rw [show 1 + 4 * (1 : ℝ) = 5 by norm_num,
      show 2 * (1 + (1 : ℝ)) * |(-5 : ℝ)| = 2 ^ 2 * 5 by norm_num,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    have hs5 : √5 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs5]
  have hrhs : (1 : ℝ) / √(2 * |(-5 : ℝ)|) = 1 / √10 := by norm_num
  rw [hlhs, hrhs] at hamp
  have hsq : (1 / (2 : ℝ)) ^ 2 = (1 / √10) ^ 2 := congrArg (· ^ 2) hamp
  rw [div_pow, div_pow, sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to Eq. `(1.23)` (Hyperbolic Solution VII): printed negative sign in
`g₁₂ D² = -[√(8 + (2B + 1)²) - (2B + 1)] (3 A β² / 2)` fails `IsCoupledNonlocalNLS` at `(0,0)`. -/
theorem erratum_hyp_sol_VII_coupling_counterexample :
    let A : ℝ := (9 + √17) / 4
    let g₁₂ : ℝ := -(√17 - 3) * (3 * A / 2)
    let g₂₁ : ℝ := -9 / A
    let ω₂ : ℝ := 4 + g₂₁
    let g₂₂ : ℝ := -16 - g₂₁ * A ^ 2
    ¬ IsCoupledNonlocalNLS (-2) g₁₂ g₂₁ g₂₂
        (fun x t ↦ Complex.exp (Complex.I * (-2 : ℂ) * (t : ℂ)) *
          ((1 - A * hypInvProfile 1 1 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) *
          ((1 * hypInvProfile 1 1 x : ℝ) : ℂ)) := by
  intro A g₁₂ g₂₁ ω₂ g₂₂ hbad
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num] at hbad
  have hA_pos : 0 < A := by have : 0 < √17 := sqrt_pos.mpr (by norm_num); dsimp [A]; linarith
  have hgood := hyperbolicSolutionVII_isCoupledNonlocalNLS (B := 1) (β := 1) (ω₁ := -2)
    (ω₂ := ω₂) (g₁₁ := -2) (g₁₂ := -g₁₂) (g₂₁ := g₂₁) (g₂₂ := g₂₂) (A := A) (D := 1)
    one_pos hA_pos.ne' (by norm_num) (by norm_num) (by dsimp [A]; norm_num)
    (by dsimp [g₁₂]; ring) (by dsimp [ω₂]; ring)
    (by dsimp [g₂₁]; field_simp [hA_pos.ne']; ring) (by dsimp [g₂₂]; ring)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp only [neg_zero, hypInvProfile_apply, mul_zero, cosh_zero, one_pow, one_mul, sub_self,
    zero_mul, zero_add] at hd
  have h17_gt : 4 < √17 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hA_gt : 3 < A := by dsimp [A]; linarith
  have hu0 : 1 - A * (1 / (1 + (1 : ℝ))) ≠ 0 := by linarith
  have hv0 : (1 / (1 + (1 : ℝ)) : ℝ) ≠ 0 := by norm_num
  have hg12_ne : g₁₂ ≠ 0 := by
    dsimp [g₁₂]
    have : 0 < √17 - 3 := by linarith
    nlinarith
  have hd' : (2 * g₁₂) * (1 / (1 + (1 : ℝ))) ^ 2 * (1 - A * (1 / (1 + (1 : ℝ)))) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hd' with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hg12_ne (by linarith)
    · exact hv0 (sq_eq_zero_iff.mp h1)
  · exact hu0 h0

/-- Counterexample to Eqs. `(1.24)` and `(1.26)` (Hyperbolic Solution VII superposition & `K₃`):
at `B = 1, β = 1, Δ = arsinh 1, g₁₁ = -2, x = 0`, both the printed bracketed formula `(1.24)` and
its factor-`2`-omitted variant disagree with `1 - A / (B + cosh²(0))`, and printed `(1.26)` puts
`- cosh(2Δ)` inside the square root (`√(9 + 8 - 3) = √14 ≠ √17 - 3`). -/
theorem erratum_hyp_sol_VII_superposition_counterexample :
    let Δ := Real.arsinh 1
    let A := (9 + √17) / 4
    let K₁ := 3 * cosh (2 * Δ) + √(8 + cosh (2 * Δ) ^ 2)
    1 - A * hypInvProfile 1 1 0 ≠
        (1 - K₁ * 1 / (sinh (2 * Δ) * √(2 * |(-2 : ℝ)|))) *
          (tanh (1 * 0 + Δ) - tanh (1 * 0 - Δ)) ∧
      1 - A * hypInvProfile 1 1 0 ≠
        1 - (K₁ * 1 / (sinh (2 * Δ) * √(2 * |(-2 : ℝ)|))) *
          (tanh (1 * 0 + Δ) - tanh (1 * 0 - Δ)) ∧
      √(8 + cosh (2 * Δ) ^ 2 - cosh (2 * Δ)) ≠ √(8 + cosh (2 * Δ) ^ 2) - cosh (2 * Δ) := by
  intro Δ A K₁
  have hsh : sinh Δ = 1 := by dsimp [Δ]; exact Real.sinh_arsinh 1
  have hB : (1 : ℝ) = sinh Δ ^ 2 := by rw [hsh, one_pow]
  have hch2 : cosh (2 * Δ) = 3 := by
    rw [cosh_two_mul]
    have hch_sq : cosh Δ ^ 2 = 2 := by linarith [cosh_sq_sub_sinh_sq Δ, hB]
    linarith
  have hsh2 : sinh (2 * Δ) = 2 * √2 := by
    have hch : cosh Δ = √2 := by
      rw [← sqrt_sq (cosh_pos Δ).le]; congr 1
      linarith [cosh_sq_sub_sinh_sq Δ, show sinh Δ ^ 2 = 1 by rw [hsh, one_pow]]
    rw [sinh_two_mul, hsh, hch]; ring
  have hth : tanh (1 * 0 + Δ) - tanh (1 * 0 - Δ) = 2 * √2 / 2 := by
    rw [one_mul, tanh_add_sub_tanh_sub 0 Δ, cosh_zero, one_pow, ← hB, hsh2]; norm_num
  have hs17 : 4 < √17 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hK₁ : K₁ = 9 + √17 := by dsimp [K₁]; rw [hch2]; norm_num
  have hsq2 : √2 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
  have hrt4 : √(2 * |(-2 : ℝ)|) = 2 := by
    rw [show 2 * |(-2 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hslhs : 1 - A * hypInvProfile 1 1 0 = -(1 + √17) / 8 := by
    dsimp [A]; norm_num [hypInvProfile_apply]; ring
  have hval : K₁ * 1 / (sinh (2 * Δ) * √(2 * |(-2 : ℝ)|)) *
      (tanh (1 * 0 + Δ) - tanh (1 * 0 - Δ)) = (9 + √17) / 4 := by
    rw [hK₁, hsh2, hth, hrt4]
    field_simp [hsq2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hslhs, hK₁, hsh2, hth, hrt4]
    have hrat : (1 - (9 + √17) * 1 / (2 * √2 * 2)) * (2 * √2 / 2) =
        √2 - (9 + √17) / 4 := by field_simp [hsq2]; ring
    rw [hrat]; intro heq
    have hrt : 8 * √2 = 17 + √17 := by linarith
    have h2 : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    linarith [hs17, h2]
  · rw [hslhs, hval]; linarith
  · rw [hch2]; norm_num; intro heq
    have hrt : √14 + 3 = √17 := by linarith
    have hsq := congrArg (· ^ 2) hrt
    have h14 : √14 ^ 2 = 14 := sq_sqrt (by norm_num)
    have h17 : √17 ^ 2 = 17 := sq_sqrt (by norm_num)
    have hp : 0 < √14 := sqrt_pos.mpr (by norm_num)
    nlinarith

/-! ### Section 2.2 Counterexamples (`(2.24)` through `(2.27a)`) -/

/-- Counterexample to Eq. `(2.24)` (Periodic Solution VIII superposition): for `k = √3/2`,
`Δ = K(k)/2, B = 1, β = 1, A = D = 1, g₁₁ = 2, g₂₁ = 6, g₁₂ = -6, g₂₂ = -2`, printed
`√(m/(2 g₂₁))` fails `u` at `x = 0` and printed `√(m/(2 |g₁₂|))` fails `v` at `x = K(k)/2`. -/
theorem erratum_per_sol_VIII_superposition_counterexample :
    let k : ℝ := √3 / 2
    let Δ : ℝ := legendreK k / 2
    1 * ellCnProfile k 1 1 0 ≠
        √(k ^ 2 / (2 * 6)) * 1 * (jacobiCn k (1 * 0 + Δ) + jacobiCn k (1 * 0 - Δ)) ∧
      1 * ellSnDnProfile k 1 1 Δ ≠
        √(k ^ 2 / (2 * |(-6 : ℝ)|)) * 1 * (jacobiCn k (1 * Δ - Δ) - jacobiCn k (1 * Δ + Δ)) := by
  intro k Δ
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hk : k ^ 2 < 1 := by linarith
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk2; norm_num at hk2
  have hr34 : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hB : (1 : ℝ) = jacobiShiftParam k Δ := by
    rw [jacobiShiftParam_def, jacobiSn_legendreK_div_two_sq hk, jacobiDn_legendreK_div_two hk, hk2,
      hr34]
    norm_num
  have hsn : 0 < jacobiSn k Δ := by dsimp [Δ]; rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn k Δ := by
    dsimp [Δ]; rw [Real.jacobiCn_legendreK_div_two hk]; rw [hk2]; norm_num; positivity
  obtain ⟨hu0, _⟩ := solutionVIII_superposition (k := k) (Δ := Δ) (A := 1) (D := 1) (β := 1)
    (g₁₁ := 2) (g₂₂ := -2) (x := 0) hk (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hcn.ne' hsn.ne'
    (by rw [← hB, hk2]; norm_num) (by rw [← hB]; norm_num)
  obtain ⟨_, hv1⟩ := solutionVIII_superposition (k := k) (Δ := Δ) (A := 1) (D := 1) (β := 1)
    (g₁₁ := 2) (g₂₂ := -2) (x := Δ) hk (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hcn.ne' hsn.ne'
    (by rw [← hB, hk2]; norm_num) (by rw [← hB]; norm_num)
  rw [← hB] at hu0 hv1
  refine ⟨?_, ?_⟩
  · rw [hu0, hk2]
    have hsum : jacobiCn k (1 * 0 + Δ) + jacobiCn k (1 * 0 - Δ) = 2 * jacobiCn k Δ := by
      simp [jacobiCn_neg]; ring
    rw [hsum]
    intro heq
    have hc : 2 * jacobiCn k Δ ≠ 0 := by positivity
    have hamp : √(3 / 4 / (2 * 2)) = √(3 / 4 / (2 * 6)) :=
      mul_right_cancel₀ hc (by linear_combination heq)
    have hsq := congrArg (· ^ 2) hamp
    rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [hv1, hk2]
    have hdiff : jacobiCn k (1 * Δ - Δ) - jacobiCn k (1 * Δ + Δ) = 1 := by
      rw [one_mul, sub_self, jacobiCn_zero, show Δ + Δ = legendreK k by dsimp [Δ]; ring,
        jacobiCn_legendreK hk, sub_zero]
    rw [hdiff]
    intro heq
    rw [show |(-6 : ℝ)| = 6 by norm_num, show |(-2 : ℝ)| = 2 by norm_num] at heq
    simp only [mul_one] at heq
    have hsq := congrArg (· ^ 2) heq
    rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample to Eq. `(2.55)` (Periodic Solution IX): printed `g₂₁ D² = 3 g₂₂ D²` is
inconsistent with `g₂₁ A² = 6 (1 + B) β²` at `A = D = 1, k = 1/2, B = 1, β = 1` (`3 = 12`), and
taking `g₁₂ = 0` violates `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_IX_coupling_counterexample :
    (¬ ∃ g₂₁ : ℝ, g₂₁ * 1 ^ 2 = 3 * 1 * 1 ^ 2 ∧ g₂₁ * 1 ^ 2 = 6 * (1 + 1) * 1 ^ 2) ∧
      ¬ IsCoupledNonlocalNLS 4 0 12 1
          (fun x t ↦ Complex.exp (Complex.I * (7 / 4 : ℂ) * (t : ℂ)) *
            ((1 * ellDnProfile (1 / 2) 1 1 x : ℝ) : ℂ))
          (fun x t ↦ Complex.exp (Complex.I * (7 / 4 : ℂ) * (t : ℂ)) *
            ((1 * ellSnCnProfile (1 / 2) 1 1 x : ℝ) : ℂ)) := by
  refine ⟨fun ⟨g, h1, h2⟩ ↦ by linarith, fun hbad ↦ ?_⟩
  rw [show (7 / 4 : ℂ) = ((7 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionIX_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := 7 / 4) (ω₂ := 7 / 4) (g₁₁ := 4) (g₁₂ := 3) (g₂₁ := 12) (g₂₂ := 1)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood (legendreK (1 / 2) / 2)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hdn : 0 < jacobiDn (1 / 2) (legendreK (1 / 2) / 2) := jacobiDn_pos hk _
  simp only [ellDnProfile_apply, ellSnCnProfile_apply, one_mul, sub_self, zero_mul, mul_neg,
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg] at hd
  have hden : 0 < 1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 := by
    have := sq_nonneg (jacobiCn (1 / 2) (legendreK (1 / 2) / 2)); positivity
  have hpos : 0 < (3 : ℝ) *
      (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) * jacobiCn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 2 *
      (jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) := by positivity
  have hz : (3 : ℝ) *
      (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) * jacobiCn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 2 *
      (jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) = 0 := by linear_combination hd
  exact hpos.ne' hz

/-- Counterexample to Eq. `(2.30)` (Periodic Solution XI): at `k = 1/2, B = 1, β = 2, A = D = 1`,
the printed parameter relations give `g₁₁ = -32, g₁₂ = -384, g₂₁ = -201/2, g₂₂ = -116` and fail
`IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XI_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-32) (-384) (-201 / 2) (-116)
        (fun x t ↦ Complex.exp (Complex.I * (-29 : ℂ) * (t : ℂ)) *
          ((1 * ellDnProfile (1 / 2) 1 2 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-20 : ℂ) * (t : ℂ)) *
          ((1 * ellSnDnProfile (1 / 2) 1 2 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-29 : ℂ) = ((-29 : ℝ) : ℂ) by norm_num,
    show (-20 : ℂ) = ((-20 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXI_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 2) (A := 1) (D := 1)
    (ω₁ := -29) (ω₂ := -20) (g₁₁ := -128) (g₁₂ := -96) (g₂₁ := -96) (g₂₂ := -80)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [ellDnProfile_apply, ellSnDnProfile_apply, jacobiDn_zero, jacobiSn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.33a)` (Periodic Solution XII): at `k = 1/2, B = 2, β = 2, A = D = 1`,
printed `(2.33a)` omits `β²` in `g₁₁, g₂₁` and prints `(1-m)B` for `(1-m)B²` in `g₁₂`, giving
`g₁₁ = -3/4, g₁₂ = -21, g₂₁ = -63/4, g₂₂ = -19` and failing `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XII_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-3 / 4) (-21) (-63 / 4) (-19)
        (fun x t ↦ Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) *
          ((1 * ellCnProfile (1 / 2) 2 2 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (4 : ℂ) * (t : ℂ)) *
          ((1 * ellSnProfile (1 / 2) 2 2 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXII_isCoupledNonlocalNLS (k := 1 / 2) (B := 2) (β := 2) (A := 1) (D := 1)
    (ω₁ := 1) (ω₂ := 4) (g₁₁ := -3) (g₁₂ := -39) (g₂₁ := -63) (g₂₂ := -19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [ellCnProfile_apply, ellSnProfile_apply, jacobiCn_zero, jacobiSn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.37)` (Periodic Solution XIII): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `ω₁ = 13/4` (from `+ 6` instead of `+ 6 m`) fails `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XIII_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-8) (-6) 0 (-4)
        (fun x t ↦ Complex.exp (Complex.I * (13 / 4 : ℂ) * (t : ℂ)) *
          ((1 * ellDnProfile (1 / 2) 1 1 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (7 / 4 : ℂ) * (t : ℂ)) *
          ((1 * ellSnProfile (1 / 2) 1 1 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (13 / 4 : ℂ) = ((13 / 4 : ℝ) : ℂ) by norm_num,
    show (7 / 4 : ℂ) = ((7 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXIII_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -5 / 4) (ω₂ := 7 / 4) (g₁₁ := -8) (g₁₂ := -6) (g₂₁ := 0) (g₂₂ := -4)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [ellDnProfile_apply, ellSnProfile_apply, jacobiDn_zero, jacobiSn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.34)` (Periodic Solution XIV): at `k = 1/2, B = 1, β = 1, A = D = 1`,
the printed coupling values `g₁₁ = -23, g₁₂ = 12, g₂₁ = -1, g₂₂ = 72` fail at `(0, 0)`. -/
theorem erratum_per_sol_XIV_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-23) 12 (-1) 72
        (fun x t ↦ Complex.exp (Complex.I * (-5 : ℂ) * (t : ℂ)) *
          ((1 * ellCnProfile (1 / 2) 1 1 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-17 / 4 : ℂ) * (t : ℂ)) *
          ((1 * ellCnDnProfile (1 / 2) 1 1 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-5 : ℂ) = ((-5 : ℝ) : ℂ) by norm_num,
    show (-17 / 4 : ℂ) = ((-17 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXIV_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -5) (ω₂ := -17 / 4) (g₁₁ := 4) (g₁₂ := -24) (g₂₁ := 0) (g₂₂ := -16)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [ellCnProfile_apply, ellCnDnProfile_apply, jacobiCn_zero, jacobiDn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.61)` (Periodic Solution XV): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₁₂ = 27/4, g₂₁ = -19, g₂₂ = 0` fail `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XV_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-8) (27 / 4) (-19) 0
        (fun x t ↦ Complex.exp (Complex.I * (-29 / 4 : ℂ) * (t : ℂ)) *
          ((1 * ellDnProfile (1 / 2) 1 1 x : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-17 / 4 : ℂ) * (t : ℂ)) *
          ((1 * ellCnDnProfile (1 / 2) 1 1 x : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-29 / 4 : ℂ) = ((-29 / 4 : ℝ) : ℂ) by norm_num,
    show (-17 / 4 : ℂ) = ((-17 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXV_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -29 / 4) (ω₂ := -17 / 4) (g₁₁ := -8) (g₁₂ := -24) (g₂₁ := 0) (g₂₂ := -16)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [ellDnProfile_apply, ellCnDnProfile_apply, ← mul_div_assoc, ← mul_assoc] at hbad
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [jacobiDn_zero, jacobiCn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.41)` (Periodic Solution XVI): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₁₂ = -6, g₂₁ = 27/32, g₂₂ = -19/16` fail `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XVI_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-2) (-6) (27 / 32) (-19 / 16)
        (fun x t ↦ Complex.exp (Complex.I * (-29 / 4 : ℂ) * (t : ℂ)) *
          ((1 * (jacobiCn (1 / 2) (1 * x) * jacobiSn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2)) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-17 / 4 : ℂ) * (t : ℂ)) *
          ((1 * (jacobiCn (1 / 2) (1 * x) * jacobiDn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2)) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-29 / 4 : ℂ) = ((-29 / 4 : ℝ) : ℂ) by norm_num,
    show (-17 / 4 : ℂ) = ((-17 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXVI_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -29 / 4) (ω₂ := -17 / 4) (g₁₁ := -2) (g₁₂ := -24) (g₂₁ := 0) (g₂₂ := -16)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simp only [← mul_div_assoc, ← mul_assoc] at hbad
  have hd := cnls_eq2_standing_diff hbad hgood 0
  simp [jacobiSn_zero, jacobiCn_zero, jacobiDn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.42)` (Periodic Solution XVI superposition): printed
`dn(βx + Δ) - dn(βx - Δ)` has opposite sign to `cn sn / (1 + B cn²)` at `x = K(1/2)/2`. -/
theorem erratum_per_sol_XVI_superposition_counterexample :
    let k : ℝ := 1 / 2
    let Δ : ℝ := legendreK k / 2
    let B : ℝ := jacobiShiftParam k Δ
    (1 : ℝ) * jacobiCn k (1 * Δ) * jacobiSn k (1 * Δ) / (1 + B * jacobiCn k (1 * Δ) ^ 2) ≠
      1 * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ) *
        (jacobiDn k (1 * Δ + Δ) - jacobiDn k (1 * Δ - Δ)) := by
  intro k Δ B heq
  have hk : k ^ 2 < 1 := by norm_num [k]
  have hdn : 0 < jacobiDn k Δ := jacobiDn_pos hk Δ
  have hsn : 0 < jacobiSn k Δ := by dsimp [Δ]; rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn k Δ := by dsimp [Δ]; rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hBp : 0 ≤ B := jacobiShiftParam_nonneg k Δ
  have hden : 0 < 1 + B * jacobiCn k (1 * Δ) ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hBp (sq_nonneg _))
  have hlhs : 0 < (1 : ℝ) * jacobiCn k (1 * Δ) * jacobiSn k (1 * Δ) /
      (1 + B * jacobiCn k (1 * Δ) ^ 2) := by
    rw [one_mul]; exact div_pos (mul_pos (by simpa using hcn) (by simpa using hsn)) hden
  have hdiff : jacobiDn k (1 * Δ + Δ) - jacobiDn k (1 * Δ - Δ) < 0 := by
    rw [one_mul, show Δ + Δ = legendreK k by dsimp [Δ]; ring, sub_self,
      jacobiDn_legendreK hk, jacobiDn_zero]
    have hlt : √(1 - k ^ 2) < 1 :=
      (sqrt_lt_sqrt (by norm_num [k]) (by norm_num [k])).trans_eq sqrt_one
    linarith
  have hrhs : 1 * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ) *
      (jacobiDn k (1 * Δ + Δ) - jacobiDn k (1 * Δ - Δ)) < 0 :=
    mul_neg_of_pos_of_neg (by dsimp [k]; positivity) hdiff
  linarith

/-- Counterexample to Eq. `(2.47)` (Periodic Solution XVII): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₁₁ = -55/4, g₂₁ = -6` fail `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XVII_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-55 / 4) 0 (-6) 4
        (fun x t ↦ Complex.exp (Complex.I * (-17 / 4 : ℂ) * (t : ℂ)) *
          ((1 * jacobiCn (1 / 2) (1 * x) * jacobiDn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-5 : ℂ) * (t : ℂ)) *
          ((1 * jacobiSn (1 / 2) (1 * x) * jacobiDn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-17 / 4 : ℂ) = ((-17 / 4 : ℝ) : ℂ) by norm_num,
    show (-5 : ℂ) = ((-5 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXVII_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -17 / 4) (ω₂ := -5) (g₁₁ := -16) (g₁₂ := 0) (g₂₁ := -24) (g₂₂ := 4)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [jacobiCn_zero, jacobiDn_zero, jacobiSn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.44)` (Periodic Solution XVIII): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₂₂ = -4` (missing the overall minus sign in `2[m + 4mB - 3(1-m)B²] B β²`) fails
`IsCoupledNonlocalNLS` at `(K(1/2)/2, 0)`. -/
theorem erratum_per_sol_XVIII_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-4) 0 (-6) (-4)
        (fun x t ↦ Complex.exp (Complex.I * (7 / 4 : ℂ) * (t : ℂ)) *
          ((1 * jacobiSn (1 / 2) (1 * x) / (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) *
          ((1 * jacobiSn (1 / 2) (1 * x) * jacobiDn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (7 / 4 : ℂ) = ((7 / 4 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXVIII_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := 7 / 4) (ω₂ := 1) (g₁₁ := -4) (g₁₂ := 0) (g₂₁ := -6) (g₂₂ := 4)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hd := cnls_eq2_standing_diff hbad hgood (legendreK (1 / 2) / 2)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hdn : 0 < jacobiDn (1 / 2) (legendreK (1 / 2) / 2) := jacobiDn_pos hk _
  simp only [one_mul, sub_self, zero_mul, jacobiSn_neg, jacobiDn_neg, jacobiCn_neg] at hd
  have hden : 0 < 1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 := by
    have := sq_nonneg (jacobiCn (1 / 2) (legendreK (1 / 2) / 2)); positivity
  have hne : jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2) ≠ 0 := by positivity
  have hpow : (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have hzero : (8 : ℝ) * (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
      jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 3 = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hzero with h8 | h3
  · norm_num at h8
  · exact hpow h3

/-- Counterexample to Eq. `(2.20)` (Periodic Solution XXI): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₁₁ = 15/8, g₁₂ = -8, g₂₁ = 8, g₂₂ = 0` fail `IsCoupledNonlocalNLS` at `(0, 0)`. -/
theorem erratum_per_sol_XXI_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (15 / 8) (-8) 8 0
        (fun x t ↦ Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) *
          ((1 * jacobiCn (1 / 2) (1 * x) / (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (-5 / 4 : ℂ) * (t : ℂ)) *
          ((1 * jacobiDn (1 / 2) (1 * x) / (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    show (-5 / 4 : ℂ) = ((-5 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXXI_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := 1) (ω₂ := -5 / 4) (g₁₁ := -4) (g₁₂ := 8) (g₂₁ := -8) (g₂₂ := 0)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood 0
  simp [jacobiCn_zero, jacobiDn_zero] at hd
  norm_num at hd

/-- Counterexample to Eq. `(2.26)` (Periodic Solution XXII): at `k = 1/2, B = 1, β = 1, A = D = 1`,
printed `g₁₁ = -3/4, g₁₂ = 8, g₂₁ = -17/4, g₂₂ = 5` fail `IsCoupledNonlocalNLS` at
`(K(1/2)/2, 0)`. -/
theorem erratum_per_sol_XXII_coupling_counterexample :
    ¬ IsCoupledNonlocalNLS (-3 / 4) 8 (-17 / 4) 5
        (fun x t ↦ Complex.exp (Complex.I * (-5 / 4 : ℂ) * (t : ℂ)) *
          ((1 * jacobiCn (1 / 2) (1 * x) * jacobiSn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ))
        (fun x t ↦ Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) *
          ((1 * jacobiSn (1 / 2) (1 * x) * jacobiDn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-5 / 4 : ℂ) = ((-5 / 4 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXXII_isCoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (A := 1) (D := 1)
    (ω₁ := -5 / 4) (ω₂ := 1) (g₁₁ := 0) (g₁₂ := -8) (g₂₁ := 2) (g₂₂ := -4)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd := cnls_eq1_standing_diff hbad hgood (legendreK (1 / 2) / 2)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn_sq : jacobiSn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 = 1 / (1 + √(3 / 4)) := by
    rw [Real.jacobiSn_legendreK_div_two_sq hk]; norm_num
  have hcn_sq : jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 = √(3 / 4) / (1 + √(3 / 4)) := by
    rw [Real.jacobiCn_legendreK_div_two_sq hk]; norm_num
  have hdn_sq : jacobiDn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 = √(3 / 4) := by
    rw [Real.jacobiDn_legendreK_div_two hk, sq_sqrt (by positivity)]; norm_num
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hcn : 0 < jacobiCn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  simp only [one_mul, sub_self, jacobiCn_neg, jacobiSn_neg, jacobiDn_neg] at hd
  have hden : 0 < 1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 := by
    have := sq_nonneg (jacobiCn (1 / 2) (legendreK (1 / 2) / 2)); positivity
  have hu : jacobiCn (1 / 2) (legendreK (1 / 2) / 2) * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2) ≠ 0 := by positivity
  have hfactor : ((3 / 4 : ℝ) * (jacobiCn (1 / 2) (legendreK (1 / 2) / 2) *
        jacobiSn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 2 -
      16 * (jacobiSn (1 / 2) (legendreK (1 / 2) / 2) *
        jacobiDn (1 / 2) (legendreK (1 / 2) / 2) /
        (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 2) = 0 := by
    rcases mul_eq_zero.mp hd with hq | hu0
    · linear_combination hq
    · exact absurd hu0 hu
  have hnum' : (3 / 4 : ℝ) * jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 *
      jacobiSn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 -
      16 * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 *
      jacobiDn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 = 0 := by
    field_simp [hden.ne'] at hfactor
    linear_combination hfactor / 4
  rw [hcn_sq, hsn_sq, hdn_sq] at hnum'
  have hr_pos : 0 < √(3 / 4 : ℝ) := sqrt_pos.mpr (by norm_num)
  have hsn_pos : 0 < (1 / (1 + √(3 / 4)) : ℝ) := by positivity
  have hdiff : (3 / 4 : ℝ) * (√(3 / 4) / (1 + √(3 / 4))) - 16 * √(3 / 4) = 0 := by
    apply mul_right_cancel₀ hsn_pos.ne'
    linear_combination hnum'
  have hcn_lt : √(3 / 4) / (1 + √(3 / 4)) < √(3 / 4) := div_lt_self hr_pos (by linarith)
  nlinarith

/-- Counterexample to Eq. `(2.27a)` (Periodic Solution XXII superposition): printed
`cn(β x - Δ) - cn(β x - Δ)` vanishes identically whereas `v` is nonzero at `x = K(1/2)/2`. -/
theorem erratum_per_sol_XXII_superposition_counterexample :
    let k : ℝ := 1 / 2
    let Δ : ℝ := legendreK k / 2
    let B : ℝ := jacobiShiftParam k Δ
    (1 : ℝ) * jacobiSn k (1 * Δ) * jacobiDn k (1 * Δ) / (1 + B * jacobiCn k (1 * Δ) ^ 2) ≠
      1 * jacobiDn k Δ / (2 * jacobiSn k Δ) *
        (jacobiCn k (1 * Δ - Δ) - jacobiCn k (1 * Δ - Δ)) := by
  intro k Δ B
  rw [sub_self, mul_zero]
  have hk : k ^ 2 < 1 := by norm_num [k]
  have hsn : 0 < jacobiSn k Δ := by dsimp [Δ]; rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hdn : 0 < jacobiDn k Δ := jacobiDn_pos hk Δ
  have hBp : 0 ≤ B := jacobiShiftParam_nonneg k Δ
  have hden : 0 < 1 + B * jacobiCn k (1 * Δ) ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hBp (sq_nonneg _))
  rw [one_mul, ne_eq, div_eq_zero_iff]
  rintro (h | h)
  · have : 0 < jacobiSn k (1 * Δ) * jacobiDn k (1 * Δ) := by
      rw [one_mul]; exact mul_pos hsn hdn
    linarith
  · linarith

/-! ### Appendix A Counterexamples (`(3.4)` through `(3.29)`) -/

/-- Counterexample to Eq. `(3.4)` (Appendix A, Solution I): at `g = 1, β = 1, A = B = 1,
k = 1/2`, printed `g A² = β²` fails `IsUncoupledNonlocalNLS 1` at `(0, 0)`. -/
theorem erratum_appA_sol_I_counterexample :
    let k : ℝ := 1 / 2
    let ω : ℝ := 2 - k ^ 2 + 6 * √(1 - k ^ 2)
    ¬ IsUncoupledNonlocalNLS 1 (fun x t ↦
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((1 * jacobiDn k (1 * x) + 1 * √(1 - k ^ 2) / jacobiDn k (1 * x) : ℝ) : ℂ)) := by
  intro k ω hbad
  have hgood := solutionI_isUncoupledNonlocalNLS (k := k) (β := 1) (g := 2) (A := 1) (B := 1)
    (s := 1) (ω := ω) (by norm_num [k]) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have hd := unls_g_diff_real hbad hgood 0
    (f := fun x ↦ 1 * jacobiDn k (1 * x) + 1 * √(1 - k ^ 2) / jacobiDn k (1 * x))
    (by simp) (by simp)
  simp only [one_mul, neg_zero, jacobiDn_zero, div_one] at hd
  have hpos : 0 < (1 : ℝ) + √(1 - k ^ 2) := by positivity
  rcases mul_eq_zero.mp hd with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h2
    · norm_num at h1
    · exact hpos.ne' (sq_eq_zero_iff.mp h2)
  · exact hpos.ne' h0

/-- Counterexample to Eq. `(3.5)` (Appendix A, Peregrine soliton): at `g = 1`, printed `1 / √(2g)`
fails `IsUncoupledNonlocalNLS 1` at `(0, 0)`. -/
theorem erratum_appA_peregrine_counterexample :
    ¬ IsUncoupledNonlocalNLS 1
        (fun x t : ℝ ↦
          ((1 / √2 : ℝ) : ℂ) *
            (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) /
              (1 + 2 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2)) *
            Complex.exp (Complex.I * (t : ℂ))) := by
  intro hbad
  rw [show (fun x t : ℝ ↦ ((1 / √2 : ℝ) : ℂ) *
      (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) /
        (1 + 2 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2)) * Complex.exp (Complex.I * (t : ℂ))) =
      fun x t : ℝ ↦ ((1 / √2 : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) /
          ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) by
    ext x t; push_cast; rfl] at hbad
  have hgood := solutionII_isUncoupledNonlocalNLS (g := 2) (by norm_num)
  have hd := unls_g_diff hbad hgood 0 0
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, mul_one, div_one, Complex.exp_zero, Complex.ofReal_one, neg_zero,
    Complex.star_def, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal] at hd
  have hre := congrArg Complex.re hd
  simp only [Complex.zero_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat, sq] at hre
  have hne : √2 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne] at hre
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample to Eq. `(3.6)` (Appendix A, Akhmediev–Eleonskii–Kulagin breather): at
`g = 1, a = 1, b = 1`, the printed formula fails `IsUncoupledNonlocalNLS 1` at `(0, 0)`. -/
theorem erratum_appA_akhmediev_counterexample :
    ¬ IsUncoupledNonlocalNLS 1
        (fun x t : ℝ ↦
          ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) *
            (((cosh t : ℂ) + Complex.I) /
              ((√2 * cosh t - cos x : ℝ) : ℂ))) := by
  intro hpde
  have h0 := hpde.pde 0 0
  have hden0 : ((√2 * cosh (0 : ℝ) - cos (0 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
    simp; linarith
  have ht : deriv (fun τ : ℝ ↦
      ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) *
        (((cosh τ : ℂ) + Complex.I) / ((√2 * cosh τ - cos 0 : ℝ) : ℂ))) 0 =
      ((1 / √2 : ℝ) : ℂ) * Complex.I * ((1 + Complex.I) / ((√2 - 1 : ℝ) : ℂ)) := by
    have he : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
        (Complex.exp (Complex.I * (0 : ℂ)) * (Complex.I * 1)) 0 :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).cexp
    have hch : HasDerivAt (fun τ : ℝ ↦ ((cosh τ : ℝ) : ℂ)) ((sinh 0 : ℝ) : ℂ) 0 :=
      (hasDerivAt_cosh 0).ofReal_comp
    have hnum : HasDerivAt (fun τ : ℝ ↦ (cosh τ : ℂ) + Complex.I) ((sinh 0 : ℝ) : ℂ) 0 := by
      simpa using hch.add_const Complex.I
    have hden : HasDerivAt (fun τ : ℝ ↦ ((√2 * cosh τ - cos 0 : ℝ) : ℂ))
        ((√2 * sinh 0 : ℝ) : ℂ) 0 :=
      ((hasDerivAt_cosh 0).const_mul √2 |>.sub_const (cos 0)).ofReal_comp
    have hq := (he.const_mul ((1 / √2 : ℝ) : ℂ)).mul (hnum.div hden hden0)
    convert hq.deriv using 1
    simp only [cosh_zero, sinh_zero, cos_zero, Complex.ofReal_zero, zero_mul, zero_div, sub_zero,
      mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_one, Complex.ofReal_sub,
      Pi.div_apply]
    ring
  have hxx : deriv (deriv (fun ξ : ℝ ↦
      ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
        (((cosh (0 : ℝ) : ℂ) + Complex.I) / ((√2 * cosh (0 : ℝ) - cos ξ : ℝ) : ℂ)))) 0 =
      ((1 / √2 : ℝ) : ℂ) * (1 + Complex.I) * ((-1 / (√2 - 1) ^ 2 : ℝ) : ℂ) := by
    have hlt : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
    have hd1_r : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ (√2 * cosh 0 - cos y)⁻¹)
        (-sin ξ / (√2 - cos ξ) ^ 2) ξ := fun ξ ↦ by
      have hpos : √2 * cosh 0 - cos ξ ≠ 0 := by
        have := cos_le_one ξ; simp; linarith
      convert ((hasDerivAt_cos ξ).const_sub (√2 * cosh 0)).inv hpos using 1
      simp [cosh_zero]
    have hd1 : deriv (fun ξ : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
        (((cosh (0 : ℝ) : ℂ) + Complex.I) / ((√2 * cosh (0 : ℝ) - cos ξ : ℝ) : ℂ))) =
        fun ξ : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * (1 + Complex.I) *
          ((-sin ξ / (√2 - cos ξ) ^ 2 : ℝ) : ℂ) := by
      ext ξ
      have hfn : (fun y : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
          (((cosh (0 : ℝ) : ℂ) + Complex.I) / ((√2 * cosh (0 : ℝ) - cos y : ℝ) : ℂ))) =
          fun y : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * (1 + Complex.I) *
            (((√2 * cosh 0 - cos y)⁻¹ : ℝ) : ℂ) := by
        ext y; simp [cosh_zero, Complex.ofReal_inv, div_eq_mul_inv]; ring
      rw [hfn]
      exact (((hd1_r ξ).ofReal_comp).const_mul (((1 / √2 : ℝ) : ℂ) * (1 + Complex.I))).deriv
    rw [hd1]
    have h0_r : √2 - cos 0 ≠ 0 := by simp; linarith
    have hd2_r : HasDerivAt (fun ξ : ℝ ↦ -sin ξ / (√2 - cos ξ) ^ 2)
        (-1 / (√2 - 1) ^ 2) 0 := by
      have hnum : HasDerivAt (fun ξ : ℝ ↦ -sin ξ) (-cos 0) 0 := (hasDerivAt_sin 0).neg
      have hden : HasDerivAt (fun ξ : ℝ ↦ (√2 - cos ξ) ^ 2)
          (2 * (√2 - cos 0) ^ 1 * (-(-sin 0))) 0 :=
        ((hasDerivAt_cos 0).const_sub √2).pow 2
      have hq := hnum.div hden (pow_ne_zero 2 h0_r)
      convert hq using 1
      have hne : √2 - 1 ≠ 0 := by linarith
      simp [cos_zero, sin_zero]; field_simp [hne]
    exact ((hd2_r.ofReal_comp).const_mul (((1 / √2 : ℝ) : ℂ) * (1 + Complex.I))).deriv
  rw [ht, hxx] at h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, cosh_zero, cos_zero,
    Complex.ofReal_one, neg_zero, Complex.star_def, map_mul, map_div₀, map_add, map_one,
    Complex.conj_I, Complex.conj_ofReal] at h0
  have hlt : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h1_c : ((√2 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hne_c : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_ne_zero'.mpr (by norm_num))
  push_cast at h0 h1_c
  field_simp [h1_c, hne_c] at h0
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq2 : (√2 : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]; norm_num
  have h1i : (1 + Complex.I) * (1 + -Complex.I) = 2 := by linear_combination -hI2
  rw [hI2, hsq2, h1i] at h0
  have hsimp : (2 : ℂ) * (1 + Complex.I) * ((√2 : ℂ) - 1) = 0 := by
    linear_combination h0 + 2 * (1 + Complex.I) * hsq2
  have hre := congrArg Complex.re hsimp
  simp only [Complex.zero_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at hre
  linarith

/-- Counterexample to Eq. `(3.7)` (Appendix A, Kuznetsov–Ma soliton): at `g = 1, a = 1, m = 1,
n = √2`, printed `a / √(2g)` fails `IsUncoupledNonlocalNLS 1` at `(0, 0)`. -/
theorem erratum_appA_kuznetsov_counterexample :
    ¬ IsUncoupledNonlocalNLS 1
        (fun x t : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) *
          (1 + 2 * (1 : ℂ) * (((cos (2 * √2 * t) : ℝ) : ℂ) +
              Complex.I * ((√2 * sin (2 * √2 * t) : ℝ) : ℂ)) /
            ((√2 * cosh (√2 * x) + cos (2 * √2 * t) : ℝ) : ℂ))) := by
  intro hbad
  have hgood := solutionIV_isUncoupledNonlocalNLS (g := 2) (a := 1) (m := 1) (n := √2)
    (by norm_num) (by norm_num) (sqrt_pos.mpr (by norm_num))
    (by rw [sq_sqrt (by norm_num)]; norm_num)
  have heq : (fun x t : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) *
        (1 + 2 * (1 : ℂ) * (((cos (2 * √2 * t) : ℝ) : ℂ) +
            Complex.I * ((√2 * sin (2 * √2 * t) : ℝ) : ℂ)) /
          ((√2 * cosh (√2 * x) + cos (2 * √2 * t) : ℝ) : ℂ))) =
      fun x t : ℝ ↦ ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((1 ^ 2 * t : ℝ) : ℂ)) *
        (1 + 2 * (1 : ℂ) * (((1 * cos (2 * 1 * √2 * 1 ^ 2 * t) : ℝ) : ℂ) +
            Complex.I * ((√2 * sin (2 * 1 * √2 * 1 ^ 2 * t) : ℝ) : ℂ)) /
          ((√2 * cosh (√2 * 1 * 1 * x) + cos (2 * 1 * √2 * 1 ^ 2 * t) : ℝ) : ℂ)) := by
    ext x t; simp [mul_assoc]
  rw [heq] at hbad
  have hd := unls_g_diff_real hbad hgood 0
    (f := fun x ↦ 1 / √2 * (1 + 2 * 1 / (√2 * cosh (√2 * 1 * 1 * x) + 1)))
    (by simp) (by simp)
  simp only [neg_zero, mul_zero, cosh_zero, mul_one] at hd
  have hpos : (0 : ℝ) < 1 / √2 * (1 + 2 / (√2 + 1)) := by positivity
  rcases mul_eq_zero.mp hd with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h2
    · norm_num at h1
    · exact hpos.ne' (sq_eq_zero_iff.mp h2)
  · exact hpos.ne' h0

/-- Counterexample to Eqs. `(3.9)`, `(3.11)`, and `(3.13)` (Appendix A, complex PT-invariant
Solutions V–X): at `g = 1, β = 1, A = B = 1/2, k = 1/2`, printed `A = β / (2g)` violates
`IsUncoupledNonlocalNLS 1` for Solutions V, VI, VII (and hence VIII, IX, X). -/
theorem erratum_appA_pt_coupling_counterexample :
    ¬ IsUncoupledNonlocalNLS 1 (fun x t : ℝ ↦
        Complex.exp (Complex.I * (-(2 * (1 / 2 : ℝ) ^ 2 - 1) / 2 : ℂ) * (t : ℂ)) *
          ((((1 / 2 : ℝ) * jacobiDn (1 / 2) (1 * x) : ℝ) : ℂ) +
            Complex.I * (((1 / 2 : ℝ) * (1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x) : ℝ) : ℂ))) ∧
      ¬ IsUncoupledNonlocalNLS 1 (fun x t : ℝ ↦
        Complex.exp (Complex.I * (-(2 - (1 / 2 : ℝ) ^ 2) / 2 : ℂ) * (t : ℂ)) *
          ((((1 / 2 : ℝ) * (1 / 2 : ℝ) * jacobiCn (1 / 2) (1 * x) : ℝ) : ℂ) +
            Complex.I * (((1 / 2 : ℝ) * (1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x) : ℝ) : ℂ))) ∧
      ¬ IsUncoupledNonlocalNLS 1 (fun x t : ℝ ↦
        Complex.exp (Complex.I * (-1 / 2 : ℂ) * (t : ℂ)) *
          ((((1 / 2 : ℝ) * (cosh (1 * x))⁻¹ : ℝ) : ℂ) +
            Complex.I * (((1 / 2 : ℝ) * tanh (1 * x) : ℝ) : ℂ))) := by
  refine ⟨fun hbad ↦ ?_, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · rw [show (-(2 * ((1 / 2 : ℝ) : ℂ) ^ 2 - 1) / 2 : ℂ) =
        ((-(2 * (1 / 2 : ℝ) ^ 2 - 1) / 2 : ℝ) : ℂ) by push_cast; rfl] at hbad
    have hgood := solutionV_isUncoupledNonlocalNLS (k := 1 / 2) (β := 1) (g := 2) (A := 1 / 2)
      (B := 1 / 2) (s := 1) (ω := -(2 * (1 / 2 : ℝ) ^ 2 - 1) / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hd := unls_g_diff hbad hgood 0 0
    simp [jacobiDn_zero, jacobiSn_zero] at hd
    norm_num at hd
  · rw [show (-(2 - ((1 / 2 : ℝ) : ℂ) ^ 2) / 2 : ℂ) =
        ((-(2 - (1 / 2 : ℝ) ^ 2) / 2 : ℝ) : ℂ) by push_cast; rfl] at hbad
    have hgood := solutionVI_isUncoupledNonlocalNLS (k := 1 / 2) (β := 1) (g := 2) (A := 1 / 2)
      (B := 1 / 2) (s := 1) (ω := -(2 - (1 / 2 : ℝ) ^ 2) / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hd := unls_g_diff hbad hgood 0 0
    simp [jacobiCn_zero, jacobiSn_zero] at hd
    norm_num at hd
  · rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num] at hbad
    have hgood := solutionVII_isUncoupledNonlocalNLS (β := 1) (g := 2) (A := 1 / 2) (B := 1 / 2)
      (s := 1) (ω := -1 / 2) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hd := unls_g_diff hbad hgood 0 0
    simp at hd
    norm_num at hd

/-- Counterexample to Eq. `(3.18)` (Appendix A, Solution XI): at `k = 1/2, B = 1, β = 1, g = -1,
A = 2 √2, ω = -17/4`, printed `|g| A² = 4 √m β² / (1 - √m)²` fails at `(0, 0)`. -/
theorem erratum_appA_sol_XI_coupling_counterexample :
    ¬ IsUncoupledNonlocalNLS (-1) (fun x t : ℝ ↦
        Complex.exp (Complex.I * (-17 / 4 : ℂ) * (t : ℂ)) *
          ((2 * √2 * jacobiDn (1 / 2) (1 * x) * jacobiCn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (-17 / 4 : ℂ) = ((-17 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hA2 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  have hgood := solutionXI_isUncoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (g := -2)
    (A := 2 * √2) (ω := -17 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [hA2])
  have hd := unls_g_diff_real hbad hgood 0
    (f := fun x ↦ 2 * √2 * jacobiDn (1 / 2) (1 * x) * jacobiCn (1 / 2) (1 * x) /
      (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2))
    (by simp) (by simp)
  simp only [mul_zero, neg_zero, jacobiDn_zero, jacobiCn_zero, one_pow, mul_one] at hd
  have hpos : (0 : ℝ) < 2 * √2 / (1 + 1) := by positivity
  have hcub : (2 * √2 / (1 + 1)) ^ 3 = 0 := by linear_combination hd
  exact (pow_ne_zero 3 hpos.ne') hcub

/-- Counterexample to Eq. `(3.22)` (Appendix A, Solution XII): at `k = 1/2, B = 1, β = 1, g = -1,
A = √2, ω = 7/4`, printed `|g| A² = 4 √m β²` fails at `(K(1/2)/2, 0)`. -/
theorem erratum_appA_sol_XII_coupling_counterexample :
    ¬ IsUncoupledNonlocalNLS (-1) (fun x t : ℝ ↦
        Complex.exp (Complex.I * (7 / 4 : ℂ) * (t : ℂ)) *
          ((√2 * jacobiSn (1 / 2) (1 * x) /
            (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2) : ℝ) : ℂ)) := by
  intro hbad
  rw [show (7 / 4 : ℂ) = ((7 / 4 : ℝ) : ℂ) by norm_num] at hbad
  have hgood := solutionXII_isUncoupledNonlocalNLS (k := 1 / 2) (B := 1) (β := 1) (g := -2)
    (A := √2) (ω := 7 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hd := unls_g_diff_real hbad hgood (legendreK (1 / 2) / 2)
    (f := fun x ↦ √2 * jacobiSn (1 / 2) (1 * x) / (1 + 1 * jacobiCn (1 / 2) (1 * x) ^ 2))
    (by simp) (by simp)
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn : 0 < jacobiSn (1 / 2) (legendreK (1 / 2) / 2) := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  simp only [mul_neg, jacobiSn_neg, jacobiCn_neg, one_mul] at hd
  have hden : 0 < 1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2 := by
    have := sq_nonneg (jacobiCn (1 / 2) (legendreK (1 / 2) / 2)); positivity
  have hval : 0 < √2 * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2) := by positivity
  have hcub : (√2 * jacobiSn (1 / 2) (legendreK (1 / 2) / 2) /
      (1 + jacobiCn (1 / 2) (legendreK (1 / 2) / 2) ^ 2)) ^ 3 = 0 := by linear_combination -hd
  exact (pow_ne_zero 3 hval.ne') hcub

/-- Counterexample to Eqs. `(3.19)` and `(3.23)` (Appendix A, Solutions XI–XII superpositions):
evaluating the genuine complex Jacobi sine `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2`
and `B = k / (1 - k)`, the printed prefactors `√(m / (2 |g|)) β` in `(3.19)` (tested at `x = 0`)
and `i √(m / |g|) β` in `(3.23)` (tested at `β x = K(k)`) disagree in square with the exact PDE
profiles under `(3.18)` and `(3.22)`; moreover no real shift `Δ₀` satisfies
`jacobiShiftParam k Δ₀ = k / (1 - k)` when `0 < k < 1`. -/
theorem erratum_appA_sol_XI_XII_superposition_counterexample
    {k A₁ A₂ β g : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hβ : β ≠ 0)
    (hA₁ : |g| * A₁ ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2)
    (hA₂ : |g| * A₂ ^ 2 = 8 * k * β ^ 2) :
    let B : ℝ := k / (1 - k)
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    (((A₁ * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2) : ℝ) : ℂ) ^ 2 ≠
        (((√(k ^ 2 / (2 * |g|)) * β : ℝ) : ℂ) *
          (JacobiElliptic.complexSn k ((0 : ℂ) + Δ) -
            JacobiElliptic.complexSn k ((0 : ℂ) - Δ))) ^ 2) ∧
      (((A₂ * jacobiSn k (legendreK k) /
            (1 + B * jacobiCn k (legendreK k) ^ 2) : ℝ) : ℂ) ^ 2 ≠
          (Complex.I * ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
            (JacobiElliptic.complexSn k ((legendreK k : ℂ) + Δ) +
              JacobiElliptic.complexSn k ((legendreK k : ℂ) - Δ))) ^ 2) ∧
      (∀ Δ₀ : ℝ, jacobiShiftParam k Δ₀ ≠ k / (1 - k)) := by
  intro B Δ
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hg_abs : 0 < |g| := abs_pos.mpr hg.ne
  have hpos : 0 < k * β ^ 2 / |g| :=
    div_pos (mul_pos hk0 (sq_pos_iff.mpr hβ)) hg_abs
  have hsk2 : √k ^ 2 = k := sq_sqrt hk0.le
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun Δ₀ hΔ ↦ ?_⟩
  · have hdiff := complexSn_add_sub_sub_quarterHalfShift hk0 hk1 0
    have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    rw [h0] at hdiff
    rw [hdiff] at heq
    have hlhs : ((A₁ * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2) : ℝ) : ℂ) ^ 2 =
        ((8 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      have hreal : (A₁ * jacobiDn k 0 * jacobiCn k 0 / (1 + B * jacobiCn k 0 ^ 2)) ^ 2 =
          8 * k * β ^ 2 / |g| := by
        simp only [B, jacobiDn_zero, jacobiCn_zero, mul_one, one_pow]
        have hden : 1 + k / (1 - k) = 1 / (1 - k) := by field_simp [h1k.ne']; ring
        rw [hden]
        calc
          (A₁ / (1 / (1 - k))) ^ 2 = (|g| * A₁ ^ 2) * ((1 - k) ^ 2 / |g|) := by
              field_simp [h1k.ne', hg_abs.ne']
          _ = 8 * k * β ^ 2 / |g| := by rw [hA₁]; field_simp [h1k.ne', hg_abs.ne']
      exact_mod_cast hreal
    have hrhs :
        ((((√(k ^ 2 / (2 * |g|)) * β : ℝ) : ℂ) *
          ((2 / (√k * (1 - k)) * (jacobiDn k 0 * jacobiCn k 0 /
            (1 + k / (1 - k) * jacobiCn k 0 ^ 2)) : ℝ) : ℂ))) ^ 2 =
          ((2 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      have hs1 : (√(k ^ 2 / (2 * |g|)) * β) ^ 2 = k ^ 2 / (2 * |g|) * β ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
      have hs2 : (2 / (√k * (1 - k)) * (jacobiDn k 0 * jacobiCn k 0 /
          (1 + k / (1 - k) * jacobiCn k 0 ^ 2))) ^ 2 = 4 / k := by
        simp only [jacobiDn_zero, jacobiCn_zero, mul_one, one_pow]
        have hden : 1 + k / (1 - k) = 1 / (1 - k) := by field_simp [h1k.ne']; ring
        rw [hden, mul_pow, div_pow, mul_pow, hsk2]
        field_simp [hk0.ne', h1k.ne']; ring
      exact_mod_cast (by rw [mul_pow, hs1, hs2]; field_simp [hk0.ne', hg_abs.ne']; ring :
        ((√(k ^ 2 / (2 * |g|)) * β) * (2 / (√k * (1 - k)) *
          (jacobiDn k 0 * jacobiCn k 0 / (1 + k / (1 - k) * jacobiCn k 0 ^ 2)))) ^ 2 =
          2 * k * β ^ 2 / |g|)
    have hre := Complex.ofReal_inj.mp (hlhs.symm.trans (heq.trans hrhs))
    have hre' : 8 * (k * β ^ 2 / |g|) = 2 * (k * β ^ 2 / |g|) := by linear_combination hre
    linarith
  · have hsum := complexSn_add_add_sub_quarterHalfShift hk0 hk1 (legendreK k)
    rw [hsum] at heq
    have hlhs : ((A₂ * jacobiSn k (legendreK k) /
          (1 + B * jacobiCn k (legendreK k) ^ 2) : ℝ) : ℂ) ^ 2 =
        ((8 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      have hreal : (A₂ * jacobiSn k (legendreK k) /
            (1 + B * jacobiCn k (legendreK k) ^ 2)) ^ 2 = 8 * k * β ^ 2 / |g| := by
        rw [jacobiSn_legendreK hk_sq, jacobiCn_legendreK hk_sq]
        field_simp [hg_abs.ne']
        nlinarith [hA₂]
      exact_mod_cast hreal
    have hrhs :
        (Complex.I * ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
          (-Complex.I * ((2 / √k * (jacobiSn k (legendreK k) /
            (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2)) : ℝ) : ℂ))) ^ 2 =
          ((4 * k * β ^ 2 / |g| : ℝ) : ℂ) := by
      have hid : Complex.I * ((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
          (-Complex.I * ((2 / √k * (jacobiSn k (legendreK k) /
            (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2)) : ℝ) : ℂ)) =
          (((√(k ^ 2 / |g|) * β) * (2 / √k * (jacobiSn k (legendreK k) /
            (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2))) : ℝ) : ℂ) := by
        calc
          _ = -(Complex.I * Complex.I) * (((√(k ^ 2 / |g|) * β : ℝ) : ℂ) *
              ((2 / √k * (jacobiSn k (legendreK k) /
                (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2)) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
      rw [hid]
      have hs1 : (√(k ^ 2 / |g|) * β) ^ 2 = k ^ 2 / |g| * β ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
      have hs2 : (2 / √k * (jacobiSn k (legendreK k) /
          (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2))) ^ 2 = 4 / k := by
        rw [jacobiSn_legendreK hk_sq, jacobiCn_legendreK hk_sq]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          div_one, mul_one]
        rw [div_pow, hsk2]; norm_num
      exact_mod_cast (by rw [mul_pow, hs1, hs2]; field_simp [hk0.ne', hg_abs.ne'] :
        ((√(k ^ 2 / |g|) * β) * (2 / √k * (jacobiSn k (legendreK k) /
          (1 + k / (1 - k) * jacobiCn k (legendreK k) ^ 2)))) ^ 2 = 4 * k * β ^ 2 / |g|)
    have hre := Complex.ofReal_inj.mp (hlhs.symm.trans (heq.trans hrhs))
    have hre' : 8 * (k * β ^ 2 / |g|) = 4 * (k * β ^ 2 / |g|) := by linear_combination hre
    linarith
  · rw [jacobiShiftParam_def] at hΔ
    have hsn_le : jacobiSn k Δ₀ ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k Δ₀, sq_nonneg (jacobiCn k Δ₀)]
    have hdn_sq : jacobiDn k Δ₀ ^ 2 = 1 - k ^ 2 * jacobiSn k Δ₀ ^ 2 := jacobiDn_sq hk_sq.le Δ₀
    have hdn_pos : 0 < jacobiDn k Δ₀ ^ 2 := by rw [hdn_sq]; nlinarith [sq_nonneg (jacobiSn k Δ₀)]
    rw [div_eq_div_iff hdn_pos.ne' h1k.ne', hdn_sq] at hΔ
    nlinarith [sq_nonneg (jacobiSn k Δ₀)]

/-- Counterexample to Eqs. `(3.25)` and `(3.26)` (Appendix A, Solution XIII): at `k = √3/2`,
printed `(3.25)` (`A² = 2 (1 - √(1 - m))² β² / √(1 - m)` at `g = -2, A = 1, β = 1`) fails
`IsUncoupledNonlocalNLS (-2)`, and printed `(3.26)` (`√(1/(2|g|))`) fails at `g = -1, A = 2,
x = K(√3/2)/2`. -/
theorem erratum_appA_sol_XIII_counterexample :
    let k : ℝ := √3 / 2
    let B : ℝ := (1 - √(1 - k ^ 2)) / √(1 - k ^ 2)
    let ω : ℝ := (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * 1 ^ 2
    ¬ IsUncoupledNonlocalNLS (-2) (fun x t : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((1 * jacobiSn k (1 * x) * jacobiCn k (1 * x) /
            (1 + B * jacobiCn k (1 * x) ^ 2) : ℝ) : ℂ)) ∧
      (2 : ℝ) * jacobiSn k (1 * (legendreK k / 2)) * jacobiCn k (1 * (legendreK k / 2)) /
          (1 + B * jacobiCn k (1 * (legendreK k / 2)) ^ 2) ≠
        1 * √(1 / (2 * |(-1 : ℝ)|)) *
          (jacobiDn k (1 * (legendreK k / 2) - legendreK k / 2) -
            jacobiDn k (1 * (legendreK k / 2) + legendreK k / 2)) := by
  intro k B ω
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hk0 : 0 < k ^ 2 := by linarith
  have hk1 : k ^ 2 < 1 := by linarith
  have hr : √(1 - k ^ 2) = 1 / 2 := by
    rw [hk2, show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hB : B = 1 := by dsimp [B]; rw [hr]; norm_num
  refine ⟨fun hbad ↦ ?_, ?_⟩
  · have hgood := solutionXIII_isUncoupledNonlocalNLS (k := k) (B := B) (β := 1) (g := -4)
      (A := 1) (ω := ω) hk0 hk1 (by norm_num) rfl rfl (by rw [hr]; norm_num)
    have hd := unls_g_diff_real hbad hgood (legendreK k / 2)
      (f := fun x ↦ 1 * jacobiSn k (1 * x) * jacobiCn k (1 * x) /
        (1 + B * jacobiCn k (1 * x) ^ 2))
      (by simp) (by simp)
    have hsn : 0 < jacobiSn k (legendreK k / 2) := by
      rw [Real.jacobiSn_legendreK_div_two hk1]; positivity
    have hcn : 0 < jacobiCn k (legendreK k / 2) := by
      rw [Real.jacobiCn_legendreK_div_two hk1, hk2]; norm_num; positivity
    simp only [mul_neg, jacobiSn_neg, jacobiCn_neg, one_mul] at hd
    have hden : 0 < 1 + B * jacobiCn k (legendreK k / 2) ^ 2 := by
      rw [hB]; have := sq_nonneg (jacobiCn k (legendreK k / 2)); positivity
    have hval : 0 < jacobiSn k (legendreK k / 2) * jacobiCn k (legendreK k / 2) /
        (1 + B * jacobiCn k (legendreK k / 2) ^ 2) := by positivity
    have hcub : (jacobiSn k (legendreK k / 2) * jacobiCn k (legendreK k / 2) /
        (1 + B * jacobiCn k (legendreK k / 2) ^ 2)) ^ 3 = 0 := by linear_combination -hd / 2
    exact (pow_ne_zero 3 hval.ne') hcub
  · have hsup := appendixASolutionXIII_superposition (k := k) (B := B) (β := 1) (g := -1) (A := 2)
      (ω := ω) hk0 hk1 (by norm_num) (by norm_num) (by norm_num) rfl (by rw [hr]; norm_num)
      (legendreK k / 2) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hsup
    have hreal := congrArg Complex.re hsup
    simp only [Complex.ofReal_re] at hreal
    simp only [one_mul]
    rw [hreal]
    have hdn_diff : jacobiDn k (legendreK k / 2 - legendreK k / 2) -
        jacobiDn k (legendreK k / 2 + legendreK k / 2) = 1 / 2 := by
      rw [sub_self, jacobiDn_zero, add_halves, jacobiDn_legendreK hk1, hr]; norm_num
    rw [hdn_diff]
    norm_num
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [sq_sqrt (by norm_num), inv_pow, sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample to Eqs. `(3.28)` and `(3.29)` (Appendix A, Solution XIV): at `k = √3/2`,
printed `(3.28)` (`A² = 4 β² / √(1 - m)` at `g = 1, A = 2 √2, β = 1`) fails
`IsUncoupledNonlocalNLS 1` at `(0, 0)`, and printed `(3.29)` (`β / √g`) fails at `g = 1, A = 4,
x = 0`. -/
theorem erratum_appA_sol_XIV_counterexample :
    let k : ℝ := √3 / 2
    let B : ℝ := (1 - √(1 - k ^ 2)) / √(1 - k ^ 2)
    let ω : ℝ := (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * 1 ^ 2
    ¬ IsUncoupledNonlocalNLS 1 (fun x t : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((2 * √2 * jacobiDn k (1 * x) / (1 + B * jacobiCn k (1 * x) ^ 2) : ℝ) : ℂ)) ∧
      (4 : ℝ) * jacobiDn k (1 * 0) / (1 + B * jacobiCn k (1 * 0) ^ 2) ≠
        (1 / √1) * (jacobiDn k (1 * 0 + legendreK k / 2) +
          jacobiDn k (1 * 0 - legendreK k / 2)) := by
  intro k B ω
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hk0 : 0 < k ^ 2 := by linarith
  have hk1 : k ^ 2 < 1 := by linarith
  have hr : √(1 - k ^ 2) = 1 / 2 := by
    rw [hk2, show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hB : B = 1 := by dsimp [B]; rw [hr]; norm_num
  refine ⟨fun hbad ↦ ?_, ?_⟩
  · have hA2 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
    have hgood := solutionXIV_isUncoupledNonlocalNLS (k := k) (B := B) (β := 1) (g := 2)
      (A := 2 * √2) (ω := ω) hk0 hk1 rfl rfl (by rw [hr, hA2]; norm_num)
    have hd := unls_g_diff_real hbad hgood 0
      (f := fun x ↦ 2 * √2 * jacobiDn k (1 * x) / (1 + B * jacobiCn k (1 * x) ^ 2))
      (by simp) (by simp)
    simp only [one_mul, neg_zero, jacobiDn_zero, jacobiCn_zero, one_pow, mul_one,
      hB] at hd
    have hpos : (0 : ℝ) < 2 * √2 / (1 + 1) := by positivity
    rcases mul_eq_zero.mp hd with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · norm_num at h1
      · exact hpos.ne' (sq_eq_zero_iff.mp h2)
    · exact hpos.ne' h0
  · have hsup := appendixASolutionXIV_superposition (k := k) (B := B) (β := 1) (g := 1) (A := 4)
      (ω := ω) hk1 one_pos (by norm_num) (by norm_num) rfl (by rw [hr]; norm_num) 0 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hsup
    have hreal := congrArg Complex.re hsup
    simp only [Complex.ofReal_re] at hreal
    simp only [one_mul]
    rw [hreal]
    have hdn_sum : jacobiDn k (0 + legendreK k / 2) +
        jacobiDn k (0 - legendreK k / 2) = 2 * √(1 / 2 : ℝ) := by
      rw [zero_add, zero_sub, jacobiDn_neg, Real.jacobiDn_legendreK_div_two hk1, hr]
      ring
    rw [hdn_sum]
    norm_num

end Papers.arxiv_2209_06976
