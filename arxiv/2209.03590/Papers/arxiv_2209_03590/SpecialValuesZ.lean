/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Karlsson, Massimiliano Pallich,
   "Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
   $\mathbb{Z}/n\mathbb{Z}$", arXiv:2209.03590, https://arxiv.org/abs/2209.03590. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2209_03590.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Special Values of $\zeta_{\mathbb{Z}}(s)$ and $\zeta_{\mathbb{Z}}'(s)$

Special values of the spectral zeta function $\zeta_{\mathbb{Z}}(s)$ and its first derivative
$\zeta_{\mathbb{Z}}'(s)$ at integers and half-integers, following Karlsson and Pallich,
*Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
$\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`), Section 3.

## Main declarations

* `Papers.arxiv_2209_03590.zetaZ_zero`, `zetaZ_neg_nat`, `zetaZ_neg_nat_add_half`,
  `zetaZ_pos_nat`, `zetaZ_eq_zero_iff`: special values of $\zeta_{\mathbb{Z}}$ at $0$, $-n$,
  $-n + 1/2$, and $n \ge 1$, and exact characterization of its zeros away from half-integer poles.
* `Papers.arxiv_2209_03590.hasDerivAt_zetaZ`, `deriv_zetaZ_eq`: general derivative formula
  for $\zeta_{\mathbb{Z}}(s)$ in terms of `Complex.polygamma 0`.
* `Papers.arxiv_2209_03590.polygamma_zero_one_half`, `polygamma_zero_one`,
  `polygamma_zero_nat_add_half`, `polygamma_zero_nat`: digamma values at positive integers and
  half-integers.
* `Papers.arxiv_2209_03590.deriv_zetaZ_zero`, `deriv_zetaZ_neg_half`, `deriv_zetaZ_neg_nat`,
  `deriv_zetaZ_neg_nat_add_half`: special values of $\zeta_{\mathbb{Z}}'$ at $0$, $-1/2$, $-n$,
  and $-n + 1/2$.
* `Papers.arxiv_2209_03590.hasDerivAt_zetaZ_pos_nat`, `deriv_zetaZ_pos_nat`: derivative
  $\zeta_{\mathbb{Z}}'(n) = \frac{1}{n} \binom{2n}{n}^{-1}$ for positive integers $n \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.03590`), Section 3:
* Line 273: `zetaZ_zero`, `zetaZ_neg_nat`, `zetaZ_neg_nat_add_half`.
* Line 275: `zetaZ_pos_nat`, `zetaZ_eq_zero_iff`.
* Line 278: `hasDerivAt_zetaZ`, `deriv_zetaZ_eq`.
* Lines 279–281 (Proposition 3): `deriv_zetaZ_zero`, `deriv_zetaZ_neg_half`,
  `deriv_zetaZ_neg_nat`, `deriv_zetaZ_neg_nat_add_half`.
* Line 284:
  `polygamma_zero_one_half`, `polygamma_zero_one`, `polygamma_zero_nat_add_half`,
  `polygamma_zero_nat`.
* Lines 293–295 (Proposition 4): `hasDerivAt_zetaZ_pos_nat`, `deriv_zetaZ_pos_nat`.

All proofs use only standard Lean axioms.

## Formalization Notes

In `main.tex` (`arXiv:2209.03590`), Section 3, line 273, the intermediate step for
$\zeta_{\mathbb{Z}}(-n + 1/2)$ prints
$4^n \pi^{-1/2} \Gamma(n)/\Gamma(1/2 + n)$ instead of
$4^{n - 1/2} \pi^{-1/2} \Gamma(n)/\Gamma(1/2 + n)$; the resulting final formula
$\frac{4^{2n}}{2\pi n} \binom{2n}{n}^{-1}$ is unaffected and holds as stated.
-/

public section

open scoped Real BigOperators Topology
open Complex Filter Set

namespace Papers.arxiv_2209_03590

/-! ### Special Values of $\zeta_{\mathbb{Z}}(s)$ -/

/-- Value of the spectral zeta function of $\mathbb{Z}$ at a nonpositive integer:
$\zeta_{\mathbb{Z}}(-n) = \binom{2n}{n}$ for all $n \in \mathbb{N}$. -/
theorem zetaZ_neg_nat (n : ℕ) :
    zetaZ (-(n : ℂ)) = (((2 * n).choose n : ℕ) : ℂ) := by
  rw [zetaZ_eq_Gamma_div_Gamma_sq]
  have h1 : (1 : ℂ) - 2 * -(n : ℂ) = ((2 * n : ℕ) : ℂ) + 1 := by push_cast; ring
  have h2 : (1 : ℂ) - -(n : ℂ) = (n : ℂ) + 1 := by ring
  rw [h1, h2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
  have hchoose : ((2 * n).choose n : ℕ) * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using h
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff (pow_ne_zero 2 hfac_ne)]
  have hchooseC :
      (((2 * n).choose n : ℕ) : ℂ) * (n.factorial : ℂ) * (n.factorial : ℂ) =
        ((2 * n).factorial : ℂ) := by
    exact_mod_cast hchoose
  linear_combination -hchooseC

/-- Value of the spectral zeta function of $\mathbb{Z}$ at $s = 0$: $\zeta_{\mathbb{Z}}(0) = 1$. -/
theorem zetaZ_zero : zetaZ 0 = 1 := by
  have h := zetaZ_neg_nat 0
  simpa using h

/-- Value of the spectral zeta function of $\mathbb{Z}$ at a negative half-integer $-n + 1/2$
for $n \ge 1$:
$$\zeta_{\mathbb{Z}}\!\left(-n + \frac{1}{2}\right)
  = \frac{4^{2n}}{2 \pi n} \binom{2n}{n}^{-1}.$$ -/
theorem zetaZ_neg_nat_add_half {n : ℕ} (hn : 1 ≤ n) :
    zetaZ (-(n : ℂ) + 1 / 2) =
      (4 : ℂ) ^ (2 * n) / (2 * (Real.pi : ℂ) * (n : ℂ)) * (((2 * n).choose n : ℂ))⁻¹ := by
  have harg : -(n : ℂ) + 1 / 2 = (((-(n : ℝ) + 1 / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, zetaZ_ofReal]
  have hreal :
      (4 : ℝ) ^ (-(-(n : ℝ) + 1 / 2)) * Real.pi ^ (-(1 / 2 : ℝ)) *
          Real.Gamma (1 / 2 - (-(n : ℝ) + 1 / 2)) *
          (Real.Gamma (1 - (-(n : ℝ) + 1 / 2)))⁻¹ =
        (4 : ℝ) ^ (2 * n) / (2 * Real.pi * (n : ℝ)) * (((2 * n).choose n : ℝ))⁻¹ := by
    have h4pow : (4 : ℝ) ^ (-(-(n : ℝ) + 1 / 2)) = (4 : ℝ) ^ n / 2 := by
      have hexp : -(-(n : ℝ) + 1 / 2) = (n : ℝ) - 1 / 2 := by ring
      rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
      have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4half]
    have hpi : Real.pi ^ (-(1 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt Real.pi_pos), ← Real.sqrt_eq_rpow]
    have hg1 : Real.Gamma (1 / 2 - (-(n : ℝ) + 1 / 2)) = ((n - 1).factorial : ℝ) := by
      have ha : (1 / 2 : ℝ) - (-(n : ℝ) + 1 / 2) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
        linarith
      rw [ha, Real.Gamma_nat_eq_factorial]
    have hg2 : Real.Gamma (1 - (-(n : ℝ) + 1 / 2)) =
        ((2 * n).factorial : ℝ) * Real.sqrt Real.pi / ((4 : ℝ) ^ n * (n.factorial : ℝ)) := by
      have ha : (1 : ℝ) - (-(n : ℝ) + 1 / 2) = (n : ℝ) + 1 / 2 := by ring
      rw [ha, Real.Gamma_nat_add_half_eq_factorial]
    have hchoose : (((2 * n).choose n : ℕ) : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have h' : ((2 * n).choose n : ℕ) * n.factorial * n.factorial = (2 * n).factorial := by
        simpa [show 2 * n - n = n by omega] using h
      exact_mod_cast h'
    have hfac_n : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      have h : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
      exact_mod_cast h
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi :=
      Real.sq_sqrt (le_of_lt Real.pi_pos)
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq0 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2nf0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch0 : (((2 * n).choose n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have h4n0 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hnf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [h4pow, hpi, hg1, hg2, pow_mul']
    field_simp [hpi0, hsq0, hn0, h2nf0, hch0, h4n0, hnf0]
    calc
      ((n - 1).factorial : ℝ) * (n.factorial : ℝ) * Real.pi * (n : ℝ) *
          (((2 * n).choose n : ℕ) : ℝ)
          = Real.pi * ((((2 * n).choose n : ℕ) : ℝ) *
              ((n : ℝ) * ((n - 1).factorial : ℝ)) * (n.factorial : ℝ)) := by ring
      _ = Real.pi * ((2 * n).factorial : ℝ) := by rw [hfac_n, hchoose]
      _ = Real.sqrt Real.pi ^ 2 * ((2 * n).factorial : ℝ) := by rw [hsqpi]
  rw [hreal]
  push_cast
  rfl

/-- Witness at $n = 1$ for the intermediate typographical factor $4^n$ vs $4^{n - 1/2}$ in
`main.tex:273`: $\zeta_{\mathbb{Z}}(-1/2) = 4 / \pi \neq 8 / \pi = 4^1 \pi^{-1/2} \Gamma(1) /
\Gamma(3/2)$. -/
theorem zetaZ_neg_half_intermediate_factor_ne :
    zetaZ (-(1 : ℕ) + 1 / 2 : ℂ) ≠
      (4 : ℂ) ^ (1 : ℕ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma 1 /
        Complex.Gamma (3 / 2 : ℂ) := by
  have hlhs : zetaZ (-(1 : ℕ) + 1 / 2 : ℂ) = 4 / (Real.pi : ℂ) := by
    have h := zetaZ_neg_nat_add_half (n := 1) le_rfl
    have harg : (-(1 : ℕ) + 1 / 2 : ℂ) = -((1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
    rw [harg, h]
    norm_num [Nat.choose]
    ring
  have hrhs : (4 : ℂ) ^ (1 : ℕ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma 1 /
      Complex.Gamma (3 / 2 : ℂ) = 8 / (Real.pi : ℂ) := by
    have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
      have h1 := Complex.ofReal_cpow (le_of_lt Real.pi_pos) (-(1 / 2 : ℝ))
      rw [Real.rpow_neg (le_of_lt Real.pi_pos), ← Real.sqrt_eq_rpow] at h1
      simpa using h1.symm
    have hg32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by ring,
        Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num),
        Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
      norm_num
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (le_of_lt Real.pi_pos)
    have hsq0 : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hpi, hg32, Complex.Gamma_one]
    field_simp [hsq0, hpi0]
    rw [hsq]
    ring
  rw [hlhs, hrhs]
  intro heq
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h48 : (4 : ℂ) = 8 := by
    have := congrArg (· * (Real.pi : ℂ)) heq
    simp [div_mul_cancel₀ _ hpi0] at this
  norm_num at h48

/-- Trivial zeros of $\zeta_{\mathbb{Z}}$ at positive integers:
$\zeta_{\mathbb{Z}}(n) = 0$ for every integer $n \ge 1$. -/
theorem zetaZ_pos_nat {n : ℕ} (hn : 1 ≤ n) : zetaZ (n : ℂ) = 0 := by
  rw [zetaZ_def]
  have h1 : (1 : ℂ) - (n : ℂ) = -((n - 1 : ℕ) : ℂ) := by
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by simpa using Nat.cast_sub (R := ℂ) hn
    linear_combination hsub
  rw [h1, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]

/-- Away from the positive half-integer poles (`1 / 2 - s ∉ -ℕ`), the zeros of $\zeta_{\mathbb{Z}}$
are precisely the positive integers. -/
theorem zetaZ_eq_zero_iff {s : ℂ} (hs : ∀ m : ℕ, 1 / 2 - s ≠ -(m : ℂ)) :
    zetaZ s = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ s = (n : ℂ) := by
  constructor
  · intro hz
    rw [zetaZ_def] at hz
    have h4 : (4 : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
      exact Complex.exp_ne_zero _
    have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    have hg1 : Complex.Gamma (1 / 2 - s) ≠ 0 := Complex.Gamma_ne_zero hs
    have hleft : (4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma (1 / 2 - s) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hpi) hg1
    have hinv0 : (Complex.Gamma (1 - s))⁻¹ = 0 := (mul_eq_zero.mp hz).resolve_left hleft
    have hg2 : Complex.Gamma (1 - s) = 0 := inv_eq_zero.mp hinv0
    by_contra hnot
    refine Complex.Gamma_ne_zero (fun m hm ↦ ?_) hg2
    exact hnot ⟨m + 1, Nat.succ_pos m, by push_cast; linear_combination -hm⟩
  · rintro ⟨n, hn, rfl⟩
    exact zetaZ_pos_nat hn

/-! ### Derivative Formula for $\zeta_{\mathbb{Z}}(s)$ -/

/-- Helper: $\log 4 = 2 \log 2$ in $\mathbb{C}$. -/
private lemma complex_log_four : Complex.log (4 : ℂ) = 2 * Complex.log (2 : ℂ) := by
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h4, h2, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4),
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have hreal : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hreal]
  push_cast
  ring

/-- Helper: derivative of `Complex.Gamma` in terms of `Complex.polygamma 0`. -/
private lemma hasDerivAt_Gamma_polygamma {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    HasDerivAt Complex.Gamma (Complex.Gamma w * Complex.polygamma 0 w) w := by
  have hdiff : DifferentiableAt ℂ Complex.Gamma w := Complex.differentiableAt_Gamma w hw
  have hderiv : deriv Complex.Gamma w = Complex.Gamma w * Complex.polygamma 0 w := by
    rw [Complex.polygamma_zero, Complex.digamma_def, logDeriv_apply,
      mul_div_cancel₀ _ (Complex.Gamma_ne_zero hw)]
  rw [← hderiv]
  exact hdiff.hasDerivAt

/-- Derivative of $\zeta_{\mathbb{Z}}(s)$ away from poles of $\Gamma(1/2 - s)$ and
$\Gamma(1 - s)$:
$$\zeta_{\mathbb{Z}}'(s)
  = \zeta_{\mathbb{Z}}(s) \left(-\psi_0\!\left(\tfrac{1}{2} - s\right)
      - 2 \log 2 + \psi_0(1 - s)\right).$$ -/
theorem hasDerivAt_zetaZ {s : ℂ}
    (hs1 : ∀ m : ℕ, 1 / 2 - s ≠ -(m : ℂ)) (hs2 : ∀ m : ℕ, 1 - s ≠ -(m : ℂ)) :
    HasDerivAt zetaZ
      (zetaZ s * (-Complex.polygamma 0 (1 / 2 - s) - 2 * Complex.log 2 +
        Complex.polygamma 0 (1 - s))) s := by
  have hzeta_fn : zetaZ = fun z : ℂ ↦
      ((4 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2 - z)) *
        (Complex.Gamma (1 - z))⁻¹ := by
    ext z
    exact zetaZ_def z
  rw [hzeta_fn]
  have hd4 : HasDerivAt (fun z : ℂ ↦ (4 : ℂ) ^ (-z))
      ((4 : ℂ) ^ (-s) * Complex.log 4 * (-1)) s := by
    have h := ((hasDerivAt_id s).neg).const_cpow (Or.inl (by norm_num : (4 : ℂ) ≠ 0))
    simpa [mul_assoc] using h
  have hd4pi : HasDerivAt (fun z : ℂ ↦ (4 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)))
      (((4 : ℂ) ^ (-s) * Complex.log 4 * (-1)) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) s :=
    hd4.mul_const _
  have hdG1 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma (1 / 2 - z))
      (Complex.Gamma (1 / 2 - s) * Complex.polygamma 0 (1 / 2 - s) * (-1)) s :=
    (hasDerivAt_Gamma_polygamma hs1).comp s ((hasDerivAt_id s).const_sub (1 / 2 : ℂ))
  have hdG2 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma (1 - z))
      (Complex.Gamma (1 - s) * Complex.polygamma 0 (1 - s) * (-1)) s :=
    (hasDerivAt_Gamma_polygamma hs2).comp s ((hasDerivAt_id s).const_sub (1 : ℂ))
  have hG2_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hs2
  have hdG2inv : HasDerivAt (fun z : ℂ ↦ (Complex.Gamma (1 - z))⁻¹)
      (-(Complex.Gamma (1 - s) * Complex.polygamma 0 (1 - s) * (-1)) /
        Complex.Gamma (1 - s) ^ 2) s :=
    hdG2.inv hG2_ne
  have hdAll : HasDerivAt
      (fun z : ℂ ↦ ((4 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2 - z)) *
        (Complex.Gamma (1 - z))⁻¹)
      ((((4 : ℂ) ^ (-s) * Complex.log 4 * (-1) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.Gamma (1 / 2 - s) +
          ((4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.Gamma (1 / 2 - s) * Complex.polygamma 0 (1 / 2 - s) * (-1))) *
          (Complex.Gamma (1 - s))⁻¹ +
        ((4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2 - s)) *
          (-(Complex.Gamma (1 - s) * Complex.polygamma 0 (1 - s) * (-1)) /
            Complex.Gamma (1 - s) ^ 2)) s :=
    (hd4pi.mul hdG1).mul hdG2inv
  convert hdAll using 1
  rw [complex_log_four]
  field_simp [hG2_ne]
  ring

/-- Value of `deriv zetaZ s` away from poles of $\Gamma(1/2 - s)$ and $\Gamma(1 - s)$. -/
theorem deriv_zetaZ_eq {s : ℂ}
    (hs1 : ∀ m : ℕ, 1 / 2 - s ≠ -(m : ℂ)) (hs2 : ∀ m : ℕ, 1 - s ≠ -(m : ℂ)) :
    deriv zetaZ s =
      zetaZ s * (-Complex.polygamma 0 (1 / 2 - s) - 2 * Complex.log 2 +
        Complex.polygamma 0 (1 - s)) :=
  (hasDerivAt_zetaZ hs1 hs2).deriv

/-! ### Digamma Values at Positive Integers and Half-Integers -/

/-- Digamma value at $1/2$: $\psi_0(1/2) = -\gamma - 2 \log 2$. -/
theorem polygamma_zero_one_half :
    Complex.polygamma 0 (1 / 2 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 := by
  rw [Complex.polygamma_zero, Complex.digamma_one_half]
  ring

/-- Digamma value at $1$: $\psi_0(1) = -\gamma$. -/
theorem polygamma_zero_one :
    Complex.polygamma 0 (1 : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [Complex.polygamma_zero, Complex.digamma_one]

/-- Digamma value at a positive half-integer $n + 1/2$:
$\psi_0(n + 1/2) = -\gamma - 2 \log 2 + 2 \sum_{k=1}^n \frac{1}{2k - 1}$. -/
theorem polygamma_zero_nat_add_half (n : ℕ) :
    Complex.polygamma 0 ((n : ℂ) + 1 / 2) =
      -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
        2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (2 * (k : ℂ) - 1) := by
  rw [Complex.polygamma_zero, add_comm (n : ℂ) (1 / 2 : ℂ)]
  have hhalf : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.digamma_apply_add_nat hhalf n, Complex.digamma_one_half]
  have hsum :
      ∑ k ∈ Finset.range n, ((1 / 2 : ℂ) + (k : ℂ))⁻¹ =
        2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (2 * (k : ℂ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have heq : (1 / 2 : ℂ) + (k : ℂ) = (2 * ((k + 1 : ℕ) : ℂ) - 1) / 2 := by
        push_cast
        ring
      rw [heq, inv_div]
      ring
  rw [hsum]
  ring

/-- Digamma value at a positive integer $n \ge 1$:
$\psi_0(n) = -\gamma + \sum_{k=1}^{n-1} \frac{1}{k}$. -/
theorem polygamma_zero_nat {n : ℕ} (hn : 1 ≤ n) :
    Complex.polygamma 0 (n : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℂ) / (k : ℂ) := by
  have hn' : (n : ℂ) = (1 : ℂ) + ((n - 1 : ℕ) : ℂ) := by
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by simpa using Nat.cast_sub (R := ℂ) hn
    linear_combination -hsub
  have hone : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.polygamma_zero, hn', Complex.digamma_apply_add_nat hone (n - 1), Complex.digamma_one]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [one_div]
    congr 1
    push_cast
    ring

/-! ### Special Values of $\zeta_{\mathbb{Z}}'(s)$ at Nonpositive Integers and Half-Integers -/

/-- Helper: any complex number with positive real part avoids all nonpositive integers. -/
private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Derivative of $\zeta_{\mathbb{Z}}$ at $s = 0$: $\zeta_{\mathbb{Z}}'(0) = 0$. -/
theorem deriv_zetaZ_zero : deriv zetaZ 0 = 0 := by
  have hs1 : ∀ m : ℕ, (1 / 2 : ℂ) - 0 ≠ -(m : ℂ) :=
    ne_neg_nat_of_re_pos (by norm_num)
  have hs2 : ∀ m : ℕ, (1 : ℂ) - 0 ≠ -(m : ℂ) :=
    ne_neg_nat_of_re_pos (by norm_num)
  rw [deriv_zetaZ_eq hs1 hs2, zetaZ_zero, sub_zero, sub_zero,
    polygamma_zero_one_half, polygamma_zero_one]
  ring

/-- Derivative of $\zeta_{\mathbb{Z}}$ at $s = -1/2$:
$\zeta_{\mathbb{Z}}'(-1/2) = \frac{8}{\pi}(1 - 2 \log 2)$. -/
theorem deriv_zetaZ_neg_half :
    deriv zetaZ (-(1 / 2 : ℂ)) = (8 : ℂ) / (Real.pi : ℂ) * (1 - 2 * Complex.log 2) := by
  have ha1 : (1 / 2 : ℂ) - -(1 / 2 : ℂ) = 1 := by ring
  have ha2 : (1 : ℂ) - -(1 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 := by norm_num
  have hs1 : ∀ m : ℕ, (1 / 2 : ℂ) - -(1 / 2 : ℂ) ≠ -(m : ℂ) := by
    rw [ha1]
    exact ne_neg_nat_of_re_pos (by norm_num)
  have hs2 : ∀ m : ℕ, (1 : ℂ) - -(1 / 2 : ℂ) ≠ -(m : ℂ) := by
    rw [ha2]
    exact ne_neg_nat_of_re_pos (by norm_num)
  rw [deriv_zetaZ_eq hs1 hs2]
  have hz : zetaZ (-(1 / 2 : ℂ)) = (4 : ℂ) / (Real.pi : ℂ) := by
    have h := zetaZ_neg_nat_add_half (n := 1) le_rfl
    have harg : -((1 : ℕ) : ℂ) + 1 / 2 = -(1 / 2 : ℂ) := by norm_num
    rw [harg] at h
    rw [h]
    have hch : ((2 * 1).choose 1 : ℂ) = 2 := by norm_num
    rw [hch]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  rw [hz, ha1, ha2, polygamma_zero_one, polygamma_zero_nat_add_half 1]
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℂ) / (2 * (k : ℂ) - 1) = 1 := by norm_num
  rw [hsum]
  ring

/-- Derivative of $\zeta_{\mathbb{Z}}$ at a negative integer $-n$ for $n \ge 1$:
$$\zeta_{\mathbb{Z}}'(-n)
  = \binom{2n}{n} \sum_{k=1}^n \left(\frac{1}{k} - \frac{2}{2k - 1}\right).$$ -/
theorem deriv_zetaZ_neg_nat {n : ℕ} (hn : 1 ≤ n) :
    deriv zetaZ (-(n : ℂ)) =
      (((2 * n).choose n : ℕ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 n, ((1 : ℂ) / (k : ℂ) - 2 / (2 * (k : ℂ) - 1)) := by
  have ha1 : (1 / 2 : ℂ) - -(n : ℂ) = (n : ℂ) + 1 / 2 := by ring
  have ha2 : (1 : ℂ) - -(n : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have hs1 : ∀ m : ℕ, (1 / 2 : ℂ) - -(n : ℂ) ≠ -(m : ℂ) := by
    rw [ha1]
    exact ne_neg_nat_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs2 : ∀ m : ℕ, (1 : ℂ) - -(n : ℂ) ≠ -(m : ℂ) := by
    rw [ha2]
    exact ne_neg_nat_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [deriv_zetaZ_eq hs1 hs2, zetaZ_neg_nat n, ha1, ha2,
    polygamma_zero_nat_add_half n, polygamma_zero_nat (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel]
  congr 1
  rw [Finset.sum_sub_distrib]
  have hmul :
      (2 : ℂ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (2 * (k : ℂ) - 1) =
        ∑ k ∈ Finset.Icc 1 n, (2 : ℂ) / (2 * (k : ℂ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hmul]
  ring

/-- Derivative of $\zeta_{\mathbb{Z}}$ at a negative half-integer $-n + 1/2$ for $n \ge 2$:
$$\zeta_{\mathbb{Z}}'\!\left(-n + \frac{1}{2}\right)
  = \frac{4^{2n}}{2 \pi n} \binom{2n}{n}^{-1}
      \left(-4 \log 2 - \sum_{k=1}^{n-1} \frac{1}{k}
        + 2 \sum_{k=1}^n \frac{1}{2k - 1}\right).$$ -/
theorem deriv_zetaZ_neg_nat_add_half {n : ℕ} (hn : 2 ≤ n) :
    deriv zetaZ (-(n : ℂ) + 1 / 2) =
      (4 : ℂ) ^ (2 * n) / (2 * (Real.pi : ℂ) * (n : ℂ)) * (((2 * n).choose n : ℂ))⁻¹ *
        (-4 * Complex.log 2 - ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℂ) / (k : ℂ) +
          2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (2 * (k : ℂ) - 1)) := by
  have ha1 : (1 / 2 : ℂ) - (-(n : ℂ) + 1 / 2) = (n : ℂ) := by ring
  have ha2 : (1 : ℂ) - (-(n : ℂ) + 1 / 2) = (n : ℂ) + 1 / 2 := by ring
  have hs1 : ∀ m : ℕ, (1 / 2 : ℂ) - (-(n : ℂ) + 1 / 2) ≠ -(m : ℂ) := by
    rw [ha1]
    exact ne_neg_nat_of_re_pos (by simp only [natCast_re, Nat.cast_pos]; omega)
  have hs2 : ∀ m : ℕ, (1 : ℂ) - (-(n : ℂ) + 1 / 2) ≠ -(m : ℂ) := by
    rw [ha2]
    exact ne_neg_nat_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [deriv_zetaZ_eq hs1 hs2, zetaZ_neg_nat_add_half (by omega : 1 ≤ n), ha1, ha2,
    polygamma_zero_nat (by omega : 1 ≤ n), polygamma_zero_nat_add_half n]
  ring

/-! ### Derivative of $\zeta_{\mathbb{Z}}(s)$ at Positive Integers -/

/-- Local analytic form of $\zeta_{\mathbb{Z}}(s)$ near a positive integer $n \ge 1$:
$\zeta_{\mathbb{Z}}(s) = \frac{\tan(\pi s)}{2\pi} \cdot \frac{\Gamma(s)^2}{\Gamma(2s)}$
on the ball $B(n, 1/4)$. -/
private lemma zetaZ_eq_tan_mul_Gamma_div_on_ball {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs : s ∈ Metric.ball (n : ℂ) (1 / 4)) :
    zetaZ s =
      (Complex.tan ((Real.pi : ℂ) * s) / (2 * (Real.pi : ℂ))) *
        (Complex.Gamma s ^ 2 / Complex.Gamma (2 * s)) := by
  by_cases hsn : s = (n : ℂ)
  · subst hsn
    rw [zetaZ_pos_nat hn, Complex.tan_eq_sin_div_cos, mul_comm (Real.pi : ℂ) (n : ℂ),
      Complex.sin_nat_mul_pi, zero_div, zero_div, zero_mul]
  · rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - (n : ℝ)| < 1 / 4 := by
      have h1 : |s.re - (n : ℝ)| = |(s - (n : ℂ)).re| := by simp
      rw [h1]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hs
    have hre_pos : 0 < s.re := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [(abs_lt.mp hre_diff).1]
    have h2re_pos : 0 < (2 * s).re := by
      simp
      linarith
    have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_pos
    have hG2s : Complex.Gamma (2 * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h2re_pos
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hsk : s = (k : ℂ) := by
        apply mul_left_cancel₀ hpi0
        linear_combination hk
      have hkn : |(k : ℝ) - (n : ℝ)| < 1 / 4 := by
        have h1 : (k : ℝ) - (n : ℝ) = s.re - (n : ℝ) := by rw [hsk]; simp
        rw [h1]
        exact hre_diff
      have hkn_int : k = (n : ℤ) := by
        have hlt := abs_lt.mp hkn
        have h1 : (k : ℝ) < (n : ℝ) + 1 := by linarith
        have h2 : (n : ℝ) - 1 < (k : ℝ) := by linarith
        have h1' : k < (n : ℤ) + 1 := by exact_mod_cast h1
        have h2' : (n : ℤ) - 1 < k := by exact_mod_cast h2
        omega
      exact hsn (by rw [hsk, hkn_int]; simp)
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * s) ≠ 0 := by
      intro h0
      rw [Complex.cos_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hsk : s = (k : ℂ) + 1 / 2 := by
        apply mul_left_cancel₀ hpi0
        linear_combination hk
      have hkn : |(k : ℝ) + 1 / 2 - (n : ℝ)| < 1 / 4 := by
        have h1 : (k : ℝ) + 1 / 2 - (n : ℝ) = s.re - (n : ℝ) := by rw [hsk]; simp
        rw [h1]
        exact hre_diff
      have hlt := abs_lt.mp hkn
      have h1 : (k : ℝ) < (n : ℝ) := by linarith
      have h2 : (n : ℝ) - 1 < (k : ℝ) := by linarith
      have h1' : k < (n : ℤ) := by exact_mod_cast h1
      have h2' : (n : ℤ) - 1 < k := by exact_mod_cast h2
      omega
    have hsin2 : Complex.sin ((Real.pi : ℂ) * (2 * s)) =
        2 * Complex.sin ((Real.pi : ℂ) * s) * Complex.cos ((Real.pi : ℂ) * s) := by
      have ha : (Real.pi : ℂ) * (2 * s) = 2 * ((Real.pi : ℂ) * s) := by ring
      rw [ha, Complex.sin_two_mul]
    have hsin2_ne : Complex.sin ((Real.pi : ℂ) * (2 * s)) ≠ 0 := by
      rw [hsin2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hsin_ne) hcos_ne
    have hrefl1 : Complex.Gamma (1 - s) =
        (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma s) := by
      have h := Complex.Gamma_mul_Gamma_one_sub s
      have hmul : Complex.Gamma (1 - s) * (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma s) =
          (Real.pi : ℂ) := by
        calc
          Complex.Gamma (1 - s) * (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma s)
              = Complex.sin ((Real.pi : ℂ) * s) * (Complex.Gamma s * Complex.Gamma (1 - s)) := by
                ring
          _ = Complex.sin ((Real.pi : ℂ) * s) *
                ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) := by rw [h]
          _ = (Real.pi : ℂ) := mul_div_cancel₀ _ hsin_ne
      exact eq_div_of_mul_eq (mul_ne_zero hsin_ne hGs) hmul
    have hrefl2 : Complex.Gamma (1 - 2 * s) =
        (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * (2 * s)) * Complex.Gamma (2 * s)) := by
      have h := Complex.Gamma_mul_Gamma_one_sub (2 * s)
      have hmul :
          Complex.Gamma (1 - 2 * s) *
              (Complex.sin ((Real.pi : ℂ) * (2 * s)) * Complex.Gamma (2 * s)) = (Real.pi : ℂ) := by
        calc
          Complex.Gamma (1 - 2 * s) *
              (Complex.sin ((Real.pi : ℂ) * (2 * s)) * Complex.Gamma (2 * s))
              = Complex.sin ((Real.pi : ℂ) * (2 * s)) *
                  (Complex.Gamma (2 * s) * Complex.Gamma (1 - 2 * s)) := by ring
          _ = Complex.sin ((Real.pi : ℂ) * (2 * s)) *
                ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (2 * s))) := by rw [h]
          _ = (Real.pi : ℂ) := mul_div_cancel₀ _ hsin2_ne
      exact eq_div_of_mul_eq (mul_ne_zero hsin2_ne hG2s) hmul
    rw [zetaZ_eq_Gamma_div_Gamma_sq, hrefl1, hrefl2, hsin2, Complex.tan_eq_sin_div_cos]
    field_simp [hpi0, hsin_ne, hcos_ne, hGs, hG2s]

/-- Derivative of $\zeta_{\mathbb{Z}}$ at a positive integer $n \ge 1$:
$$\zeta_{\mathbb{Z}}'(n) = \frac{1}{n} \binom{2n}{n}^{-1}.$$ -/
theorem hasDerivAt_zetaZ_pos_nat {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt zetaZ (((n : ℂ)⁻¹) * (((2 * n).choose n : ℂ))⁻¹) (n : ℂ) := by
  set f : ℂ → ℂ := fun s ↦ Complex.tan ((Real.pi : ℂ) * s) / (2 * (Real.pi : ℂ))
  set h : ℂ → ℂ := fun s ↦ Complex.Gamma s ^ 2 / Complex.Gamma (2 * s)
  have hev : zetaZ =ᶠ[𝓝 (n : ℂ)] fun s ↦ f s * h s := by
    filter_upwards [Metric.ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    exact zetaZ_eq_tan_mul_Gamma_div_on_ball hn hs
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos_sq : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ^ 2 = 1 := by
    have hcast : (Real.pi : ℂ) * (n : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    norm_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hcos_sq
    exact zero_ne_one hcos_sq
  have hdf : HasDerivAt f (1 / 2 : ℂ) (n : ℂ) := by
    have hmul : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s) (Real.pi : ℂ) (n : ℂ) := by
      simpa using (hasDerivAt_id' (n : ℂ)).const_mul (Real.pi : ℂ)
    have htan : HasDerivAt (fun s : ℂ ↦ Complex.tan ((Real.pi : ℂ) * s))
        ((1 / Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ^ 2) * (Real.pi : ℂ)) (n : ℂ) :=
      (Complex.hasDerivAt_tan hcos_ne).comp (n : ℂ) hmul
    have hdiv := htan.div_const (2 * (Real.pi : ℂ))
    convert hdiv using 1
    rw [hcos_sq]
    field_simp [hpi0]
  have hfn : f (n : ℂ) = 0 := by
    simp only [f, Complex.tan_eq_sin_div_cos, mul_comm (Real.pi : ℂ) (n : ℂ),
      Complex.sin_nat_mul_pi, zero_div]
  have hdiff_h : DifferentiableAt ℂ h (n : ℂ) := by
    have h1 : ∀ m : ℕ, (n : ℂ) ≠ -(m : ℂ) :=
      ne_neg_nat_of_re_pos (by simp only [natCast_re, Nat.cast_pos]; omega)
    have h2 : ∀ m : ℕ, 2 * (n : ℂ) ≠ -(m : ℂ) :=
      ne_neg_nat_of_re_pos (by simp only [mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
        mul_zero, sub_zero, Nat.ofNat_pos, mul_pos_iff_of_pos_left, Nat.cast_pos]; omega)
    have hd1 : DifferentiableAt ℂ Complex.Gamma (n : ℂ) := Complex.differentiableAt_Gamma _ h1
    have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 * s)) (n : ℂ) :=
      (Complex.differentiableAt_Gamma _ h2).comp (n : ℂ) (differentiableAt_id.const_mul 2)
    exact (hd1.pow 2).div hd2 (Complex.Gamma_ne_zero h2)
  have hdh : HasDerivAt (fun s ↦ f s * h s) ((1 / 2 : ℂ) * h (n : ℂ)) (n : ℂ) := by
    have hprod : HasDerivAt (fun s ↦ f s * h s)
        ((1 / 2 : ℂ) * h (n : ℂ) + f (n : ℂ) * deriv h (n : ℂ)) (n : ℂ) :=
      hdf.mul hdiff_h.hasDerivAt
    simpa [hfn] using hprod
  have hval : (1 / 2 : ℂ) * h (n : ℂ) = ((n : ℂ)⁻¹) * (((2 * n).choose n : ℂ))⁻¹ := by
    simp only [h]
    have hg1 : Complex.Gamma (n : ℂ) = ((n - 1).factorial : ℂ) := by
      have ha : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
        have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by simpa using Nat.cast_sub (R := ℂ) hn
        linear_combination -hsub
      rw [ha, Complex.Gamma_nat_eq_factorial]
    have hg2 : Complex.Gamma (2 * (n : ℂ)) = ((2 * n - 1).factorial : ℂ) := by
      have ha : 2 * (n : ℂ) = ((2 * n - 1 : ℕ) : ℂ) + 1 := by
        have hsub : ((2 * n - 1 : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) - 1 := by
          simpa using Nat.cast_sub (R := ℂ) (show 1 ≤ 2 * n by omega)
        push_cast at hsub
        linear_combination -hsub
      rw [ha, Complex.Gamma_nat_eq_factorial]
    have hfac_n : (n : ℂ) * ((n - 1).factorial : ℂ) = (n.factorial : ℂ) := by
      have hm : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
      exact_mod_cast hm
    have hfac_2n : (2 * (n : ℂ)) * ((2 * n - 1).factorial : ℂ) = ((2 * n).factorial : ℂ) := by
      have hm : (2 * n) * (2 * n - 1).factorial = (2 * n).factorial :=
        Nat.mul_factorial_pred (by omega)
      exact_mod_cast hm
    have hchoose : (((2 * n).choose n : ℕ) : ℂ) * (n.factorial : ℂ) * (n.factorial : ℂ) =
        ((2 * n).factorial : ℂ) := by
      have hm := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hm' : ((2 * n).choose n : ℕ) * n.factorial * n.factorial = (2 * n).factorial := by
        simpa [show 2 * n - n = n by omega] using hm
      exact_mod_cast hm'
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n1f0 : ((2 * n - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch0 : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    rw [hg1, hg2]
    field_simp [hn0, h2n1f0, hch0]
    apply mul_right_cancel₀ hn0
    calc
      ((n - 1).factorial : ℂ) ^ 2 * (n : ℂ) * (((2 * n).choose n : ℕ) : ℂ) * (n : ℂ)
          = (((2 * n).choose n : ℕ) : ℂ) * ((n : ℂ) * ((n - 1).factorial : ℂ)) *
              ((n : ℂ) * ((n - 1).factorial : ℂ)) := by ring
      _ = ((2 * n).factorial : ℂ) := by rw [hfac_n, hchoose]
      _ = (2 * (n : ℂ)) * ((2 * n - 1).factorial : ℂ) := hfac_2n.symm
      _ = 2 * ((2 * n - 1).factorial : ℂ) * (n : ℂ) := by ring
  rw [← hval]
  exact hdh.congr_of_eventuallyEq hev

/-- Value of `deriv zetaZ n` at a positive integer $n \ge 1$:
$\zeta_{\mathbb{Z}}'(n) = \frac{1}{n} \binom{2n}{n}^{-1}$. -/
theorem deriv_zetaZ_pos_nat {n : ℕ} (hn : 1 ≤ n) :
    deriv zetaZ (n : ℂ) = ((n : ℂ)⁻¹) * (((2 * n).choose n : ℂ))⁻¹ :=
  (hasDerivAt_zetaZ_pos_nat hn).deriv

end Papers.arxiv_2209_03590
