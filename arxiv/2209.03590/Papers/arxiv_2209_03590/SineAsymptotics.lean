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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_03590.Defs
public import Papers.arxiv_2209_03590.SineAsymptoticsComplex

import PaperLib.Analysis.Asymptotics.ZetaEulerMaclaurin
import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2209_03590.SineAsymptoticsEngine
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Integer-Exponent Sidi / Friedli–Karlsson Sine-Power Asymptotics

Proves the all-orders expansion `sum_Ico_sin_asymptotic_all_orders` ($s = -1$) and the
even-power expansion `sum_Ico_sin_pow_even_asymptotic` ($s = -2m$) used in Section 4 of
Karlsson and Pallich (`arXiv:2209.03590`), and re-exports `sum_Ico_sin_cpow_neg_asymptotic`
from `Papers.arxiv_2209_03590.SineAsymptoticsComplex`, under standard Lean axioms.
-/

public section

open scoped Real BigOperators Topology Nat
open Complex Filter Set MeasureTheory Asymptotics

namespace Papers.arxiv_2209_03590

/-! ### 2. All-Orders Expansion at $s = -1$ and Even-Power Expansion at $s = -2m$ -/

private lemma iteratedDeriv_sin_pi_sub_taylor_zero (M k : ℕ) (hk : k < 2 * M + 1) :
    iteratedDeriv k (fun x : ℝ ↦
      ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
        ∑ j ∈ Finset.range M,
          ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
            (x : ℂ) ^ (2 * j + 1)) 0 = 0 := by
  have hsin_r : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ Real.sin (Real.pi * x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsin_cd : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsin_r
  have hterm_cd (j : ℕ) : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦
      ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
        (x : ℂ) ^ (2 * j + 1)) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow (2 * j + 1))
  have hpoly_cd : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦
      ∑ j ∈ Finset.range M,
        ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
          (x : ℂ) ^ (2 * j + 1)) :=
    ContDiff.sum fun j _ ↦ hterm_cd j
  rw [show (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
      ∑ j ∈ Finset.range M,
        ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
          (x : ℂ) ^ (2 * j + 1)) =
      (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ)) -
      (fun x : ℝ ↦ ∑ j ∈ Finset.range M,
        ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
          (x : ℂ) ^ (2 * j + 1)) by rfl,
    iteratedDeriv_sub hsin_cd.contDiffAt hpoly_cd.contDiffAt]
  have hsin_d : iteratedDeriv k (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ)) 0 =
      if Even k then 0 else (-1 : ℂ) ^ (k / 2) * (Real.pi : ℂ) ^ k := by
    have hclm := ContinuousLinearMap.iteratedDeriv_comp_left Complex.ofRealCLM
      (hsin_r.contDiffAt (x := (0 : ℝ))) (i := k) le_rfl
    have hmul := congr_fun (TauCeti.iteratedDeriv_comp_mul_left k Real.pi Real.sin) (0 : ℝ)
    simp only [Function.comp_def, Complex.ofRealCLM_apply, mul_zero, smul_eq_mul] at hclm hmul
    rw [hclm, hmul]
    have hsin_iter : ∀ n : ℕ,
        iteratedDeriv n Real.sin 0 = if Even n then 0 else (-1 : ℝ) ^ (n / 2) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | 0 => simp
        | 1 => simp [iteratedDeriv_one, Real.deriv_sin]
        | n + 2 =>
          rw [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos]
          simp only [Pi.neg_apply, ih n (by omega)]
          have hev : Even (n + 2) ↔ Even n := by
            constructor
            · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          by_cases hn : Even n
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (hev.mpr hn) h), neg_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
              ite_eq_right_iff.mpr (fun h ↦ absurd (hev.mp h) hn)]
            have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
            rw [hdiv, pow_succ]
            ring
    rw [hsin_iter]
    split_ifs <;> push_cast <;> ring
  have hpoly_d : iteratedDeriv k (fun x : ℝ ↦
      ∑ j ∈ Finset.range M,
        ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
          (x : ℂ) ^ (2 * j + 1)) 0 =
      if Even k then 0 else (-1 : ℂ) ^ (k / 2) * (Real.pi : ℂ) ^ k := by
    have hfn : (fun x : ℝ ↦
        ∑ j ∈ Finset.range M,
          ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
            (x : ℂ) ^ (2 * j + 1)) =
        ∑ j ∈ Finset.range M, fun x : ℝ ↦
          ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
            (x : ℂ) ^ (2 * j + 1) := by ext x; simp
    rw [hfn, iteratedDeriv_sum (fun j _ ↦ (hterm_cd j).contDiffAt)]
    have hterm (j : ℕ) :
        iteratedDeriv k (fun x : ℝ ↦
          ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
            (x : ℂ) ^ (2 * j + 1)) 0 =
        if k = 2 * j + 1 then (-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) else 0 := by
      rw [iteratedDeriv_const_mul_field]
      have hpow_d : iteratedDeriv k (fun x : ℝ ↦ (x : ℂ) ^ (2 * j + 1)) 0 =
          if k = 2 * j + 1 then ((2 * j + 1).factorial : ℂ) else 0 := by
        have hclm := ContinuousLinearMap.iteratedDeriv_comp_left Complex.ofRealCLM
          ((contDiff_id.pow (2 * j + 1)).contDiffAt (x := (0 : ℝ))) (i := k) le_rfl
        simp only [Function.comp_def, Complex.ofRealCLM_apply, id_eq] at hclm
        have hcomp : (fun x : ℝ ↦ ((x ^ (2 * j + 1) : ℝ) : ℂ)) =
            fun x : ℝ ↦ (x : ℂ) ^ (2 * j + 1) := by ext x; push_cast; rfl
        rw [← hcomp, hclm, iteratedDeriv_pow]
        split_ifs with hkj
        · subst hkj
          rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
          simp
        · by_cases hlt : k < 2 * j + 1
          · rw [zero_pow (by omega), mul_zero, Complex.ofReal_zero]
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
              Complex.ofReal_zero]
      rw [hpow_d]
      split_ifs with hkj
      · have hne : (((2 * j + 1).factorial : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact div_mul_cancel₀ _ hne
      · simp
    simp_rw [hterm]
    split_ifs with hev
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hkj ↦ ?_
      rcases hev with ⟨t, ht⟩
      omega
    · rw [Finset.sum_eq_single (k / 2)]
      · have hk_eq : k = 2 * (k / 2) + 1 := by
          rw [Nat.not_even_iff_odd] at hev
          rcases hev with ⟨t, ht⟩
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_eq h), ← hk_eq]
      · intro j _ hjne
        refine ite_eq_right_iff.mpr fun hkj ↦ ?_
        exact absurd (by omega : j = k / 2) hjne
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_range]
        rw [Nat.not_even_iff_odd] at hev
        rcases hev with ⟨t, ht⟩
        omega
  rw [hsin_d, hpoly_d, sub_self]

/-- All-orders Sidi / Friedli–Karlsson asymptotic expansion at $s = -1$:
for every $M \ge 1$,
$$\sum_{k=1}^{n-1} \sin\left(\frac{\pi k}{n}\right)
  = \frac{2}{\pi} n + 2 \sum_{j=0}^{M-1}
    \frac{(-1)^j \pi^{2j+1}}{(2j+1)!} \zeta(-1 - 2j) n^{-1 - 2j}
    + O\!\left(n^{-(2M+1)}\right),$$
proved directly from `Asymptotics.sum_Ico_cpow_neg_sub_zeta_isBigO` and
`Asymptotics.abs_euler_maclaurin_remainder_iteratedDeriv_le`. -/
theorem sum_Ico_sin_asymptotic_all_orders (M : ℕ) (hM : 1 ≤ M) :
    (fun n : ℕ ↦
      ((∑ k ∈ Finset.Ico 1 n, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) -
        ((2 / (Real.pi : ℂ)) * (n : ℂ) +
          2 * ∑ j ∈ Finset.range M,
            ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
              riemannZeta (-((2 * j + 1 : ℕ) : ℂ)) * (n : ℂ) ^ (-((2 * j + 1 : ℕ) : ℂ))))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (M : ℝ) + 1))) := by
  set M' : ℕ := M + 1
  set r : ℕ := M'
  set c : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)
  set w : ℕ → ℂ := fun j ↦ -((2 * j + 1 : ℕ) : ℂ)
  set f : ℝ → ℂ := fun x ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ)
  set g : ℝ → ℂ := fun x ↦
    f x - ∑ j ∈ Finset.range M', c j * ((x : ℂ) ^ (2 * j + 1) + ((1 - x : ℝ) : ℂ) ^ (2 * j + 1))
  have hg_cd : ContDiff ℝ (2 * r : ℕ) g := by
    refine (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub ?_
    refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
    refine ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow _).add ?_
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).pow _
  have hsym : ∀ x : ℝ, g (1 - x) = g x := by
    intro x
    simp only [g, f]
    have hsin_sym : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsin_sym]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (1 - (1 - x) : ℝ) = x := by ring
    rw [h1, add_comm]
  have hrel : ∀ x ∈ Ioo (0 : ℝ) 1,
      g x = f x - ∑ j ∈ Finset.range M', c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)) := by
    intro x _
    simp only [g, w, neg_neg, Complex.cpow_natCast]
  have hg0 : g 0 = -∑ j ∈ Finset.range M', c j := by
    simp only [g, f, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_sub, sub_zero,
      Complex.ofReal_one, one_pow, zero_pow (Nat.succ_ne_zero _), zero_add, mul_one]
  have hg_deriv : ∀ k ∈ Finset.Icc 1 r,
      iteratedDeriv (2 * k - 1) g 0 =
        -∑ j ∈ Finset.range M', c j * (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hdecomp : g =
        (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
          ∑ j ∈ Finset.range M', c j * (x : ℂ) ^ (2 * j + 1)) -
        (fun x : ℝ ↦ ∑ j ∈ Finset.range M', c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) := by
      ext x
      simp only [g, f, Pi.sub_apply]
      have hsplit : ∑ j ∈ Finset.range M',
          c j * ((x : ℂ) ^ (2 * j + 1) + ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) =
          (∑ j ∈ Finset.range M', c j * (x : ℂ) ^ (2 * j + 1)) +
            ∑ j ∈ Finset.range M', c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
      rw [hsplit]
      ring
    have hcd1 : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
          ∑ j ∈ Finset.range M', c j * (x : ℂ) ^ (2 * j + 1)) 0 := by
      refine ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).sub ?_).contDiffAt
      exact ContDiff.sum fun j _ ↦
        contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow _)
    have hterm2_cd (j : ℕ) : ContDiff ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).pow _)
    have hcd2 : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ ∑ j ∈ Finset.range M', c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) 0 :=
      (ContDiff.sum fun j _ ↦ hterm2_cd j).contDiffAt
    rw [hdecomp, iteratedDeriv_sub hcd1 hcd2]
    have hlt : 2 * k - 1 < 2 * M' + 1 := by omega
    have hfirst := iteratedDeriv_sin_pi_sub_taylor_zero M' (2 * k - 1) hlt
    rw [show (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
        ∑ j ∈ Finset.range M', c j * (x : ℂ) ^ (2 * j + 1)) =
        (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) -
          ∑ j ∈ Finset.range M',
            ((-1 : ℂ) ^ j * (Real.pi : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) *
              (x : ℂ) ^ (2 * j + 1)) from rfl, hfirst, zero_sub]
    congr 1
    have hfn : (fun x : ℝ ↦ ∑ j ∈ Finset.range M', c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) =
        ∑ j ∈ Finset.range M', fun x : ℝ ↦ c j * ((1 - x : ℝ) : ℂ) ^ (2 * j + 1) := by ext x; simp
    rw [hfn, iteratedDeriv_sum (fun j _ ↦ (hterm2_cd j).contDiffAt)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    have heq : (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (2 * j + 1)) =
        fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-w j) := by
      ext x
      simp only [w, neg_neg, Complex.cpow_natCast]
    rw [heq, Asymptotics.iteratedDeriv_one_sub_cpow_neg (2 * k - 1) (w j)
      (by norm_num : (0 : ℝ) < 1)]
    simp [Complex.one_cpow]
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (Complex.ofRealCLM.continuous.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hint_f : ∫ x in (0 : ℝ)..1, f x = 2 / (Real.pi : ℂ) := by
    have hreal : ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) = 2 / Real.pi := by
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (c := Real.pi) Real.sin
      simp only [mul_zero, mul_one, smul_eq_mul, integral_sin, Real.cos_zero, Real.cos_pi,
        sub_neg_eq_add] at hcomp
      rw [hcomp Real.pi_ne_zero]
      ring
    have hcont_r : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hclm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM
      (hcont_r.intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.ofRealCLM_apply] at hclm
    rw [show ∫ x in (0 : ℝ)..1, f x =
          ∫ x in (0 : ℝ)..1, ((Real.sin (Real.pi * x) : ℝ) : ℂ) from rfl,
      hclm, hreal]
    push_cast
    rfl
  have hmain := sin_asymptotic_cancel_sum (J := Finset.range M') (c := c) (w := w) (f := f) (g := g)
    (r := r) (by omega) hg_cd hsym hrel hg0 hg_deriv
    (fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      have hj_le : (j : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast hj
      simp only [w, Complex.neg_re, Complex.natCast_re, r]
      push_cast
      linarith)
    (fun j _ ↦ by
      intro h
      have := congr_arg Complex.re h
      simp [w] at this
      linarith)
    (fun j _ ↦ by simp [w]; linarith) hf_int
  have hexp : 1 - (2 * r : ℝ) = -(2 * (M : ℝ) + 1) := by simp [r, M']; ring
  rw [hexp, hint_f] at hmain
  have hlast :
      (fun n : ℕ ↦ 2 * (c M * riemannZeta (w M) * (n : ℂ) ^ (w M)))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (M : ℝ) + 1))) := by
    refine IsBigO.of_bound ‖2 * c M * riemannZeta (w M)‖ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 2 * (c M * riemannZeta (w M) * (n : ℂ) ^ (w M)) =
        (2 * c M * riemannZeta (w M)) * (n : ℂ) ^ (w M) by ring,
      norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _)]
    have hre : (w M).re = -(2 * (M : ℝ) + 1) := by simp [w]
    rw [hre]
  refine (hmain.add hlast).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  have hsum_cast : ((∑ k ∈ Finset.Ico 1 n, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ico 1 n, f ((k : ℝ) / (n : ℝ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f]
    congr 2
    ring
  dsimp only
  rw [hsum_cast, show M' = M + 1 from rfl, Finset.sum_range_succ]
  simp only [c, w]
  ring

/-- The Beta-Gamma integral $\int_0^1 \sin^{2m}(\pi x)\,dx = 4^{-m} \binom{2m}{m}$. -/
private lemma integral_sin_pi_pow_even (m : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ (2 * m) =
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := Real.pi)
    (fun u : ℝ ↦ Real.sin u ^ (2 * m))
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp Real.pi_ne_zero, integral_sin_pow_even, inv_mul_cancel_left₀ Real.pi_ne_zero]
  clear hcomp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hchoose : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (((2 * m).choose m : ℕ) : ℝ) * (2 * (2 * (m : ℝ) + 1)) := by
      have hnat : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m).choose m * (2 * (2 * m + 1)) := by
        have h3 : ((m + 1) + m).choose (m + 1) = ((m + 1) + m).choose m := Nat.choose_symm_add
        have h4 : (2 * m + 2).choose (m + 1) =
            (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
        have h5 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          simpa [show m + 1 + m = 2 * m + 1 by omega] using h3
        have h6 : (2 * m + 1).choose (m + 1) * (m + 1) = (2 * m).choose m * (2 * m + 1) := by
          have h := Nat.add_one_mul_choose_eq (2 * m) m
          linarith
        rw [h4, h5]
        rw [h5] at h6
        linarith
      have hcast : (((2 * m + 2).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          (((2 * m).choose m * (2 * (2 * m + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hcast
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hm1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [h4m, hm1]
    push_cast at hchoose
    linarith

private lemma iteratedDeriv_sin_pi_pow_even_sub_zero (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    iteratedDeriv k (fun x : ℝ ↦
      ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ) -
        ((Real.pi : ℂ) * (x : ℂ)) ^ (2 * m)) 0 = 0 := by
  set h : ℝ → ℂ := fun x ↦ (Real.sinc (Real.pi * x) : ℂ) ^ (2 * m) - 1
  have hcont : ContDiff ℝ (k : ℕ) h := by
    have hs : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ Real.sinc (Real.pi * x)) :=
      (Real.contDiff_sinc.of_le le_top).comp (contDiff_const.mul contDiff_id)
    exact ((Complex.ofRealCLM.contDiff.comp hs).pow (2 * m)).sub contDiff_const
  have hfact : (fun x : ℝ ↦
      ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ) - ((Real.pi : ℂ) * (x : ℂ)) ^ (2 * m)) =
      fun x : ℝ ↦ ((Real.pi : ℂ) ^ (2 * m)) * ((x : ℂ) ^ (2 * m) * h x) := by
    ext x
    simp only [h]
    by_cases hx : x = 0
    · subst hx
      cases m with
      | zero => simp [Real.sinc_zero]
      | succ m => simp [Real.sinc_zero]
    · have hpx : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
      rw [Real.sinc_of_ne_zero hpx]
      push_cast
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hprod_ne : (Real.pi : ℂ) ^ (2 * m) * (x : ℂ) ^ (2 * m) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hpiC) (pow_ne_zero _ hxC)
      rw [div_pow, mul_pow, mul_sub, mul_one, mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hprod_ne]
  have hh0 : h 0 = 0 := by simp [h, Real.sinc_zero]
  have hh1 : deriv h 0 = 0 := by
    have hd_sinc : HasDerivAt (fun x : ℝ ↦ Real.sinc (Real.pi * x)) 0 0 := by
      have h1 : HasDerivAt Real.sinc 0 (Real.pi * 0) := by
        rw [mul_zero]
        have h0 := (Real.contDiff_sinc.differentiable (by decide) 0).hasDerivAt
        rwa [Real.deriv_sinc_zero] at h0
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi 0 := hasDerivAt_const_mul Real.pi
      have hc := h1.comp 0 h2
      simpa [Function.comp_def] using hc
    have hd_c : HasDerivAt (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ)) 0 0 := by
      simpa [Function.comp_def] using hd_sinc.ofReal_comp
    have hd_h : HasDerivAt h 0 0 := by
      simpa [h] using (hd_c.pow (2 * m)).sub_const (1 : ℂ)
    exact hd_h.deriv
  rw [hfact, iteratedDeriv_const_mul_field]
  have hmul_zero : iteratedDeriv k (fun x : ℝ ↦ (x : ℂ) ^ (2 * m) * h x) 0 = 0 := by
    have hpow_cd : ContDiff ℝ (k : ℕ) (fun x : ℝ ↦ (x : ℂ) ^ (2 * m)) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_id).pow (2 * m)
    have hfn : (fun x : ℝ ↦ (x : ℂ) ^ (2 * m) * h x) =
        (fun x : ℝ ↦ (x : ℂ) ^ (2 * m)) * h := rfl
    rw [hfn, iteratedDeriv_mul hpow_cd.contDiffAt hcont.contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    have hpow_d : iteratedDeriv i (fun x : ℝ ↦ (x : ℂ) ^ (2 * m)) 0 =
        if i = 2 * m then ((2 * m).factorial : ℂ) else 0 := by
      have hclm := ContinuousLinearMap.iteratedDeriv_comp_left Complex.ofRealCLM
        ((contDiff_id.pow (2 * m)).contDiffAt (x := (0 : ℝ))) (i := i) le_rfl
      simp only [Function.comp_def, Complex.ofRealCLM_apply, id_eq] at hclm
      have hcomp : (fun x : ℝ ↦ ((x ^ (2 * m) : ℝ) : ℂ)) =
          fun x : ℝ ↦ (x : ℂ) ^ (2 * m) := by ext x; push_cast; rfl
      rw [← hcomp, hclm, iteratedDeriv_pow]
      split_ifs with him
      · subst him
        rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
        simp
      · by_cases hlt : i < 2 * m
        · rw [zero_pow (by omega), mul_zero, Complex.ofReal_zero]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
            Complex.ofReal_zero]
    rw [hpow_d]
    split_ifs with him
    · have hsub : k - i = 0 ∨ k - i = 1 := by omega
      rcases hsub with h0 | h1
      · rw [h0, iteratedDeriv_zero, hh0, mul_zero]
      · rw [h1, iteratedDeriv_one, hh1, mul_zero]
    · simp
  rw [hmul_zero, mul_zero]

/-- Leading asymptotic expansion for even sine powers $s = -2m$:
for $m \ge 1$,
$$\sum_{k=1}^{n-1} \sin^{2m}\left(\frac{\pi k}{n}\right)
  = \frac{1}{4^m} \binom{2m}{m} n + 2 \pi^{2m} \zeta(-2m) n^{-2m} + O(n^{-(2m + 1)}).$$ -/
theorem sum_Ico_sin_pow_even_asymptotic (m : ℕ) (hm : 1 ≤ m) :
    (fun n : ℕ ↦
      ((∑ k ∈ Finset.Ico 1 n, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m) : ℝ) : ℂ) -
        ((((2 * m).choose m : ℂ) / (4 : ℂ) ^ m) * (n : ℂ) +
          2 * (Real.pi : ℂ) ^ (2 * m) * riemannZeta (-((2 * m : ℕ) : ℂ)) *
            (n : ℂ) ^ (-((2 * m : ℕ) : ℂ))))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (m : ℝ) + 1))) := by
  set r : ℕ := m + 1
  set c : ℕ → ℂ := fun _ ↦ (Real.pi : ℂ) ^ (2 * m)
  set w : ℕ → ℂ := fun _ ↦ -((2 * m : ℕ) : ℂ)
  set f : ℝ → ℂ := fun x ↦ ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ)
  set g : ℝ → ℂ := fun x ↦
    f x - (Real.pi : ℂ) ^ (2 * m) * ((x : ℂ) ^ (2 * m) + ((1 - x : ℝ) : ℂ) ^ (2 * m))
  have hg_cd : ContDiff ℝ (2 * r : ℕ) g := by
    refine ((Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow _))).sub ?_
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_id).pow _).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).pow _))
  have hsym : ∀ x : ℝ, g (1 - x) = g x := by
    intro x
    simp only [g, f]
    have hsin_sym : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsin_sym, show (1 - (1 - x) : ℝ) = x by ring, add_comm]
  have hrel : ∀ x ∈ Ioo (0 : ℝ) 1,
      g x = f x -
        ∑ j ∈ ({0} : Finset ℕ), c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)) := by
    intro x _
    simp only [Finset.sum_singleton, g, c, w, neg_neg, Complex.cpow_natCast]
  have hg0 : g 0 = -∑ j ∈ ({0} : Finset ℕ), c j := by
    simp only [Finset.sum_singleton, g, f, c, mul_zero, Real.sin_zero,
      zero_pow (by omega : 2 * m ≠ 0), Complex.ofReal_zero, sub_zero, Complex.ofReal_one,
      one_pow, zero_add, mul_one, zero_sub]
  have hg_deriv : ∀ k ∈ Finset.Icc 1 r,
      iteratedDeriv (2 * k - 1) g 0 =
        -∑ j ∈ ({0} : Finset ℕ), c j * (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.sum_singleton, c, w] at hk ⊢
    have hdecomp : g =
        (fun x : ℝ ↦ ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ) -
          ((Real.pi : ℂ) * (x : ℂ)) ^ (2 * m)) -
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (2 * m) * ((1 - x : ℝ) : ℂ) ^ (2 * m)) := by
      ext x; simp only [g, f, Pi.sub_apply, mul_pow]; ring
    have hcd1 : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ) -
          ((Real.pi : ℂ) * (x : ℂ)) ^ (2 * m)) 0 :=
      ((Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow _)).sub
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_id)).pow _)).contDiffAt
    have hcd2 : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (2 * m) * ((1 - x : ℝ) : ℂ) ^ (2 * m)) 0 :=
      (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).pow _)).contDiffAt
    rw [hdecomp, iteratedDeriv_sub hcd1 hcd2,
      iteratedDeriv_sin_pi_pow_even_sub_zero m (2 * k - 1) (by omega), zero_sub]
    congr 1
    rw [iteratedDeriv_const_mul_field]
    have heq : (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (2 * m)) =
        fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-(-((2 * m : ℕ) : ℂ))) := by
      ext x; simp only [neg_neg, Complex.cpow_natCast]
    rw [heq, Asymptotics.iteratedDeriv_one_sub_cpow_neg (2 * k - 1) (-((2 * m : ℕ) : ℂ))
      (by norm_num : (0 : ℝ) < 1)]
    simp [Complex.one_cpow]
  have hf_int : IntervalIntegrable f volume 0 1 := by
    have hcont : Continuous f :=
      Complex.ofRealCLM.continuous.comp
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow _)
    exact hcont.intervalIntegrable 0 1
  have hint_f : ∫ x in (0 : ℝ)..1, f x = ((2 * m).choose m : ℂ) / (4 : ℂ) ^ m := by
    have hcont_r : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * m)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (2 * m)
    have hclm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM
      (hcont_r.intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.ofRealCLM_apply] at hclm
    rw [show ∫ x in (0 : ℝ)..1, f x =
      ∫ x in (0 : ℝ)..1, ((Real.sin (Real.pi * x) ^ (2 * m) : ℝ) : ℂ) from rfl,
      hclm, integral_sin_pi_pow_even]
    push_cast
    rfl
  have hmain := sin_asymptotic_cancel_sum (J := {0}) (c := c) (w := w) (f := f) (g := g)
    (r := r) (by omega) hg_cd hsym hrel hg0 hg_deriv
    (fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; subst hj
      simp only [w, Complex.neg_re, Complex.natCast_re, r]
      push_cast; linarith)
    (fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; subst hj
      intro h; have := congr_arg Complex.re h; simp [w] at this; linarith)
    (fun j hj ↦ by simp only [Finset.mem_singleton] at hj; subst hj; simp [w]; linarith) hf_int
  have hexp : 1 - (2 * r : ℝ) = -(2 * (m : ℝ) + 1) := by simp [r]; ring
  rw [hexp, hint_f] at hmain
  refine hmain.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  have hsum_cast : ((∑ k ∈ Finset.Ico 1 n,
      Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ico 1 n, f ((k : ℝ) / (n : ℝ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f]
    congr 3
    ring
  dsimp only
  rw [hsum_cast]
  simp only [Finset.sum_singleton, c, w]
  ring

end Papers.arxiv_2209_03590
