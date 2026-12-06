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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import PaperLib.Analysis.Asymptotics.ZetaEulerMaclaurin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Bernoulli
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Symmetric Euler–Maclaurin Engine for Sine-Power Asymptotics

Provides the symmetric Euler–Maclaurin / Hurwitz–Riemann zeta boundary cancellation lemma
`Papers.arxiv_2209_03590.sin_asymptotic_cancel_sum` used to derive the Sidi / Friedli–Karlsson /
Meiners–Vertman asymptotic expansions in Section 4 of Karlsson and Pallich (`arXiv:2209.03590`),
under standard Lean axioms.
-/

public section

open scoped Real BigOperators Topology Nat
open Complex Filter Set MeasureTheory Asymptotics

namespace Papers.arxiv_2209_03590

/-! ### 1. Symmetric Euler–Maclaurin Engine on $[0, 1]$ -/

/-- Complex Euler–Maclaurin remainder bound on $[0, n]$ for a symmetric function
$g : \mathbb{R} \to \mathbb{C}$ ($g(1 - x) = g(x)$) of class $C^{2r}$ ($r \ge 1$). -/
private lemma symmetric_euler_maclaurin_isBigO {g : ℝ → ℂ} {r : ℕ} (hr : 1 ≤ r)
    (hg : ContDiff ℝ (2 * r : ℕ) g) (hsym : ∀ x : ℝ, g (1 - x) = g x) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ))) -
        ((n : ℂ) * (∫ x in (0 : ℝ)..1, g x) - g 0 -
          ∑ k ∈ Finset.Icc 1 r,
            ((2 : ℂ) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
              iteratedDeriv (2 * k - 1) g 0 * (n : ℂ) ^ (-(2 * k - 1 : ℤ))))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * r : ℝ))) := by
  have hg_re : ContDiff ℝ (2 * r : ℕ) (fun x : ℝ ↦ (g x).re) :=
    Complex.reCLM.contDiff.comp hg
  have hg_im : ContDiff ℝ (2 * r : ℕ) (fun x : ℝ ↦ (g x).im) :=
    Complex.imCLM.contDiff.comp hg
  have hcont_re : Continuous (iteratedDeriv (2 * r) (fun x : ℝ ↦ (g x).re)) :=
    hg_re.continuous_iteratedDeriv (2 * r) le_rfl
  have hcont_im : Continuous (iteratedDeriv (2 * r) (fun x : ℝ ↦ (g x).im)) :=
    hg_im.continuous_iteratedDeriv (2 * r) le_rfl
  obtain ⟨Mre, hMre⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_re.continuousOn
  obtain ⟨Mim, hMim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_im.continuousOn
  set M : ℝ := max (max Mre Mim) 0
  have hMre' : ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv (2 * r) (fun y : ℝ ↦ (g y).re) x| ≤ M := by
    intro x hx
    have h1 : |iteratedDeriv (2 * r) (fun y : ℝ ↦ (g y).re) x| ≤ Mre := by
      simpa [Real.norm_eq_abs] using hMre x hx
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMim' : ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv (2 * r) (fun y : ℝ ↦ (g y).im) x| ≤ M := by
    intro x hx
    have h1 : |iteratedDeriv (2 * r) (fun y : ℝ ↦ (g y).im) x| ≤ Mim := by
      simpa [Real.norm_eq_abs] using hMim x hx
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hre_deriv (m : ℕ) (hm : m ≤ 2 * r) (x : ℝ) :
      iteratedDeriv m (fun y : ℝ ↦ (g y).re) x = (iteratedDeriv m g x).re := by
    have h := ContinuousLinearMap.iteratedDeriv_comp_left Complex.reCLM
      (hg.contDiffAt (x := x)) (i := m) (by exact_mod_cast hm)
    simpa [Function.comp_def] using h
  have him_deriv (m : ℕ) (hm : m ≤ 2 * r) (x : ℝ) :
      iteratedDeriv m (fun y : ℝ ↦ (g y).im) x = (iteratedDeriv m g x).im := by
    have h := ContinuousLinearMap.iteratedDeriv_comp_left Complex.imCLM
      (hg.contDiffAt (x := x)) (i := m) (by exact_mod_cast hm)
    simpa [Function.comp_def] using h
  have hreal_bound : ∀ fR : ℝ → ℝ, ContDiff ℝ (2 * r : ℕ) fR →
      (∀ x, fR (1 - x) = fR x) →
      (∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv (2 * r) fR x| ≤ M) →
      ∀ n : ℕ, 1 ≤ n →
        |(∑ k ∈ Finset.Ico 1 n, fR ((k : ℝ) / (n : ℝ))) -
          ((n : ℝ) * (∫ x in (0 : ℝ)..1, fR x) - fR 0 -
            ∑ k ∈ Finset.Icc 1 r,
              (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
                iteratedDeriv (2 * k - 1) fR 0 * (n : ℝ) ^ (-(2 * k - 1 : ℤ)))| ≤
          (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
            (n : ℝ) ^ (1 - (2 * r : ℝ)) := by
    intro fR hfR hfR_sym hfR_M n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    set psi : ℝ → ℝ := fun t ↦ fR ((n : ℝ)⁻¹ * t)
    have hpsi : ContDiff ℝ (2 * r : ℕ) psi :=
      hfR.comp (contDiff_const.mul contDiff_id)
    have hpsi_deriv (m : ℕ) (t : ℝ) :
        iteratedDeriv m psi t = ((n : ℝ)⁻¹) ^ m * iteratedDeriv m fR ((n : ℝ)⁻¹ * t) := by
      have h := congr_fun (TauCeti.iteratedDeriv_comp_mul_left m ((n : ℝ)⁻¹) fR) t
      simpa [psi, smul_eq_mul] using h
    have hpsi_M : ∀ t ∈ Icc ((0 : ℤ) : ℝ) ((n : ℤ) : ℝ),
        |iteratedDeriv (2 * r) psi t| ≤ ((n : ℝ)⁻¹) ^ (2 * r) * M := by
      intro t ht
      rw [hpsi_deriv, abs_mul, abs_pow, abs_inv, abs_of_pos hn_pos]
      have hmem : (n : ℝ)⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
        simp only [Int.cast_zero, Int.cast_natCast, mem_Icc] at ht ⊢
        constructor
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)) ht.1
        · rw [inv_mul_le_one₀ hn_pos]
          exact ht.2
      exact mul_le_mul_of_nonneg_left (hfR_M _ hmem) (by positivity)
    have hem := Asymptotics.abs_euler_maclaurin_remainder_iteratedDeriv_le
      (f := psi) (m := 2 * r) (by omega) (a := (0 : ℤ)) (b := (n : ℤ))
      (Mm := ((n : ℝ)⁻¹) ^ (2 * r) * M) (by exact_mod_cast (Nat.zero_le n)) hpsi hpsi_M
    have hsum_eq : ∑ j ∈ Finset.Ioc (0 : ℤ) (n : ℤ), psi (j : ℝ) =
        (∑ k ∈ Finset.Ico 1 n, fR ((k : ℝ) / (n : ℝ))) + fR 1 := by
      have hnat : ∑ j ∈ Finset.Ioc (0 : ℤ) (n : ℤ), psi (j : ℝ) =
          ∑ k ∈ Finset.Icc 1 n, fR ((k : ℝ) / (n : ℝ)) := by
        refine Finset.sum_nbij (fun j : ℤ ↦ j.toNat) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_Ioc] at hj₁ hj₂
          dsimp only at heq
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨(k : ℤ), ?_, by simp⟩
          simp only [Finset.mem_coe, Finset.mem_Ioc]
          omega
        · intro j hj
          simp only [Finset.mem_Ioc] at hj
          have hcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
            have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hcast, div_eq_inv_mul]
      rw [hnat, ← Finset.insert_right_Ico hn, Finset.sum_insert (by simp),
        div_self hn_ne, add_comm]
    have hint_eq : ∫ t in ((0 : ℤ) : ℝ)..((n : ℤ) : ℝ), psi t =
        (n : ℝ) * ∫ x in (0 : ℝ)..1, fR x := by
      simp only [Int.cast_zero, Int.cast_natCast, psi]
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (n : ℝ))
        (c := (n : ℝ)⁻¹) fR
      simp only [mul_zero, inv_mul_cancel₀ hn_ne, inv_inv, smul_eq_mul] at hcomp
      exact hcomp (inv_ne_zero hn_ne)
    have hfR1 : fR 1 = fR 0 := by simpa using hfR_sym 0
    have hfR_deriv_sym (m : ℕ) : iteratedDeriv m fR 1 = (-1 : ℝ) ^ m * iteratedDeriv m fR 0 := by
      have h1 : iteratedDeriv m (fun x : ℝ ↦ fR (1 - x)) 0 = iteratedDeriv m fR 0 := by
        congr 1; ext x; exact hfR_sym x
      have h2 : iteratedDeriv m (fun x : ℝ ↦ fR (1 - x)) 0 =
          (-1 : ℝ) ^ m * iteratedDeriv m fR 1 := by
        have hcomp : (fun x : ℝ ↦ fR (1 - x)) = (fun x : ℝ ↦ (fun y : ℝ ↦ fR (y + 1)) (-x)) := by
          ext x; ring_nf
        rw [hcomp]
        have hneg := iteratedDeriv_comp_neg m (fun y : ℝ ↦ fR (y + 1)) (0 : ℝ)
        rw [neg_zero, smul_eq_mul] at hneg
        rw [hneg]
        have hshift : iteratedDeriv m (fun y : ℝ ↦ fR (y + 1)) 0 = iteratedDeriv m fR 1 := by
          have := congr_fun (iteratedDeriv_comp_add_const (n := m) (f := fR) (s := (1 : ℝ))) 0
          simpa using this
        rw [hshift]
      have h3 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * iteratedDeriv m fR 1) =
          (-1 : ℝ) ^ m * iteratedDeriv m fR 0 := by rw [← h2, h1]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul] at h3
      exact h3
    have hbern_sum : ∑ j ∈ Finset.Icc 2 (2 * r),
        ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ)) *
          (iteratedDeriv (j - 1) psi (n : ℝ) - iteratedDeriv (j - 1) psi (0 : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 r,
          (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
            iteratedDeriv (2 * k - 1) fR 0 * (n : ℝ) ^ (-(2 * k - 1 : ℤ))) := by
      have hfilt : ∑ j ∈ Finset.Icc 2 (2 * r),
          ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ)) *
            (iteratedDeriv (j - 1) psi (n : ℝ) - iteratedDeriv (j - 1) psi (0 : ℝ)) =
          ∑ j ∈ (Finset.Icc 2 (2 * r)).filter Even,
            ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ)) *
              (iteratedDeriv (j - 1) psi (n : ℝ) - iteratedDeriv (j - 1) psi (0 : ℝ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
        simp only [Finset.mem_filter, hj, true_and, Nat.not_even_iff_odd] at hnot
        simp only [Finset.mem_Icc] at hj
        have hb0 : bernoulli j = 0 := bernoulli_eq_zero_of_odd hnot (by omega)
        simp [hb0]
      rw [hfilt]
      have hbij : ∑ j ∈ (Finset.Icc 2 (2 * r)).filter Even,
          ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ)) *
            (iteratedDeriv (j - 1) psi (n : ℝ) - iteratedDeriv (j - 1) psi (0 : ℝ)) =
          ∑ k ∈ Finset.Icc 1 r,
            ((-1 : ℝ) ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
              (iteratedDeriv (2 * k - 1) psi (n : ℝ) - iteratedDeriv (2 * k - 1) psi (0 : ℝ)) := by
        symm
        refine Finset.sum_nbij (fun k ↦ 2 * k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
        · intro k₁ _ k₂ _ heq
          dsimp only at heq
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj.2 with ⟨k, rfl⟩
          refine ⟨k, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · intro k _
          rfl
      rw [hbij, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      rw [hpsi_deriv, hpsi_deriv, mul_zero, inv_mul_cancel₀ hn_ne, hfR_deriv_sym]
      have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := Odd.neg_one_pow ⟨k - 1, by omega⟩
      have heven : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by omega⟩
      have hpow_z : ((n : ℝ)⁻¹) ^ (2 * k - 1) = (n : ℝ) ^ (-(2 * k - 1 : ℤ)) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      rw [hodd, heven, hpow_z]
      ring
    have hrhs_eq : (((n : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) *
        (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ)) * (((n : ℝ)⁻¹) ^ (2 * r) * M) =
        (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
          (n : ℝ) ^ (1 - (2 * r : ℝ)) := by
      simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
      have hrpow : (n : ℝ) * ((n : ℝ)⁻¹) ^ (2 * r) = (n : ℝ) ^ (1 - (2 * r : ℝ)) := by
        calc
          (n : ℝ) * ((n : ℝ)⁻¹) ^ (2 * r)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((2 * r : ℕ) : ℝ)) := by
                rw [Real.rpow_one, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hn_pos)]
          _ = (n : ℝ) ^ ((1 : ℝ) + -((2 * r : ℕ) : ℝ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (1 - (2 * r : ℝ)) := by congr 1; push_cast; ring
      calc
        (n : ℝ) * (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ)) *
            (((n : ℝ)⁻¹) ^ (2 * r) * M)
            = (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
                ((n : ℝ) * ((n : ℝ)⁻¹) ^ (2 * r)) := by ring
        _ = (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
              (n : ℝ) ^ (1 - (2 * r : ℝ)) := by rw [hrpow]
    have hpsin : psi (n : ℝ) = fR 1 := by simp [psi, inv_mul_cancel₀ hn_ne]
    have hpsi0 : psi (0 : ℝ) = fR 0 := by simp [psi]
    rw [hsum_eq, hint_eq, hrhs_eq, Int.cast_natCast, Int.cast_zero,
      hpsin, hpsi0, hfR1, hbern_sum] at hem
    have hdiff :
        (∑ k ∈ Finset.Ico 1 n, fR ((k : ℝ) / (n : ℝ))) -
          ((n : ℝ) * (∫ x in (0 : ℝ)..1, fR x) - fR 0 -
            ∑ k ∈ Finset.Icc 1 r,
              (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
                iteratedDeriv (2 * k - 1) fR 0 * (n : ℝ) ^ (-(2 * k - 1 : ℤ))) =
        (∑ k ∈ Finset.Ico 1 n, fR ((k : ℝ) / (n : ℝ))) + fR 0 -
          (n : ℝ) * (∫ x in (0 : ℝ)..1, fR x) - (fR 0 - fR 0) / 2 -
          -(∑ k ∈ Finset.Icc 1 r,
            (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
              iteratedDeriv (2 * k - 1) fR 0 * (n : ℝ) ^ (-(2 * k - 1 : ℤ))) := by ring
    rw [hdiff]
    exact hem
  set C : ℝ := 2 * (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M)
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  set z : ℂ :=
    (∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ))) -
      ((n : ℂ) * (∫ x in (0 : ℝ)..1, g x) - g 0 -
        ∑ k ∈ Finset.Icc 1 r,
          ((2 : ℂ) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            iteratedDeriv (2 * k - 1) g 0 * (n : ℂ) ^ (-(2 * k - 1 : ℤ)))
  have hre_int : (∫ x in (0 : ℝ)..1, (g x).re) = (∫ x in (0 : ℝ)..1, g x).re := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      ((hg.continuous.intervalIntegrable (μ := volume) (0 : ℝ) 1))
    simpa [Function.comp_def] using h
  have him_int : (∫ x in (0 : ℝ)..1, (g x).im) = (∫ x in (0 : ℝ)..1, g x).im := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
      ((hg.continuous.intervalIntegrable (μ := volume) (0 : ℝ) 1))
    simpa [Function.comp_def] using h
  have hz_re : z.re =
      (∑ k ∈ Finset.Ico 1 n, (g ((k : ℝ) / (n : ℝ))).re) -
        ((n : ℝ) * (∫ x in (0 : ℝ)..1, (g x).re) - (g 0).re -
          ∑ k ∈ Finset.Icc 1 r,
            (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
              iteratedDeriv (2 * k - 1) (fun y : ℝ ↦ (g y).re) 0 *
              (n : ℝ) ^ (-(2 * k - 1 : ℤ))) := by
    simp only [z, Complex.sub_re, Complex.re_sum, hre_int]
    have hmuln : ((n : ℂ) * ∫ x in (0 : ℝ)..1, g x).re =
        (n : ℝ) * (∫ x in (0 : ℝ)..1, g x).re := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hmuln]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [hre_deriv (2 * k - 1) (by omega) 0]
    have h1 : (((2 : ℂ) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        iteratedDeriv (2 * k - 1) g 0 * (n : ℂ) ^ (-(2 * k - 1 : ℤ))) =
        ((((2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (n : ℝ) ^ (-(2 * k - 1 : ℤ)) : ℝ) : ℂ)) * iteratedDeriv (2 * k - 1) g 0 := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
    ring
  have hz_im : z.im =
      (∑ k ∈ Finset.Ico 1 n, (g ((k : ℝ) / (n : ℝ))).im) -
        ((n : ℝ) * (∫ x in (0 : ℝ)..1, (g x).im) - (g 0).im -
          ∑ k ∈ Finset.Icc 1 r,
            (2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
              iteratedDeriv (2 * k - 1) (fun y : ℝ ↦ (g y).im) 0 *
              (n : ℝ) ^ (-(2 * k - 1 : ℤ))) := by
    simp only [z, Complex.sub_im, Complex.im_sum, him_int]
    have hmuln : ((n : ℂ) * ∫ x in (0 : ℝ)..1, g x).im =
        (n : ℝ) * (∫ x in (0 : ℝ)..1, g x).im := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    rw [hmuln]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [him_deriv (2 * k - 1) (by omega) 0]
    have h1 : (((2 : ℂ) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        iteratedDeriv (2 * k - 1) g 0 * (n : ℂ) ^ (-(2 * k - 1 : ℤ))) =
        ((((2 * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (n : ℝ) ^ (-(2 * k - 1 : ℤ)) : ℝ) : ℂ)) * iteratedDeriv (2 * k - 1) g 0 := by
      push_cast; ring
    rw [h1, Complex.im_ofReal_mul]
    ring
  have hbre := hreal_bound (fun x ↦ (g x).re) hg_re (fun x ↦ by rw [hsym x]) hMre' n hn
  have hbim := hreal_bound (fun x ↦ (g x).im) hg_im (fun x ↦ by rw [hsym x]) hMim' n hn
  rw [← hz_re] at hbre
  rw [← hz_im] at hbim
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    ‖z‖ ≤ |z.re| + |z.im| := hnorm_le
    _ ≤ (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
          (n : ℝ) ^ (1 - (2 * r : ℝ)) +
        (bernoulliPolyBound (2 * r) / ((2 * r).factorial : ℝ) * M) *
          (n : ℝ) ^ (1 - (2 * r : ℝ)) := add_le_add hbre hbim
    _ = C * (n : ℝ) ^ (1 - (2 * r : ℝ)) := by simp [C]; ring

/-- Exact cancellation identity combining `symmetric_euler_maclaurin_isBigO` (order `2r`) with
`Asymptotics.sum_Ico_cpow_neg_sub_zeta_isBigO` (order `2(r+1)`), absorbing the extra `(r+1)`-th
Bernoulli boundary term of order `n^{-(2r+1)}` into `O(n^{1 - 2r})`. This only requires
`-(2r + 1) < (w j).re` rather than `1 - 2r < (w j).re`. -/
theorem sin_asymptotic_cancel_sum {J : Finset ℕ} {c w : ℕ → ℂ} {f g : ℝ → ℂ} {r : ℕ}
    (hr : 1 ≤ r) (hg : ContDiff ℝ (2 * r : ℕ) g) (hsym : ∀ x : ℝ, g (1 - x) = g x)
    (hrel : ∀ x ∈ Ioo (0 : ℝ) 1,
      g x = f x - ∑ j ∈ J, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)))
    (hg0 : g 0 = -∑ j ∈ J, c j)
    (hg_deriv : ∀ k ∈ Finset.Icc 1 r,
      iteratedDeriv (2 * k - 1) g 0 =
        -∑ j ∈ J, c j * (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j))
    (hw_re : ∀ j ∈ J, 1 - (2 * (r + 1) : ℝ) < (w j).re)
    (hw_ne : ∀ j ∈ J, w j ≠ 1)
    (hw_int : ∀ j ∈ J, (w j).re < 1)
    (hf_int : IntervalIntegrable f volume 0 1) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Ico 1 n, f ((k : ℝ) / (n : ℝ))) -
        ((n : ℂ) * (∫ x in (0 : ℝ)..1, f x) +
          2 * ∑ j ∈ J, c j * riemannZeta (w j) * (n : ℂ) ^ (w j)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * r : ℝ))) := by
  have hem_g := symmetric_euler_maclaurin_isBigO hr hg hsym
  have hzeta_term : ∀ j ∈ J,
      (fun n : ℕ ↦
        2 * c j * (n : ℂ) ^ (w j) *
          ((∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j)) -
            (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
              (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
              ∑ k ∈ Finset.Icc 1 r,
                ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                  (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                  (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * r : ℝ))) := by
    intro j hj
    have hz := Asymptotics.sum_Ico_cpow_neg_sub_zeta_isBigO (r + 1) (by omega)
      (by simpa using hw_re j hj) (hw_ne j hj)
    have hmul :
        (fun n : ℕ ↦
          (2 * c j * (n : ℂ) ^ (w j)) *
            ((∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j)) -
              (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
                (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
                ∑ k ∈ Finset.Icc 1 (r + 1),
                  ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                    (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                    (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))))
          =O[atTop] (fun n : ℕ ↦ (2 * c j * (n : ℂ) ^ (w j)) *
            (((n : ℝ) ^ (-((w j).re + (2 * (r + 1 : ℕ) : ℝ) - 1)) : ℝ) : ℂ)) := by
      have hzC :
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w j)) -
              (riemannZeta (w j) - (N : ℂ) ^ (1 - w j) / (w j - 1) -
                (1 / 2 : ℂ) * (N : ℂ) ^ (-w j) -
                ∑ k ∈ Finset.Icc 1 (r + 1),
                  ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                    (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                    (N : ℂ) ^ (-(w j + (2 * k - 1 : ℕ)))))
            =O[atTop] (fun N : ℕ ↦
              (((N : ℝ) ^ (-((w j).re + (2 * (r + 1 : ℕ) : ℝ) - 1)) : ℝ) : ℂ)) := by
        refine hz.trans ?_
        refine IsBigO.of_bound 1 (Eventually.of_forall fun N ↦ ?_)
        simp
      exact (isBigO_refl (fun n : ℕ ↦ 2 * c j * (n : ℂ) ^ (w j)) atTop).mul hzC
    have htail :
        (fun n : ℕ ↦
          2 * c j * (n : ℂ) ^ (w j) *
            ((∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j)) -
              (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
                (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
                ∑ k ∈ Finset.Icc 1 (r + 1),
                  ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                    (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                    (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * r : ℝ))) := by
      refine hmul.trans ?_
      refine IsBigO.of_bound ‖2 * c j‖ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, norm_mul, Complex.norm_real,
        show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _),
        mul_assoc, ← Real.rpow_add hn_pos]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    set extra : ℂ :=
      2 * c j * ((bernoulli (2 * (r + 1)) : ℂ) / ((2 * (r + 1)).factorial : ℂ)) *
        (_root_.ascPochhammer ℂ (2 * (r + 1) - 1)).eval (w j)
    have hextra :
        (fun n : ℕ ↦ extra * (n : ℂ) ^ (-(2 * r + 1 : ℤ)))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * r : ℝ))) := by
      refine IsBigO.of_bound ‖extra‖ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, norm_zpow, Complex.norm_natCast,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _),
        show -(2 * r + 1 : ℤ) = -((2 * r + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hn_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    refine (htail.sub hextra).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp
    have hpow_extra :
        (n : ℂ) ^ (w j) * (n : ℂ) ^ (-(w j + ((2 * (r + 1) - 1 : ℕ) : ℂ))) =
          (n : ℂ) ^ (-(2 * r + 1 : ℤ)) := by
      rw [← Complex.cpow_add _ _ hnC,
        show w j + -(w j + ((2 * (r + 1) - 1 : ℕ) : ℂ)) = -(((2 * r + 1 : ℕ) : ℂ)) by
          rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]; ring,
        Complex.cpow_neg, Complex.cpow_natCast,
        show -(2 * r + 1 : ℤ) = -((2 * r + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    dsimp only
    rw [hIcc, Finset.sum_insert hnotmem]
    have hmul_extra :
        2 * c j * (n : ℂ) ^ (w j) *
          ((bernoulli (2 * (r + 1)) : ℂ) / ((2 * (r + 1)).factorial : ℂ) *
            (_root_.ascPochhammer ℂ (2 * (r + 1) - 1)).eval (w j) *
            (n : ℂ) ^ (-(w j + ((2 * (r + 1) - 1 : ℕ) : ℂ)))) =
        extra * (n : ℂ) ^ (-(2 * r + 1 : ℤ)) := by
      rw [← hpow_extra]
      simp only [extra]
      ring
    have hdiff :
        2 * c j * (n : ℂ) ^ (w j) *
          (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j) -
            (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
              (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
              ((bernoulli (2 * (r + 1)) : ℂ) / ((2 * (r + 1)).factorial : ℂ) *
                (_root_.ascPochhammer ℂ (2 * (r + 1) - 1)).eval (w j) *
                (n : ℂ) ^ (-(w j + ((2 * (r + 1) - 1 : ℕ) : ℂ))) +
              ∑ k ∈ Finset.Icc 1 r,
                ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                  (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                  (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ)))))) -
          extra * (n : ℂ) ^ (-(2 * r + 1 : ℤ)) =
        2 * c j * (n : ℂ) ^ (w j) *
          (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j) -
            (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
              (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
              ∑ k ∈ Finset.Icc 1 r,
                ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                  (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                  (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))) := by
      linear_combination hmul_extra
    exact hdiff
  have htot := hem_g.add (IsBigO.sum hzeta_term)
  have hint_g : ∫ x in (0 : ℝ)..1, g x =
      (∫ x in (0 : ℝ)..1, f x) - ∑ j ∈ J, (2 : ℂ) * c j / (1 - w j) := by
    have hpow_int : ∀ j ∈ J,
        IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (-w j)) volume 0 1 ∧
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (-w j) = (1 - w j)⁻¹ := by
      intro j hj
      have hre : -1 < (-w j).re := by simp; linarith [hw_int j hj]
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (-w j)) volume 0 1 := by
        have hdom : IntervalIntegrable (fun x : ℝ ↦ x ^ (-w j).re) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' hre
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hdom ⊢
        refine hdom.mono' ?_ ?_
        · have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-w j)) (Ioo (0 : ℝ) 1) := by
            intro x hx
            have hx0 : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx.1)
            exact ((_root_.continuousAt_cpow_const hx0).comp
              Complex.continuous_ofReal.continuousAt).continuousWithinAt
          exact hcont.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      refine ⟨hint1, ?_⟩
      have hval := integral_cpow (a := (0 : ℝ)) (b := 1) (r := -w j) (Or.inl hre)
      have h0 : ((0 : ℝ) : ℂ) ^ (-w j + 1) = 0 := by
        rw [Complex.ofReal_zero, Complex.zero_cpow]
        intro h
        have := congr_arg Complex.re h
        simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at this
        linarith [hw_int j hj]
      simp only [Complex.ofReal_one, Complex.one_cpow, h0, sub_zero] at hval
      rw [hval, one_div, show -w j + 1 = 1 - w j by ring]
    have h1sub_int : ∀ j ∈ J,
        IntervalIntegrable (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-w j)) volume 0 1 ∧
        ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) ^ (-w j) = (1 - w j)⁻¹ := by
      intro j hj
      have ⟨hint1, hval1⟩ := hpow_int j hj
      refine ⟨?_, ?_⟩
      · have hsym_int := (hint1.comp_sub_left 1).symm
        simpa [sub_zero, sub_self] using hsym_int
      · have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
          (f := fun x : ℝ ↦ (x : ℂ) ^ (-w j)) 1
        simpa [sub_zero, sub_self, hval1] using hcomp
    have hsum_int_val : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ J) →
        IntervalIntegrable
          (fun x : ℝ ↦ ∑ j ∈ S, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)))
          volume 0 1 ∧
        ∫ x in (0 : ℝ)..1, (∑ j ∈ S, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j))) =
          ∑ j ∈ S, (2 : ℂ) * c j / (1 - w j) := by
      intro S hS
      classical
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty, intervalIntegral.integral_zero]
        exact ⟨intervalIntegrable_const, trivial⟩
      | @insert a S ha ih =>
        have haJ : a ∈ J := hS a (Finset.mem_insert_self a S)
        have hSJ : ∀ j ∈ S, j ∈ J := fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
        obtain ⟨hS_int, hS_val⟩ := ih hSJ
        have ha_int : IntervalIntegrable
            (fun x : ℝ ↦ c a * ((x : ℂ) ^ (-w a) + ((1 - x : ℝ) : ℂ) ^ (-w a))) volume 0 1 :=
          ((hpow_int a haJ).1.add (h1sub_int a haJ).1).const_mul (c a)
        have hfun : (fun x : ℝ ↦ ∑ j ∈ insert a S,
            c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j))) =
            fun x : ℝ ↦ c a * ((x : ℂ) ^ (-w a) + ((1 - x : ℝ) : ℂ) ^ (-w a)) +
              ∑ j ∈ S, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)) := by
          ext x; exact Finset.sum_insert ha
        rw [hfun]
        refine ⟨ha_int.add hS_int, ?_⟩
        rw [intervalIntegral.integral_add ha_int hS_int, hS_val, Finset.sum_insert ha,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hpow_int a haJ).1 (h1sub_int a haJ).1,
          (hpow_int a haJ).2, (h1sub_int a haJ).2]
        ring
    obtain ⟨hsum_int, hsum_val⟩ := hsum_int_val J (fun _ h ↦ h)
    have hcongr_int : ∫ x in (0 : ℝ)..1, g x =
        ∫ x in (0 : ℝ)..1,
          (f x - ∑ j ∈ J, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j))) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hrel
    rw [hcongr_int, intervalIntegral.integral_sub hf_int hsum_int, hsum_val]
  refine htot.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_split : ∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ)) =
      (∑ k ∈ Finset.Ico 1 n, f ((k : ℝ) / (n : ℝ))) -
        ∑ j ∈ J, 2 * c j * (n : ℂ) ^ (w j) * ∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j) := by
    have hpt : ∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ)) =
        ∑ k ∈ Finset.Ico 1 n, (f ((k : ℝ) / (n : ℝ)) -
          ∑ j ∈ J, c j * ((((k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (-w j) +
            ((1 - (k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (-w j))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      refine hrel _ ⟨div_pos (Nat.cast_pos.mpr (by omega)) hn_pos, ?_⟩
      rw [div_lt_one hn_pos]
      exact_mod_cast hk.2
    rw [hpt, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.Ico 1 n, (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (-w j) =
        (n : ℂ) ^ (w j) * ∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, Complex.ofReal_mul]
      rw [hdiv, Complex.mul_cpow_ofReal_nonneg (le_of_lt hk_pos) (inv_nonneg.mpr (le_of_lt hn_pos))]
      have hinv : (((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (-w j) = (n : ℂ) ^ (w j) := by
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
        have harg : ((n : ℝ) : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg (le_of_lt hn_pos)]
          exact Real.pi_ne_zero.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h harg), Complex.cpow_neg, inv_inv]
        push_cast
        rfl
      rw [hinv, mul_comm]
      simp
    have h2 : ∑ k ∈ Finset.Ico 1 n, ((1 - (k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (-w j) =
        ∑ k ∈ Finset.Ico 1 n, (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (-w j) := by
      refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨n - k, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        congr 2
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hsub]
        field_simp [ne_of_gt hn_pos]
    rw [h2, h1]
    ring
  have hcpow_cancel : ∀ j ∈ J,
      (n : ℂ) ^ (w j) * (n : ℂ) ^ (1 - w j) = (n : ℂ) ∧
      (n : ℂ) ^ (w j) * (n : ℂ) ^ (-w j) = 1 ∧
      ∀ k ∈ Finset.Icc 1 r,
        (n : ℂ) ^ (w j) * (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))) = (n : ℂ) ^ (-(2 * k - 1 : ℤ)) := by
    intro j _
    refine ⟨?_, ?_, ?_⟩
    · rw [← Complex.cpow_add _ _ hnC, show w j + (1 - w j) = 1 by ring, Complex.cpow_one]
    · rw [← Complex.cpow_add _ _ hnC, add_neg_cancel, Complex.cpow_zero]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← Complex.cpow_add _ _ hnC,
        show w j + -(w j + ((2 * k - 1 : ℕ) : ℂ)) = -(((2 * k - 1 : ℕ) : ℂ)) by ring,
        Complex.cpow_neg, Complex.cpow_natCast,
        show (-(2 * k - 1 : ℤ)) = -((2 * k - 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
  have hbern_cancel :
      ∑ k ∈ Finset.Icc 1 r,
        ((2 : ℂ) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          iteratedDeriv (2 * k - 1) g 0 * (n : ℂ) ^ (-(2 * k - 1 : ℤ)) =
      -(∑ j ∈ J, ∑ k ∈ Finset.Icc 1 r,
        2 * c j * ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
          ((n : ℂ) ^ (w j) * (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hg_deriv k hk, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hcpow_cancel j hj).2.2 k hk]
    ring
  have hzeta_expand :
      ∑ j ∈ J, 2 * c j * (n : ℂ) ^ (w j) *
        ((∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j)) -
          (riemannZeta (w j) - (n : ℂ) ^ (1 - w j) / (w j - 1) -
            (1 / 2 : ℂ) * (n : ℂ) ^ (-w j) -
            ∑ k ∈ Finset.Icc 1 r,
              ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
                (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
                (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))) =
      (∑ j ∈ J, 2 * c j * (n : ℂ) ^ (w j) * ∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-w j)) -
        2 * (∑ j ∈ J, c j * riemannZeta (w j) * (n : ℂ) ^ (w j)) -
        (n : ℂ) * (∑ j ∈ J, (2 : ℂ) * c j / (1 - w j)) +
        (∑ j ∈ J, c j) +
        (∑ j ∈ J, ∑ k ∈ Finset.Icc 1 r,
          2 * c j * ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
            ((n : ℂ) ^ (w j) * (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 := (hcpow_cancel j hj).1
    have h2 := (hcpow_cancel j hj).2.1
    have hsub : w j - 1 = -(1 - w j) := by ring
    have hdiv : (n : ℂ) ^ (w j) * ((n : ℂ) ^ (1 - w j) / (w j - 1)) = -(n : ℂ) / (1 - w j) := by
      rw [mul_div_assoc', h1, hsub, div_neg, neg_div]
    rw [mul_sub, mul_sub, mul_sub, mul_sub]
    have ht1 : 2 * c j * (n : ℂ) ^ (w j) * ((n : ℂ) ^ (1 - w j) / (w j - 1)) =
        -(n : ℂ) * ((2 : ℂ) * c j / (1 - w j)) := by
      rw [mul_assoc (2 * c j), hdiv]
      ring
    have ht2 : 2 * c j * (n : ℂ) ^ (w j) * ((1 / 2 : ℂ) * (n : ℂ) ^ (-w j)) = c j := by
      calc
        2 * c j * (n : ℂ) ^ (w j) * ((1 / 2 : ℂ) * (n : ℂ) ^ (-w j))
            = c j * ((n : ℂ) ^ (w j) * (n : ℂ) ^ (-w j)) := by ring
        _ = c j := by rw [h2, mul_one]
    have ht3 : 2 * c j * (n : ℂ) ^ (w j) *
        (∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
            (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ))))) =
        ∑ k ∈ Finset.Icc 1 r,
          2 * c j * ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) *
            ((n : ℂ) ^ (w j) * (n : ℂ) ^ (-(w j + (2 * k - 1 : ℕ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [ht1, ht2, ht3]
    ring
  dsimp only
  rw [Finset.sum_apply, hsum_split, hint_g, hg0, hbern_cancel, hzeta_expand]
  ring


end Papers.arxiv_2209_03590
