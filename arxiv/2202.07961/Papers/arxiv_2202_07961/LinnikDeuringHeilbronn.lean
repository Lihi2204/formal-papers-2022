module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.LandauPageRegion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Deriv
import Papers.arxiv_2202_07961.LandauPage
import Papers.arxiv_2202_07961.LinnikDerivBounds
import Papers.arxiv_2202_07961.PrimeDensityGRH
import Papers.arxiv_2202_07961.SelbergQuadraticPrime
import Papers.arxiv_2202_07961.TuranPowerSum
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero

/-!
# Effective Deuring–Heilbronn Zero Repulsion (`arXiv:2202.07961`)

This module proves the effective Deuring–Heilbronn zero-repulsion phenomenon (Linnik's second
principle) for Dirichlet `L`-functions modulo `N`, combining:

- Turán's second main theorem (`TuranPowerSum.lean`),
- the log-free `k`-th derivative local zero-sum approximation (`LandauPage.lean`),
- the `L`-series derivative and prime-sum tail bounds (`LinnikDerivBounds.lean`),
- the Selberg sieve upper bound on primes weighted by `1 + χ₁(p)` (`SelbergQuadraticPrime.lean`),
- and Dirichlet's effective lower bound `1 - β₁ ≥ log φ / (648 q₁)` (`TauCeti`).

## Main results

- `exists_deuring_heilbronn`: effective Deuring–Heilbronn zero repulsion across all characters
  modulo `N` up to height `T ≥ 2`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex Filter Topology MeasureTheory ArithmeticFunction
open scoped BigOperators Real

namespace Papers.arxiv_2202_07961

/-! ### 1. Dirichlet-series derivative upper bound for `L(s, χ) * L(s, χ * χ₁)` -/

/-- Upper bound on the `k`-th logarithmic derivative sum for `L(s, χ)` and `L(s, χ * χ₁)` at
`s₀ = (1 + η) + i γ₀`, splitting into non-primes, imprimitive primes `p ∣ N`, small primes
`p ≤ C_sel * q₁ ^ 32`, and large primes bounded by the Selberg sieve. -/
private lemma dh_deriv_series_upper {N : ℕ} [NeZero N] {C_H C_sel ℒ β₁ γ₀ η : ℝ} {k : ℕ}
    (hCH_pos : 0 < C_H)
    (hCH : ∀ (L : StandardLData) {s : ℂ}, 1 < s.re → s.re ≤ 2 → ∀ (S : Finset ℂ),
      (negLogDerivL L.data s).re ≤ (L.poleOrderAtOne : ℝ) * (s - 1)⁻¹.re +
        C_H * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|s.im| + 2)) -
        ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re)
    (hCsel1 : 1 ≤ C_sel)
    (hSel : ∀ {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁),
      χ₁.IsPrimitive → χ₁.IsQuadratic → χ₁ ≠ 1 →
      ∀ {β₁ : ℝ}, 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
      ∀ {X : ℝ}, C_sel * (q₁ : ℝ) ^ 32 ≤ X →
        ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (1 + (χ₁ p).re) ≤
          4 * (1 - β₁) * X)
    (χ₁ χ : DirichletCharacter ℂ N) (hχ₁_ne : χ₁ ≠ 1) (hχ₁_quad : χ₁.IsQuadratic)
    (hβ₁_lo : 3 / 4 ≤ β₁) (hβ₁_hi : β₁ < 1)
    (hβ₁_zero : (dirichletPrimLData χ₁).data.entireCompletion (β₁ : ℂ) = 0)
    (hlogN_le_ℒ : Real.log (N : ℝ) ≤ ℒ)
    (hη_pos : 0 < η) (hη_le40 : η ≤ 1 / 40) (hk_pos : 1 ≤ k)
    (hmax_log : η * Real.log (max (C_sel * (χ₁.conductor : ℝ) ^ 32) (N : ℝ)) ≤ (k : ℝ) / 30) :
    let L₁ := dirichletPrimLData χ
    let L₂ := dirichletPrimLData (χ * χ₁)
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ₀ : ℂ) * I
    ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (negLogDerivL L₁.data) s₀) +
      (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (negLogDerivL L₂.data) s₀)‖ ≤
    16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η +
      (4 * C_H + 100 + 2 * η * ℒ) * (1 / 10 : ℝ) ^ k := by
  intro L₁ L₂ s₀
  let _ : NeZero χ₁.conductor := ⟨χ₁.conductor_ne_zero⟩
  set ψ₁ := χ₁.primitiveCharacter
  have hprim₁ : ψ₁.IsPrimitive := χ₁.primitiveCharacter_isPrimitive
  have hquad₁ : ψ₁.IsQuadratic := hχ₁_quad.primitiveCharacter
  have hψ₁_ne : ψ₁ ≠ 1 := fun h1 => hχ₁_ne (by
    have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ₁)
    rw [show χ₁.primitiveCharacter = 1 from h1, map_one] at hch; exact hch.symm)
  have hψ₁_zero : ψ₁.LFunction (β₁ : ℂ) = 0 :=
    (dirichletPrimLData_entireCompletion_eq_zero_iff χ₁ (by simp; linarith)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith)).mp hβ₁_zero
  set Y₀ : ℝ := C_sel * (χ₁.conductor : ℝ) ^ 32
  have hY₀_ge1 : (1 : ℝ) ≤ Y₀ := by
    dsimp only [Y₀]
    have hq1 : (1 : ℝ) ≤ (χ₁.conductor : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero χ₁.conductor_ne_zero)
    nlinarith only [hCsel1, one_le_pow₀ hq1 (n := 32)]
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith only [hη_pos]
  rw [iteratedDeriv_negLogDerivL_eq_LSeries L₁ k hs₀_gt1,
    iteratedDeriv_negLogDerivL_eq_LSeries L₂ k hs₀_gt1]
  have hsum1 : LSeriesSummable (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀ := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt (abscissaOfAbsConv_le_one_of_norm_le_mul_vonMangoldt
      (Nat.cast_nonneg _) L₁.norm_vonMangoldtCoeff_le) (by exact_mod_cast hs₀_gt1)
  have hsum2 : LSeriesSummable (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀ := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt (abscissaOfAbsConv_le_one_of_norm_le_mul_vonMangoldt
      (Nat.cast_nonneg _) L₂.norm_vonMangoldtCoeff_le) (by exact_mod_cast hs₀_gt1)
  have hcomb : (η : ℂ) ^ (k + 1) * ((k.factorial : ℂ)⁻¹ *
        LSeries (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀) +
      (η : ℂ) ^ (k + 1) * ((k.factorial : ℂ)⁻¹ *
        LSeries (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀) =
      ∑' m : ℕ, (η : ℂ) ^ (k + 1) * (k.factorial : ℂ)⁻¹ *
        (LSeries.term (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀ m +
          LSeries.term (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀ m) := by
    rw [LSeries, LSeries, ← mul_add, ← mul_add, ← hsum1.tsum_add hsum2, ← tsum_mul_left,
      ← tsum_mul_left]
    refine tsum_congr fun m => by ring
  rw [hcomb]
  let p_nonp : ℕ → ℝ := fun m => if m.Prime then 0
    else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
      (m : ℝ) ^ (-(1 + η)))
  let p_badN : ℕ → ℝ := fun m => if m.Prime ∧ ¬ Nat.Coprime m N then
    η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
      (m : ℝ) ^ (-(1 + η))) else 0
  let p_small : ℕ → ℝ := fun m => if m.Prime ∧ m ≤ ⌊Y₀⌋₊ then
    η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
      (m : ℝ) ^ (-(1 + η))) else 0
  let p_large : ℕ → ℝ := fun m => if m.Prime ∧ ⌊Y₀⌋₊ < m then
    η ^ (k + 1) * (Λ m * (1 + (ψ₁ m).re) * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
      (m : ℝ) ^ (-(1 + η))) else 0
  have hpt_le : ∀ m : ℕ,
      ‖(η : ℂ) ^ (k + 1) * (k.factorial : ℂ)⁻¹ *
        (LSeries.term (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀ m +
          LSeries.term (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀ m)‖ ≤
      2 * p_nonp m + 2 * p_badN m + 2 * p_small m + p_large m := by
    intro m
    by_cases hm0 : m = 0
    · simp [hm0, LSeries.term, p_nonp, p_badN, p_small, p_large]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm1)
    have hlog_norm : ‖(Complex.log (m : ℂ)) ^ k‖ = (Real.log (m : ℝ)) ^ k := by
      rw [norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
    have hcpow_norm : ‖(m : ℂ) ^ s₀‖ = (m : ℝ) ^ (1 + η) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, hs₀_re]
    have hfac_norm : ‖(η : ℂ) ^ (k + 1) * (k.factorial : ℂ)⁻¹ *
          (LSeries.term (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀ m +
            LSeries.term (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀ m)‖ =
        η ^ (k + 1) * (((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
          (m : ℝ) ^ (-(1 + η))) * ‖L₁.vonMangoldtCoeff m + L₂.vonMangoldtCoeff m‖ := by
      simp only [LSeries.term, hm0, ↓reduceIte, logMul_iterate_apply]
      have heq : (η : ℂ) ^ (k + 1) * (k.factorial : ℂ)⁻¹ *
          ((Complex.log (m : ℂ)) ^ k * L₁.vonMangoldtCoeff m / (m : ℂ) ^ s₀ +
            (Complex.log (m : ℂ)) ^ k * L₂.vonMangoldtCoeff m / (m : ℂ) ^ s₀) =
          (η : ℂ) ^ (k + 1) * ((Complex.log (m : ℂ)) ^ k / (k.factorial : ℂ) / (m : ℂ) ^ s₀) *
            (L₁.vonMangoldtCoeff m + L₂.vonMangoldtCoeff m) := by ring
      rw [heq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη_pos, norm_div, norm_div, hlog_norm, Complex.norm_natCast, hcpow_norm,
        Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    rw [hfac_norm]
    have hcoeff_triv : ‖L₁.vonMangoldtCoeff m + L₂.vonMangoldtCoeff m‖ ≤ 2 * Λ m := by
      have h1 := L₁.norm_vonMangoldtCoeff_le m
      have h2 := L₂.norm_vonMangoldtCoeff_le m
      rw [dirichletPrimLData_degree, Nat.cast_one, one_mul] at h1 h2
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have hbase_nn : 0 ≤ η ^ (k + 1) * (((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
        (m : ℝ) ^ (-(1 + η))) := by positivity
    have hnn_all : 0 ≤ p_nonp m ∧ 0 ≤ p_badN m ∧ 0 ≤ p_small m ∧ 0 ≤ p_large m := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [p_nonp]; split_ifs <;> positivity
      · dsimp only [p_badN]; split_ifs <;> positivity
      · dsimp only [p_small]; split_ifs <;> positivity
      · dsimp only [p_large]; split_ifs
        · have h1 := (Complex.abs_re_le_norm (ψ₁ m)).trans (DirichletCharacter.norm_le_one ψ₁ m)
          have : 0 ≤ 1 + (ψ₁ m).re := by linarith [neg_abs_le (ψ₁ m).re]
          positivity
        · exact le_rfl
    by_cases hmp : m.Prime
    · by_cases hcop : Nat.Coprime m N
      · by_cases hsm : m ≤ ⌊Y₀⌋₊
        · have h1 : p_small m =
              η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                (m : ℝ) ^ (-(1 + η))) := by simp [p_small, hmp, hsm]
          have h2 := mul_le_mul_of_nonneg_left hcoeff_triv hbase_nn
          linarith only [h1, h2, hnn_all.1, hnn_all.2.1, hnn_all.2.2.2]
        · push Not at hsm
          have hL1 : L₁.vonMangoldtCoeff m = χ m * (Λ m : ℂ) := by
            rw [dirichletPrimLData_vonMangoldtCoeff]
            congr 1
            have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
            have hcopZ : IsCoprime (m : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
            have h1 := congrFun (congrArg DFunLike.coe hch) ((m : ℤ) : ZMod N)
            have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.conductor_dvd_level
              (χ := χ.primitiveCharacter) hcopZ
            simpa only [Int.cast_natCast] using (h1.symm.trans h2).symm
          have hL2 : L₂.vonMangoldtCoeff m = (χ m * ψ₁ m) * (Λ m : ℂ) := by
            rw [dirichletPrimLData_vonMangoldtCoeff]
            congr 1
            have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ * χ₁)
            have hch1 := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ₁)
            have hcopZ : IsCoprime (m : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
            have h1 := congrFun (congrArg DFunLike.coe hch) ((m : ℤ) : ZMod N)
            have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ * χ₁).conductor_dvd_level
              (χ := (χ * χ₁).primitiveCharacter) hcopZ
            have h3 := congrFun (congrArg DFunLike.coe hch1) ((m : ℤ) : ZMod N)
            have h4 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁.conductor_dvd_level
              (χ := χ₁.primitiveCharacter) hcopZ
            have hv : ((χ * χ₁).primitiveCharacter (m : ZMod (χ * χ₁).conductor)) =
                (χ * χ₁) m := by
              simpa only [Int.cast_natCast] using (h1.symm.trans h2).symm
            have hv1 : ψ₁ m = χ₁ m := by
              simpa only [Int.cast_natCast] using (h3.symm.trans h4).symm
            rw [hv, MulChar.mul_apply, hv1]
          have h1_im : (ψ₁ m).im = 0 := by
            rcases hquad₁ (m : ZMod χ₁.conductor) with h | h | h <;> simp [h]
          have hnn1 : 0 ≤ 1 + (ψ₁ m).re := by
            have h1 := (Complex.abs_re_le_norm (ψ₁ m)).trans (DirichletCharacter.norm_le_one ψ₁ m)
            linarith [neg_abs_le (ψ₁ m).re]
          have hnorm_1p : ‖(1 : ℂ) + ψ₁ m‖ = 1 + (ψ₁ m).re := by
            have hreal : (1 : ℂ) + ψ₁ m = ((1 + (ψ₁ m).re : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [h1_im]
            rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn1]
          have hcoeff_exact : ‖L₁.vonMangoldtCoeff m + L₂.vonMangoldtCoeff m‖ ≤
              Λ m * (1 + (ψ₁ m).re) := by
            rw [hL1, hL2, show χ m * (Λ m : ℂ) + χ m * ψ₁ m * (Λ m : ℂ) =
                χ m * ((1 : ℂ) + ψ₁ m) * (Λ m : ℂ) by ring,
              norm_mul, norm_mul, hnorm_1p, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg vonMangoldt_nonneg]
            have hle1 : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ m
            have hprod_nn : 0 ≤ (1 + (ψ₁ m).re) * Λ m := mul_nonneg hnn1 vonMangoldt_nonneg
            have hm := mul_le_mul_of_nonneg_right hle1 hprod_nn
            linarith only [hm]
          have h1 : p_large m = η ^ (k + 1) * (Λ m * (1 + (ψ₁ m).re) *
              ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) * (m : ℝ) ^ (-(1 + η))) := by
            simp [p_large, hmp, hsm]
          have h2 := mul_le_mul_of_nonneg_left hcoeff_exact hbase_nn
          linarith only [h1, h2, hnn_all.1, hnn_all.2.1, hnn_all.2.2.1]
      · have h1 : p_badN m = η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
            (m : ℝ) ^ (-(1 + η))) := by simp [p_badN, hmp, hcop]
        have h2 := mul_le_mul_of_nonneg_left hcoeff_triv hbase_nn
        linarith only [h1, h2, hnn_all.1, hnn_all.2.2.1, hnn_all.2.2.2]
    · have h1 : p_nonp m = η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
          (m : ℝ) ^ (-(1 + η))) := by simp [p_nonp, hmp]
      have h2 := mul_le_mul_of_nonneg_left hcoeff_triv hbase_nn
      linarith only [h1, h2, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2]
  obtain ⟨hsum_np, hbd_np⟩ := tsum_nonprime_deriv_le hη_pos hη_le40 k
  obtain ⟨hsum_lg, hbd_lg⟩ := tsum_large_prime_quad_le hCsel1 hSel ψ₁ hprim₁ hquad₁ hψ₁_ne
    hβ₁_lo hβ₁_hi hψ₁_zero hη_pos hη_le40 k
  have hbd_badN : Summable p_badN ∧ ∑' m : ℕ, p_badN m ≤ η * ℒ * (1 / 10 : ℝ) ^ k := by
    have hsupp : ∀ m : ℕ, m ∉ N.primeFactors → p_badN m = 0 := fun m hm => by
      dsimp only [p_badN]; split_ifs with h
      · exfalso; apply hm
        refine Nat.mem_primeFactors.mpr ⟨h.1, ?_, NeZero.ne N⟩
        by_contra hndvd; exact h.2 (h.1.coprime_iff_not_dvd.mpr hndvd)
      · rfl
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    calc ∑ m ∈ N.primeFactors, p_badN m
        ≤ ∑ m ∈ N.primeFactors, η * Real.log (m : ℝ) * (1 / 10 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_p := Nat.prime_of_mem_primeFactors hm
          have hm_le : (m : ℝ) ≤ (N : ℝ) :=
            Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
              (Nat.dvd_of_mem_primeFactors hm))
          have hlog_m : η * Real.log (m : ℝ) ≤ (k : ℝ) / 30 :=
            (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hm_p.pos)
              (hm_le.trans (le_max_right Y₀ (N : ℝ)))) hη_pos.le).trans hmax_log
          have hpow_le := pow_div_factorial_le_one_tenth_pow
            (mul_nonneg hη_pos.le
              (Real.log_nonneg (Nat.one_le_cast.mpr hm_p.one_le))) hk_pos hlog_m
          have hrpow_le1 : (m : ℝ) ^ (-(1 + η)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm_p.one_le)
              (by linarith only [hη_pos])
          dsimp only [p_badN]; split_ifs
          · rw [vonMangoldt_apply_prime hm_p]
            have heq : η ^ (k + 1) * (Real.log (m : ℝ) *
                ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) * (m : ℝ) ^ (-(1 + η))) =
                η * Real.log (m : ℝ) * ((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                  (m : ℝ) ^ (-(1 + η)) := by rw [pow_succ', mul_pow]; ring
            rw [heq]
            calc η * Real.log (m : ℝ) * ((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                  (m : ℝ) ^ (-(1 + η))
                ≤ η * Real.log (m : ℝ) * ((1 / 10 : ℝ) ^ k) * 1 := by
                  have hlog_nn := Real.log_nonneg (Nat.one_le_cast.mpr hm_p.one_le)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                    hrpow_le1 (by positivity) (by positivity)
              _ = η * Real.log (m : ℝ) * (1 / 10 : ℝ) ^ k := mul_one _
          · have hlog_nn := Real.log_nonneg (Nat.one_le_cast.mpr hm_p.one_le)
            positivity
      _ = η * (∑ m ∈ N.primeFactors, Real.log (m : ℝ)) * (1 / 10 : ℝ) ^ k := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ η * Real.log (N : ℝ) * (1 / 10 : ℝ) ^ k := by
          have hprod : ∑ m ∈ N.primeFactors, Real.log (m : ℝ) ≤ Real.log (N : ℝ) := by
            rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr
              (Nat.prime_of_mem_primeFactors hp).pos).ne'), ← Nat.cast_prod]
            have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
            have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
              Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
            exact Real.log_le_log (Nat.cast_pos.mpr hpos)
              (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hdvd))
          gcongr
      _ ≤ η * ℒ * (1 / 10 : ℝ) ^ k := by gcongr
  have hbd_small : Summable p_small ∧
      ∑' m : ℕ, p_small m ≤ (2 * C_H + 4) * (1 / 10 : ℝ) ^ k := by
    have hsupp : ∀ m : ℕ, m ∉ Finset.Icc 1 ⌊Y₀⌋₊ → p_small m = 0 := fun m hm => by
      dsimp only [p_small]; split_ifs with h
      · exfalso; exact hm (Finset.mem_Icc.mpr ⟨h.1.one_le, h.2⟩)
      · rfl
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    have hzeta_bound : η * ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, Λ m * (m : ℝ) ^ (-(1 + η)) ≤
        2 * C_H + 4 := by
      let Lζ := dirichletStandardLData (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one
      have hre1 : (1 : ℝ) < (((1 + η : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
      have hre2 : (((1 + η : ℝ) : ℂ)).re ≤ 2 := by rw [Complex.ofReal_re]; linarith only [hη_le40]
      have hH := hCH Lζ (s := ((1 + η : ℝ) : ℂ)) hre1 hre2 ∅
      simp only [Finset.sum_empty, sub_zero, Complex.ofReal_im, abs_zero, zero_add] at hH
      rw [dirichletStandardLData_poleOrderAtOne_one _ _ rfl,
        dirichletStandardLData_conductor, dirichletStandardLData_degree,
        Nat.cast_one, Real.log_one, zero_add, one_mul, one_mul] at hH
      have hpole : (((1 + η : ℝ) : ℂ) - 1)⁻¹.re = η⁻¹ := by
        rw [show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
          ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hpole] at hH
      have hLζ_eq : (negLogDerivL Lζ.data ((1 + η : ℝ) : ℂ)).re =
          ∑' m : ℕ, Λ m * (m : ℝ) ^ (-(1 + η)) := by
        rw [Lζ.negLogDerivL_eq_LSeries _ hre1, LSeries]
        have hΛs : LSeriesSummable Lζ.vonMangoldtCoeff ((1 + η : ℝ) : ℂ) := by
          refine lSeriesSummable_of_norm_le (g := fun n => (Λ n : ℂ)) (fun n => ?_)
            (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1)
          have h1 := Lζ.norm_vonMangoldtCoeff_le n
          rw [dirichletStandardLData_degree, Nat.cast_one, one_mul] at h1
          rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        have hre := (Complex.reCLM.hasSum hΛs.hasSum).tsum_eq
        simp only [Complex.reCLM_apply] at hre
        rw [← hre]
        refine tsum_congr fun m => ?_
        by_cases hm0 : m = 0
        · simp [hm0, LSeries.term]
        · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          have h1u : (1 : DirichletCharacter ℂ 1) m = 1 :=
            MulChar.one_apply (isUnit_of_subsingleton _)
          simp only [LSeries.term, hm0, ↓reduceIte, Lζ, dirichletStandardLData_vonMangoldtCoeff,
            h1u, one_mul]
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm_pos.le,
            ← Complex.ofReal_div, Complex.ofReal_re, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
      have hsum_real : Summable (fun m : ℕ => Λ m * (m : ℝ) ^ (-(1 + η))) := by
        have hΛs := (ArithmeticFunction.LSeriesSummable_vonMangoldt
          (s := ((1 + η : ℝ) : ℂ)) hre1).norm
        refine hΛs.congr fun m => ?_
        by_cases hm0 : m = 0
        · simp [hm0, LSeries.term]
        · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          simp only [LSeries.term, hm0, ↓reduceIte, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
            Complex.ofReal_re, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
      have hpart_le : ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, Λ m * (m : ℝ) ^ (-(1 + η)) ≤
          η⁻¹ + C_H * Real.log 2 := by
        calc ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, Λ m * (m : ℝ) ^ (-(1 + η))
            ≤ ∑' m : ℕ, Λ m * (m : ℝ) ^ (-(1 + η)) :=
              hsum_real.sum_le_tsum _ fun _ _ => mul_nonneg vonMangoldt_nonneg (by positivity)
          _ = (negLogDerivL Lζ.data ((1 + η : ℝ) : ℂ)).re := hLζ_eq.symm
          _ ≤ η⁻¹ + C_H * Real.log 2 := by simpa using hH
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          _ = 1 := Real.log_exp 1
      calc η * ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, Λ m * (m : ℝ) ^ (-(1 + η))
          ≤ η * (η⁻¹ + C_H * Real.log 2) := mul_le_mul_of_nonneg_left hpart_le hη_pos.le
        _ = 1 + η * C_H * Real.log 2 := by field_simp [hη_pos.ne']
        _ ≤ 2 * C_H + 4 := by
            have h1 := mul_le_mul_of_nonneg_left hlog2_le1 hCH_pos.le
            nlinarith only [hη_pos, hη_le40, hCH_pos, h1]
    calc ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, p_small m
        ≤ ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊,
            (1 / 10 : ℝ) ^ k * (η * (Λ m * (m : ℝ) ^ (-(1 + η)))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_le : (m : ℝ) ≤ Y₀ :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans
              (Nat.floor_le (by linarith only [hY₀_ge1]))
          have hlog_m : η * Real.log (m : ℝ) ≤ (k : ℝ) / 30 :=
            (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hm1)
              (hm_le.trans (le_max_left Y₀ (N : ℝ)))) hη_pos.le).trans hmax_log
          have hpow_le := pow_div_factorial_le_one_tenth_pow
            (mul_nonneg hη_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr hm1))) hk_pos hlog_m
          dsimp only [p_small]; split_ifs
          · have heq : η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                (m : ℝ) ^ (-(1 + η))) =
                ((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                  (η * (Λ m * (m : ℝ) ^ (-(1 + η)))) := by rw [pow_succ', mul_pow]; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg hη_pos.le (mul_nonneg vonMangoldt_nonneg (by positivity)))
          · exact mul_nonneg (by positivity)
              (mul_nonneg hη_pos.le (mul_nonneg vonMangoldt_nonneg (by positivity)))
      _ = (1 / 10 : ℝ) ^ k * (η * ∑ m ∈ Finset.Icc 1 ⌊Y₀⌋₊, Λ m * (m : ℝ) ^ (-(1 + η))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 10 : ℝ) ^ k * (2 * C_H + 4) :=
          mul_le_mul_of_nonneg_left hzeta_bound (by positivity)
      _ = (2 * C_H + 4) * (1 / 10 : ℝ) ^ k := mul_comm _ _
  have hsum_maj : Summable (fun m => 2 * p_nonp m + 2 * p_badN m + 2 * p_small m + p_large m) :=
    (((hsum_np.mul_left 2).add (hbd_badN.1.mul_left 2)).add (hbd_small.1.mul_left 2)).add hsum_lg
  have hsum_norm : Summable (fun m =>
      ‖(η : ℂ) ^ (k + 1) * (k.factorial : ℂ)⁻¹ *
        (LSeries.term (LSeries.logMul^[k] L₁.vonMangoldtCoeff) s₀ m +
          LSeries.term (LSeries.logMul^[k] L₂.vonMangoldtCoeff) s₀ m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hsum_maj
  calc ‖∑' m : ℕ, _‖
      ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, (2 * p_nonp m + 2 * p_badN m + 2 * p_small m + p_large m) :=
        Summable.tsum_le_tsum hpt_le hsum_norm hsum_maj
    _ = 2 * (∑' m, p_nonp m) + 2 * (∑' m, p_badN m) + 2 * (∑' m, p_small m) +
          ∑' m, p_large m := by
        rw [Summable.tsum_add (((hsum_np.mul_left 2).add (hbd_badN.1.mul_left 2)).add
            (hbd_small.1.mul_left 2)) hsum_lg,
          Summable.tsum_add ((hsum_np.mul_left 2).add (hbd_badN.1.mul_left 2))
            (hbd_small.1.mul_left 2),
          Summable.tsum_add (hsum_np.mul_left 2) (hbd_badN.1.mul_left 2),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (20 * (1 / 10 : ℝ) ^ k) + 2 * (η * ℒ * (1 / 10 : ℝ) ^ k) +
          2 * ((2 * C_H + 4) * (1 / 10 : ℝ) ^ k) +
          16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by
        linarith only [hbd_np, hbd_badN.2, hbd_small.2, hbd_lg]
    _ ≤ 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η +
          (4 * C_H + 100 + 2 * η * ℒ) * (1 / 10 : ℝ) ^ k := by
        have hp_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k := by positivity
        linarith only [hp_nn]

/-! ### 2. Main theorem: Effective Deuring–Heilbronn Zero Repulsion -/

private lemma dh_zrem_vs_poles_le {N : ℕ} [NeZero N]
    [DecidableEq ℂ] [DecidableEq (DirichletCharacter ℂ N)] [DecidableLE ℝ]
    (χ₁ χ : DirichletCharacter ℂ N) (hχ₁_ne : χ₁ ≠ 1) (hχ₁_quad : χ₁.IsQuadratic)
    {β₁ γ₀ η : ℝ} (hβ₁_hi : β₁ < 1)
    (hβ₁_zero : (dirichletPrimLData χ₁).data.entireCompletion (β₁ : ℂ) = 0)
    (hη_pos : 0 < η) (h1mβ₁_le_η : 1 - β₁ ≤ η) {k : ℕ} :
    let L₁ : StandardLData := dirichletPrimLData χ
    let L₂ : StandardLData := dirichletPrimLData (χ * χ₁)
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ₀ : ℂ) * I
    let Z₁ : Finset ℂ := (L₁.zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η)
    let Z₂ : Finset ℂ := (L₂.zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η)
    let isPoleNear : Prop := (χ = 1 ∨ χ = χ₁) ∧ |γ₀| ≤ 10 * η
    let baseZ : Finset (Fin 2 × ℂ) :=
      (Z₁.image (fun z => ((0 : Fin 2), z))) ∪ (Z₂.image (fun z => ((1 : Fin 2), z)))
    let betaPair : Fin 2 × ℂ :=
      if χ = 1 then ((1 : Fin 2), (β₁ : ℂ)) else ((0 : Fin 2), (β₁ : ℂ))
    let ordPair : Fin 2 × ℂ → ℕ := fun p =>
      if p.1 = 0 then L₁.zeroOrder p.2 else L₂.zeroOrder p.2
    let wt : Fin 2 × ℂ → ℕ := fun p =>
      if isPoleNear ∧ p = betaPair then ordPair p - 1 else ordPair p
    let Z_rem : Finset (Fin 2 × ℂ) := baseZ.filter (fun p => 1 ≤ wt p)
    ‖((L₁.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
        ∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
      ((L₂.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
        ∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
      ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)‖ ≤
    ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + (1 / 10 : ℝ) ^ k := by
  intro L₁ L₂ s₀ Z₁ Z₂ isPoleNear baseZ betaPair ordPair wt Z_rem
  classical
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = γ₀ := by simp [s₀]
  have h1mβ₁_pos : 0 < 1 - β₁ := by linarith
  have hpo_iff : ∀ φ : DirichletCharacter ℂ N,
      (dirichletPrimLData φ).poleOrderAtOne = if φ = 1 then 1 else 0 :=
    fun φ => by rw [dirichletPrimLData_poleOrderAtOne]; split_ifs <;> rfl
  have hsum_base : ∑ p ∈ baseZ, (ordPair p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
      (∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
      (∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) := by
    have hdisj : Disjoint (Z₁.image (fun z => ((0 : Fin 2), z)))
        (Z₂.image (fun z => ((1 : Fin 2), z))) := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact absurd (congrArg Prod.fst h2') Fin.zero_ne_one.symm
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h),
      Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    simp [ordPair]
  have hsum_Zrem : ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
      ∑ p ∈ baseZ, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) := by
    dsimp only [Z_rem]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : 1 ≤ wt p
    · simp [h]
    · have h0 : wt p = 0 := by omega
      simp [h0]
  have hpo_sum : ((L₁.poleOrderAtOne : ℂ) + (L₂.poleOrderAtOne : ℂ)) =
      if χ = 1 ∨ χ = χ₁ then (1 : ℂ) else 0 := by
    have hχ1_iff : χ * χ₁ = 1 ↔ χ = χ₁ := by
      constructor
      · intro h
        have hsq := MulChar.isQuadratic_iff_sq_eq_one.mp hχ₁_quad
        calc χ = χ * 1 := (mul_one χ).symm
          _ = χ * (χ₁ * χ₁) := by rw [← sq, hsq]
          _ = (χ * χ₁) * χ₁ := by rw [mul_assoc]
          _ = χ₁ := by rw [h, one_mul]
      · intro h; subst h; rw [← sq]; exact MulChar.isQuadratic_iff_sq_eq_one.mp hχ₁_quad
    rw [hpo_iff χ, hpo_iff (χ * χ₁)]
    simp only [hχ1_iff]
    by_cases h1 : χ = 1
    · simp [h1, hχ₁_ne.symm]
    · by_cases h2 : χ = χ₁
      · simp [h2, hχ₁_ne]
      · simp [h1, h2]
  by_cases hpn : isPoleNear
  · have hβ₁_dist : ‖(β₁ : ℂ) - s₀‖ ≤ 20 * η := by
      have h1 : (β₁ : ℂ) - s₀ = ((-(1 + η - β₁) : ℝ) : ℂ) + ((-(γ₀ : ℝ) : ℂ) * I) := by
        apply Complex.ext <;> simp [s₀]
      calc ‖(β₁ : ℂ) - s₀‖ ≤ ‖((-(1 + η - β₁) : ℝ) : ℂ)‖ + ‖((-(γ₀ : ℝ) : ℂ) * I)‖ := by
            rw [h1]; exact norm_add_le _ _
        _ = (1 + η - β₁) + |γ₀| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
              abs_neg, abs_of_pos (by linarith only [hη_pos, h1mβ₁_pos]), norm_neg,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 20 * η := by linarith only [h1mβ₁_le_η, hpn.2, hη_pos]
    have hβ₁_mem : betaPair ∈ baseZ ∧ 1 ≤ ordPair betaPair := by
      dsimp only [betaPair, ordPair]
      by_cases h1 : χ = 1
      · simp only [h1, ↓reduceIte]
        have hL₂_eq : L₂ = dirichletPrimLData χ₁ := by simp [L₂, h1]
        have hmem2 : (β₁ : ℂ) ∈ Z₂ := by
          refine Finset.mem_filter.mpr ⟨(L₂.mem_zeroFinset_iff _ _).mpr
            ⟨by rw [hL₂_eq]; exact hβ₁_zero, by simp; linarith [abs_nonneg γ₀]⟩, hβ₁_dist⟩
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem2),
          Nat.pos_of_ne_zero ((L₂.zeroOrder_ne_zero_iff _).mpr (by rw [hL₂_eq]; exact hβ₁_zero))⟩
      · have h2 : χ = χ₁ := hpn.1.resolve_left h1
        simp only [h1, ↓reduceIte]
        have hL₁_eq : L₁ = dirichletPrimLData χ₁ := by simp [L₁, h2]
        have hmem1 : (β₁ : ℂ) ∈ Z₁ := by
          refine Finset.mem_filter.mpr ⟨(L₁.mem_zeroFinset_iff _ _).mpr
            ⟨by rw [hL₁_eq]; exact hβ₁_zero, by simp; linarith [abs_nonneg γ₀]⟩, hβ₁_dist⟩
        exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem1),
          Nat.pos_of_ne_zero ((L₁.zeroOrder_ne_zero_iff _).mpr (by rw [hL₁_eq]; exact hβ₁_zero))⟩
    have hdiff_wt : ∑ p ∈ baseZ, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
        (∑ p ∈ baseZ, (ordPair p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)) -
          ((η : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) := by
      have hpt : ∀ p ∈ baseZ, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
          (ordPair p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) -
            (if p = betaPair then ((η : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) else 0) := by
        intro p _
        dsimp only [wt]
        by_cases hp : p = betaPair
        · subst hp
          have hbp2 : betaPair.2 = (β₁ : ℂ) := by dsimp only [betaPair]; split_ifs <;> rfl
          simp only [hpn, and_self, ↓reduceIte, hbp2]
          rw [Nat.cast_sub hβ₁_mem.2, Nat.cast_one]; ring
        · simp [hp]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq' baseZ betaPair]
      simp only [hβ₁_mem.1, ↓reduceIte]
    have halg :
        ((L₁.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ((L₂.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
        ((η : ℂ) / (s₀ - 1)) ^ (k + 1) - ((η : ℂ) / (s₀ - (β₁ : ℂ))) ^ (k + 1) := by
      rw [hsum_Zrem, hdiff_wt, hsum_base]
      have hpo1 : (L₁.poleOrderAtOne : ℂ) + (L₂.poleOrderAtOne : ℂ) = 1 := by
        rw [hpo_sum]; simp only [hpn.1, ↓reduceIte]
      linear_combination ((η : ℂ) / (s₀ - 1)) ^ (k + 1) * hpo1
    rw [halg]
    set a : ℂ := (η : ℂ) / (s₀ - 1)
    set b : ℂ := (η : ℂ) / (s₀ - (β₁ : ℂ))
    have ha_le1 : ‖a‖ ≤ 1 := by
      dsimp only [a]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hre : η ≤ ‖s₀ - 1‖ := by
        have := Complex.abs_re_le_norm (s₀ - 1)
        rw [Complex.sub_re, hs₀_re, Complex.one_re, show 1 + η - 1 = η by ring,
          abs_of_pos hη_pos] at this; exact this
      exact (div_le_one (lt_of_lt_of_le hη_pos hre)).mpr hre
    have hb_le1 : ‖b‖ ≤ 1 := by
      dsimp only [b]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hre : η ≤ ‖s₀ - (β₁ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (s₀ - (β₁ : ℂ))
        rw [Complex.sub_re, hs₀_re, Complex.ofReal_re, abs_of_pos (by linarith)] at this
        linarith
      exact (div_le_one (lt_of_lt_of_le hη_pos hre)).mpr hre
    have hab_le : ‖a - b‖ ≤ (1 - β₁) / η := by
      have hne1 : s₀ - 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hs₀_re] at this; linarith
      have hne2 : s₀ - (β₁ : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hs₀_re] at this; linarith
      have hsub : a - b = (η : ℂ) * ((1 - β₁ : ℝ) : ℂ) / ((s₀ - 1) * (s₀ - (β₁ : ℂ))) := by
        dsimp only [a, b]; push_cast; field_simp [hne1, hne2]; ring
      rw [hsub, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos, abs_of_pos h1mβ₁_pos]
      have h1 : η ≤ ‖s₀ - 1‖ := by
        have := Complex.abs_re_le_norm (s₀ - 1)
        rw [Complex.sub_re, hs₀_re, Complex.one_re, show 1 + η - 1 = η by ring,
          abs_of_pos hη_pos] at this; exact this
      have h2 : η ≤ ‖s₀ - (β₁ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (s₀ - (β₁ : ℂ))
        rw [Complex.sub_re, hs₀_re, Complex.ofReal_re, abs_of_pos (by linarith)] at this; linarith
      calc η * (1 - β₁) / (‖s₀ - 1‖ * ‖s₀ - (β₁ : ℂ)‖)
          ≤ η * (1 - β₁) / (η * η) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul h1 h2 hη_pos.le (by linarith))
        _ = (1 - β₁) / η := by field_simp [hη_pos.ne']
    have hpow_sub : ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by
      rw [← geom_sum₂_mul]
      calc ‖(∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - 1 - i)) * (a - b)‖
          = ‖∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - 1 - i)‖ * ‖a - b‖ := norm_mul _ _
        _ ≤ (∑ i ∈ Finset.range (k + 1), ‖a ^ i * b ^ (k + 1 - 1 - i)‖) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ (∑ _i ∈ Finset.range (k + 1), (1 : ℝ)) * ‖a - b‖ := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
            rw [norm_mul, norm_pow, norm_pow]
            exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha_le1)
              (pow_le_one₀ (norm_nonneg _) hb_le1) (pow_nonneg (norm_nonneg _) _)
              zero_le_one).trans_eq (one_mul 1)
        _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by simp
    calc ‖a ^ (k + 1) - b ^ (k + 1)‖
        ≤ ((k + 1 : ℕ) : ℝ) * ((1 - β₁) / η) :=
          hpow_sub.trans (mul_le_mul_of_nonneg_left hab_le (Nat.cast_nonneg _))
      _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + (1 / 10 : ℝ) ^ k := by
          rw [mul_div_assoc]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k]
  · have hwt_eq : ∀ p ∈ baseZ, wt p = ordPair p := fun p _ => by
      dsimp only [wt]; simp only [hpn, false_and, ↓reduceIte]
    have halg :
        ((L₁.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ((L₂.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
        (if χ = 1 ∨ χ = χ₁ then ((η : ℂ) / (s₀ - 1)) ^ (k + 1) else 0) := by
      have hwt_sum : ∑ p ∈ baseZ, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) =
          ∑ p ∈ baseZ, (ordPair p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) :=
        Finset.sum_congr rfl fun p hp => by rw [hwt_eq p hp]
      rw [hsum_Zrem, hwt_sum, hsum_base]
      by_cases h12 : χ = 1 ∨ χ = χ₁
      · have hpo1 : (L₁.poleOrderAtOne : ℂ) + (L₂.poleOrderAtOne : ℂ) = 1 := by
          rw [hpo_sum]; simp only [h12, ↓reduceIte]
        simp only [h12, ↓reduceIte]
        linear_combination ((η : ℂ) / (s₀ - 1)) ^ (k + 1) * hpo1
      · have hpo0 : (L₁.poleOrderAtOne : ℂ) + (L₂.poleOrderAtOne : ℂ) = 0 := by
          rw [hpo_sum]; simp only [h12, ↓reduceIte]
        simp only [h12, ↓reduceIte]
        linear_combination ((η : ℂ) / (s₀ - 1)) ^ (k + 1) * hpo0
    rw [halg]
    split_ifs with h12
    · have hγ_gt : 10 * η < |γ₀| := by
        by_contra hle; push Not at hle; exact hpn ⟨h12, hle⟩
      have hdiv_le : ‖(η : ℂ) / (s₀ - 1)‖ ≤ 1 / 10 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
        have him : |γ₀| ≤ ‖s₀ - 1‖ := by
          have h := Complex.abs_im_le_norm (s₀ - 1)
          simpa [hs₀_im] using h
        have hnorm_pos : 0 < ‖s₀ - 1‖ :=
          lt_of_lt_of_le (by linarith only [hη_pos]) (hγ_gt.le.trans him)
        rw [div_le_iff₀ hnorm_pos]
        linarith only [hγ_gt, him]
      rw [norm_pow]
      calc ‖(η : ℂ) / (s₀ - 1)‖ ^ (k + 1) ≤ (1 / 10 : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hdiv_le _
        _ ≤ (1 / 10 : ℝ) ^ k := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg (by norm_num) k) (by norm_num)
        _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + (1 / 10 : ℝ) ^ k := by
            have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η :=
              div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1mβ₁_pos.le) hη_pos.le
            linarith only [hnn]
    · rw [norm_zero]
      exact add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1mβ₁_pos.le) hη_pos.le)
        (pow_nonneg (by norm_num) k)

private lemma dh_extract_repulsion
    {C_err B_M B_base D₀ C_DH c_DH ℒ β₁ β₀ η lam_max S_norm : ℝ}
    {A_mul M K k : ℕ}
    (hCerr_pos : 0 < C_err) (hBM_pos : 0 < B_M) (hBbase_gt2 : 2 < B_base)
    (hBbase_eq : B_base = 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 2))
    (hD₀_ge1 : 1 ≤ D₀) (hD₀_ge : 34 * ((A_mul : ℝ) + 2) * B_M ≤ D₀)
    (hCDH_ge1 : 1 ≤ C_DH) (hD0sq : D₀ ^ 2 ≤ C_DH)
    (hCDH_exp : Real.exp (1 + B_M * Real.log B_base / 25) ≤ C_DH)
    (hc_le : c_DH ≤ 1 / (20 * B_M * Real.log B_base))
    (hA_big_ceil : ⌈1200 * Real.exp 2 * (C_err + 1)⌉₊ + 20 ≤ A_mul)
    (hℒ_pos : 0 < ℒ) (h1mβ₁_pos : 0 < 1 - β₁)
    (hβ₁_small : (1 - β₁) * ℒ ≤ 1 / C_DH)
    (hη_def : η = max (1 / (100 * ℒ)) (10 * (1 - β₀)))
    (hη_pos : 0 < η) (hM_pos : 1 ≤ M) (hK_eq : K = A_mul * M)
    (hk_ge_K : K ≤ k) (hk_le_AM : k + 1 ≤ (A_mul + 1) * M)
    (hM_le_BM : (M : ℝ) ≤ B_M * η * ℒ) (hηℒ_le_M : η * ℒ ≤ (M : ℝ))
    (hlam_ge : 10 / 11 ≤ lam_max)
    (hsum_turan_ge : lam_max ^ (k + 1) * ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M ≤ S_norm)
    (hcomb_upper : S_norm ≤
      17 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η + C_err * (η * ℒ) * (1 / 10 : ℝ) ^ k) :
    c_DH * Real.log (1 / ((1 - β₁) * ℒ)) / ℒ ≤ 1 - β₀ := by
  have hlam_pos : 0 < lam_max := by linarith only [hlam_ge]
  have hlogB_pos : 0 < Real.log B_base := Real.log_pos (by linarith only [hBbase_gt2])
  have hKM_eq : ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) =
      1 / (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) := by
    have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hK_r : (K : ℝ) = (A_mul : ℝ) * (M : ℝ) := by rw [hK_eq]; push_cast; rfl
    rw [hK_r]
    field_simp [hM_pos'.ne', (Real.exp_pos 2).ne', (show (0 : ℝ) < (A_mul : ℝ) +
      1 by positivity).ne']
  rw [hKM_eq] at hsum_turan_ge
  have hbeat_err : C_err * (η * ℒ) * (1 / 10 : ℝ) ^ k ≤
      (1 / 2) * (lam_max ^ (k + 1) * (1 / (12 * Real.exp 2 * ((A_mul : ℝ) + 1))) ^ M) := by
    have hA_big : 1200 * Real.exp 2 * (C_err + 1) ≤ (3 : ℝ) ^ A_mul := by
      have h2 : (A_mul : ℝ) ≤ (3 : ℝ) ^ A_mul := by
        calc (A_mul : ℝ) ≤ (2 : ℝ) ^ A_mul := by exact_mod_cast Nat.lt_two_pow_self.le
          _ ≤ (3 : ℝ) ^ A_mul := pow_le_pow_left₀ (by norm_num) (by norm_num) A_mul
      have h3 : 1200 * Real.exp 2 * (C_err + 1) ≤ (A_mul : ℝ) := by
        have h4 : ((⌈1200 * Real.exp 2 * (C_err + 1)⌉₊ + 20 : ℕ) : ℝ) ≤ (A_mul : ℝ) := by
          exact_mod_cast hA_big_ceil
        push_cast at h4; linarith [Nat.le_ceil (1200 * Real.exp 2 * (C_err + 1))]
      exact h3.trans h2
    have hA_ge_succ : (A_mul : ℝ) + 1 ≤ (3 : ℝ) ^ A_mul := by
      have h1 : A_mul + 1 ≤ 3 ^ A_mul := by
        have h2 : A_mul < 2 ^ A_mul := Nat.lt_two_pow_self
        have h3 : 2 ^ A_mul ≤ 3 ^ A_mul := Nat.pow_le_pow_left (by omega) A_mul
        omega
      exact_mod_cast h1
    have h9A : 100 * (C_err + 1) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ≤ (9 : ℝ) ^ A_mul := by
      have h9 : (9 : ℝ) ^ A_mul = (3 : ℝ) ^ A_mul * (3 : ℝ) ^ A_mul := by
        rw [← mul_pow]; norm_num
      rw [h9]
      calc 100 * (C_err + 1) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1))
          = (1200 * Real.exp 2 * (C_err + 1)) * ((A_mul : ℝ) + 1) := by ring
        _ ≤ (3 : ℝ) ^ A_mul * (3 : ℝ) ^ A_mul :=
            mul_le_mul hA_big hA_ge_succ (by positivity) (by positivity)
    have h10lam : (9 : ℝ) ≤ 10 * lam_max := by linarith only [hlam_ge]
    have hpow_k : ((9 : ℝ) ^ A_mul) ^ M ≤ (10 * lam_max) ^ k := by
      rw [← pow_mul, ← hK_eq]
      exact (pow_le_pow_right₀ (by norm_num) hk_ge_K).trans
        (pow_le_pow_left₀ (by norm_num) h10lam k)
    have hM_fac : 2 * C_err * (η * ℒ) ≤ (10 / 11 : ℝ) * (100 * (C_err + 1)) ^ M := by
      have h2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
      have h100M : 50 * (2 : ℝ) ^ M ≤ (100 : ℝ) ^ M := by
        have : (100 : ℝ) ^ M = (50 : ℝ) ^ M * (2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 50) hM_pos) (by positivity)
      have hCerr_pow : C_err + 1 ≤ (C_err + 1) ^ M := by
        have h1 : (1 : ℝ) ≤ C_err + 1 := by linarith only [hCerr_pos]
        simpa using pow_le_pow_right₀ h1 hM_pos
      rw [mul_pow]
      have hprod := mul_le_mul h100M hCerr_pow (by positivity) (by positivity)
      have hηM := mul_le_mul_of_nonneg_left (hηℒ_le_M.trans h2M) hCerr_pos.le
      nlinarith only [hprod, hηM, hCerr_pos, pow_pos (by norm_num : (0 : ℝ) < 2) M]
    have hbase_pos : 0 < (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M := by positivity
    have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
    have hmain_mul : 2 * C_err * (η * ℒ) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M ≤
        lam_max * (10 * lam_max) ^ k := by
      calc 2 * C_err * (η * ℒ) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M
          ≤ ((10 / 11 : ℝ) * (100 * (C_err + 1)) ^ M) *
              (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M :=
            mul_le_mul_of_nonneg_right hM_fac hbase_pos.le
        _ = (10 / 11 : ℝ) * (100 * (C_err + 1) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1))) ^ M := by
            rw [mul_assoc, ← mul_pow]
        _ ≤ lam_max * ((9 : ℝ) ^ A_mul) ^ M :=
            mul_le_mul hlam_ge (pow_le_pow_left₀ (by positivity) h9A M) (by positivity) hlam_pos.le
        _ ≤ lam_max * (10 * lam_max) ^ k := mul_le_mul_of_nonneg_left hpow_k hlam_pos.le
    have hdiv := div_le_div_of_nonneg_right hmain_mul
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ k) hbase_pos.le)
    have hlhs_eq : 2 * C_err * (η * ℒ) * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M /
        (2 * (10 : ℝ) ^ k * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M) =
        C_err * (η * ℒ) * (1 / 10 : ℝ) ^ k := by
      rw [one_div, inv_pow]; field_simp [h10k_pos.ne', hbase_pos.ne']
    have hrhs_eq : lam_max * (10 * lam_max) ^ k /
        (2 * (10 : ℝ) ^ k * (12 * Real.exp 2 * ((A_mul : ℝ) + 1)) ^ M) =
        (1 / 2) * (lam_max ^ (k + 1) * (1 / (12 * Real.exp 2 * ((A_mul : ℝ) + 1))) ^ M) := by
      rw [mul_pow, pow_succ', div_pow, one_pow]; field_simp [h10k_pos.ne', hbase_pos.ne']
    rwa [hlhs_eq, hrhs_eq] at hdiv
  have hmain_ineq : (1 / 2) * (lam_max ^ (k + 1) * (1 / (12 * Real.exp 2 * ((A_mul : ℝ) +
    1))) ^ M) ≤ 17 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by
    linarith only [hsum_turan_ge, hcomb_upper, hbeat_err]
  have hBbase_inv_le : (B_base ^ M)⁻¹ ≤ D₀ * (1 - β₁) * ℒ := by
    have hlam_pow_ge : ((10 / 11 : ℝ) ^ (A_mul + 2)) ^ M ≤ lam_max ^ (k + 1) := by
      rw [← pow_mul]
      have hexp : k + 1 ≤ (A_mul + 2) * M := by nlinarith only [hk_le_AM, hM_pos]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp).trans
        (pow_le_pow_left₀ (by norm_num) hlam_ge _)
    have hBinv_eq : (B_base ^ M)⁻¹ =
        ((10 / 11 : ℝ) ^ (A_mul + 2)) ^ M * (1 / (12 * Real.exp 2 * ((A_mul : ℝ) + 1))) ^ M := by
      rw [hBbase_eq, ← mul_pow, ← inv_pow]
      congr 1
      rw [one_div, mul_inv, ← inv_pow, inv_div]
      ring
    have hrhs_le : 34 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η ≤ D₀ * (1 - β₁) * ℒ := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((A_mul : ℝ) + 2) * (M : ℝ) := by
        have : k + 1 ≤ (A_mul + 2) * M := by nlinarith only [hk_le_AM, hM_pos]
        exact_mod_cast this
      have hMdiv_le : (M : ℝ) / η ≤ B_M * ℒ := by
        rw [div_le_iff₀ hη_pos]; linarith only [hM_le_BM]
      calc 34 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η
          ≤ 34 * (1 - β₁) * (((A_mul : ℝ) + 2) * (M : ℝ)) / η :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_le (by positivity)) hη_pos.le
        _ = 34 * ((A_mul : ℝ) + 2) * ((M : ℝ) / η) * (1 - β₁) := by ring
        _ ≤ 34 * ((A_mul : ℝ) + 2) * (B_M * ℒ) * (1 - β₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMdiv_le (by positivity)) h1mβ₁_pos.le
        _ ≤ D₀ * (1 - β₁) * ℒ := by nlinarith only [hD₀_ge, mul_pos h1mβ₁_pos hℒ_pos]
    have hstep1 : (B_base ^ M)⁻¹ ≤
        lam_max ^ (k + 1) * (1 / (12 * Real.exp 2 * ((A_mul : ℝ) + 1))) ^ M := by
      rw [hBinv_eq]
      exact mul_le_mul_of_nonneg_right hlam_pow_ge (by positivity)
    have h34 : 2 * (17 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η) =
        34 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by ring
    linarith only [hstep1, hmain_ineq, hrhs_le, h34]
  have hM_log_ge : (1 / 2) * Real.log (1 / ((1 - β₁) * ℒ)) ≤ (M : ℝ) * Real.log B_base := by
    have hB_pos : 0 < B_base := by linarith
    have hinv_ge : 1 / (D₀ * (1 - β₁) * ℒ) ≤ B_base ^ M := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hBbase_inv_le (pow_pos hB_pos M).le
      rwa [inv_mul_cancel₀ (pow_pos hB_pos M).ne', mul_comm] at this
    have hlog1 : Real.log (1 / (D₀ * (1 - β₁) * ℒ)) ≤ (M : ℝ) * Real.log B_base := by
      calc Real.log (1 / (D₀ * (1 - β₁) * ℒ)) ≤ Real.log (B_base ^ M) :=
            Real.log_le_log (by positivity) hinv_ge
        _ = (M : ℝ) * Real.log B_base := Real.log_pow B_base M
    have hsq_le : (1 / ((1 - β₁) * ℒ)) ^ (1 / 2 : ℝ) ≤ 1 / (D₀ * (1 - β₁) * ℒ) := by
      have hD0_le : D₀ ≤ (1 / ((1 - β₁) * ℒ)) ^ (1 / 2 : ℝ) := by
        have h1 : D₀ ^ 2 ≤ 1 / ((1 - β₁) * ℒ) := by
          rw [le_div_iff₀ (by positivity)]
          calc D₀ ^ 2 * ((1 - β₁) * ℒ) ≤ D₀ ^ 2 * (1 / C_DH) :=
                mul_le_mul_of_nonneg_left hβ₁_small (by positivity)
            _ ≤ 1 := by
                rw [mul_one_div, div_le_one (lt_of_lt_of_le (by positivity) hD0sq)]; exact hD0sq
        calc D₀ = (D₀ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ (1 / ((1 - β₁) * ℒ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have heq : 1 / ((1 - β₁) * ℒ) =
          (1 / ((1 - β₁) * ℒ)) ^ (1 / 2 : ℝ) * (1 / ((1 - β₁) * ℒ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hdiv_rew : 1 / (D₀ * (1 - β₁) * ℒ) = (1 / ((1 - β₁) * ℒ)) / D₀ := by
        rw [div_div, mul_comm ((1 - β₁) * ℒ) D₀, mul_assoc]
      rw [hdiv_rew, le_div_iff₀ (by linarith)]
      conv_rhs => rw [heq]
      exact mul_le_mul_of_nonneg_left hD0_le (by positivity)
    have hlog2 : (1 / 2) * Real.log (1 / ((1 - β₁) * ℒ)) ≤ Real.log (1 / (D₀ * (1 - β₁) * ℒ)) := by
      rw [← Real.log_rpow (by positivity)]
      exact Real.log_le_log (by positivity) hsq_le
    exact hlog2.trans hlog1
  have hηℒ_lb : (1 / (2 * B_M * Real.log B_base)) * Real.log (1 / ((1 - β₁) * ℒ)) ≤ η * ℒ := by
    have h1 : (1 / 2) * Real.log (1 / ((1 - β₁) * ℒ)) ≤ (B_M * Real.log B_base) * (η * ℒ) := by
      calc (1 / 2) * Real.log (1 / ((1 - β₁) * ℒ)) ≤ (M : ℝ) * Real.log B_base := hM_log_ge
        _ ≤ (B_M * η * ℒ) * Real.log B_base := mul_le_mul_of_nonneg_right hM_le_BM hlogB_pos.le
        _ = (B_M * Real.log B_base) * (η * ℒ) := by ring
    rw [show (1 / (2 * B_M * Real.log B_base)) * Real.log (1 / ((1 - β₁) * ℒ)) =
        ((1 / 2) * Real.log (1 / ((1 - β₁) * ℒ))) / (B_M * Real.log B_base) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hη_eq : η = 10 * (1 - β₀) := by
    by_contra hne
    have hη_left : η = 1 / (100 * ℒ) := by
      rw [hη_def] at hne ⊢
      exact (max_choice _ _).resolve_right hne
    have hηℒ_eq : η * ℒ = 1 / 100 := by rw [hη_left]; field_simp [hℒ_pos.ne']
    rw [hηℒ_eq] at hηℒ_lb
    have hlog_ge_exp : 1 + B_M * Real.log B_base / 25 ≤ Real.log (1 / ((1 - β₁) * ℒ)) := by
      have h1 : C_DH ≤ 1 / ((1 - β₁) * ℒ) := by
        rw [le_div_iff₀ (by positivity)]
        have hpos := lt_of_lt_of_le (Real.exp_pos _) hCDH_exp
        have := mul_le_mul_of_nonneg_left hβ₁_small hpos.le
        rwa [mul_one_div, div_self hpos.ne'] at this
      calc 1 + B_M * Real.log B_base / 25
          = Real.log (Real.exp (1 + B_M * Real.log B_base / 25)) := (Real.log_exp _).symm
        _ ≤ Real.log (1 / ((1 - β₁) * ℒ)) := Real.log_le_log (Real.exp_pos _) (hCDH_exp.trans h1)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge_exp
      (by positivity : 0 ≤ 1 / (2 * B_M * Real.log B_base))
    have hgt : 1 / 100 < (1 / (2 * B_M * Real.log B_base)) * (1 + B_M * Real.log B_base / 25) := by
      have heq : (1 / (2 * B_M * Real.log B_base)) * (1 + B_M * Real.log B_base / 25) =
          1 / (2 * B_M * Real.log B_base) + 1 / 50 := by
        field_simp [hBM_pos.ne', hlogB_pos.ne']; ring
      rw [heq]; linarith [show 0 < 1 / (2 * B_M * Real.log B_base) by positivity]
    linarith
  rw [hη_eq] at hηℒ_lb
  have hlog_nn : 0 ≤ Real.log (1 / ((1 - β₁) * ℒ)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hβ₁_small.trans (div_le_one_of_le₀ hCDH_ge1 (by positivity))
  have h1 : c_DH * Real.log (1 / ((1 - β₁) * ℒ)) ≤ (1 - β₀) * ℒ := by
    calc c_DH * Real.log (1 / ((1 - β₁) * ℒ))
        ≤ (1 / (20 * B_M * Real.log B_base)) * Real.log (1 / ((1 - β₁) * ℒ)) :=
          mul_le_mul_of_nonneg_right hc_le hlog_nn
      _ = ((1 / (2 * B_M * Real.log B_base)) * Real.log (1 / ((1 - β₁) * ℒ))) / 10 := by ring
      _ ≤ (10 * (1 - β₀) * ℒ) / 10 := div_le_div_of_nonneg_right hηℒ_lb (by norm_num)
      _ = (1 - β₀) * ℒ := by ring
  exact (div_le_iff₀ hℒ_pos).mpr h1

/-- **Effective Deuring–Heilbronn zero repulsion** (Linnik's second principle): there exist
effective constants `c_DH > 0`, `C_DH ≥ 1` such that for every modulus `N ≥ 1`, `T ≥ 2`,
nonprincipal quadratic character `χ₁ mod N` with a real zero `β₁ ∈ [3/4, 1)` of
`L(s, χ₁.primitiveCharacter)` satisfying `(1 - β₁) * (log N + log T) ≤ 1 / C_DH`, and every
character `χ mod N` and zero `ρ` of `L(s, χ.primitiveCharacter)` with `|Im ρ| ≤ T` and
`(χ, ρ) ≠ (χ₁, β₁)`:
`c_DH * log (1 / ((1 - β₁) * (log N + log T))) / (log N + log T) ≤ 1 - Re ρ`. -/
theorem exists_deuring_heilbronn :
    ∃ (c_DH C_DH : ℝ), 0 < c_DH ∧ 1 ≤ C_DH ∧
      ∀ {N : ℕ} [NeZero N] {T : ℝ}, 2 ≤ T →
        let ℒ : ℝ := Real.log (N : ℝ) + Real.log T
        ∀ (χ₁ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₁.IsQuadratic →
          ∀ {β₁ : ℝ}, 3 / 4 ≤ β₁ → β₁ < 1 →
          (dirichletPrimLData χ₁).data.entireCompletion (β₁ : ℂ) = 0 →
          (1 - β₁) * ℒ ≤ 1 / C_DH →
          ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
            (dirichletPrimLData χ).data.entireCompletion ρ = 0 →
            |ρ.im| ≤ T →
            ¬ (χ = χ₁ ∧ ρ = (β₁ : ℂ)) →
            c_DH * Real.log (1 / ((1 - β₁) * ℒ)) / ℒ ≤ 1 - ρ.re := by
  classical
  obtain ⟨C_N, hCN_pos, hCN⟩ := StandardLData.exists_local_zero_count_le
  obtain ⟨C_D, hCD_pos, hCD⟩ := StandardLData.exists_iteratedDeriv_negLogDerivL_approx
  obtain ⟨C_H, hCH_pos, hCH⟩ := StandardLData.exists_re_negLogDerivL_le
  obtain ⟨C_sel, hCsel1, hSel⟩ := exists_quad_prime_sum_le_of_real_zero
  -- Define all effective absolute constants upfront.
  set C_err : ℝ := 1000 * (C_D + C_H + 20)
  set A_mul : ℕ := max (⌈60 * Real.log C_sel⌉₊ + 2000)
    (⌈1200 * Real.exp 2 * (C_err + 1)⌉₊ + 20)
  have hA_pos : 1 ≤ A_mul := by omega
  set B_M : ℝ := 368 * C_N + 101
  have hBM_pos : 0 < B_M := by dsimp only [B_M]; linarith only [hCN_pos]
  set B_base : ℝ := 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 2)
  have hBbase_gt2 : 2 < B_base := by
    have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ (A_mul + 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h3 : (2 : ℝ) ≤ (A_mul : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ A_mul + 1)
    dsimp only [B_base]
    calc (2 : ℝ) < 12 * 1 * 2 * 1 := by norm_num
      _ ≤ 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 2) := by
          refine mul_le_mul ?_ h1 zero_le_one (by positivity)
          refine mul_le_mul ?_ h3 (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hlogB_pos : 0 < Real.log B_base := Real.log_pos (by linarith only [hBbase_gt2])
  set D₀ : ℝ := 34 * ((A_mul : ℝ) + 2) * B_M + 1
  have hD₀_ge1 : 1 ≤ D₀ := by
    dsimp only [D₀]
    have hnn : 0 ≤ 34 * ((A_mul : ℝ) + 2) * B_M := by positivity
    linarith only [hnn]
  set C_DH : ℝ := max (max 10 (D₀ ^ 2)) (Real.exp (1 + B_M * Real.log B_base / 25))
  set c_DH : ℝ := min (1 / 10000) (1 / (20 * B_M * Real.log B_base))
  have hcDH_pos : 0 < c_DH := lt_min (by norm_num) (by positivity)
  refine ⟨c_DH, C_DH, hcDH_pos,
    (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N _ T hT ℒ χ₁ hχ₁_ne hχ₁_quad β₁ hβ₁_lo hβ₁_hi hβ₁_zero hβ₁_small χ ρ hρ_zero hρ_im hne_pair
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT, Real.log_two_gt_d9]
  have hℒ_ge : (1 / 2 : ℝ) ≤ ℒ := by dsimp only [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := by linarith
  have h1mβ₁_pos : 0 < 1 - β₁ := by linarith
  -- Step 0: Bound `log(1 / ((1 - β₁) * ℒ)) / ℒ ≤ 19` via Dirichlet's lower bound on `1 - β₁`.
  let _ : NeZero χ₁.conductor := ⟨χ₁.conductor_ne_zero⟩
  set ψ₁ := χ₁.primitiveCharacter
  have hprim₁ : ψ₁.IsPrimitive := χ₁.primitiveCharacter_isPrimitive
  have hquad₁ : ψ₁.IsQuadratic := hχ₁_quad.primitiveCharacter
  have hψ₁_ne : ψ₁ ≠ 1 := fun h1 => hχ₁_ne (by
    have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ₁)
    rw [show χ₁.primitiveCharacter = 1 from h1, map_one] at hch; exact hch.symm)
  have hψ₁_zero : ψ₁.LFunction (β₁ : ℂ) = 0 :=
    (dirichletPrimLData_entireCompletion_eq_zero_iff χ₁ (by simp; linarith)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith)).mp hβ₁_zero
  have hlog_div_ℒ_le : Real.log (1 / ((1 - β₁) * ℒ)) / ℒ ≤ 19 := by
    have hdir := DirichletCharacter.div_level_le_one_sub_of_LFunction_eq_zero hprim₁ hquad₁ hψ₁_ne
      hψ₁_zero
    have hφ_ge : (3 / 2 : ℝ) ≤ Real.goldenRatio := by
      rw [Real.goldenRatio]
      have hsq5 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hlogφ_ge : (1 / 3 : ℝ) ≤ Real.log Real.goldenRatio := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Real.goldenRatio)
      have h2 : Real.goldenRatio⁻¹ ≤ 2 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hq₁_le_N : (χ₁.conductor : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) χ₁.conductor_dvd_level)
    have hq₁_pos : (0 : ℝ) < (χ₁.conductor : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ₁.conductor_ne_zero)
    have h1mβ₁_ge : 1 / (1944 * (N : ℝ)) ≤ 1 - β₁ := by
      calc 1 / (1944 * (N : ℝ)) = (1 / 3) / (648 * (N : ℝ)) := by ring
        _ ≤ Real.log Real.goldenRatio / (648 * (χ₁.conductor : ℝ)) :=
            div_le_div₀ (by linarith) hlogφ_ge (by positivity) (by nlinarith)
        _ ≤ 1 - β₁ := hdir
    have hinv_le : 1 / ((1 - β₁) * ℒ) ≤ 3888 * (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul h1mβ₁_ge hℒ_ge (by norm_num) (by positivity)
      have h2 : (1 / (1944 * (N : ℝ))) * (1 / 2) * (3888 * (N : ℝ)) = 1 := by
        field_simp [hN_pos.ne']; ring
      nlinarith
    have hlog3888 : Real.log 3888 ≤ 9 := by
      have h1 : (3888 : ℝ) ≤ Real.exp 9 := by
        have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (3888 : ℝ) ≤ (27 / 10 : ℝ) ^ 9 := by norm_num
          _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he 9
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log 3888 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) h1
        _ = 9 := Real.log_exp 9
    have hlog_le : Real.log (1 / ((1 - β₁) * ℒ)) ≤ 19 * ℒ := by
      calc Real.log (1 / ((1 - β₁) * ℒ)) ≤ Real.log (3888 * (N : ℝ)) :=
            Real.log_le_log (by positivity) hinv_le
        _ = Real.log 3888 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
        _ ≤ 9 + ℒ := by dsimp only [ℒ]; linarith
        _ ≤ 19 * ℒ := by linarith
    exact (div_le_iff₀ hℒ_pos).mpr hlog_le
  -- Case 1: `1 / 500 ≤ 1 - ρ.re`. Done immediately since `c_DH * 19 ≤ 19 / 10000 < 1 / 500`.
  by_cases hfar : 1 / 500 ≤ 1 - ρ.re
  · have hc_le : c_DH ≤ 1 / 10000 := min_le_left _ _
    have hlog_nn : 0 ≤ Real.log (1 / ((1 - β₁) * ℒ)) / ℒ := by
      refine div_nonneg (Real.log_nonneg ?_) hℒ_pos.le
      rw [le_div_iff₀ (by positivity), one_mul]
      have hCDH1 : (1 : ℝ) ≤ C_DH :=
        (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_left _ _).trans (le_max_left _ _))
      exact hβ₁_small.trans (div_le_one_of_le₀ hCDH1 (by positivity))
    calc c_DH * Real.log (1 / ((1 - β₁) * ℒ)) / ℒ
        = c_DH * (Real.log (1 / ((1 - β₁) * ℒ)) / ℒ) := by ring
      _ ≤ (1 / 10000) * 19 := mul_le_mul hc_le hlog_div_ℒ_le hlog_nn (by norm_num)
      _ ≤ 1 - ρ.re := by linarith
  -- Case 2: `1 - ρ.re < 1 / 500`. Apply Turán's second main theorem at `s₀ = 1 + η + i * ρ.im`.
  push Not at hfar
  set β₀ : ℝ := ρ.re
  set γ₀ : ℝ := ρ.im
  let LOf : DirichletCharacter ℂ N → StandardLData := dirichletPrimLData
  set L₁ : StandardLData := LOf χ
  set L₂ : StandardLData := LOf (χ * χ₁)
  have hρ_strip := L₁.re_mem_Ioo_of_zero hρ_zero
  have h1mβ₀_pos : 0 < 1 - β₀ := by linarith [hρ_strip.2]
  set η : ℝ := max (1 / (100 * ℒ)) (10 * (1 - β₀))
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hη_le50 : η ≤ 1 / 50 := by
    refine max_le ?_ (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hη_le40 : η ≤ 1 / 40 := by linarith
  have hηℒ_ge : 1 / 100 ≤ η * ℒ := by
    have h1 : 1 / (100 * ℒ) ≤ η := le_max_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hℒ_pos.le
    rwa [show 1 / (100 * ℒ) * ℒ = 1 / 100 by field_simp [hℒ_pos.ne']] at h2
  have h1mβ₁_le_η : 1 - β₁ ≤ η := by
    have hD₀_ge100 : (100 : ℝ) ≤ D₀ := by
      dsimp only [D₀, B_M]
      have hA_nn : (0 : ℝ) ≤ (A_mul : ℝ) := Nat.cast_nonneg A_mul
      nlinarith only [hCN_pos, hA_nn]
    have hCDH100 : (100 : ℝ) ≤ C_DH :=
      (by nlinarith only [hD₀_ge100] : (100 : ℝ) ≤ D₀ ^ 2).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : (1 - β₁) * ℒ ≤ 1 / 100 :=
      hβ₁_small.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hCDH100)
    have h4 : 1 - β₁ ≤ 1 / (100 * ℒ) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h3])
    exact h4.trans (le_max_left _ _)
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ₀ : ℂ) * I
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = γ₀ := by simp [s₀]
  set Z₁ : Finset ℂ := (L₁.zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η)
  set Z₂ : Finset ℂ := (L₂.zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η)
  -- Local zero-count bound for `L₁` and `L₂`.
  have hlogγ_le : Real.log (|γ₀| + 2) ≤ 3 * ℒ := by
    have h1 : |γ₀| + 2 ≤ T ^ 3 := by nlinarith [sq_nonneg T]
    calc Real.log (|γ₀| + 2) ≤ Real.log (T ^ 3) :=
          Real.log_le_log (by linarith [abs_nonneg γ₀]) h1
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
      _ ≤ 3 * ℒ := by dsimp only [ℒ]; linarith
  have hL_cond_le : ∀ φ : DirichletCharacter ℂ N,
      Real.log ((LOf φ).data.conductor : ℕ) ≤ Real.log (N : ℝ) := fun φ => by
    rw [dirichletPrimLData_conductor]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero φ.conductor_ne_zero))
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) φ.conductor_dvd_level))
  have hZ_count : ∀ φ : DirichletCharacter ℂ N,
      ∑ z ∈ ((LOf φ).zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η),
        ((LOf φ).zeroOrder z : ℝ) ≤ 184 * C_N * η * ℒ := by
    intro φ
    have hsub : ((LOf φ).zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - s₀‖ ≤ 20 * η) ⊆
        ((LOf φ).zeroFinset (|γ₀| + 1)).filter (fun z => ‖z - (1 + (γ₀ : ℂ) * I)‖ ≤ 21 * η) := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hz'.1, ?_⟩
      have htri := norm_add_le (z - s₀) (s₀ - (1 + (γ₀ : ℂ) * I))
      have hdiff : s₀ - (1 + (γ₀ : ℂ) * I) = (η : ℂ) := by dsimp only [s₀]; push_cast; ring
      rw [sub_add_sub_cancel, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at htri
      linarith [hz'.2]
    have hcn := hCN (LOf φ) γ₀ (21 * η) (by positivity) (by linarith)
    rw [dirichletPrimLData_degree, Nat.cast_one, one_mul] at hcn
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans hcn
    have hlog_sum : Real.log ((LOf φ).data.conductor : ℕ) + Real.log (|γ₀| + 2) ≤ 4 * ℒ := by
      have hcond := hL_cond_le φ
      dsimp only [ℒ] at hlogγ_le ⊢
      linarith only [hcond, hlogγ_le, hlogT_ge]
    have h2 : 21 * η * (Real.log ((LOf φ).data.conductor : ℕ) + Real.log (|γ₀| + 2)) + 1 ≤
        184 * η * ℒ := by
      have hm := mul_le_mul_of_nonneg_left hlog_sum (by linarith only [hη_pos] : 0 ≤ 21 * η)
      linarith only [hm, hηℒ_ge]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCN_pos.le).trans_eq (by ring))
  -- Determine whether the pole at `1` is near `s₀` and must be cancelled by `β₁`.
  set isPoleNear : Prop := (χ = 1 ∨ χ = χ₁) ∧ |γ₀| ≤ 10 * η
  -- Build the combined list of `(index, zero)` pairs `Z_rem ⊆ Fin 2 × ℂ` and weights `wt ≥ 1`.
  let baseZ : Finset (Fin 2 × ℂ) :=
    (Z₁.image (fun z => ((0 : Fin 2), z))) ∪ (Z₂.image (fun z => ((1 : Fin 2), z)))
  let betaPair : Fin 2 × ℂ := if χ = 1 then ((1 : Fin 2), (β₁ : ℂ)) else ((0 : Fin 2), (β₁ : ℂ))
  let ordPair : Fin 2 × ℂ → ℕ := fun p =>
    if p.1 = 0 then L₁.zeroOrder p.2 else L₂.zeroOrder p.2
  let wt : Fin 2 × ℂ → ℕ := fun p =>
    if isPoleNear ∧ p = betaPair then ordPair p - 1 else ordPair p
  let Z_rem : Finset (Fin 2 × ℂ) := baseZ.filter (fun p => 1 ≤ wt p)
  -- Verify `(0, ρ) ∈ Z_rem`!
  have hρ_in_Z₁ : ρ ∈ Z₁ := by
    refine Finset.mem_filter.mpr ⟨(L₁.mem_zeroFinset_iff (|γ₀| + 1) ρ).mpr
      ⟨hρ_zero, by linarith [abs_nonneg γ₀]⟩, ?_⟩
    have hsub : ρ - s₀ = ((-(1 + η - β₀) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀, β₀, γ₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have : 10 * (1 - β₀) ≤ η := le_max_right _ _
    linarith
  have hρ_in_Zrem : ((0 : Fin 2), ρ) ∈ Z_rem := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ_in_Z₁), ?_⟩
    dsimp only [wt]
    by_cases hpn : isPoleNear
    · have hne' : ((0 : Fin 2), ρ) ≠ betaPair := by
        intro heq
        dsimp only [betaPair] at heq
        split_ifs at heq with h1
        · exact absurd (congrArg Prod.fst heq) Fin.zero_ne_one
        · have hχeq : χ = χ₁ := hpn.1.resolve_left h1
          exact hne_pair ⟨hχeq, congrArg Prod.snd heq⟩
      simp only [hpn, hne', and_false, ↓reduceIte, ordPair]
      exact Nat.pos_of_ne_zero ((L₁.zeroOrder_ne_zero_iff ρ).mpr hρ_zero)
    · simp only [hpn, false_and, ↓reduceIte, ordPair]
      exact Nat.pos_of_ne_zero ((L₁.zeroOrder_ne_zero_iff ρ).mpr hρ_zero)
  -- Cardinality bound: `1 ≤ Z_rem.card ≤ 368 * C_N * η * ℒ`.
  set M_act : ℕ := Z_rem.card
  have hMact_pos : 0 < M_act := Finset.card_pos.mpr ⟨((0 : Fin 2), ρ), hρ_in_Zrem⟩
  have hMact_le : (M_act : ℝ) ≤ 368 * C_N * η * ℒ := by
    have h1 : (M_act : ℝ) ≤ ∑ p ∈ Z_rem, (ordPair p : ℝ) := by
      calc (M_act : ℝ) = ∑ _p ∈ Z_rem, (1 : ℝ) := by simp [M_act]
        _ ≤ ∑ p ∈ Z_rem, (ordPair p : ℝ) := Finset.sum_le_sum fun p hp => by
            have hwt := (Finset.mem_filter.mp hp).2
            have hord : 1 ≤ ordPair p := by
              dsimp only [wt] at hwt; split_ifs at hwt <;> omega
            exact_mod_cast hord
    have h2 : ∑ p ∈ Z_rem, (ordPair p : ℝ) ≤
        (∑ z ∈ Z₁, (L₁.zeroOrder z : ℝ)) + ∑ z ∈ Z₂, (L₂.zeroOrder z : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => (ordPair p : ℝ))
        (Finset.filter_subset (fun p => 1 ≤ wt p) baseZ) fun _ _ _ => Nat.cast_nonneg _
      have hun := Finset.sum_union_inter (s₁ := Z₁.image (fun z => ((0 : Fin 2), z)))
        (s₂ := Z₂.image (fun z => ((1 : Fin 2), z))) (f := fun p => (ordPair p : ℝ))
      have hnn : 0 ≤ ∑ p ∈ (Z₁.image (fun z => ((0 : Fin 2), z))) ∩
          (Z₂.image (fun z => ((1 : Fin 2), z))), (ordPair p : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have himg1 : ∑ p ∈ Z₁.image (fun z => ((0 : Fin 2), z)), (ordPair p : ℝ) =
          ∑ z ∈ Z₁, (L₁.zeroOrder z : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]; simp [ordPair]
      have himg2 : ∑ p ∈ Z₂.image (fun z => ((1 : Fin 2), z)), (ordPair p : ℝ) =
          ∑ z ∈ Z₂, (L₂.zeroOrder z : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]; simp [ordPair]
      linarith
    linarith [hZ_count χ, hZ_count (χ * χ₁)]
  -- Set padded `M` and `K = A_mul * M`.
  set M : ℕ := ⌈(368 * C_N + 1) * η * ℒ⌉₊
  have hM_ge_Mact : M_act ≤ M := by
    have hηℒ_pos : 0 < η * ℒ := mul_pos hη_pos hℒ_pos
    have hle : (M_act : ℝ) ≤ (368 * C_N + 1) * η * ℒ := by nlinarith only [hMact_le, hηℒ_pos]
    exact Nat.le_ceil _ |> fun h => by exact_mod_cast hle.trans h
  have hM_pos : 1 ≤ M := le_trans hMact_pos hM_ge_Mact
  have hM_le_BM : (M : ℝ) ≤ B_M * η * ℒ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (368 * C_N + 1) * η * ℒ)
    dsimp only [B_M]; nlinarith only [hlt, hηℒ_ge]
  have hηℒ_le_M : η * ℒ ≤ (M : ℝ) := by
    have hηℒ_pos : 0 < η * ℒ := mul_pos hη_pos hℒ_pos
    have h1 : η * ℒ ≤ (368 * C_N + 1) * η * ℒ := by nlinarith only [hCN_pos, hηℒ_pos]
    exact h1.trans (Nat.le_ceil _)
  set K : ℕ := A_mul * M
  -- Set up Turán's second main theorem on `Z_rem`!
  let eZ : Fin M_act ≃ Z_rem := (Fintype.equivFinOfCardEq (Fintype.card_coe Z_rem)).symm
  let wVec : Fin M_act → ℂ := fun j => (η : ℂ) / (s₀ - (eZ j).1.2)
  have hw_pos : ∀ j : Fin M_act, 0 < ‖wVec j‖ := fun j => by
    have hp := Finset.mem_filter.mp (eZ j).2
    have hstrip : ((eZ j).1.2).re < 1 := by
      rcases Finset.mem_union.mp hp.1 with h1 | h2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
        have hz0 := ((L₁.mem_zeroFinset_iff _ z).mp (Finset.mem_filter.mp hz).1).1
        rw [← congrArg Prod.snd heq]; exact (L₁.re_mem_Ioo_of_zero hz0).2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
        have hz0 := ((L₂.mem_zeroFinset_iff _ z).mp (Finset.mem_filter.mp hz).1).1
        rw [← congrArg Prod.snd heq]; exact (L₂.re_mem_Ioo_of_zero hz0).2
    have hne : s₀ - (eZ j).1.2 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [hs₀_re] at this; linarith
    dsimp only [wVec]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    exact div_pos hη_pos (norm_pos_iff.mpr hne)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M_act))
    (fun j => ‖wVec j‖) ⟨⟨0, hMact_pos⟩, Finset.mem_univ _⟩
  set lam_max : ℝ := ‖wVec j_max‖
  have hlam_pos : 0 < lam_max := hw_pos j_max
  have hlam_ge : 10 / 11 ≤ lam_max := by
    let jρ : Fin M_act := eZ.symm ⟨((0 : Fin 2), ρ), hρ_in_Zrem⟩
    have h1 : ‖wVec jρ‖ ≤ lam_max := hj_max jρ (Finset.mem_univ _)
    have heq : (eZ jρ).1.2 = ρ := by simp [jρ]
    have hval : ‖wVec jρ‖ = η / (1 + η - β₀) := by
      dsimp only [wVec]; rw [heq]
      have hsub : s₀ - ρ = ((1 + η - β₀ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₀, β₀, γ₀]
      rw [hsub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hη_pos (by linarith))]
    rw [hval] at h1
    have h10 : 10 * (1 - β₀) ≤ η := le_max_right _ _
    have h2 : 10 / 11 ≤ η / (1 + η - β₀) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact h2.trans h1
  let zVec : Fin M_act → ℂ := fun j => wVec j / (lam_max : ℂ)
  let bVec : Fin M_act → ℝ := fun j => (wt (eZ j).1 : ℝ)
  have hz_le1 : ∀ j, ‖zVec j‖ ≤ 1 := fun j => by
    dsimp only [zVec]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    exact (div_le_one hlam_pos).mpr (hj_max j (Finset.mem_univ _))
  have hz_eq1 : ∃ j₀, ‖zVec j₀‖ = 1 := ⟨j_max, by
    dsimp only [zVec]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_self hlam_pos.ne']⟩
  have hb_ge1 : ∀ j, 1 ≤ bVec j := fun j => by
    dsimp only [bVec]; exact_mod_cast (Finset.mem_filter.mp (eZ j).2).2
  -- Apply Turán's second main theorem to obtain `k_pow ∈ [K + 1, K + M_act]`, write `k = k_pow -
  -- 1`.
  obtain ⟨k_pow, hk_mem, hk_turan⟩ := turan_second_main_theorem hMact_pos K zVec bVec hz_le1 hz_eq1
    hb_ge1
  have hk_lo : K + 1 ≤ k_pow := (Finset.mem_Icc.mp hk_mem).1
  have hk_hi : k_pow ≤ K + M_act := (Finset.mem_Icc.mp hk_mem).2
  set k : ℕ := k_pow - 1
  have hk_succ : k + 1 = k_pow := by omega
  have hk_ge_K : K ≤ k := by omega
  have hK_pos : 1 ≤ K := Nat.mul_pos hA_pos hM_pos
  have hk_pos : 1 ≤ k := by omega
  have hk_le_AM : k + 1 ≤ (A_mul + 1) * M := by
    have : k + 1 ≤ A_mul * M + M := by omega
    linarith only [this]
  -- Convert the Turán lower bound back to `∑ p ∈ Z_rem, (wt p) * (η / (s₀ - p.2)) ^ (k + 1)`.
  have hsum_turan_ge : lam_max ^ (k + 1) * ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M ≤
      ‖∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)‖ := by
    have hrew : ∑ j : Fin M_act, (bVec j : ℂ) * zVec j ^ (k + 1) =
        ((lam_max : ℂ) ^ (k + 1))⁻¹ *
          ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1) := by
      have h1 : ∑ j : Fin M_act, (bVec j : ℂ) * zVec j ^ (k + 1) =
          ((lam_max : ℂ) ^ (k + 1))⁻¹ *
            ∑ j : Fin M_act, (bVec j : ℂ) * wVec j ^ (k + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [zVec]; rw [div_pow]; ring
      rw [h1]; congr 1
      rw [Fintype.sum_equiv eZ (fun j => (bVec j : ℂ) * wVec j ^ (k + 1))
        (fun p : Z_rem => (wt p.1 : ℂ) * ((η : ℂ) / (s₀ - p.1.2)) ^ (k + 1))
        (fun j => by simp [bVec, wVec])]
      exact Finset.sum_coe_sort Z_rem (fun p => (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1))
    rw [← hk_succ] at hk_turan
    rw [hrew, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos] at hk_turan
    have hmono := turan_factor_antitone (K := K) hMact_pos hM_ge_Mact
    have h2 : lam_max ^ (k + 1) * ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M ≤
        lam_max ^ (k + 1) * ((M_act : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M_act))) ^ M_act :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hk_turan (by positivity : 0 ≤ lam_max ^ (k + 1))
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hlam_pos _).ne', one_mul] at h3
    exact h2.trans h3
  -- Now upper-bound `‖∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)‖`!
  -- Part A: Connect `∑ p ∈ Z_rem` to `∑_{Z₁} + ∑_{Z₂} - pole_term`.
  have hZrem_vs_poles :
      ‖((L₁.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ((L₂.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)) +
        ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)‖ ≤
      ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + (1 / 10 : ℝ) ^ k :=
    dh_zrem_vs_poles_le χ₁ χ hχ₁_ne hχ₁_quad hβ₁_hi hβ₁_zero hη_pos h1mβ₁_le_η
  -- Part B: Apply `exists_iteratedDeriv_negLogDerivL_approx` to `L₁` and `L₂`.
  have hCD1 := hCD L₁ γ₀ hη_pos hη_le40 hk_pos
  have hCD2 := hCD L₂ γ₀ hη_pos hη_le40 hk_pos
  have hCD_err_le : ∀ φ : DirichletCharacter ℂ N,
      C_D * (η * (Real.log ((LOf φ).data.conductor : ℕ) +
        ((LOf φ).data.degree : ℝ) * Real.log (|γ₀| + 2)) + ((LOf φ).data.degree : ℝ)) *
        (1 / 10 : ℝ) ^ k ≤ 4 * C_D * (η * ℒ + 1) * (1 / 10 : ℝ) ^ k := fun φ => by
    rw [dirichletPrimLData_degree, Nat.cast_one, one_mul]
    have h1 : Real.log ((LOf φ).data.conductor : ℕ) + Real.log (|γ₀| + 2) ≤ 4 * ℒ := by
      have hcond := hL_cond_le φ
      dsimp only [ℒ] at hlogγ_le ⊢
      linarith only [hcond, hlogγ_le, hlogT_ge]
    have h2 : η * (Real.log ((LOf φ).data.conductor : ℕ) + Real.log (|γ₀| + 2)) + 1 ≤
        4 * (η * ℒ + 1) := by
      have hm := mul_le_mul_of_nonneg_left h1 hη_pos.le
      linarith only [hm]
    have h3 := mul_le_mul_of_nonneg_left h2 hCD_pos.le
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k)
    linarith only [h4]
  -- Part C: Bound `‖η^(k+1) * ((-1)^k/k!) * (negLogDerivL L₁ + negLogDerivL L₂)^(k)(s₀)‖`!
  -- First express it as `η^(k+1) / k! * LSeries (logMul^[k] (L₁.vonMangoldtCoeff +
  -- L₂.vonMangoldtCoeff)) s₀`,
  -- split off imprimitive `p ∣ N` terms, small `m ≤ Y₀`, non-primes, and large primes `p > Y₀`.
  set Y₀ : ℝ := C_sel * (χ₁.conductor : ℝ) ^ 32
  have hmax_log : η * Real.log (max Y₀ (N : ℝ)) ≤ (k : ℝ) / 30 := by
    have hlogY : Real.log Y₀ ≤ Real.log C_sel + 32 * ℒ := by
      dsimp only [Y₀]
      have hq_pos : (0 : ℝ) < (χ₁.conductor : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ₁.conductor_ne_zero)
      have hq_le : Real.log (χ₁.conductor : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq_pos
          (Nat.cast_le.mpr
            (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) χ₁.conductor_dvd_level))
      rw [Real.log_mul (by linarith only [hCsel1]) (pow_ne_zero 32 hq_pos.ne'), Real.log_pow]
      push_cast; dsimp only [ℒ]; linarith only [hq_le, hlogT_ge]
    have hlogM : Real.log (max Y₀ (N : ℝ)) ≤ Real.log C_sel + 32 * ℒ := by
      rcases max_choice Y₀ (N : ℝ) with h | h
      · rw [h]; exact hlogY
      · rw [h]; dsimp only [ℒ]; linarith only [Real.log_nonneg hCsel1, hlogN_nn, hlogT_ge]
    have hA_ge : 60 * Real.log C_sel + 2000 ≤ (A_mul : ℝ) := by
      have h1 : ⌈60 * Real.log C_sel⌉₊ + 2000 ≤ A_mul := le_max_left _ _
      have h2 : ((⌈60 * Real.log C_sel⌉₊ + 2000 : ℕ) : ℝ) ≤ (A_mul : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith only [h2, Nat.le_ceil (60 * Real.log C_sel)]
    have hk_ge_AM : (A_mul : ℝ) * (η * ℒ) ≤ (k : ℝ) := by
      have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K
      have h2 : (K : ℝ) = (A_mul : ℝ) * (M : ℝ) := by dsimp only [K]; push_cast; rfl
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_left hηℒ_le_M (Nat.cast_nonneg A_mul)).trans h1
    have hlogC_nn : 0 ≤ Real.log C_sel := Real.log_nonneg hCsel1
    have hη_logC : 30 * η * Real.log C_sel ≤ 60 * Real.log C_sel * (η * ℒ) := by
      have h2ℒ : (1 : ℝ) ≤ 2 * ℒ := by linarith only [hℒ_ge]
      have hmul := mul_le_mul_of_nonneg_left h2ℒ
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 30 * η) hlogC_nn)
      linarith only [hmul]
    have hmulA := mul_le_mul_of_nonneg_right hA_ge (mul_nonneg hη_pos.le hℒ_pos.le)
    have hmul30 := mul_le_mul_of_nonneg_left hlogM (by linarith only [hη_pos] : 0 ≤ 30 * η)
    linarith only [hmul30, hη_logC, hmulA, hk_ge_AM, mul_pos hη_pos hℒ_pos]
  -- Bound the Dirichlet series sum `η^(k+1) * ((-1)^k/k!) * (negLogDerivL L₁ + negLogDerivL
  -- L₂)^(k)(s₀)` via `dh_deriv_series_upper`.
  have hderiv_upper :
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L₁.data) s₀) +
        (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L₂.data) s₀)‖ ≤
      16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η +
        (4 * C_H + 100 + 2 * η * ℒ) * (1 / 10 : ℝ) ^ k :=
    dh_deriv_series_upper hCH_pos hCH hCsel1 hSel χ₁ χ hχ₁_ne hχ₁_quad hβ₁_lo hβ₁_hi hβ₁_zero
      (by dsimp only [ℒ]; linarith only [hlogT_ge]) hη_pos hη_le40 hk_pos hmax_log
  -- Combine Turán lower bound with Parts A, B, C!
  have hcomb_upper :
      ‖∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)‖ ≤
      17 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η + C_err * (η * ℒ) * (1 / 10 : ℝ) ^ k := by
    let T1 := (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (negLogDerivL L₁.data) s₀)
    let T2 := (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (negLogDerivL L₂.data) s₀)
    let P1 := (L₁.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
        ∑ z ∈ Z₁, (L₁.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)
    let P2 := (L₂.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
        ∑ z ∈ Z₂, (L₂.zeroOrder z : ℂ) * ((η : ℂ) / (s₀ - z)) ^ (k + 1)
    let S := ∑ p ∈ Z_rem, (wt p : ℂ) * ((η : ℂ) / (s₀ - p.2)) ^ (k + 1)
    have hsplit : S = (P1 + P2 + S) + (T1 - P1) + (T2 - P2) - (T1 + T2) := by ring
    have htri : ‖S‖ ≤ ‖P1 + P2 + S‖ + ‖T1 - P1‖ + ‖T2 - P2‖ + ‖T1 + T2‖ := by
      calc ‖S‖ = ‖(P1 + P2 + S) + (T1 - P1) + (T2 - P2) - (T1 + T2)‖ := congrArg norm hsplit
        _ ≤ ‖(P1 + P2 + S) + (T1 - P1) + (T2 - P2)‖ + ‖T1 + T2‖ := norm_sub_le _ _
        _ ≤ ‖(P1 + P2 + S) + (T1 - P1)‖ + ‖T2 - P2‖ + ‖T1 + T2‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖P1 + P2 + S‖ + ‖T1 - P1‖ + ‖T2 - P2‖ + ‖T1 + T2‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    have h1' : ‖T1 - P1‖ ≤ 4 * C_D * (η * ℒ + 1) * (1 / 10 : ℝ) ^ k :=
      hCD1.trans (hCD_err_le χ)
    have h2' : ‖T2 - P2‖ ≤ 4 * C_D * (η * ℒ + 1) * (1 / 10 : ℝ) ^ k :=
      hCD2.trans (hCD_err_le (χ * χ₁))
    have h3' : ‖P1 + P2 + S‖ ≤ ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + (1 / 10 : ℝ) ^ k :=
      hZrem_vs_poles
    have h4' : ‖T1 + T2‖ ≤ 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η +
        (4 * C_H + 100 + 2 * η * ℒ) * (1 / 10 : ℝ) ^ k := hderiv_upper
    have h100 : (1 : ℝ) ≤ 100 * (η * ℒ) := by linarith only [hηℒ_ge]
    have hpow_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k := by positivity
    have hcoeff_err : (1 : ℝ) + 4 * C_D * (η * ℒ + 1) + 4 * C_D * (η * ℒ + 1) +
        (4 * C_H + 100 + 2 * η * ℒ) ≤ C_err * (η * ℒ) := by
      dsimp only [C_err]
      nlinarith only [h100, hCD_pos, hCH_pos]
    have hmul_pow := mul_le_mul_of_nonneg_right hcoeff_err hpow_nn
    have h17 : ((k + 1 : ℕ) : ℝ) * (1 - β₁) / η + 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η =
        17 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by ring
    change ‖S‖ ≤ _
    linarith only [htri, h1', h2', h3', h4', hmul_pow, h17]
  -- Step 4: Beat the `(1/10)^k` error term and extract Deuring–Heilbronn repulsion via
  -- `dh_extract_repulsion`.
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; linarith only [hCD_pos, hCH_pos]
  have hCDH_ge1 : 1 ≤ C_DH :=
    (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact dh_extract_repulsion hCerr_pos hBM_pos hBbase_gt2 rfl hD₀_ge1
    (by dsimp only [D₀]; linarith) hCDH_ge1 ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _) (min_le_right _ _) (le_max_right _ _) hℒ_pos h1mβ₁_pos hβ₁_small
    rfl hη_pos hM_pos rfl hk_ge_K hk_le_AM hM_le_BM hηℒ_le_M hlam_ge hsum_turan_ge hcomb_upper

end Papers.arxiv_2202_07961

end
