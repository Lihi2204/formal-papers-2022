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

public import Papers.arxiv_2202_07961.ExplicitFormulaBounds
public import Papers.arxiv_2202_07961.PrimeDensityGRH

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Complex.Hadamard.RealPart
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Hadamard Local Zero Counts and High Derivatives (`arXiv:2202.07961`)

This module supplies the shared analytic infrastructure for both Deuring–Heilbronn zero repulsion
and Gallagher's log-free zero-density theorem needed for the unconditional proof of Theorem
`th:prime_density` (Part 2) of `arXiv:2202.07961`:

## Main results

- `StandardLData.exists_re_negLogDerivL_le`: real-part Hadamard upper bound for `-L'/L(s)` on
  `1 < Re s ≤ 2` keeping any finite subset `S` of zeros explicit.
- `StandardLData.exists_local_zero_count_le`: log-free Jensen/Hadamard local zero count in disks
  `‖ρ - (1 + it)‖ ≤ r` (`0 < r ≤ 1/2`): `N(1 + it, r) ≤ C_N * (r * (log N + d * log(|t| + 2)) + d)`.
- `StandardLData.exists_iteratedDeriv_negLogDerivL_approx`: log-free local zero-sum approximation
  to `η^(k+1) * ((-1)^k / k!) * (-L'/L)^(k)(1 + η + it)` with error `O((η ℒ + d) * 10^(-k))`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real ArithmeticFunction
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2202_07961

/-! ### 1. Real-part Hadamard upper bound and local zero count for `StandardLData` -/

namespace StandardLData

/-- **Real-part Hadamard upper bound on `1 < Re s ≤ 2`**: for any `StandardLData` record `L`,
any `s` with `1 < s.re ≤ 2`, and any finite set `S` of complex numbers,
`Re(-L'/L(s)) ≤
  m_1 * Re(1/(s - 1)) + C₀ * (log N + d * log(|Im s| + 2)) - ∑_{ρ ∈ S} m_ρ Re(1/(s - ρ))`. -/
theorem exists_re_negLogDerivL_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (L : StandardLData) {s : ℂ}, 1 < s.re → s.re ≤ 2 →
      ∀ S : Finset ℂ,
        (negLogDerivL L.data s).re ≤
          (L.poleOrderAtOne : ℝ) * ((s - 1)⁻¹).re +
          C₀ * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|s.im| + 2)) -
          ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re := by
  obtain ⟨C_γ, hCγ_pos, hCγ⟩ := exists_norm_logDeriv_gammaFactor_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₀ : ℝ := C_γ + 1 + 1 / Real.log 2
  refine ⟨C₀, by positivity, fun L s hs1 hs2 S => ?_⟩
  have hs0 : s ≠ 0 := fun h => by subst h; simp at hs1; linarith
  have hs1_ne : s ≠ 1 := fun h => by subst h; simp at hs1
  have hnorm_ge : (1 / 4 : ℝ) ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    linarith [le_abs_self s.re]
  have hgam_bd : ‖logDeriv L.data.gammaFactor s‖ ≤
      C_γ * (L.data.degree : ℝ) * Real.log (|s.im| + 2) :=
    hCγ L s ⟨by linarith, hs2⟩ hnorm_ge
  have hgam_re : (logDeriv L.data.gammaFactor s).re ≤
      C_γ * (L.data.degree : ℝ) * Real.log (|s.im| + 2) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hgam_bd)
  have hhad : ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) * (1 / (s - ρ)).re ≤
      (logDeriv L.data.entireCompletion s).re := by
    have h1 := L.orderLE_one.sum_divisor_toNat_mul_re_one_div_sub_le_re_logDeriv
      L.hasMeromorphic.differentiable_entireCompletion L.entireCompletion_zero_ne_zero
      (a := 1) (c := (-1 : ℂ) ^ L.data.polarPolynomial.natDegree * L.data.rootNumber)
      (fun z => L.hasFE.entireCompletion_one_sub_eq_mul_conj_conj L.hasMeromorphic z)
      (L.nonvanishing_re_ge_one s hs1.le) S
      (fun ρ _ hρ => (L.re_mem_Ioo_of_zero hρ).2.le.trans hs1.le)
    simpa only [zeroOrder_eq_toNat] using h1
  have hpol_re : (logDeriv (fun z => L.data.polarPolynomial.eval z) s).re ≤
      (L.poleOrderAtOne : ℝ) * ((s - 1)⁻¹).re + 1 := by
    rw [L.logDeriv_polarPolynomial_eq hs0 hs1_ne]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.add_re]
    have hs_inv : (s⁻¹).re ≤ 1 := by
      have h1 : (s⁻¹).re ≤ ‖s⁻¹‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [norm_inv] at h1
      have hns : (1 : ℝ) ≤ ‖s‖ := by
        have := Complex.abs_re_le_norm s; linarith [le_abs_self s.re]
      exact h1.trans (inv_le_one_of_one_le₀ hns)
    have hpo_le1 : (L.poleOrderAtOne : ℝ) ≤ 1 := by
      rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne_eq, h]
    nlinarith [Nat.cast_nonneg (α := ℝ) L.poleOrderAtOne]
  have hlog_ge : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hdeg_ge1 : (1 : ℝ) ≤ (L.data.degree : ℝ) := by exact_mod_cast L.hasDirichlet.degree_pos
  have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * ((L.data.degree : ℝ) * Real.log (|s.im| + 2)) := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
    nlinarith
  have hneg_re : (negLogDerivL L.data s).re =
      -(logDeriv L.data.entireCompletion s).re +
      (logDeriv (fun z => L.data.polarPolynomial.eval z) s).re +
      Real.log (L.data.conductor : ℕ) / 2 +
      (logDeriv L.data.gammaFactor s).re := by
    rw [negLogDerivL_eq]
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
  have hC0_bd : Real.log (L.data.conductor : ℕ) / 2 +
      C_γ * (L.data.degree : ℝ) * Real.log (|s.im| + 2) + 1 ≤
      C₀ * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|s.im| + 2)) := by
    dsimp only [C₀]
    have hnn2 : 0 ≤ (L.data.degree : ℝ) * Real.log (|s.im| + 2) := by
      have : 0 ≤ Real.log (|s.im| + 2) := le_trans hlog2_pos.le hlog_ge
      positivity
    have hnn_logN : 0 ≤ (C_γ + 1 / Real.log 2) * Real.log (L.data.conductor : ℕ) := by positivity
    nlinarith
  linarith

/-- **Log-free Jensen/Hadamard local zero count**: for any `StandardLData` record `L`, any height
`t : ℝ`, and any radius `0 < r ≤ 1 / 2`, the total multiplicity of zeros in `‖ρ - (1 + it)‖ ≤ r`
is at most `C_N * (r * (log N + d * log(|t| + 2)) + d)`. -/
theorem exists_local_zero_count_le :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (L : StandardLData) (t r : ℝ), 0 < r → r ≤ 1 / 2 →
      ∑ ρ ∈ (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r),
          (L.zeroOrder ρ : ℝ) ≤
        C_N * (r * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
          (L.data.degree : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_re_negLogDerivL_le
  set C_N : ℝ := 5 * (C₀ + C₀ * Real.log 2 + 3)
  refine ⟨C_N, by positivity, fun L t r hr hr_half => ?_⟩
  set s₁ : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * I
  set S : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r)
  have hs₁_re : s₁.re = 1 + r := by simp [s₁]
  have hs₁_im : s₁.im = t := by simp [s₁]
  -- Each zero `ρ ∈ S` contributes `≥ 1 / (5 * r)` to `Re(1 / (s₁ - ρ))`.
  have hsum_ge : (1 / (5 * r)) * ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) ≤
      ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) * (1 / (s₁ - ρ)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hρ' := Finset.mem_filter.mp hρ
    have hρ0 := (L.mem_zeroFinset_iff (|t| + 1) ρ).mp hρ'.1 |>.1
    have hstrip := L.re_mem_Ioo_of_zero hρ0
    have hdist : ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r := hρ'.2
    have hre_sub : 1 - ρ.re ≤ r := by
      have h1 := Complex.abs_re_le_norm (ρ - (1 + (t : ℂ) * I))
      have h2 : (ρ - (1 + (t : ℂ) * I)).re = ρ.re - 1 := by simp
      rw [h2, abs_of_neg (by linarith [hstrip.2])] at h1
      linarith
    have him_sub : |ρ.im - t| ≤ r := by
      have h1 := Complex.abs_im_le_norm (ρ - (1 + (t : ℂ) * I))
      have h2 : (ρ - (1 + (t : ℂ) * I)).im = ρ.im - t := by simp
      rw [h2] at h1
      exact h1.trans hdist
    have hnum_ge : r ≤ (s₁ - ρ).re := by simp [hs₁_re]; linarith [hstrip.2]
    have hnum_le : (s₁ - ρ).re ≤ 2 * r := by simp [hs₁_re]; linarith
    have him_eq : |(s₁ - ρ).im| ≤ r := by
      have : (s₁ - ρ).im = -(ρ.im - t) := by simp [hs₁_im]
      rw [this, abs_neg]; exact him_sub
    have hnsq_le : Complex.normSq (s₁ - ρ) ≤ 5 * r ^ 2 := by
      rw [Complex.normSq_apply]
      have hsq1 : (s₁ - ρ).re * (s₁ - ρ).re ≤ 4 * r ^ 2 := by nlinarith
      have hsq2 : (s₁ - ρ).im * (s₁ - ρ).im ≤ r ^ 2 := by
        rw [← sq, ← sq_abs]; nlinarith [abs_nonneg (s₁ - ρ).im]
      linarith
    have hnsq_pos : 0 < Complex.normSq (s₁ - ρ) := by
      rw [Complex.normSq_pos]; intro h0; have := congrArg Complex.re h0
      simp [hs₁_re] at this; linarith [hstrip.2, hr]
    have hre_inv : (1 / (s₁ - ρ)).re ≥ 1 / (5 * r) := by
      rw [one_div, Complex.inv_re, ge_iff_le, div_le_div_iff₀ (by positivity) hnsq_pos]
      nlinarith
    calc (1 / (5 * r)) * (L.zeroOrder ρ : ℝ)
        = (L.zeroOrder ρ : ℝ) * (1 / (5 * r)) := by ring
      _ ≤ (L.zeroOrder ρ : ℝ) * (1 / (s₁ - ρ)).re :=
          mul_le_mul_of_nonneg_left hre_inv (Nat.cast_nonneg _)
  -- Lower bound `Re(negLogDerivL L.data s₁)` via `-d * (-ζ'/ζ(1 + r))`.
  have hzeta_bd : (-deriv riemannZeta ((1 + r : ℝ) : ℂ) / riemannZeta ((1 + r : ℝ) : ℂ)).re ≤
      1 / r + C₀ * Real.log 2 := by
    let χ1 : DirichletCharacter ℂ 1 := 1
    have hprim1 : χ1.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
    let L1 := dirichletStandardLData χ1 hprim1
    have h1 := hC₀ L1 (s := ((1 + r : ℝ) : ℂ)) (by simp; linarith) (by simp; linarith) ∅
    have hld1 : negLogDerivL L1.data ((1 + r : ℝ) : ℂ) =
        -deriv riemannZeta ((1 + r : ℝ) : ℂ) / riemannZeta ((1 + r : ℝ) : ℂ) := by
      rw [L1.negLogDerivL_eq_LSeries _ (by simp; linarith)]
      have hL : LSeries L1.vonMangoldtCoeff ((1 + r : ℝ) : ℂ) =
          LSeries (fun n => (Λ n : ℂ)) ((1 + r : ℝ) : ℂ) := by
        refine LSeries_congr (fun {n} _ => ?_) _
        rw [show L1.vonMangoldtCoeff n = χ1 n * (Λ n : ℂ) from
          dirichletStandardLData_vonMangoldtCoeff χ1 hprim1 n]
        have hu : IsUnit (n : ZMod 1) := by
          rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one
        simp [χ1, MulChar.one_apply hu]
      rw [hL, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp; linarith)]
    have hpo1 : (L1.poleOrderAtOne : ℝ) = 1 := by
      simp [L1, dirichletStandardLData_poleOrderAtOne_one χ1 hprim1 rfl]
    have hcond1 : (L1.data.conductor : ℕ) = 1 := dirichletStandardLData_conductor χ1 hprim1
    have hdeg1 : (L1.data.degree : ℝ) = 1 := by simp [L1, dirichletStandardLData_degree]
    have hsub1 : ((((1 + r : ℝ) : ℂ) - 1)⁻¹).re = 1 / r := by
      have : ((1 + r : ℝ) : ℂ) - 1 = (r : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hld1, hpo1, hcond1, hdeg1, hsub1] at h1
    simpa using h1
  have hneg_ge : -((L.data.degree : ℝ) * (1 / r + C₀ * Real.log 2)) ≤
    (negLogDerivL L.data s₁).re := by
    have hnorm_le : ‖negLogDerivL L.data s₁‖ ≤
        (L.data.degree : ℝ) *
          (-deriv riemannZeta ((1 + r : ℝ) : ℂ) / riemannZeta ((1 + r : ℝ) : ℂ)).re := by
      rw [L.negLogDerivL_eq_LSeries s₁ (by simp [hs₁_re]; linarith), LSeries]
      have hΛ_sum : LSeriesSummable (fun n => (Λ n : ℂ)) ((1 + r : ℝ) : ℂ) :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; linarith)
      have hsum_L : Summable (LSeries.term L.vonMangoldtCoeff s₁) := by
        refine Summable.of_norm_bounded (hΛ_sum.norm.mul_left (L.data.degree : ℝ)) fun n => ?_
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg vonMangoldt_nonneg]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs₁_re, Complex.ofReal_re, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (L.norm_vonMangoldtCoeff_le n) (by positivity)
      have hzeta_eq : (-deriv riemannZeta ((1 + r : ℝ) : ℂ) / riemannZeta ((1 + r : ℝ) : ℂ)).re =
          ∑' n : ℕ, ‖LSeries.term (fun k => (Λ k : ℂ)) ((1 + r : ℝ) : ℂ) n‖ := by
        rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp; linarith),
          LSeries]
        have hre := (Complex.reCLM.hasSum hΛ_sum.hasSum).tsum_eq
        simp only [Complex.reCLM_apply] at hre
        rw [← hre]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, ← Complex.ofReal_natCast,
            ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re,
            Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))]
      rw [hzeta_eq, ← tsum_mul_left]
      calc ‖∑' n : ℕ, LSeries.term L.vonMangoldtCoeff s₁ n‖
          ≤ ∑' n : ℕ, ‖LSeries.term L.vonMangoldtCoeff s₁ n‖ := norm_tsum_le_tsum_norm hsum_L.norm
        _ ≤ ∑' n : ℕ, (L.data.degree : ℝ) *
              ‖LSeries.term (fun k => (Λ k : ℂ)) ((1 + r : ℝ) : ℂ) n‖ := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsum_L.norm (hΛ_sum.norm.mul_left _)
            by_cases hn : n = 0
            · simp [hn, LSeries.term]
            · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
              simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
                Real.norm_eq_abs,
                abs_of_nonneg vonMangoldt_nonneg]
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
                Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs₁_re, Complex.ofReal_re,
                ← mul_div_assoc]
              exact div_le_div_of_nonneg_right (L.norm_vonMangoldtCoeff_le n) (by positivity)
    have hre_ge := neg_abs_le (negLogDerivL L.data s₁).re
    have habs_le := (Complex.abs_re_le_norm (negLogDerivL L.data s₁)).trans hnorm_le
    have hmul_bd := mul_le_mul_of_nonneg_left hzeta_bd (Nat.cast_nonneg (α := ℝ) L.data.degree)
    linarith
  have hmain := hC₀ L (s := s₁) (by simp [hs₁_re]; linarith) (by simp [hs₁_re]; linarith) S
  rw [hs₁_im] at hmain
  have hpole_le : (L.poleOrderAtOne : ℝ) * ((s₁ - 1)⁻¹).re ≤ (L.data.degree : ℝ) * (1 / r) := by
    have hinv_re : ((s₁ - 1)⁻¹).re ≤ 1 / r := by
      have hre : (s₁ - 1).re = r := by simp [hs₁_re]
      have hnsq : r ^ 2 ≤ Complex.normSq (s₁ - 1) := by
        rw [Complex.normSq_apply, hre, sq]; nlinarith
      rw [Complex.inv_re, hre, one_div]
      exact (div_le_div_of_nonneg_left hr.le (by positivity) hnsq).trans_eq
        (by field_simp [hr.ne'])
    have hpo_le_d : (L.poleOrderAtOne : ℝ) ≤ (L.data.degree : ℝ) := by
      have h1 : (L.poleOrderAtOne : ℝ) ≤ 1 := by
        rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne_eq, h]
      have h2 : (1 : ℝ) ≤ (L.data.degree : ℝ) := by exact_mod_cast L.hasDirichlet.degree_pos
      linarith
    calc (L.poleOrderAtOne : ℝ) * ((s₁ - 1)⁻¹).re
        ≤ (L.poleOrderAtOne : ℝ) * (1 / r) :=
          mul_le_mul_of_nonneg_left hinv_re (Nat.cast_nonneg _)
      _ ≤ (L.data.degree : ℝ) * (1 / r) :=
          mul_le_mul_of_nonneg_right hpo_le_d (by positivity)
  have hcomb : (1 / (5 * r)) * ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) ≤
      2 * (L.data.degree : ℝ) * (1 / r) +
      C₀ * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
      (L.data.degree : ℝ) * (C₀ * Real.log 2) := by linarith
  have hmul5r := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 5 * r)
  have hlhs : 5 * r * ((1 / (5 * r)) * ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ)) =
      ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) := by field_simp [hr.ne']
  rw [hlhs] at hmul5r
  have hrhs : 5 * r * (2 * (L.data.degree : ℝ) * (1 / r) +
        C₀ * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
        (L.data.degree : ℝ) * (C₀ * Real.log 2)) ≤
      C_N * (r * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
        (L.data.degree : ℝ)) := by
    have hterm1 : 5 * r * (2 * (L.data.degree : ℝ) * (1 / r)) = 10 * (L.data.degree : ℝ) := by
      field_simp [hr.ne']; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdeg_nn : (0 : ℝ) ≤ L.data.degree := Nat.cast_nonneg _
    have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    have hlogt_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hA_nn : 0 ≤ r * (Real.log (L.data.conductor : ℕ) +
        (L.data.degree : ℝ) * Real.log (|t| + 2)) := by positivity
    have hterm2 : 5 * r * (C₀ * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (|t| + 2))) =
        5 * C₀ * (r * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (|t| + 2))) := by ring
    have hterm3 : 5 * r * ((L.data.degree : ℝ) * (C₀ * Real.log 2)) ≤
        5 * (C₀ * Real.log 2) * (L.data.degree : ℝ) := by
      have hnn : 0 ≤ (L.data.degree : ℝ) * (C₀ * Real.log 2) := by positivity
      nlinarith
    have hnn_A : 0 ≤ (5 * (C₀ * Real.log 2 + 3)) * (r * (Real.log (L.data.conductor : ℕ) +
        (L.data.degree : ℝ) * Real.log (|t| + 2))) := by positivity
    have hnn_d : 0 ≤ (5 * C₀) * (L.data.degree : ℝ) := by positivity
    dsimp only [C_N]
    rw [mul_add, mul_add, hterm1, hterm2]
    nlinarith
  linarith

/-! ### 2. Log-free `k`-th derivative local zero-sum approximation for `StandardLData` -/

/-- Cauchy derivative estimate on a closed disk `closedBall c R`: if `f` is differentiable on
`closedBall c R` (`R > 0`) and `‖f z‖ ≤ M` on `sphere c R`, then
`‖iteratedDeriv k f c / k!‖ ≤ M / R^k`. -/
lemma norm_iteratedDeriv_div_factorial_le_of_norm_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hd : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hb : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f c / (k.factorial : ℂ)‖ ≤ M / R ^ k := by
  have hcauchy := hd.circleIntegral_one_div_sub_center_pow_smul hR k
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have heq : iteratedDeriv k f c / (k.factorial : ℂ) =
      (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, R), (1 / (z - c) ^ (k + 1)) • f z := by
    rw [hcauchy, smul_eq_mul]
    field_simp [h2pi_ne]
  rw [heq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hci := circleIntegral.norm_integral_le_of_norm_le_const hR.le
    (f := fun z : ℂ => (1 / (z - c) ^ (k + 1)) • f z) (C := M / R ^ (k + 1))
    (fun z hz => by
      have hz_dist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz_dist, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hb z hz) (by positivity))
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(c, R), (1 / (z - c) ^ (k + 1)) • f z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (M / R ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = M / R ^ k := by rw [pow_succ]; field_simp [Real.pi_ne_zero, hR.ne']

/-- Exact `k`-th derivative of `z ↦ (z - a)⁻¹` at `s ≠ a`:
`iteratedDeriv k (fun z => (z - a)⁻¹) s = (-1)^k * k! / (s - a)^(k + 1)`. -/
lemma iteratedDeriv_sub_inv (a : ℂ) (k : ℕ) :
    ∀ {s : ℂ}, s ≠ a →
      iteratedDeriv k (fun z : ℂ => (z - a)⁻¹) s =
        (-1 : ℂ) ^ k * (k.factorial : ℂ) / (s - a) ^ (k + 1) := by
  induction k with
  | zero =>
      intro s hs; simp [one_div]
  | succ n ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n (fun z : ℂ => (z - a)⁻¹) =ᶠ[𝓝 s]
          fun z : ℂ => (-1 : ℂ) ^ n * (n.factorial : ℂ) / (z - a) ^ (n + 1) := by
        filter_upwards [eventually_ne_nhds hs] with z hz
        exact ih hz
      rw [hev.deriv_eq]
      have hsub_ne : s - a ≠ 0 := sub_ne_zero.mpr hs
      set m : ℤ := -((n + 1 : ℕ) : ℤ)
      have hd : HasDerivAt (fun z : ℂ => ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (z - a) ^ m)
          (((-1 : ℂ) ^ n * (n.factorial : ℂ)) * ((m : ℂ) * (s - a) ^ (m - 1))) s := by
        have h1 := (hasDerivAt_zpow m (s - a) (Or.inl hsub_ne)).comp s
          ((hasDerivAt_id s).sub_const a)
        simpa [Function.comp_def] using h1.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))
      have hfun : (fun z : ℂ => (-1 : ℂ) ^ n * (n.factorial : ℂ) / (z - a) ^ (n + 1)) =
          fun z : ℂ => ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (z - a) ^ m := by
        funext z; dsimp only [m]; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
      rw [hfun, hd.deriv]
      have hzpow : (s - a) ^ (m - 1) = ((s - a) ^ (n + 2))⁻¹ := by
        rw [show m - 1 = -((n + 2 : ℕ) : ℤ) by dsimp only [m]; omega, zpow_neg, zpow_natCast]
      rw [hzpow, Nat.factorial_succ, pow_succ]
      dsimp only [m]
      push_cast
      field_simp [hsub_ne]
      ring

/-- Uniform bound on `‖digamma z - digamma s₀‖` for `Re s₀ ≥ 1/2`, `‖z - s₀‖ ≤ 1/4`:
completely independent of `Im s₀`. -/
private lemma norm_digamma_sub_le {s₀ z : ℂ} (hs₀ : 1 / 2 ≤ s₀.re)
    (hz : z ∈ Metric.closedBall s₀ (1 / 4)) :
    ‖Complex.digamma z - Complex.digamma s₀‖ ≤ 8 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre_z : 1 / 4 ≤ z.re := by
    have h1 := Complex.abs_re_le_norm (z - s₀)
    have h2 : (z - s₀).re = z.re - s₀.re := by simp
    rw [h2] at h1
    linarith [neg_abs_le (z.re - s₀.re)]
  have hnot_s₀ : ∀ m : ℕ, s₀ ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hnot_z : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  rw [Complex.digamma_eq_gaussSeries hnot_z, Complex.digamma_eq_gaussSeries hnot_s₀,
    add_sub_add_left_eq_sub]
  have hsum_term : ∀ w : ℂ, 1 / 4 ≤ w.re →
      Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) - 1 / (w + n)) := by
    intro w hw
    have hdom : Summable fun n : ℕ => (‖w - 1‖ / (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 1) ^ 2) := by
      have h1 : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        simpa [Function.comp_def, Nat.cast_succ, one_div] using
          (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
      exact h1.mul_left _
    refine Summable.of_norm_bounded hdom fun n => ?_
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hwn : w + n ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have heq : (1 : ℂ) / ((n : ℂ) + 1) - 1 / (w + n) = (w - 1) / (((n : ℂ) + 1) * (w + n)) := by
      field_simp [hn1, hwn]; ring
    rw [heq, norm_div, norm_mul]
    have hwn_ge : (1 / 4 : ℝ) * ((n : ℝ) + 1) ≤ ‖w + n‖ := by
      have h1 := Complex.abs_re_le_norm (w + n)
      have h2 : (w + n).re = w.re + n := by simp
      rw [h2, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])] at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1_eq : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hn1_eq]
    have hden : (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ‖w + n‖ := by nlinarith
    calc ‖w - 1‖ / (((n : ℝ) + 1) * ‖w + n‖)
        ≤ ‖w - 1‖ / ((1 / 4 : ℝ) * ((n : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
      _ = (‖w - 1‖ / (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hpos]
  rw [← (hsum_term z hre_z).tsum_sub (hsum_term s₀ (by linarith))]
  have hsub_eq : (fun n : ℕ => ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (z + n)) -
        ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (s₀ + n))) =
      fun n : ℕ => (z - s₀) / ((s₀ + n) * (z + n)) := by
    funext n
    have hzn : z + n ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs0n : s₀ + n ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [hzn, hs0n]; ring
  rw [hsub_eq]
  -- Bound each term by `(1/4) / ((1/4 + n) * (1/2 + n))` and telescope `1/((n+1)(n+2))` after
  -- `n=0`.
  have htel_hasSum : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [sub_nonneg, div_le_div_iff₀ hk2 hk1]; linarith)]
    have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdom : Summable fun n : ℕ => if n = 0 then (2 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have htel_shift : Summable fun n : ℕ =>
        if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [← summable_nat_add_iff (f := fun n : ℕ =>
        if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1))) 1]
      refine htel_hasSum.summable.congr fun k => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk1, hk2]; ring
    have hfin : Summable fun n : ℕ => if n = 0 then (2 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
    refine (hfin.add htel_shift).congr fun n => ?_
    cases n <;> simp
  have hpt : ∀ n : ℕ, ‖(z - s₀) / ((s₀ + n) * (z + n))‖ ≤
      if n = 0 then (2 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    intro n
    rw [norm_div, norm_mul]
    have hs_ge : (1 / 2 : ℝ) + n ≤ ‖s₀ + n‖ := by
      have h1 := Complex.abs_re_le_norm (s₀ + n)
      have h2 : (s₀ + n).re = s₀.re + n := by simp
      rw [h2, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])] at h1; linarith
    have hz_ge : (1 / 4 : ℝ) + n ≤ ‖z + n‖ := by
      have h1 := Complex.abs_re_le_norm (z + n)
      have h2 : (z + n).re = z.re + n := by simp
      rw [h2, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])] at h1; linarith
    cases n with
    | zero =>
        simp only [Nat.cast_zero, add_zero, ↓reduceIte] at hs_ge hz_ge ⊢
        calc ‖z - s₀‖ / (‖s₀‖ * ‖z‖) ≤ (1 / 4 : ℝ) / ((1 / 2 : ℝ) * (1 / 4 : ℝ)) :=
              div_le_div₀ (by norm_num) hz (by norm_num)
                (mul_le_mul hs_ge hz_ge (by norm_num) (norm_nonneg _))
          _ = 2 := by norm_num
    | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have hden : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 4 ≤
          ‖s₀ + (k + 1 : ℕ)‖ * ‖z + (k + 1 : ℕ)‖ := by
          have h1 : ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖z + (k + 1 : ℕ)‖ := by linarith
          have h2 : (((k + 1 : ℕ) : ℝ) + 1) / 2 ≤ ‖s₀ + (k + 1 : ℕ)‖ := by linarith
          nlinarith [mul_le_mul h2 h1 (by positivity) (norm_nonneg _)]
        calc ‖z - s₀‖ / (‖s₀ + (k + 1 : ℕ)‖ * ‖z + (k + 1 : ℕ)‖)
            ≤ (1 / 4 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 4) :=
              div_le_div₀ (by norm_num) hz (by positivity) hden
          _ = 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by field_simp
  have hsum_bd : (∑' n : ℕ, if n = 0 then (2 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1))) ≤ 8 := by
    have h1 : (∑' n : ℕ, if n = 0 then (2 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1))) =
        2 + ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      rw [hdom.tsum_eq_zero_add]
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one]
      congr 1; refine tsum_congr fun k => ?_
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk1, hk2]; ring
    have htel_val : ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 :=
      htel_hasSum.tsum_eq
    rw [h1, htel_val]; norm_num
  have hsn : Summable fun n : ℕ => ‖(z - s₀) / ((s₀ + n) * (z + n))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
  exact (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum hpt hsn hdom).trans hsum_bd)

/-- `Gammaℝ` is differentiable at every point with positive real part. -/
private lemma differentiableAt_Gammaℝ_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    DifferentiableAt ℂ Gammaℝ u := by
  rw [show Gammaℝ =
    fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def]
  refine (DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul ?_
  refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp u (differentiableAt_id.div_const 2)
  have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- `Gammaℂ` is differentiable at every point with positive real part. -/
private lemma differentiableAt_Gammaℂ_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    DifferentiableAt ℂ Gammaℂ u := by
  rw [show Gammaℂ =
    fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w from funext Gammaℂ_def]
  refine ((differentiableAt_const 2).mul (DifferentiableAt.const_cpow differentiableAt_id.neg
    (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))).mul
    (Complex.differentiableAt_Gamma _ fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])

/-- `L.data.gammaFactor z ≠ 0` on the right half-plane `0 < Re z`. -/
private lemma gammaFactor_ne_zero_of_re_pos (L : StandardLData) {z : ℂ} (hz : 0 < z.re) :
    L.data.gammaFactor z ≠ 0 := by
  rw [L.data.gammaFactor_def]
  refine mul_ne_zero (Multiset.prod_ne_zero fun h0 => ?_) (Multiset.prod_ne_zero fun h0 => ?_)
  · rcases Multiset.mem_map.mp h0 with ⟨μ, hμ, hμ0⟩
    rcases L.gammaR_mem μ hμ with rfl | rfl <;>
      exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith) hμ0
  · rcases Multiset.mem_map.mp h0 with ⟨ν, hν, hν0⟩
    rw [L.gammaC_mem ν hν, add_zero] at hν0
    exact Complex.Gammaℂ_ne_zero_of_re_pos hz hν0

/-- `L.data.gammaFactor` is analytic on the right half-plane `0 < Re z`. -/
private lemma analyticAt_gammaFactor_of_re_pos (L : StandardLData) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ L.data.gammaFactor z := by
  have hdiff_on : DifferentiableOn ℂ L.data.gammaFactor {w : ℂ | 0 < w.re} := by
    intro w hw
    rw [show L.data.gammaFactor = fun u => (L.data.gammaR.map fun μ => Gammaℝ (u + μ)).prod *
      (L.data.gammaC.map fun ν => Gammaℂ (u + ν)).prod from funext L.data.gammaFactor_def]
    have hprod_diff : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
        (∀ i ∈ M, DifferentiableAt ℂ (f i) w) →
        DifferentiableAt ℂ (fun u => (M.map fun i => f i u).prod) w := by
      intro M f hf
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
          rw [show (fun u => ((a ::ₘ M).map fun i => f i u).prod) =
            fun u => f a u * (M.map fun i => f i u).prod from funext fun u => by simp]
          exact (hf a (Multiset.mem_cons_self a M)).mul
            (ih fun i hi => hf i (Multiset.mem_cons_of_mem hi))
    have hw_pos : 0 < w.re := hw
    have hR := hprod_diff L.data.gammaR (fun μ u => Gammaℝ (u + μ)) fun μ hμ =>
      (differentiableAt_Gammaℝ_of_re_pos (by rcases L.gammaR_mem μ hμ with rfl | rfl <;>
        simp <;> linarith)).comp w (differentiableAt_id.add (differentiableAt_const μ))
    have hC := hprod_diff L.data.gammaC (fun ν u => Gammaℂ (u + ν)) fun ν hν => by
      rw [L.gammaC_mem ν hν]
      exact (differentiableAt_Gammaℂ_of_re_pos (by simpa using hw_pos)).comp w
        (differentiableAt_id.add (differentiableAt_const 0))
    exact (hR.mul hC).differentiableWithinAt
  exact hdiff_on.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

/-- Cauchy bound on `iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ / k!` for `k ≥ 1` and
`1 ≤ s₀.re`: completely independent of `N` and `Im s₀`. -/
private lemma norm_iteratedDeriv_logDeriv_gammaFactor_le (L : StandardLData) {s₀ : ℂ}
    (hs₀ : 1 ≤ s₀.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ / (k.factorial : ℂ)‖ ≤
      16 * (L.data.degree : ℝ) * (4 : ℝ) ^ k := by
  let g : ℂ → ℂ := fun z => logDeriv L.data.gammaFactor z - logDeriv L.data.gammaFactor s₀
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall s₀ (1 / 4)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_z : 3 / 4 ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z - s₀)
      have h2 : (z - s₀).re = z.re - s₀.re := by simp
      rw [h2] at h1; linarith [neg_abs_le (z.re - s₀.re)]
    have hgf_an := analyticAt_gammaFactor_of_re_pos L (by linarith)
    have hgf_ne := gammaFactor_ne_zero_of_re_pos L (by linarith)
    have hld_diff : DifferentiableAt ℂ (logDeriv L.data.gammaFactor) z :=
      hgf_an.deriv.differentiableAt.div hgf_an.differentiableAt hgf_ne
    exact (hld_diff.sub (differentiableAt_const _)).differentiableWithinAt
  have hlogDeriv_eq : ∀ w : ℂ, 1 / 2 ≤ w.re →
      logDeriv L.data.gammaFactor w =
        (L.data.gammaR.map fun μ => Complex.digamma ((w +
          μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum +
        (L.data.gammaC.map fun ν => Complex.digamma (w +
          ν) - (Real.log (2 * Real.pi) : ℂ)).sum := by
    intro w hw
    have hgf_fun : L.data.gammaFactor = fun z =>
        (L.data.gammaR.map fun μ => Gammaℝ (z + μ)).prod *
          (L.data.gammaC.map fun ν => Gammaℂ (z + ν)).prod := funext L.data.gammaFactor_def
    have hR_ne : ∀ μ ∈ L.data.gammaR, Gammaℝ (w + μ) ≠ 0 := fun μ hμ => by
      rcases L.gammaR_mem μ hμ with rfl | rfl <;>
        exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hC_ne : ∀ ν ∈ L.data.gammaC, Gammaℂ (w + ν) ≠ 0 := fun ν hν => by
      rw [L.gammaC_mem ν hν, add_zero]; exact Complex.Gammaℂ_ne_zero_of_re_pos (by linarith)
    have hR_diff : ∀ μ ∈ L.data.gammaR, DifferentiableAt ℂ (fun z => Gammaℝ (z + μ)) w :=
      fun μ hμ => (differentiableAt_Gammaℝ_of_re_pos (by
        rcases L.gammaR_mem μ hμ with rfl | rfl <;> simp <;> linarith)).comp w
        (differentiableAt_id.add (differentiableAt_const μ))
    have hC_diff : ∀ ν ∈ L.data.gammaC, DifferentiableAt ℂ (fun z => Gammaℂ (z + ν)) w :=
      fun ν hν => by
      rw [L.gammaC_mem ν hν]
      exact (differentiableAt_Gammaℂ_of_re_pos (by simp; linarith)).comp w
        (differentiableAt_id.add (differentiableAt_const 0))
    have hmult_prod : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
        (∀ i ∈ M, f i w ≠ 0) → (∀ i ∈ M, DifferentiableAt ℂ (f i) w) →
        logDeriv (fun z => (M.map fun i => f i z).prod) w = (M.map fun i => logDeriv (f i) w).sum ∧
        DifferentiableAt ℂ (fun z => (M.map fun i => f i z).prod) w ∧
        (M.map fun i => f i w).prod ≠ 0 := by
      intro M f hne hd
      induction M using Multiset.induction_on with
      | empty => simp [logDeriv]
      | cons a M ih =>
          have ha_ne := hne a (Multiset.mem_cons_self a M)
          have ha_d := hd a (Multiset.mem_cons_self a M)
          obtain ⟨hih_ld, hih_d, hih_ne⟩ := ih (fun i hi => hne i (Multiset.mem_cons_of_mem hi))
            (fun i hi => hd i (Multiset.mem_cons_of_mem hi))
          have hfun : (fun z => ((a ::ₘ M).map fun i => f i z).prod) =
              fun z => f a z * (M.map fun i => f i z).prod := by funext z; simp
          refine ⟨?_, ?_, ?_⟩
          · rw [hfun, logDeriv_fun_mul w ha_ne hih_ne ha_d hih_d, Multiset.map_cons,
              Multiset.sum_cons, hih_ld]
          · rw [hfun]; exact ha_d.mul hih_d
          · simp [mul_ne_zero ha_ne hih_ne]
    obtain ⟨hR_ld, hR_d, hR_pne⟩ :=
      hmult_prod L.data.gammaR (fun μ z => Gammaℝ (z + μ)) hR_ne hR_diff
    obtain ⟨hC_ld, hC_d, hC_pne⟩ :=
      hmult_prod L.data.gammaC (fun ν z => Gammaℂ (z + ν)) hC_ne hC_diff
    rw [hgf_fun, logDeriv_fun_mul w hR_pne hC_pne hR_d hC_d, hR_ld, hC_ld]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun μ hμ => ?_
      have hre : 0 < w.re + μ.re := by rcases L.gammaR_mem μ hμ with rfl | rfl <;> simp <;> linarith
      have hnot : ∀ n : ℕ, w + μ ≠ -(2 * (n : ℂ)) := fun n h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdG := differentiableAt_Gammaℝ_of_re_pos (u := w + μ)
        (by simpa [Complex.add_re] using hre)
      have hc := logDeriv_fun_comp (f := Gammaℝ) (g := fun z => z + μ) hdG
        (differentiableAt_id.add (differentiableAt_const μ))
      simp only [deriv_add_const, deriv_id'', mul_one] at hc
      rw [hc, Complex.logDeriv_Gammaℝ hnot]
    · congr 1
      refine Multiset.map_congr rfl fun ν hν => ?_
      rw [L.gammaC_mem ν hν]
      have hnot : ∀ n : ℕ, w + 0 ≠ -(n : ℂ) := fun n h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [add_zero] at hnot ⊢
      exact Complex.logDeriv_Gammaℂ hnot
  have hg_bd : ∀ z ∈ Metric.sphere s₀ (1 / 4), ‖g z‖ ≤ 16 * (L.data.degree : ℝ) := by
    intro z hz
    have hz_ball : z ∈ Metric.closedBall s₀ (1 / 4) := Metric.sphere_subset_closedBall hz
    have hre_z : 3 / 4 ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z - s₀)
      have h2 : (z - s₀).re = z.re - s₀.re := by simp
      rw [h2] at h1
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      linarith [neg_abs_le (z.re - s₀.re)]
    dsimp only [g]
    rw [hlogDeriv_eq z (by linarith), hlogDeriv_eq s₀ (by linarith)]
    have hsub_ms : ∀ (M : Multiset ℂ) (f₁ f₂ : ℂ → ℂ),
        ‖(M.map f₁).sum - (M.map f₂).sum‖ ≤ (M.map fun i => ‖f₁ i - f₂ i‖).sum := by
      intro M f₁ f₂
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have : f₁ a + (M.map f₁).sum - (f₂ a + (M.map f₂).sum) =
              (f₁ a - f₂ a) + ((M.map f₁).sum - (M.map f₂).sum) := by ring
          rw [this]; exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    have hsplit : ((L.data.gammaR.map fun μ => Complex.digamma ((z +
      μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum +
        (L.data.gammaC.map fun ν => Complex.digamma (z + ν) - (Real.log (2 * Real.pi) : ℂ)).sum) -
      ((L.data.gammaR.map fun μ => Complex.digamma ((s₀ +
        μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum +
        (L.data.gammaC.map fun ν => Complex.digamma (s₀ + ν) - (Real.log (2 * Real.pi) : ℂ)).sum) =
      ((L.data.gammaR.map fun μ => Complex.digamma ((z +
        μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum -
        (L.data.gammaR.map fun μ => Complex.digamma ((s₀ +
          μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum) +
      ((L.data.gammaC.map fun ν => Complex.digamma (z + ν) - (Real.log (2 * Real.pi) : ℂ)).sum -
        (L.data.gammaC.map fun ν => Complex.digamma (s₀ +
          ν) - (Real.log (2 * Real.pi) : ℂ)).sum) := by ring
    rw [hsplit]
    have hms_le : ∀ (M : Multiset ℂ) (f : ℂ → ℝ) (c : ℝ),
        (∀ x ∈ M, f x ≤ c) → (M.map f).sum ≤ (M.card : ℝ) * c := by
      intro M f c hle
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          have h1 := hle a (Multiset.mem_cons_self a M)
          have h2 := ih (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
          linarith
    have hR_le : (L.data.gammaR.map fun μ =>
          ‖(Complex.digamma ((z + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) -
            (Complex.digamma ((s₀ + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2)‖).sum ≤
        (L.data.gammaR.card : ℝ) * 8 := by
      refine hms_le L.data.gammaR _ 8 fun μ hμ => ?_
      have heq : (Complex.digamma ((z + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) -
          (Complex.digamma ((s₀ + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) =
          (Complex.digamma ((z + μ) / 2) - Complex.digamma ((s₀ + μ) / 2)) / 2 := by ring
      rw [heq, norm_div, Complex.norm_ofNat]
      have hre_s : 1 / 2 ≤ ((s₀ + μ) / 2).re := by
        rcases L.gammaR_mem μ hμ with rfl | rfl <;> simp <;> linarith
      have hball_s : (z + μ) / 2 ∈ Metric.closedBall ((s₀ + μ) / 2) (1 / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (z + μ) / 2 - (s₀ + μ) / 2 =
          (z - s₀) / 2 by ring,
          norm_div, Complex.norm_ofNat]
        rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball; linarith
      linarith [norm_digamma_sub_le hre_s hball_s]
    have hC_le : (L.data.gammaC.map fun ν =>
          ‖(Complex.digamma (z + ν) - (Real.log (2 * Real.pi) : ℂ)) -
            (Complex.digamma (s₀ + ν) - (Real.log (2 * Real.pi) : ℂ))‖).sum ≤
        (L.data.gammaC.card : ℝ) * 8 := by
      refine hms_le L.data.gammaC _ 8 fun ν hν => ?_
      rw [L.gammaC_mem ν hν, add_zero, add_zero, sub_sub_sub_cancel_right]
      exact norm_digamma_sub_le (by linarith) hz_ball
    have hdeg_eq : (L.data.degree : ℝ) =
      (L.data.gammaR.card : ℝ) + 2 * (L.data.gammaC.card : ℝ) := by
      rw [L.data.degree_def]; push_cast; rfl
    refine (norm_add_le _ _).trans ?_
    have h1 := (hsub_ms L.data.gammaR _ _).trans hR_le
    have h2 := (hsub_ms L.data.gammaC _ _).trans hC_le
    rw [hdeg_eq]; linarith
  have hderiv_eq : iteratedDeriv k g s₀ = iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ := by
    have hfun : g = fun z => -logDeriv L.data.gammaFactor s₀ + logDeriv L.data.gammaFactor z := by
      funext z; dsimp only [g]; ring
    rw [hfun, iteratedDeriv_const_add hk]
  rw [← hderiv_eq]
  have hci := norm_iteratedDeriv_div_factorial_le_of_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    hg_diff hg_bd k
  have hpow : (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
  rw [hpow, div_inv_eq_mul] at hci
  exact hci

/-- Outer-zero inverse-square sum bound outside `Z_loc` via dyadic shells + vertical strip bound. -/
private lemma summable_zeroOrder_div_norm_sq_outside_le {C_N C_Z : ℝ}
    (hCN_pos : 0 < C_N) (hCZ_pos : 0 < C_Z)
    (hCN : ∀ (L : StandardLData) (t : ℝ) (r : ℝ), 0 < r → r ≤ 1 / 2 →
      ∑ ρ ∈ (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r),
        (L.zeroOrder ρ : ℝ) ≤
        C_N * (r * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (|t| + 2)) + (L.data.degree : ℝ)))
    (hCZ : ∀ (L : StandardLData) (t : ℝ),
      Summable (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ∧
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)))
    (L : StandardLData) {η : ℝ} (t : ℝ) (hη : 0 < η) (hη_le : η ≤ 1 / 40) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
    let Z_loc : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - s₀‖ ≤ 20 * η)
    let ℒ : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)
    (Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) ∧
    (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) ≤
      (10 * C_N + 6 * C_Z) * (ℒ / (20 * η) + (L.data.degree : ℝ) / (20 * η) ^ 2) := by
  intro s₀ Z_loc ℒ
  set deg : ℝ := (L.data.degree : ℝ)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hℒ_nn : 0 ≤ ℒ := add_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [abs_nonneg t])))
  obtain ⟨hsum_Z, htsum_Z⟩ := hCZ L t
  let g_far : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    if (1 / 2 : ℝ) < ‖s₀ - (ρ : ℂ)‖ then (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2 else 0
  let g_near : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    if (ρ : ℂ) ∉ Z_loc ∧ ‖s₀ - (ρ : ℂ)‖ ≤ 1 / 2 then
      (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2 else 0
  have hfar_le : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      g_far ρ ≤ 6 * ((L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ; dsimp only [g_far]; split_ifs with hgt
    · have him : |t - (ρ : ℂ).im| ≤ ‖s₀ - (ρ : ℂ)‖ := by
        simpa [hs₀_im] using Complex.abs_im_le_norm (s₀ - (ρ : ℂ))
      have hsq1 : (t - (ρ : ℂ).im) ^ 2 ≤ ‖s₀ - (ρ : ℂ)‖ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (t - (ρ : ℂ).im), norm_nonneg (s₀ - (ρ : ℂ))]) him
      have hden : (1 + (t - (ρ : ℂ).im) ^ 2) / 6 ≤ ‖s₀ - (ρ : ℂ)‖ ^ 2 := by
        nlinarith [show (1 / 4 : ℝ) ≤ ‖s₀ - (ρ : ℂ)‖ ^ 2 by nlinarith]
      rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos (lt_trans (by norm_num) hgt))
        (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
    · positivity
  have hsum_far : Summable g_far :=
    Summable.of_nonneg_of_le (fun _ => by dsimp only [g_far]; split_ifs <;> positivity)
      hfar_le (hsum_Z.mul_left 6)
  have htsum_far : ∑' ρ, g_far ρ ≤ 6 * C_Z * ℒ := by
    calc ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support, g_far ρ
        ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            6 * ((L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
          Summable.tsum_le_tsum hfar_le hsum_far (hsum_Z.mul_left 6)
      _ = 6 * ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2) := tsum_mul_left
      _ ≤ 6 * (C_Z * ℒ) := mul_le_mul_of_nonneg_left htsum_Z (by norm_num)
      _ = 6 * C_Z * ℒ := by ring
  let F_near : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun ρ => ρ ∉ Z_loc ∧ ‖s₀ - ρ‖ ≤ 1 / 2)
  let F_near_sub : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
    F_near.attach.image fun ⟨ρ, hρ⟩ =>
      ⟨ρ, by
        have hord := (L.zeroOrder_ne_zero_iff ρ).mpr
          ((L.mem_zeroFinset_iff (|t| + 1) ρ).mp (Finset.mem_filter.mp hρ).1).1
        rw [Function.mem_support]; intro hd; simp [zeroOrder_eq_toNat, hd] at hord⟩
  have hnear_eq_sum : Summable g_near ∧
      ∑' ρ, g_near ρ = ∑ ρ ∈ F_near, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 := by
    have hsupp : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        ρ ∉ F_near_sub → g_near ρ = 0 := by
      intro ρ hρ; dsimp only [g_near]; split_ifs with hcond
      · exfalso; apply hρ
        have hρ0 : L.data.entireCompletion ρ = 0 :=
          (L.zeroOrder_ne_zero_iff ρ).mp fun h0 => Function.mem_support.mp ρ.2
            (by have := L.divisor_nonneg ρ; rw [zeroOrder_eq_toNat] at h0; omega)
        have him : |(ρ : ℂ).im| ≤ |t| + 1 := by
          have h1 : |t - (ρ : ℂ).im| ≤ ‖s₀ - (ρ : ℂ)‖ := by
            simpa [hs₀_im] using Complex.abs_im_le_norm (s₀ - (ρ : ℂ))
          rw [abs_sub_comm] at h1
          linarith [abs_sub_abs_le_abs_sub (ρ : ℂ).im t, hcond.2]
        exact Finset.mem_image.mpr ⟨⟨ρ.1, Finset.mem_filter.mpr
          ⟨(L.mem_zeroFinset_iff (|t| + 1) ρ).mpr ⟨hρ0, him⟩, hcond⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
      · rfl
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]; dsimp only [F_near_sub]
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    trans ∑ ρ ∈ F_near.attach, (L.zeroOrder ρ.1 : ℝ) / ‖s₀ - ρ.1‖ ^ 2
    · refine Finset.sum_congr rfl fun ⟨ρ, hρ⟩ _ => ?_
      have hcond := (Finset.mem_filter.mp hρ).2
      simp only [g_near, hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte]
    · exact Finset.sum_attach F_near (fun ρ => (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2)
  let J : ℕ := Nat.clog 2 ⌈(1 / (40 * η) : ℝ)⌉₊ + 1
  let shell : ℕ → Finset ℂ := fun j =>
    F_near.filter fun ρ =>
      (2 : ℝ) ^ j * (20 * η) < ‖s₀ - ρ‖ ∧ ‖s₀ - ρ‖ ≤ (2 : ℝ) ^ (j + 1) * (20 * η)
  have hcover : F_near ⊆ (Finset.range J).biUnion shell := by
    intro ρ hρ
    have hρ' := Finset.mem_filter.mp hρ
    have hgt : 20 * η < ‖s₀ - ρ‖ := by
      rw [norm_sub_rev]; by_contra hle; push Not at hle
      exact hρ'.2.1 (Finset.mem_filter.mpr ⟨hρ'.1, hle⟩)
    have htop : ‖s₀ - ρ‖ ≤ (2 : ℝ) ^ J * (20 * η) := by
      have h1 : (1 / (40 * η) : ℝ) ≤ (2 : ℝ) ^ J :=
        (Nat.le_ceil _).trans <| (by exact_mod_cast Nat.le_pow_clog one_lt_two _ :
          (⌈(1 / (40 * η) : ℝ)⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈(1 / (40 * η) : ℝ)⌉₊).trans
          (pow_le_pow_right₀ (by norm_num) (by dsimp only [J]; omega))
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 20 * η)
      have heq : 1 / (40 * η) * (20 * η) = 1 / 2 := by field_simp [hη.ne']; ring
      exact hρ'.2.2.trans (by linarith)
    have hex : ∀ n : ℕ, 20 * η < ‖s₀ - ρ‖ → ‖s₀ - ρ‖ ≤ (2 : ℝ) ^ n * (20 * η) →
        ∃ j < n, (2 : ℝ) ^ j * (20 * η) < ‖s₀ - ρ‖ ∧ ‖s₀ - ρ‖ ≤ (2 : ℝ) ^ (j + 1) * (20 * η) := by
      intro n; induction n with
      | zero => intro h1 h2; simp at h2; linarith
      | succ m ih =>
          intro h1 h2; by_cases hmid : ‖s₀ - ρ‖ ≤ (2 : ℝ) ^ m * (20 * η)
          · obtain ⟨j, hj, hja, hjb⟩ := ih h1 hmid; exact ⟨j, by omega, hja, hjb⟩
          · push Not at hmid; exact ⟨m, Nat.lt_succ_self m, hmid, h2⟩
    obtain ⟨j, hj, hja, hjb⟩ := hex J hgt htop
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hρ, hja, hjb⟩⟩
  have hshell_bd : ∀ j : ℕ, ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 ≤
      C_N * (4 * ℒ / ((2 : ℝ) ^ j * (20 * η)) + deg / ((2 : ℝ) ^ j * (20 * η)) ^ 2) := by
    intro j; by_cases hempty : (shell j).Nonempty
    · set r_j : ℝ := min (1 / 2) ((2 : ℝ) ^ (j + 1) * (20 * η) + η)
      have hsub_disk : shell j ⊆
          (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - (1 + (t : ℂ) * I)‖ ≤ r_j) := by
        intro ρ hρ
        have h1 := Finset.mem_filter.mp hρ; have h2 := Finset.mem_filter.mp h1.1
        refine Finset.mem_filter.mpr ⟨h2.1, le_min ?_ ?_⟩
        · have hstrip := L.re_mem_Ioo_of_zero ((L.mem_zeroFinset_iff (|t| + 1) ρ).mp h2.1).1
          have hle_s0 : ‖ρ - (1 + (t : ℂ) * I)‖ ≤ ‖s₀ - ρ‖ := by
            rw [Complex.norm_def, Complex.norm_def]
            apply Real.sqrt_le_sqrt
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
              Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hs₀_re, hs₀_im]
            nlinarith [hstrip.2]
          exact hle_s0.trans h2.2.2
        · have htri : ‖ρ - (1 + (t : ℂ) * I)‖ ≤ ‖ρ - s₀‖ + ‖s₀ - (1 + (t : ℂ) * I)‖ := by
            simpa using norm_add_le (ρ - s₀) (s₀ - (1 + (t : ℂ) * I))
          have hs0_dist : ‖s₀ - (1 + (t : ℂ) * I)‖ = η := by
            rw [show s₀ - (1 + (t : ℂ) * I) = (η : ℂ) by dsimp only [s₀]; push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
          rw [norm_sub_rev ρ s₀] at htri; linarith [h1.2.2]
      have hcount : ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) ≤ C_N * (r_j * ℒ + deg) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_disk fun _ _ _ => Nat.cast_nonneg _).trans
          (hCN L t r_j (lt_min (by norm_num) (by positivity)) (min_le_left _ _))
      have hrj_le : r_j ≤ 4 * ((2 : ℝ) ^ j * (20 * η)) :=
        (min_le_right _ _).trans (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          rw [pow_succ]; nlinarith)
      calc ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2
          ≤ ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) / ((2 : ℝ) ^ j * (20 * η)) ^ 2 :=
            Finset.sum_le_sum fun ρ hρ => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (by positivity)
              (sq_le_sq'
                (by linarith [(Finset.mem_filter.mp hρ).2.1,
                  show (0 : ℝ) < (2 : ℝ) ^ j * (20 * η) by positivity])
                (Finset.mem_filter.mp hρ).2.1.le)
        _ = (∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ)) / ((2 : ℝ) ^ j * (20 * η)) ^ 2 :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (C_N * (4 * ((2 : ℝ) ^ j * (20 * η)) * ℒ + deg)) / ((2 : ℝ) ^ j * (20 * η)) ^ 2 := by
            refine div_le_div_of_nonneg_right (hcount.trans ?_) (by positivity); gcongr
        _ = C_N * (4 * ℒ / ((2 : ℝ) ^ j * (20 * η)) + deg / ((2 : ℝ) ^ j * (20 * η)) ^ 2) := by
            field_simp [hη.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]; positivity
  have hgeom1 : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
    have hfun : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := fun j => by rw [one_div, inv_pow]
    simp_rw [hfun, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) J]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
    linarith [show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring]
  have hgeom2 : ∑ j ∈ Finset.range J, (((2 : ℝ) ^ j) ^ 2)⁻¹ ≤ 2 := by
    have hfun : ∀ j : ℕ, (((2 : ℝ) ^ j) ^ 2)⁻¹ = (1 / 4 : ℝ) ^ j := fun j => by
      rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]
    simp_rw [hfun, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) J]
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J := by positivity
    linarith [show ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = 4 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ J by ring]
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∑ ρ ∈ s.biUnion shell, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 ≤
        ∑ j ∈ s, ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 := Finset.sum_union_inter (s₁ := shell a) (s₂ := s.biUnion shell)
          (f := fun ρ => (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2)
        have hnn : 0 ≤ ∑ ρ ∈ shell a ∩ s.biUnion shell, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
  have hnear_bd : ∑ ρ ∈ F_near, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 ≤
      10 * C_N * (ℒ / (20 * η) + deg / (20 * η) ^ 2) := by
    calc ∑ ρ ∈ F_near, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2
        ≤ ∑ ρ ∈ (Finset.range J).biUnion shell, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ shell j, (L.zeroOrder ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 :=
          hbiUnion_le (Finset.range J)
      _ ≤ ∑ j ∈ Finset.range J,
            C_N * (4 * ℒ / ((2 : ℝ) ^ j * (20 * η)) + deg / ((2 : ℝ) ^ j * (20 * η)) ^ 2) :=
          Finset.sum_le_sum fun j _ => hshell_bd j
      _ = C_N * (4 * (ℒ / (20 * η)) * (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹) +
            (deg / (20 * η) ^ 2) * (∑ j ∈ Finset.range J, (((2 : ℝ) ^ j) ^ 2)⁻¹)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1; congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ C_N * (4 * (ℒ / (20 * η)) * 2 + (deg / (20 * η) ^ 2) * 2) := by gcongr
      _ ≤ 10 * C_N * (ℒ / (20 * η) + deg / (20 * η) ^ 2) := by
          linarith [show 0 ≤ C_N * (ℒ / (20 * η)) by positivity,
            show 0 ≤ C_N * (deg / (20 * η) ^ 2) by positivity]
  have hpt_comb : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) ≤
        g_far ρ + g_near ρ := by
    intro ρ; dsimp only [g_far, g_near]
    by_cases hZ : (ρ : ℂ) ∈ Z_loc
    · simp only [hZ, ↓reduceIte, not_true_eq_false, false_and]; split_ifs <;> positivity
    · by_cases hfar : (1 / 2 : ℝ) < ‖s₀ - (ρ : ℂ)‖
      · simp only [hZ, not_false_eq_true, true_and, hfar, not_le.mpr hfar, ↓reduceIte, add_zero,
          le_rfl]
      · push Not at hfar
        simp only [hZ, not_false_eq_true, true_and, hfar, not_lt.mpr hfar, ↓reduceIte, zero_add,
          le_rfl]
  have hsum_comb : Summable
      (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hpt_comb
      (hsum_far.add hnear_eq_sum.1)
  refine ⟨hsum_comb, ?_⟩
  have hfar_scale : 6 * C_Z * ℒ ≤ 6 * C_Z * (ℒ / (20 * η) + deg / (20 * η) ^ 2) := by
    have h1 : ℒ ≤ ℒ / (20 * η) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have h2 : 0 ≤ deg / (20 * η) ^ 2 := by positivity
    nlinarith
  calc ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2)
      ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (g_far ρ + g_near ρ) :=
        Summable.tsum_le_tsum hpt_comb hsum_comb (hsum_far.add hnear_eq_sum.1)
    _ = (∑' ρ, g_far ρ) + (∑' ρ, g_near ρ) := hsum_far.tsum_add hnear_eq_sum.1
    _ ≤ 6 * C_Z * ℒ + 10 * C_N * (ℒ / (20 * η) + deg / (20 * η) ^ 2) :=
          add_le_add htsum_far (hnear_eq_sum.2 ▸ hnear_bd)
    _ ≤ (10 * C_N + 6 * C_Z) * (ℒ / (20 * η) + deg / (20 * η) ^ 2) := by linarith

/-- **Log-free `k`-th derivative local zero-sum approximation**: for any `StandardLData` record `L`,
`0 < η ≤ 1 / 40`, `t : ℝ`, and `k ≥ 1`, setting `s₀ = 1 + η + it` and
`Z_loc = {ρ ∈ zeroFinset (|t| + 1) | ‖ρ - s₀‖ ≤ 20 * η}`,
`η^(k+1) * ((-1)^k / k!) * (-L'/L)^(k)(s₀)` equals the pole term minus the local zero sum up to
`C_D * (η * (log N + d * log(|t| + 2)) + d) * 10^(-k)`. -/
theorem exists_iteratedDeriv_negLogDerivL_approx :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ (L : StandardLData) {η : ℝ} (t : ℝ) {k : ℕ},
      0 < η → η ≤ 1 / 40 → 1 ≤ k →
      let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
      let Z_loc : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - s₀‖ ≤ 20 * η)
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            iteratedDeriv k (negLogDerivL L.data) s₀) -
        ((L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * ((η : ℂ) / (s₀ - ρ)) ^ (k + 1))‖ ≤
        C_D * (η * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)) +
          (L.data.degree : ℝ)) * (1 / 10 : ℝ) ^ k := by
  obtain ⟨C_N, hCN_pos, hCN⟩ := exists_local_zero_count_le
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  set C_D : ℝ := 200 * C_N + 120 * C_Z + 40
  refine ⟨C_D, by positivity, fun L η t k hη hη_le hk => ?_⟩
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set Z_loc : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun ρ => ‖ρ - s₀‖ ≤ 20 * η)
  set logN : ℝ := Real.log (L.data.conductor : ℕ)
  set deg : ℝ := (L.data.degree : ℝ)
  set ℒ : ℝ := logN + deg * Real.log (|t| + 2)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hdeg_ge1 : (1 : ℝ) ≤ deg := by dsimp only [deg]; exact_mod_cast L.hasDirichlet.degree_pos
  have hlogt_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hℒ_nn : 0 ≤ ℒ := by positivity
  -- Define the holomorphic remainder `H(z)` of `logDeriv Λ₀` on `closedBall s₀ (10 * η)`.
  let H : ℂ → ℂ := fun z =>
    (logDeriv L.data.entireCompletion z - logDeriv L.data.entireCompletion s₀) -
      ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))
  have hs₀_ne_zero : L.data.entireCompletion s₀ ≠ 0 :=
    L.nonvanishing_re_ge_one s₀ (by simp [hs₀_re]; linarith)
  -- Express `H(z)` as a convergent `tsum` over zeros outside `Z_loc`, valid on `closedBall s₀ (10 *
  -- η)`.
  have hH_tsum : ∀ z ∈ Metric.closedBall s₀ (10 * η),
      (L.data.entireCompletion z ≠ 0 →
        H z = ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          if (ρ : ℂ) ∈ Z_loc then 0
          else (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ)))) ∧
      (∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (ρ : ℂ) ∉ Z_loc → 20 * η < ‖(ρ : ℂ) - s₀‖ ∧ ‖(ρ : ℂ) - s₀‖ / 2 ≤ ‖z - (ρ : ℂ)‖) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hnotZ : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (ρ : ℂ) ∉ Z_loc → 20 * η < ‖(ρ : ℂ) - s₀‖ ∧ ‖(ρ : ℂ) - s₀‖ / 2 ≤ ‖z - (ρ : ℂ)‖ := by
      intro ρ hρ_not
      have hρ0 : L.data.entireCompletion ρ = 0 := by
        refine (L.zeroOrder_ne_zero_iff ρ).mp fun h0 => ?_
        have hnn := L.divisor_nonneg ρ
        have hd0 : MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ = 0 := by
          rw [zeroOrder_eq_toNat] at h0; omega
        exact Function.mem_support.mp ρ.2 hd0
      have hgt : 20 * η < ‖(ρ : ℂ) - s₀‖ := by
        by_contra hle
        push Not at hle
        apply hρ_not
        refine Finset.mem_filter.mpr ⟨(L.mem_zeroFinset_iff (|t| + 1) ρ).mpr ⟨hρ0, ?_⟩, hle⟩
        have him := Complex.abs_im_le_norm ((ρ : ℂ) - s₀)
        have h2 : ((ρ : ℂ) - s₀).im = (ρ : ℂ).im - t := by simp [hs₀_im]
        rw [h2] at him
        have htri := abs_sub_abs_le_abs_sub (ρ : ℂ).im t
        linarith
      have hhalf : ‖(ρ : ℂ) - s₀‖ / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have htri : ‖(ρ : ℂ) - s₀‖ ≤ ‖(ρ : ℂ) - z‖ + ‖z - s₀‖ := by
          simpa using norm_add_le ((ρ : ℂ) - z) (z - s₀)
        rw [norm_sub_rev (ρ : ℂ) z] at htri
        linarith
      exact ⟨hgt, hhalf⟩
    refine ⟨fun hz_ne => ?_, hnotZ⟩
    have hsub := L.logDeriv_entireCompletion_sub_eq_tsum hz_ne hs₀_ne_zero
    -- Subtract the finite `Z_loc` sum from the convergent `tsum`.
    let F_loc : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
      Z_loc.attach.image fun ⟨ρ, hρ⟩ =>
        ⟨ρ, by
          have hρ0 := ((L.mem_zeroFinset_iff (|t| + 1) ρ).mp (Finset.mem_filter.mp hρ).1).1
          have hord := (L.zeroOrder_ne_zero_iff ρ).mpr hρ0
          rw [Function.mem_support]; intro hd; simp [zeroOrder_eq_toNat, hd] at hord⟩
    have hsum_Zloc : ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ)) =
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          if (ρ : ℂ) ∈ Z_loc then (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ)))
          else 0 := by
      rw [tsum_eq_sum (s := F_loc) (fun ρ hρ => by
        split_ifs with hmem
        · exfalso; exact hρ (Finset.mem_image.mpr ⟨⟨ρ.1, hmem⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩)
        · rfl)]
      dsimp only [F_loc]
      rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
      have h1 : ∑ ρ ∈ Z_loc.attach,
            (if (ρ.1 : ℂ) ∈ Z_loc then (L.zeroOrder ρ.1 : ℂ) * (1 / (z - ρ.1) - 1 / (s₀ -
              ρ.1)) else 0) =
          ∑ ρ ∈ Z_loc.attach, (L.zeroOrder ρ.1 : ℂ) * (1 / (z - ρ.1) - 1 / (s₀ - ρ.1)) :=
        Finset.sum_congr rfl fun ⟨ρ, hρ⟩ _ => by simp [hρ]
      rw [h1, Finset.sum_attach Z_loc (fun ρ => (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ)))]
    have hsum_in : Summable
        (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
          if (ρ : ℂ) ∈ Z_loc then (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ -
            (ρ : ℂ))) else 0) :=
      summable_of_ne_finset_zero (s := F_loc) fun ρ hρ => by
        split_ifs with hmem
        · exfalso; exact hρ (Finset.mem_image.mpr ⟨⟨ρ.1, hmem⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩)
        · rfl
    have hsum_all : Summable
        (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
          (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ)))) := by
      have hdiff := L.hasMeromorphic.differentiable_entireCompletion
      have hz_s := (L.orderLE_one.summable_norm_divisor_mul_one_div_sub_add_one_div hdiff
        (by norm_num) z).of_norm
      have hs_s := (L.orderLE_one.summable_norm_divisor_mul_one_div_sub_add_one_div hdiff
        (by norm_num) s₀).of_norm
      exact (hz_s.sub hs_s).congr fun ρ => by simp only [zeroOrder_eq_toNat]; ring
    dsimp only [H]
    rw [hsub, hsum_Zloc, ← hsum_all.tsum_sub hsum_in]
    congr 1; funext ρ; split_ifs <;> ring
  -- Bound `∑'_{ρ ∉ Z_loc} m_ρ / ‖s₀ - ρ‖²` via `summable_zeroOrder_div_norm_sq_outside_le`.
  have hinv_sq_bd :
      (Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) ∧
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) ≤
        (10 * C_N + 6 * C_Z) * (ℒ / (20 * η) + deg / (20 * η) ^ 2) :=
    summable_zeroOrder_div_norm_sq_outside_le hCN_pos hCZ_pos hCN hCZ L t hη hη_le
  -- Define the holomorphic tsum remainder `H_tsum` on the open ball `U = ball s₀ (15 * η)`.
  let F_term : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℂ → ℂ :=
    fun ρ z => if (ρ : ℂ) ∈ Z_loc then 0
      else (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ)))
  let H_tsum : ℂ → ℂ := fun z => ∑' ρ, F_term ρ z
  let U : Set ℂ := Metric.ball s₀ (15 * η)
  have hgt_notZ : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      (ρ : ℂ) ∉ Z_loc → 20 * η < ‖(ρ : ℂ) - s₀‖ :=
    fun ρ hρ => ((hH_tsum s₀ (Metric.mem_closedBall_self (by positivity))).2 ρ hρ).1
  have hF_pt_bound : ∀ {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
      (ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support) (w : ℂ),
      ‖w - s₀‖ ≤ r → ((ρ : ℂ) ∉ Z_loc → ‖s₀ - (ρ : ℂ)‖ / c ≤ ‖w - (ρ : ℂ)‖) →
      ‖F_term ρ w‖ ≤ (c * r) *
        (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) := by
    intro r c hr hc ρ w hw hlow
    dsimp only [F_term]
    by_cases hZ : (ρ : ℂ) ∈ Z_loc
    · simp [hZ]
    · simp only [hZ, ↓reduceIte]
      have hs0ρ_pos : 0 < ‖s₀ - (ρ : ℂ)‖ := by rw [norm_sub_rev]; linarith [hgt_notZ ρ hZ]
      have hwρ_ge := hlow hZ
      have hwρ_pos : 0 < ‖w - (ρ : ℂ)‖ := lt_of_lt_of_le (by positivity) hwρ_ge
      have hsub_id : 1 / (w - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ)) =
          (s₀ - w) / ((w - (ρ : ℂ)) * (s₀ - (ρ : ℂ))) := by
        field_simp [norm_pos_iff.mp hwρ_pos, norm_pos_iff.mp hs0ρ_pos]; ring
      rw [hsub_id, norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_sub_rev s₀ w]
      have hden_ge := mul_le_mul_of_nonneg_right hwρ_ge hs0ρ_pos.le
      calc (L.zeroOrder ρ : ℝ) * (‖w - s₀‖ / (‖w - (ρ : ℂ)‖ * ‖s₀ - (ρ : ℂ)‖))
          ≤ (L.zeroOrder ρ : ℝ) * (r / ((‖s₀ - (ρ : ℂ)‖ / c) * ‖s₀ - (ρ : ℂ)‖)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ hr.le hw (by positivity) hden_ge)
              (Nat.cast_nonneg _)
        _ = (c * r) * ((L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) := by
            field_simp [hs0ρ_pos.ne', hc.ne']
  have hF_bound_U : ∀ (ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support)
      (w : ℂ), w ∈ U →
      ‖F_term ρ w‖ ≤ (60 * η) *
        (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) := by
    intro ρ w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    simpa only [show (4 : ℝ) * (15 * η) = 60 * η by ring] using
      hF_pt_bound (by positivity : 0 < 15 * η) (by norm_num : (0 : ℝ) < 4) ρ w hw.le fun hZ => by
        have htri : ‖(ρ : ℂ) - s₀‖ ≤ ‖(ρ : ℂ) - w‖ + ‖w - s₀‖ := by
          simpa using norm_add_le ((ρ : ℂ) - w) (w - s₀)
        have hgt := hgt_notZ ρ hZ
        rw [norm_sub_rev (ρ : ℂ) s₀, norm_sub_rev (ρ : ℂ) w] at htri
        rw [norm_sub_rev] at hgt; linarith
  have hF_diff_U : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      DifferentiableOn ℂ (F_term ρ) U := by
    intro ρ
    by_cases hZ : (ρ : ℂ) ∈ Z_loc
    · rw [show F_term ρ = fun _ => (0 : ℂ) from funext fun _ => by simp [F_term, hZ]]
      exact differentiableOn_const 0
    · intro w hw
      rw [show F_term ρ = fun z =>
        (L.zeroOrder ρ : ℂ) * (1 / (z - (ρ : ℂ)) - 1 / (s₀ - (ρ : ℂ))) from
        funext fun _ => by simp [F_term, hZ]]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hwρ_ne : w - (ρ : ℂ) ≠ 0 := fun h0 => by
        have := sub_eq_zero.mp h0; rw [this] at hw; linarith [hgt_notZ ρ hZ]
      exact (((differentiableAt_const (c := (1 : ℂ)) (x := w)).div
        ((differentiableAt_id (x := w)).sub (differentiableAt_const (c := (ρ : ℂ)) (x := w)))
        hwρ_ne).sub (differentiableAt_const _)).const_mul _ |>.differentiableWithinAt
  have hHtsum_diff : DifferentiableOn ℂ H_tsum (Metric.closedBall s₀ (10 * η)) :=
    (Complex.differentiableOn_tsum_of_summable_norm (hinv_sq_bd.1.mul_left (60 * η)) hF_diff_U
      Metric.isOpen_ball hF_bound_U).mono
      (Metric.closedBall_subset_ball (by linarith))
  have hHtsum_sphere : ∀ w ∈ Metric.sphere s₀ (10 * η),
      ‖H_tsum w‖ ≤ (10 * C_N + 6 * C_Z) * (ℒ + deg / (20 * η)) := by
    intro w hw
    have hw_ball : w ∈ Metric.closedBall s₀ (10 * η) := Metric.sphere_subset_closedBall hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hpt : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        ‖F_term ρ w‖ ≤ (20 * η) *
          (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) :=
      fun ρ => by
        simpa only [show (2 : ℝ) * (10 * η) = 20 * η by ring] using
          hF_pt_bound (by positivity : 0 < 10 * η) (by norm_num : (0 : ℝ) < 2) ρ w hw.le
            fun hZ => by
              have hhalf := ((hH_tsum w hw_ball).2 ρ hZ).2
              rwa [norm_sub_rev (ρ : ℂ) s₀] at hhalf
    have hsum_norm : Summable fun ρ => ‖F_term ρ w‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hinv_sq_bd.1.mul_left (20 * η))
    calc ‖H_tsum w‖
        ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            ‖F_term ρ w‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support, (20 * η) *
            (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum_norm (hinv_sq_bd.1.mul_left (20 * η))
      _ = (20 * η) * ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (if (ρ : ℂ) ∈ Z_loc then (0 : ℝ) else (L.zeroOrder ρ : ℝ) / ‖s₀ - (ρ : ℂ)‖ ^ 2) :=
          tsum_mul_left
      _ ≤ (20 * η) * ((10 * C_N + 6 * C_Z) * (ℒ / (20 * η) + deg / (20 * η) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_sq_bd.2 (by positivity)
      _ = (10 * C_N + 6 * C_Z) * (ℒ + deg / (20 * η)) := by
          field_simp [hη.ne']
  have hHtsum_deriv : ‖iteratedDeriv k H_tsum s₀ / (k.factorial : ℂ)‖ ≤
      (10 * C_N + 6 * C_Z) * (ℒ + deg / (20 * η)) / (10 * η) ^ k :=
    norm_iteratedDeriv_div_factorial_le_of_norm_le (by positivity)
      hHtsum_diff hHtsum_sphere k
  -- Show `H =ᶠ[𝓝 s₀] H_tsum`, hence `iteratedDeriv k H s₀ = iteratedDeriv k H_tsum s₀`.
  have hH_eq_tsum : H =ᶠ[𝓝 s₀] H_tsum := by
    have hne_ev : ∀ᶠ z in 𝓝 s₀, L.data.entireCompletion z ≠ 0 :=
      (L.hasMeromorphic.differentiable_entireCompletion.continuous.continuousAt).eventually_ne
        hs₀_ne_zero
    have hball_ev : ∀ᶠ z in 𝓝 s₀, z ∈ Metric.closedBall s₀ (10 * η) :=
      Metric.closedBall_mem_nhds s₀ (by positivity)
    filter_upwards [hne_ev, hball_ev] with z hz_ne hz_ball
    exact (hH_tsum z hz_ball).1 hz_ne
  have hiter_H_eq : iteratedDeriv k H s₀ = iteratedDeriv k H_tsum s₀ :=
    hH_eq_tsum.iteratedDeriv_eq k
  -- Relate `iteratedDeriv k (negLogDerivL L.data) s₀` to `iteratedDeriv k H s₀`,
  -- the pole term, the local zero sum, and `iteratedDeriv k (logDeriv γ) s₀`.
  have hneg_ev : negLogDerivL L.data =ᶠ[𝓝 s₀] fun z =>
      ((L.poleOrderAtOne : ℂ) * (1 / (z - 1) + 1 / z)) +
        ((Real.log (L.data.conductor : ℕ) : ℂ) / 2 - logDeriv L.data.entireCompletion s₀) +
        logDeriv L.data.gammaFactor z - H z -
        ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ)) := by
    have hs₀_gt1 : (1 : ℝ) < s₀.re := by linarith
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_gt1] with z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    rw [negLogDerivL_eq]
    dsimp only [H]
    rw [L.logDeriv_polarPolynomial_eq hz0 hz1]
    simp only [one_div]; ring
  -- Compute `iteratedDeriv k` term by term (`k ≥ 1`).
  have hk_ne : k ≠ 0 := by omega
  have hs₀_ne0 : s₀ ≠ 0 := fun h => by rw [h] at hs₀_re; norm_num at hs₀_re; linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h => by rw [h] at hs₀_re; norm_num at hs₀_re; linarith
  have hid_add : ∀ {f g : ℂ → ℂ}, ContDiffAt ℂ k f s₀ → ContDiffAt ℂ k g s₀ →
      iteratedDeriv k (fun z => f z + g z) s₀ = iteratedDeriv k f s₀ + iteratedDeriv k g s₀ :=
    fun hf hg => iteratedDeriv_add hf hg
  have hid_sub : ∀ {f g : ℂ → ℂ}, ContDiffAt ℂ k f s₀ → ContDiffAt ℂ k g s₀ →
      iteratedDeriv k (fun z => f z - g z) s₀ = iteratedDeriv k f s₀ - iteratedDeriv k g s₀ :=
    fun hf hg => iteratedDeriv_sub hf hg
  have hcd_inv : ∀ c : ℂ, s₀ - c ≠ 0 → ContDiffAt ℂ k (fun z : ℂ => 1 / (z - c)) s₀ := by
    intro c hc
    have h1 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - c)) s₀ :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) hc
    exact h1.contDiffAt.of_le le_top
  have hcd_H : ContDiffAt ℂ k H s₀ := by
    have hH_an : AnalyticAt ℂ H_tsum s₀ :=
      ((Complex.differentiableOn_tsum_of_summable_norm (hinv_sq_bd.1.mul_left (60 * η))
        hF_diff_U Metric.isOpen_ball hF_bound_U).analyticOnNhd Metric.isOpen_ball) s₀
        (Metric.mem_ball_self (by positivity))
    exact (hH_an.congr hH_eq_tsum.symm).contDiffAt.of_le le_top
  have hcd_gam : ContDiffAt ℂ k (logDeriv L.data.gammaFactor) s₀ := by
    have hgf_ne := gammaFactor_ne_zero_of_re_pos L (by linarith)
    have hgf_an := analyticAt_gammaFactor_of_re_pos L (by linarith)
    exact (hgf_an.deriv.div hgf_an hgf_ne).contDiffAt.of_le le_top
  have hcd_Z : ∀ ρ ∈ Z_loc,
      ContDiffAt ℂ k (fun z : ℂ => (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) s₀ := by
    intro ρ hρ
    have hρ0 := ((L.mem_zeroFinset_iff (|t| + 1) ρ).mp (Finset.mem_filter.mp hρ).1).1
    have hne : s₀ - ρ ≠ 0 := sub_ne_zero.mpr (fun heq => hs₀_ne_zero (heq ▸ hρ0))
    exact contDiffAt_const.mul ((hcd_inv ρ hne).sub contDiffAt_const)
  have hcd_pol : ContDiffAt ℂ k
      (fun z : ℂ => (L.poleOrderAtOne : ℂ) * (1 / (z - 1) + 1 / z)) s₀ := by
    have h0 : ContDiffAt ℂ k (fun z : ℂ => 1 / z) s₀ := by
      simpa using hcd_inv 0 (by simpa using hs₀_ne0)
    exact contDiffAt_const.mul ((hcd_inv 1 (sub_ne_zero.mpr hs₀_ne1)).add h0)
  have hiter_sum_Z : iteratedDeriv k
      (fun z : ℂ => ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) s₀ =
      ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - ρ) ^ (k + 1)) := by
    have hsum_cd : ∀ s : Finset ℂ, s ⊆ Z_loc →
        iteratedDeriv k (fun z : ℂ => ∑ ρ ∈ s,
            (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) s₀ =
          ∑ ρ ∈ s, iteratedDeriv k
            (fun z : ℂ => (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) s₀ := by
      classical
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert ρ s hρ ih =>
          have hfun : (fun z : ℂ => ∑ x ∈ insert ρ s,
                (L.zeroOrder x : ℂ) * (1 / (z - x) - 1 / (s₀ - x))) =
              (fun z => (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) +
              (fun z => ∑ x ∈ s, (L.zeroOrder x : ℂ) * (1 / (z - x) - 1 / (s₀ - x))) := by
            funext z; exact Finset.sum_insert hρ
          have hcd_s : ContDiffAt ℂ k
              (fun z : ℂ => ∑ x ∈ s, (L.zeroOrder x : ℂ) * (1 / (z - x) - 1 / (s₀ - x))) s₀ := by
            exact ContDiffAt.sum fun x hx => hcd_Z x (hs (Finset.mem_insert_of_mem hx))
          rw [hfun, iteratedDeriv_add (hcd_Z ρ (hs (Finset.mem_insert_self ρ s))) hcd_s,
            ih (fun x hx => hs (Finset.mem_insert_of_mem hx)), Finset.sum_insert hρ]
    rw [hsum_cd Z_loc (Finset.Subset.refl Z_loc)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ0 := ((L.mem_zeroFinset_iff (|t| + 1) ρ).mp (Finset.mem_filter.mp hρ).1).1
    have hne : s₀ - ρ ≠ 0 := sub_ne_zero.mpr (fun heq => hs₀_ne_zero (heq ▸ hρ0))
    have hne' : s₀ ≠ ρ := sub_ne_zero.mp hne
    rw [iteratedDeriv_const_mul_field, hid_sub (hcd_inv ρ hne) contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (fun h => absurd h hk_ne), sub_zero]
    simp only [one_div, iteratedDeriv_sub_inv ρ k hne']
  have hiter_all : iteratedDeriv k (negLogDerivL L.data) s₀ =
      (L.poleOrderAtOne : ℂ) *
        (((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - 1) ^ (k + 1)) +
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s₀ ^ (k + 1))) +
        iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ - iteratedDeriv k H_tsum s₀ -
        ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - ρ) ^ (k + 1)) := by
    rw [hneg_ev.iteratedDeriv_eq k]
    have hcd_Zsum : ContDiffAt ℂ k
        (fun z : ℂ => ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * (1 / (z - ρ) - 1 / (s₀ - ρ))) s₀ :=
      ContDiffAt.sum fun ρ hρ => hcd_Z ρ hρ
    rw [hid_sub (((hcd_pol.add contDiffAt_const).add hcd_gam).sub hcd_H) hcd_Zsum,
      hid_sub ((hcd_pol.add contDiffAt_const).add hcd_gam) hcd_H,
      hid_add (hcd_pol.add contDiffAt_const) hcd_gam,
      hid_add hcd_pol contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (fun h => absurd h hk_ne), add_zero, hiter_H_eq,
      hiter_sum_Z]
    have hpol_k : iteratedDeriv k
        (fun z : ℂ => (L.poleOrderAtOne : ℂ) * (1 / (z - 1) + 1 / z)) s₀ =
        (L.poleOrderAtOne : ℂ) *
          (((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - 1) ^ (k + 1)) +
            ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s₀ ^ (k + 1))) := by
      have h0 : iteratedDeriv k (fun z : ℂ => 1 / z) s₀ =
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / s₀ ^ (k + 1) := by
        simpa [one_div] using iteratedDeriv_sub_inv (0 : ℂ) k hs₀_ne0
      have hcd0 : ContDiffAt ℂ k (fun z : ℂ => 1 / z) s₀ := by
        simpa using hcd_inv 0 (by simpa using hs₀_ne0)
      rw [iteratedDeriv_const_mul_field,
        hid_add (hcd_inv 1 (sub_ne_zero.mpr hs₀_ne1)) hcd0, h0]
      simp only [one_div, iteratedDeriv_sub_inv (1 : ℂ) k hs₀_ne1]
    rw [hpol_k]
  -- Cancel the pole and local-zero terms algebraically!
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hneg1_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hcancel : ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-1 : ℂ) ^ k * (k.factorial : ℂ)) = 1 := by
    calc _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ) / (k.factorial : ℂ)) := by ring
      _ = 1 := by rw [hneg1_sq, div_self hfac_ne, mul_one]
  have hdiff_id :
      (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L.data) s₀) -
        ((L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
          ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * ((η : ℂ) / (s₀ - ρ)) ^ (k + 1)) =
      (L.poleOrderAtOne : ℂ) * ((η : ℂ) / s₀) ^ (k + 1) +
        (η : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k *
          (iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ / (k.factorial : ℂ))) -
        (η : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k * (iteratedDeriv k H_tsum s₀ / (k.factorial : ℂ))) := by
    rw [hiter_all]
    have hZ_cancel : (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - ρ) ^ (k + 1))) =
        ∑ ρ ∈ Z_loc, (L.zeroOrder ρ : ℂ) * ((η : ℂ) / (s₀ - ρ)) ^ (k + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [div_pow]
      calc _ = (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-1 : ℂ) ^ k * (k.factorial : ℂ))) *
            ((L.zeroOrder ρ : ℂ) * ((η : ℂ) ^ (k + 1) / (s₀ - ρ) ^ (k + 1))) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hpol1 : (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        ((L.poleOrderAtOne : ℂ) *
          (((-1 : ℂ) ^ k * (k.factorial : ℂ) / (s₀ - 1) ^ (k + 1)) +
            ((-1 : ℂ) ^ k * (k.factorial : ℂ) / s₀ ^ (k + 1))))) =
        (L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) +
        (L.poleOrderAtOne : ℂ) * ((η : ℂ) / s₀) ^ (k + 1) := by
      rw [div_pow, div_pow]
      calc _ = (L.poleOrderAtOne : ℂ) *
            ((((-1 : ℂ) ^ k / (k.factorial : ℂ)) * ((-1 : ℂ) ^ k * (k.factorial : ℂ))) *
              ((η : ℂ) ^ (k + 1) / (s₀ - 1) ^ (k + 1) + (η : ℂ) ^ (k + 1) / s₀ ^ (k + 1))) := by
            ring
        _ = _ := by rw [hcancel]; ring
    linear_combination hpol1 - hZ_cancel
  dsimp only
  rw [hdiff_id]
  have hterm1 : ‖(L.poleOrderAtOne : ℂ) * ((η : ℂ) / s₀) ^ (k + 1)‖ ≤
      deg * (1 / 10 : ℝ) ^ k := by
    have hpo_le : (L.poleOrderAtOne : ℝ) ≤ 1 := by
      rcases L.polarOrder_cases with hp | hp <;> simp [poleOrderAtOne_eq, hp]
    have hs₀_ge1 : (1 : ℝ) ≤ ‖s₀‖ := by
      have h1 := Complex.abs_re_le_norm s₀
      rw [hs₀_re, abs_of_pos (by linarith [hη])] at h1; linarith [hη]
    have hdiv_le : ‖(η : ℂ) / s₀‖ ≤ 1 / 10 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      exact (div_le_div_of_nonneg_left hη.le zero_lt_one hs₀_ge1).trans (by linarith [hη_le])
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    calc (L.poleOrderAtOne : ℝ) * ‖(η : ℂ) / s₀‖ ^ (k + 1)
        ≤ 1 * (1 / 10 : ℝ) ^ (k + 1) :=
          mul_le_mul hpo_le (pow_le_pow_left₀ (norm_nonneg _) hdiv_le _) (by positivity) zero_le_one
      _ ≤ deg * (1 / 10 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k, hdeg_ge1]
  have hterm2 : ‖(η : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k *
      (iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ / (k.factorial : ℂ)))‖ ≤
      deg * (1 / 10 : ℝ) ^ k := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have hs₀_ge1_re : (1 : ℝ) ≤ s₀.re := by rw [hs₀_re]; linarith [hη]
    calc η ^ (k + 1) * ‖iteratedDeriv k (logDeriv L.data.gammaFactor) s₀ / (k.factorial : ℂ)‖
        ≤ η ^ (k + 1) * (16 * deg * (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (norm_iteratedDeriv_logDeriv_gammaFactor_le L hs₀_ge1_re hk) (by positivity)
      _ = (16 * η) * deg * (4 * η) ^ k := by rw [pow_succ', mul_pow]; ring
      _ ≤ 1 * deg * (1 / 10 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hη_le]) (by positivity))
            (pow_le_pow_left₀ (by positivity) (by linarith [hη_le]) k) (by positivity)
              (by positivity)
      _ = deg * (1 / 10 : ℝ) ^ k := by ring
  have hterm3 : ‖(η : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k *
      (iteratedDeriv k H_tsum s₀ / (k.factorial : ℂ)))‖ ≤
      (10 * C_N + 6 * C_Z) * (η * ℒ + deg) * (1 / 10 : ℝ) ^ k := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    calc η ^ (k + 1) * ‖iteratedDeriv k H_tsum s₀ / (k.factorial : ℂ)‖
        ≤ η ^ (k + 1) * ((10 * C_N + 6 * C_Z) * (ℒ + deg / (20 * η)) / (10 * η) ^ k) :=
          mul_le_mul_of_nonneg_left hHtsum_deriv (by positivity)
      _ = (10 * C_N + 6 * C_Z) * (η * ℒ + deg / 20) * (1 / 10 : ℝ) ^ k := by
          rw [pow_succ, mul_pow, one_div, inv_pow]; field_simp [hη.ne']
      _ ≤ (10 * C_N + 6 * C_Z) * (η * ℒ + deg) * (1 / 10 : ℝ) ^ k := by
          gcongr; linarith [hdeg_ge1]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have hpow_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k := by positivity
  have h2 : deg * (1 / 10 : ℝ) ^ k ≤ (η * ℒ + deg) * (1 / 10 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hη.le hℒ_nn]) hpow_nn
  have h3 : (10 * C_N + 6 * C_Z + 2) * ((η * ℒ + deg) * (1 / 10 : ℝ) ^ k) ≤
      C_D * ((η * ℒ + deg) * (1 / 10 : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_D]; linarith [hCN_pos, hCZ_pos]) (by positivity)
  linarith [hterm1, hterm2, hterm3, h2, h3]

end StandardLData

end Papers.arxiv_2202_07961

end
